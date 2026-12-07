-- Prove2me | Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs
-- name    : QCatCVQC_Amp_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:38.008463+00:00
-- url     : https://prove2.me/theorems/8a8b7543-cfd1-5e18-8483-9ac932bb9267
-- title:
--   ZX Hamiltonians, Construction 4, good transcripts and qualifying rounds (Definition 14, eq. (9))
-- statement:
--   **ZX Hamiltonians** $H_{\lambda,x}=\sum_{j=1}^M\Pi_j$: each $\Pi_j$ penalizes listed local outcomes when its qubits are measured in the $X$ or $Z$ basis. The **uniform-term test** samples $j$ uniformly and rejects with probability $\mathrm{Tr}(\Pi_j\rho)$, in total $\mathrm{Tr}(H\rho)/M$.
--
--   **Construction 4.** $N=\lceil128\lambda(1/(\eta\Delta)+1/\Delta^2)\rceil$ sequential runs of a testable verifier with fresh coins; reject if a test run rejects; otherwise accept iff the accepting check runs number at least $\frac{c+s}{2}|B|$.
--
--   **The repetition experiment.** Fair branch choices; history-dependent conditional laws of each round's verdict and data; abort after a failed test. $p_{T,i},p_{C,i}$ are the conditional test and check acceptance probabilities given $\tau_{i-1}$. **Definition 14**: $\tau\in\mathsf{Good}$ if it is accepted and at least $N-K$ rounds, $K=\lfloor\Delta N/24\rfloor$, have $p_{T,i}\ge1-\eta$. **Eq. (9)**: a round qualifies if it is reached before an abort, $p_{T,i}\ge1-\eta$ and $p_{C,i}>s+\Delta/4$; $J$ counts them. $X_i$ indicates an accepted check round before an abort; $E[X_i\mid\tau_{i-1}]=p_{C,i}/2$ before an abort.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 44-46 (PDF 47-49), Theorems 12, 13 (ZX Hamiltonians, uniform-term test); pp. 50-53 (PDF 53-56), Construction 4, Definition 14, eq. (9)

import Mathlib
import Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # Witness-preserving CVQC for QMA (Section 7)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Section 7.1 (ZX Hamiltonians, pp. 44–48, PDF 47–51)
and Section 7.2 (Construction 4, Definition 14, eq. (9), pp. 50–53, PDF 53–56). -/

variable {G : GateSet}

/-! ## ZX Hamiltonians and the uniform-term test -/

/-- A projector term of a ZX Hamiltonian on `N` qubits: on the qubits `supp` (in order), each measured
in the `X` basis (`xb = true`) or the `Z` basis, the projector onto the local outcomes listed in
`bad`; the identity elsewhere. It is diagonal in a product of `X`/`Z` bases. -/
structure ZXTerm (N : ℕ) where
  supp : List (Fin N)
  xb : List Bool
  bad : List (List Bool)

/-- `H^{⊗S}`: Hadamards on the qubits `k` with `S k`. -/
def hadOn {N : ℕ} (S : Fin N → Bool) : Matrix (Bits N) (Bits N) ℂ :=
  Matrix.of fun y y' => ∏ k, if S k then
      (if y k && y' k then -1 else 1) / (Real.sqrt 2 : ℂ)
    else if y k = y' k then 1 else 0

/-- The qubits of a term measured in the `X` basis. -/
def ZXTerm.xs {N : ℕ} (T : ZXTerm N) : Fin N → Bool :=
  fun k => decide (∃ t : Fin T.supp.length, T.supp.get t = k ∧ T.xb.getD t.val false = true)

/-- The projector `Π` of a term. -/
def ZXTerm.proj {N : ℕ} (T : ZXTerm N) : Matrix (Bits N) (Bits N) ℂ :=
  hadOn T.xs * Matrix.diagonal (fun y => if T.supp.map y ∈ T.bad then 1 else 0) * hadOn T.xs

/-- A well-formed `k`-local term: at most `k` distinct qubits, one basis per qubit, distinct
penalized outcomes of the right length (so that `Π` is a projector). -/
def ZXTerm.Valid {N : ℕ} (k : ℕ) (T : ZXTerm N) : Prop :=
  T.supp.Nodup ∧ T.supp.length ≤ k ∧ T.xb.length = T.supp.length ∧ T.bad.Nodup ∧
    ∀ o ∈ T.bad, o.length = T.supp.length

/-- The description of a term. -/
def ZXTerm.enc {N : ℕ} (T : ZXTerm N) : Str :=
  tup [tup (T.supp.map fun k => encNat k.val), T.xb, tup T.bad]

/-- A family of ZX Hamiltonians `H_{λ,x} = Σ_{j=1}^M Π_j` on `N(λ, x)` qubits. -/
structure ZXHam where
  N : ℕ → Str → ℕ
  terms : (l : ℕ) → (x : Str) → List (ZXTerm (N l x))

/-- `H_{λ,x}`. -/
def ZXHam.H (H : ZXHam) (l : ℕ) (x : Str) : Matrix (Bits (H.N l x)) (Bits (H.N l x)) ℂ :=
  ((H.terms l x).map ZXTerm.proj).sum

/-- **The uniform-term test** (Theorem 13, p. 45): sample one of the `M` terms uniformly, measure its
qubits in its bases, reject iff the outcome is penalized; rejection probability
`(1/M) Σ_j Tr(Π_j ρ)`. -/
def ZXHam.rej (H : ZXHam) (l : ℕ) (x : Str) (ρ : Matrix (Bits (H.N l x)) (Bits (H.N l x)) ℂ) : ℝ :=
  (((H.terms l x).map fun T => accProb T.proj ρ).sum) / (H.terms l x).length

/-- A uniformly generated, polynomial-size family of `k`-local ZX Hamiltonians. -/
def ZXHam.IsEfficient (H : ZXHam) (k : ℕ) : Prop :=
  IsUniform (fun s : Str => s)
    (fun s => tup ([encNat (H.N (unaryVal (comp s 0)) (comp s 1))] ++
      (H.terms (unaryVal (comp s 0)) (comp s 1)).map ZXTerm.enc)) ∧
  ∀ l x, 0 < (H.terms l x).length ∧ ∀ T ∈ H.terms l x, T.Valid k

/-! ## Construction 4 (Sequential Amplification) -/

/-- The repetition count `N = ⌈128 λ (1/(ηΔ) + 1/Δ²)⌉` of Construction 4, `Δ = c − s`. -/
def c4N (c s η : ℕ → ℕ → ℝ) (l n : ℕ) : ℕ :=
  ⌈128 * (l : ℝ) * (1 / (η l n * (c l n - s l n)) + 1 / (c l n - s l n) ^ 2)⌉₊

/-- **The verifier of Construction 4** (p. 51) for a testable base verifier `V` (first coin = branch,
`0` = `V_T`, `1` = `V_check`) with parameters `c, s, η`: `N` sequential runs of `V` with fresh coins;
`V'` rejects if some test run rejects, and otherwise accepts iff the number of accepting check runs
is at least `((c + s)/2)·|B|`, `B` the set of check runs. -/
def c4Verifier (V : Verifier) (c s η : ℕ → ℕ → ℝ) : Verifier where
  shape l n :=
    let sh := V.shape l n
    { rounds := c4N c s η l n * sh.rounds
      qlen := sh.qlen
      alen := sh.alen
      coins := c4N c s η l n * sh.coins }
  vf str :=
    let l := unaryVal (comp str 0)
    let x := comp str 1
    let n := x.length
    let sh := V.shape l n
    let Nr := c4N c s η l n
    let r := comp str 2
    let i := unaryVal (comp str 3)
    let ans := (untup str).drop 4
    let rk (k : ℕ) : Bits sh.coins := bitsOf _ (sub r (k * sh.coins) sh.coins)
    let ansk (k : ℕ) : List Str := (List.range sh.rounds).map fun j => ans.getD (k * sh.rounds + j) []
    if i < Nr * sh.rounds then
      let k := i / sh.rounds
      let j := i % sh.rounds
      V.vf (vIn l x (rk k) j ((ansk k).take j))
    else
      let vk (k : ℕ) : Bool := V.verdict l x (rk k) (ansk k)
      let testFail := (List.range Nr).any fun k => !(firstCoin (rk k)) && !(vk k)
      let nB := ((List.range Nr).filter fun k => firstCoin (rk k)).length
      let nAcc := ((List.range Nr).filter fun k => firstCoin (rk k) && vk k).length
      [!testFail && decide (((c l n + s l n) / 2) * (nB : ℝ) ≤ (nAcc : ℝ))]

/-! ## The repetition experiment of Section 7.2 (Definition 14, eq. (9), Claims 5–7)

The classical history of `N` sequential repetitions: in round `i` the verifier picks the branch `c_i`
(`false` = test, `true` = check) with a fair coin, independently of the past; given the history
`τ_{i−1}`, the round's verdict `b_i` and further classical data `e_i` (coins, transcript, outcomes)
have an arbitrary conditional law (`kT` in the test branch, `kC` in the check branch). After the first
failed test the verifier has aborted; later rounds carry `b_i = 0` and the default data. -/

/-- One round of history: (branch, verdict, data). -/
abbrev HStep (E : Type) := Bool × Bool × E

/-- The conditional laws of a repetition experiment. -/
structure RepGame (E : Type) [Fintype E] where
  kT : List (HStep E) → Bool × E → ℝ
  kC : List (HStep E) → Bool × E → ℝ

/-- The conditional laws are probability distributions. -/
def RepGame.Valid {E : Type} [Fintype E] (g : RepGame E) : Prop :=
  ∀ h, (∀ o, 0 ≤ g.kT h o) ∧ (∀ o, 0 ≤ g.kC h o) ∧ ∑ o, g.kT h o = 1 ∧ ∑ o, g.kC h o = 1

/-- The verifier has aborted on the history `h`: some test round rejected. -/
def abortedH {E : Type} (h : List (HStep E)) : Prop := ∃ st ∈ h, st.1 = false ∧ st.2.1 = false

/-- The prefix `τ_{i}` of a full history. -/
def pre {E : Type} {N : ℕ} (h : Fin N → HStep E) (i : ℕ) : List (HStep E) := (List.ofFn h).take i

open Classical in
/-- The probability of a full history of `N` rounds. -/
def RepGame.prob {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) {N : ℕ}
    (h : Fin N → HStep E) : ℝ :=
  ∏ i : Fin N, (1 / 2 : ℝ) *
    if abortedH (pre h i.val) then (if (h i).2.1 = false ∧ (h i).2.2 = default then 1 else 0)
    else if (h i).1 then g.kC (pre h i.val) (h i).2 else g.kT (pre h i.val) (h i).2

/-- `p_T`: conditional probability that the test passes in the next round given the history. -/
def RepGame.pT {E : Type} [Fintype E] (g : RepGame E) (τ : List (HStep E)) : ℝ :=
  ∑ e, g.kT τ (true, e)

/-- `p_C`: conditional probability that the check passes in the next round given the history. -/
def RepGame.pC {E : Type} [Fintype E] (g : RepGame E) (τ : List (HStep E)) : ℝ :=
  ∑ e, g.kC τ (true, e)

open Classical in
/-- Acceptance by the Construction 4 verifier with thresholds `c, s`: no test failed and the
accepting check rounds number at least `((c + s)/2)·|B|`. -/
def acceptedH {E : Type} {N : ℕ} (c s : ℝ) (h : Fin N → HStep E) : Prop :=
  ¬ abortedH (List.ofFn h) ∧
    (c + s) / 2 * ((Finset.univ.filter fun i => (h i).1 = true).card : ℝ) ≤
      ((Finset.univ.filter fun i => (h i).1 = true ∧ (h i).2.1 = true).card : ℝ)

open Classical in
/-- **Definition 14, `Good_λ`**: `τ` is accepted and at least `N − K` rounds `i`, `K = ⌊ΔN/24⌋`,
have conditional test-acceptance probability `≥ 1 − η` given `τ_{i−1}`. -/
def RepGame.Good {E : Type} [Fintype E] (g : RepGame E) {N : ℕ} (c s η : ℝ)
    (h : Fin N → HStep E) : Prop :=
  acceptedH c s h ∧
    (N : ℝ) - ⌊(c - s) * N / 24⌋₊ ≤ ((Finset.univ.filter fun i : Fin N => 1 - η ≤ g.pT (pre h i.val)).card : ℝ)

open Classical in
/-- **Qualifying rounds, eq. (9)**, and their number `J(τ)`: rounds reached before an abort with
`p_{T,i} ≥ 1 − η` and `p_{C,i} > s + Δ/4`. -/
def RepGame.J {E : Type} [Fintype E] (g : RepGame E) {N : ℕ} (c s η : ℝ) (h : Fin N → HStep E) : ℕ :=
  (Finset.univ.filter fun i : Fin N => ¬ abortedH (pre h i.val) ∧ 1 - η ≤ g.pT (pre h i.val) ∧
    s + (c - s) / 4 < g.pC (pre h i.val)).card

open Classical in
/-- `X_i`: the verifier picked `V_C` in round `i`, the prover passed it, and no abort happened earlier. -/
def Xi {E : Type} {N : ℕ} (h : Fin N → HStep E) (i : Fin N) : ℝ :=
  if (h i).1 = true ∧ (h i).2.1 = true ∧ ¬ abortedH (pre h i.val) then 1 else 0

open Classical in
/-- `E[X_i | τ_{i−1}] = ½ p_{C,i}` before an abort, `0` after. -/
def RepGame.condX {E : Type} [Fintype E] (g : RepGame E) {N : ℕ} (h : Fin N → HStep E) (i : Fin N) : ℝ :=
  if abortedH (pre h i.val) then 0 else g.pC (pre h i.val) / 2

open Classical in
/-- Probability of an event over full histories. -/
def RepGame.P {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (N : ℕ)
    (Ev : (Fin N → HStep E) → Prop) : ℝ :=
  ∑ h : Fin N → HStep E, if Ev h then g.prob h else 0

end QCatCVQC


