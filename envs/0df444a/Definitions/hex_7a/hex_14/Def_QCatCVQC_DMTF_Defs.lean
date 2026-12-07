-- Prove2me | Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs
-- name    : QCatCVQC_DMTF_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:27.825905+00:00
-- url     : https://prove2.me/theorems/7a1469a4-8c40-57f6-8cb5-553abf5f24b4
-- title:
--   Dual-mode trapdoor functions with state recovery, LWE (Section 4.1), Construction 1 (Definition 10)
-- statement:
--   **Definition 10.** A dual-mode trapdoor function family $\{f_{pp}:X\times R\to Y\}$, $X=\{0,1\}^N$, has a PPT $\mathsf{Setup}(1^\lambda,\mathrm{mode})$ for $\mathrm{mode}\in\{\mathrm{recovery},\mathrm{injective}\}$ with good events of probability $\ge1-\nu_{\mathrm{mode}}$; computationally indistinguishable public parameters in the two modes; efficient evaluation with a randomness mass function $p$ whose support $R$ is recognizable in polynomial time and a preparable state $|\mathrm{rand}_{pp}\rangle=\sum_r\sqrt{p(r)}|r\rangle$; an injective-mode extractor with $\mathsf{Ext}(td,f_{pp}(x;r))=x$; and a QPT $\mathsf{Recover}$ such that, after coherent evaluation on a pure input $\sum_x\alpha_x|\phi_x\rangle_A|x\rangle_B$ and measurement of $y$,
--
--   $$\Pr_y\Big[\tfrac12\|\rho^y_{A,B}-|\psi\rangle\langle\psi|\|_1>\tau(\lambda)\Big]\le\beta(\lambda)$$
--
--   for every good recovery key, with $\tau,\beta$ negligible. $(1-\delta)$-state recovery means $\tau\le\delta$. The averaged error is $d=\tfrac12\|\mathsf{Recover}_{td}\circ\mathsf{Exp}_{pp}-\mathrm{Id}\|_\diamond$.
--
--   **LWE.** Post-quantum decisional $\mathsf{LWE}_{n,m,q,D_{\mathbb Z,\sigma}}$ with $n=\kappa^2$, a prime $2^{8\kappa}\le q<2^{8\kappa+1}$, $m=\lceil c_0n\log_2q\rceil$, $\sigma=n$ (uniform secret, errors reduced mod $q$, modulus-to-noise ratio $2^{\Theta(\kappa)}$). "Under LWE" means: for every sufficiently large $c_0$, if this holds for every choice of the primes, the statement holds.
--
--   **Construction 1** objects: $t=\kappa+\lceil\log_2(16m)\rceil+10$, $B=\lceil t\sigma\rceil$, $\sigma'=2^{3\kappa}mB$, $B'=\lceil t\sigma'\rceil$, the truncated Gaussians $\chi_B,\chi_{B'}$, $p(z)=\prod_i\chi_{B'}(z_i)$, $c_e=\sum_z\sqrt{p(z)p(z-e)}$, $\eta_e=1-c_e$, $\Lambda_e(\rho)=c_e\rho+(1-c_e)\mathcal D_Z(\rho)$, $f_{A,u}(b;(x,z))=Ax+bu+z\bmod q$, and $\mathsf{Recover}$ conditioned on $y$ (XOR the encoding of the decoder's output into the randomness register).
--
--   **Formalization Note** Classical data are fixed-length bit strings; the recovery experiment uses the ideal randomness state. The lattice decoder of [MP11] is not formalized: Construction 1's $\mathsf{Recover}$ takes any decoder as a parameter, and Claim 1 assumes its correctness on the decoding ball.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 20-22 (PDF 23-25), Definition 10 and Lemma 2; pp. 23-27 (PDF 26-30), Theorem 8, Construction 1, the LWE assumption, Claim 1

import Mathlib
import Definitions.hex_ce.hex_14.Def_QCatCVQC_Prelim_CVQC

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # Dual-mode trapdoor functions with state recovery, LWE, Construction 1 (Section 4)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Section 4: Definition 10 (pp. 20–22, PDF 23–25),
Lemma 2 (p. 22), Section 4.1 (pp. 23–27, PDF 26–30).

**Formalization Note** All classical data (public parameters, trapdoors, evaluation randomness,
outputs) are fixed-length bit vectors whose lengths are functions of `λ`. The randomness domain
`R` is encoded in `rlen` bits; strings of mass zero are not in `R`. -/

variable {G : GateSet}

/-- The data of a dual-mode trapdoor function family `F = {f_pp : X × R → Y}` with
`X = {0,1}^{N(λ)}` (Definition 10). `mode = false` is the recovery mode, `true` the injective mode.
`recover λ td y` is the circuit of `Recover` on `recW λ` wires: the input register `B` on wires
`0 … N−1`, the randomness register `C` on the next `rlen` wires, workspace `|0⟩` on the rest; its
output is `B`. `prep λ pp k` prepares `|rand_pp⟩` on its first `rlen` wires to accuracy `2^{-k}`.
`τ, β, ν_recovery, ν_injective` are the claimed error functions and `goodRec`, `goodInj` the good
setup events. -/
structure DMTF (G : GateSet) where
  N : ℕ → ℕ
  scoins : ℕ → ℕ
  ppLen : ℕ → ℕ
  tdLen : ℕ → ℕ
  setup : (l : ℕ) → Bool → Bits (scoins l) → Bits (ppLen l) × Bits (tdLen l)
  rlen : ℕ → ℕ
  ylen : ℕ → ℕ
  f : (l : ℕ) → Bits (ppLen l) → Bits (N l) → Bits (rlen l) → Bits (ylen l)
  pmass : (l : ℕ) → Bits (ppLen l) → Bits (rlen l) → ℝ
  ext : (l : ℕ) → Bits (tdLen l) → Bits (ylen l) → Option (Bits (N l))
  recW : ℕ → ℕ
  recover : (l : ℕ) → Bits (tdLen l) → Bits (ylen l) → GateSeq G (recW l)
  prepW : ℕ → ℕ → ℕ
  prep : (l : ℕ) → Bits (ppLen l) → (k : ℕ) → GateSeq G (prepW l k)
  τ : ℕ → ℝ
  β : ℕ → ℝ
  νrec : ℕ → ℝ
  νinj : ℕ → ℝ
  goodRec : (l : ℕ) → Bits (ppLen l) × Bits (tdLen l) → Prop
  goodInj : (l : ℕ) → Bits (ppLen l) × Bits (tdLen l) → Prop

namespace DMTF

variable (F : DMTF G)

/-- The distribution of `pp` from `Setup(1^λ, mode)` (unconditioned). -/
def ppDist (l : ℕ) (mode : Bool) (pp : Bits (F.ppLen l)) : ℝ :=
  ((Finset.univ.filter fun c => (F.setup l mode c).1 = pp).card : ℝ) / 2 ^ F.scoins l

open Classical in
/-- Probability of a setup event in a mode. -/
def setupProb (l : ℕ) (mode : Bool) (E : Bits (F.ppLen l) × Bits (F.tdLen l) → Prop) : ℝ :=
  ((Finset.univ.filter fun c => E (F.setup l mode c)).card : ℝ) / 2 ^ F.scoins l

/-- The state `|rand_pp⟩ = Σ_r √p(r) |r⟩`. -/
def randVec (l : ℕ) (pp : Bits (F.ppLen l)) : Bits (F.rlen l) → ℂ :=
  fun r => (Real.sqrt (F.pmass l pp r) : ℂ)

/-- The experiment `Exp(pp, |ψ⟩)` of Definition 10 conditioned on the output `y` (ideal preparation):
the subnormalized vector `Σ_x α_x |φ_x⟩_A |x⟩_B Σ_{r : f(x;r) = y} √p(r) |r⟩_C` on `(B, C) ⊗ A`, for
an input `ψ` on `B ⊗ A` (reference `A`). Its squared norm is `Pr[y]`. -/
def expVec (l : ℕ) (pp : Bits (F.ppLen l)) {A : Type} (ψ : Bits (F.N l) × A → ℂ)
    (y : Bits (F.ylen l)) : Bits (F.N l + F.rlen l) × A → ℂ :=
  fun p => let xr := splitBits (F.N l) (F.rlen l) p.1
    ψ (xr.1, p.2) * (Real.sqrt (F.pmass l pp xr.2) : ℂ) * if F.f l pp xr.1 xr.2 = y then 1 else 0

/-- The channel of `Recover_{td,y}` on `(B, C)`, with the identity on a reference `A`: run the
recover circuit on `B, C` and `|0⟩` workspace, keep `B`. -/
def recChan (l : ℕ) (td : Bits (F.tdLen l)) (y : Bits (F.ylen l)) {A : Type} [Fintype A]
    [DecidableEq A] (ρ : Matrix (Bits (F.N l + F.rlen l) × A) (Bits (F.N l + F.rlen l) × A) ℂ) :
    Matrix (Bits (F.N l) × A) (Bits (F.N l) × A) ℂ :=
  let W := (seqU (F.recover l td y) * placeEmbed (F.recW l) 0 (F.N l + F.rlen l)) ⊗ₖ
    (1 : Matrix A A ℂ)
  restrictWin (F.recW l) 0 (F.N l) (W * ρ * Wᴴ)

/-- The recovered joint state `ρ^y_{A,B}` conditioned on `y`, normalized (zero if `Pr[y] = 0`). -/
def recovered (l : ℕ) (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)) {A : Type} [Fintype A]
    [DecidableEq A] (ψ : Bits (F.N l) × A → ℂ) (y : Bits (F.ylen l)) :
    Matrix (Bits (F.N l) × A) (Bits (F.N l) × A) ℂ :=
  let v := F.expVec l pp ψ y
  ((star v ⬝ᵥ v).re)⁻¹ • F.recChan l td y (proj v)

/-- The channel `Recover_td ∘ Exp_pp` on `B` (output `y` and ancillas discarded). -/
def recExp (l : ℕ) (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)) :
    Superop (Bits (F.N l)) (Bits (F.N l)) :=
  fun ρ => Matrix.of fun x x' => ∑ y : Bits (F.ylen l),
    F.recChan l td y (A := Unit)
      (Matrix.of fun p p' =>
        let xr := splitBits (F.N l) (F.rlen l) p.1
        let xr' := splitBits (F.N l) (F.rlen l) p'.1
        ρ xr.1 xr'.1 * (Real.sqrt (F.pmass l pp xr.2) : ℂ) * (Real.sqrt (F.pmass l pp xr'.2) : ℂ) *
          (if F.f l pp xr.1 xr.2 = y ∧ F.f l pp xr'.1 xr'.2 = y then 1 else 0)) (x, ()) (x', ())

/-- The averaged recovery error `d = ½‖Recover_td ∘ Exp_pp − Id‖_⋄` of a key (Definition 10). -/
def avgErr (l : ℕ) (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)) : ℝ :=
  halfDiamond (F.recExp l pp td) idOp

/-- **Definition 10** (pp. 20–22): `F` is a dual-mode trapdoor function family with state recovery,
with the error functions `τ, β, ν_recovery, ν_injective` (all negligible):
1. efficient generation: `Setup` is a classical polynomial-time algorithm of its coins, with
   polynomially many coins and polynomial-length outputs; each mode's good event has probability
   at least `1 − ν_mode(λ)`;
2. dual-mode indistinguishability of the unconditioned `pp` distributions against QPT algorithms;
3. efficient evaluation (`f` polynomial-time), `p` a probability mass function on `R`, membership
   in `R` (positive mass) decidable in polynomial time (the PPT verifier of Construction 2 checks
   `r_i, r_j ∈ R`, p. 30), and
   `|rand_pp⟩` preparable within trace distance `2^{-k}` by a circuit generated in time
   `poly(λ, k)`;
4. injective-mode trapdoor: a deterministic polynomial-time `Ext` with `Ext(td, f_pp(x; r)) = x` for
   every good injective key and every `(x, r) ∈ X × R`;
5. recovery-mode trapdoor: a QPT `Recover` (circuits generated uniformly from `(1^λ, td, y)`) such
   that for every good recovery key, every reference `A` and every pure input `|ψ⟩` on `A, B`,
   `Pr_y[½‖ρ^y_{A,B} − |ψ⟩⟨ψ|‖₁ > τ(λ)] ≤ β(λ)`. -/
def IsDMTF : Prop :=
  -- 1. efficient generation and good events
  (PolyBounded F.scoins ∧ PolyBounded F.ppLen ∧ PolyBounded F.tdLen ∧ PolyBounded F.rlen ∧
    PolyBounded F.ylen ∧ PolyBounded F.N ∧
    (∃ g : Str → Str, PolyTimeComputable g ∧ ∀ l mode c,
      g (tup [unary l, [mode], strOf c]) = tup [strOf (F.setup l mode c).1, strOf (F.setup l mode c).2]) ∧
    (∀ l, 1 - F.νrec l ≤ F.setupProb l false (F.goodRec l)) ∧
    (∀ l, 1 - F.νinj l ≤ F.setupProb l true (F.goodInj l)) ∧
    Negligible F.νrec ∧ Negligible F.νinj) ∧
  -- 2. dual-mode indistinguishability
  CompIndist G F.ppLen (fun l => F.ppDist l true) (fun l => F.ppDist l false) ∧
  -- 3. efficient evaluation and range superposition
  ((∃ g : Str → Str, PolyTimeComputable g ∧ ∀ l pp x r,
      g (tup [unary l, strOf pp, strOf x, strOf r]) = strOf (F.f l pp x r)) ∧
    (∀ l pp r, 0 ≤ F.pmass l pp r) ∧ (∀ l pp, ∑ r, F.pmass l pp r = 1) ∧
    (∃ g : Str → Str, PolyTimeComputable g ∧ ∀ l pp r,
      g (tup [unary l, strOf pp, strOf r]) = [decide (0 < F.pmass l pp r)]) ∧
    IsUniform (fun s : Σ m, GateSeq G m => encSeq s.2)
      (fun s => ⟨F.prepW (unaryVal (comp s 0)) (unaryVal (comp s 2)),
        F.prep (unaryVal (comp s 0)) (bitsOf _ (comp s 1)) (unaryVal (comp s 2))⟩) ∧
    (∀ l pp k, F.rlen l ≤ F.prepW l k ∧
      traceDist (restrictWin0 (F.prepW l k) 0 (F.rlen l)
          (seqU (F.prep l pp k) * proj (ket (zeros _)) * (seqU (F.prep l pp k))ᴴ))
        (proj (F.randVec l pp)) ≤ 1 / 2 ^ k)) ∧
  -- 4. injective-mode trapdoor
  ((∃ g : Str → Str, PolyTimeComputable g ∧ ∀ l td y,
      g (tup [unary l, strOf td, strOf y]) =
        match F.ext l td y with | some x => tup [[true], strOf x] | none => tup [[false]]) ∧
    ∀ l key, F.goodInj l key → ∀ x r, 0 < F.pmass l key.1 r → F.ext l key.2 (F.f l key.1 x r) = some x) ∧
  -- 5. recovery-mode trapdoor
  (IsUniform (fun s : Σ m, GateSeq G m => encSeq s.2)
      (fun s => ⟨F.recW (unaryVal (comp s 0)),
        F.recover (unaryVal (comp s 0)) (bitsOf _ (comp s 1)) (bitsOf _ (comp s 2))⟩) ∧
    (∀ l, F.N l + F.rlen l ≤ F.recW l) ∧
    Negligible F.τ ∧ Negligible F.β ∧
    ∀ l key, F.goodRec l key → ∀ (A : Type) [Fintype A] [DecidableEq A]
      (ψ : Bits (F.N l) × A → ℂ), IsUnitVec ψ →
      (∑ y, if F.τ l < traceDist (F.recovered l key.1 key.2 ψ y) (proj ψ)
        then (star (F.expVec l key.1 ψ y) ⬝ᵥ F.expVec l key.1 ψ y).re else 0) ≤ F.β l)

/-- **`(1 − δ)`-state recovery** (Definition 10, p. 22): `F` satisfies Definition 10 with
`τ ≤ δ`; the conditional failure `β` and the setup failure `ν_recovery` are kept separate. -/
def StateRecovery (δ : ℕ → ℝ) : Prop := F.IsDMTF ∧ ∀ l, F.τ l ≤ δ l

end DMTF

/-! ## Decisional LWE with the parameters of Section 4.1 -/

/-- The discrete Gaussian weight `e^{-π a²/σ²}`. -/
def gaussW (σ : ℝ) (a : ℤ) : ℝ := Real.exp (-Real.pi * (a : ℝ) ^ 2 / σ ^ 2)

/-- `D_{ℤ,σ}` reduced modulo `q`: the mass of the residue `a ∈ {0, …, q−1}`. -/
def dgModQ (σ : ℝ) (q : ℕ) (a : ℕ) : ℝ :=
  (∑' k : ℤ, if (k % (q : ℤ)).toNat = a then gaussW σ k else 0) / ∑' k : ℤ, gaussW σ k

/-- A residue modulo `q` as a `w`-bit string (least significant bit first). -/
def encRes (w : ℕ) (a : ℕ) : Str := List.ofFn fun j : Fin w => a.testBit j.val

/-- The bit encoding of an LWE sample `(A, b) ∈ ℤ_q^{m×n} × ℤ_q^m`, entries in `⌈log₂ q⌉` bits. -/
def encLWE (n m q : ℕ) (A : Fin m → Fin n → Fin q) (b : Fin m → ℕ) :
    Bits ((m * n + m) * Nat.clog 2 q) :=
  bitsOf _ (((List.ofFn fun i => (List.ofFn fun j => encRes (Nat.clog 2 q) (A i j).val).flatten).flatten) ++
    (List.ofFn fun i => encRes (Nat.clog 2 q) (b i)).flatten)

/-- The distribution of `(A, As + e mod q)`: `A`, `s` uniform, `e ← D_{ℤ,σ}^m` reduced mod `q`. -/
def lweReal (n m q : ℕ) (σ : ℝ) : Bits ((m * n + m) * Nat.clog 2 q) → ℝ := fun s =>
  ∑ A : Fin m → Fin n → Fin q, ∑ sec : Fin n → Fin q, ∑ e : Fin m → Fin q,
    if encLWE n m q A (fun i => ((∑ j, (A i j).val * (sec j).val) + (e i).val) % q) = s then
      (1 / (q : ℝ) ^ (m * n)) * (1 / (q : ℝ) ^ n) * ∏ i, dgModQ σ q (e i).val
    else 0

/-- The distribution of `(A, u)` with `A, u` uniform. -/
def lweRand (n m q : ℕ) : Bits ((m * n + m) * Nat.clog 2 q) → ℝ := fun s =>
  ∑ A : Fin m → Fin n → Fin q, ∑ u : Fin m → Fin q,
    if encLWE n m q A (fun i => (u i).val) = s then (1 / (q : ℝ) ^ (m * n)) * (1 / (q : ℝ) ^ m) else 0

/-- **Post-quantum decisional `LWE_{n,m,q,D_{ℤ,σ}}`** for parameter functions of `κ`: no non-uniform
QPT algorithm with quantum advice distinguishes `(A, As + e)` from `(A, u)` with non-negligible
advantage in `κ`. -/
def LWEHard (G : GateSet) (n m q : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  CompIndist G (fun κ => (m κ * n κ + m κ) * Nat.clog 2 (q κ))
    (fun κ => lweReal (n κ) (m κ) (q κ) (σ κ)) (fun κ => lweRand (n κ) (m κ) (q κ))

/-- A choice of moduli as in Section 4.1: `q(κ)` a prime with `2^{8κ} ≤ q < 2^{8κ+1}`. -/
def Sec41Prime (qs : ℕ → ℕ) : Prop :=
  ∀ κ, (qs κ).Prime ∧ 2 ^ (8 * κ) ≤ qs κ ∧ qs κ < 2 ^ (8 * κ + 1)

/-- **The LWE assumption of Section 4.1** (p. 26) with constant `c₀`: for every choice of primes
`2^{8κ} ≤ q < 2^{8κ+1}`, `LWE_{n,m,q,D_{ℤ,σ}}` is hard with `n = κ²`, `m = ⌈c₀ n log₂ q⌉`, `σ = n`
(modulus-to-noise ratio `q/σ = 2^{Θ(κ)}`). -/
def LWESec41 (G : GateSet) (c₀ : ℝ) : Prop :=
  ∀ qs : ℕ → ℕ, Sec41Prime qs →
    LWEHard G (fun κ => κ ^ 2) (fun κ => ⌈c₀ * (κ : ℝ) ^ 2 * Real.logb 2 (qs κ)⌉₊) qs
      (fun κ => ((κ : ℝ) ^ 2))

/-- **"Assuming the post-quantum hardness of LWE with superpolynomial modulus-to-noise ratio"**
(Section 4.1): the statement `P` holds under the Section 4.1 assumption for every sufficiently large
constant `c₀`. -/
def UnderLWE (G : GateSet) (P : Prop) : Prop :=
  ∃ c₀' : ℝ, ∀ c₀ : ℝ, c₀' ≤ c₀ → LWESec41 G c₀ → P

/-! ## Construction 1 (Section 4.1, pp. 24–27) -/

/-- `t = κ + ⌈log₂(16m)⌉ + 10`. -/
def c1t (κ m : ℕ) : ℕ := κ + Nat.clog 2 (16 * m) + 10

/-- `σ = n = κ²`. -/
def c1σ (κ : ℕ) : ℕ := κ ^ 2

/-- `B = ⌈tσ⌉`. -/
def c1B (κ m : ℕ) : ℕ := c1t κ m * c1σ κ

/-- `σ' = 2^{3κ} m B`. -/
def c1σ' (κ m : ℕ) : ℕ := 2 ^ (3 * κ) * m * c1B κ m

/-- `B' = ⌈tσ'⌉`. -/
def c1B' (κ m : ℕ) : ℕ := c1t κ m * c1σ' κ m

/-- The normalized truncated discrete Gaussian `χ_B(a) = e^{-πa²/σ²} / Σ_{|j| ≤ B} e^{-πj²/σ²}` for
`|a| ≤ B`, extended by zero. -/
def chiT (σ : ℝ) (B : ℕ) (a : ℤ) : ℝ :=
  if |a| ≤ (B : ℤ) then gaussW σ a / ∑ j ∈ Finset.Icc (-(B : ℤ)) B, gaussW σ j else 0

/-- `p(z) = Π_i χ_{B'}(z_i)`, the mass function of `χ^m_{B'}` on `ℤ^m`. -/
def c1p (κ m : ℕ) (z : Fin m → ℤ) : ℝ := ∏ i, chiT (c1σ' κ m) (c1B' κ m) (z i)

/-- The cube `[-B', B']^m` (the support `C` of `χ^m_{B'}`) as a finite set. -/
def c1C (κ m : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(c1B' κ m : ℤ)) (c1B' κ m)

/-- `c_e = Σ_{z ∈ ℤ^m} √(p(z) p(z − e))` (Claim 1); the summand vanishes outside `C`. -/
def c1c (κ m : ℕ) (e : Fin m → ℤ) : ℝ :=
  ∑ z ∈ c1C κ m, Real.sqrt (c1p κ m z * c1p κ m (z - e))

/-- `η_e = 1 − c_e`. -/
def c1η (κ m : ℕ) (e : Fin m → ℤ) : ℝ := 1 - c1c κ m e

/-- The recovered channel of Claim 1, `Λ_e(ρ) = c_e ρ + (1 − c_e) D_Z(ρ)`, on the input bit. -/
def c1Λ (κ m : ℕ) (e : Fin m → ℤ) : Superop Bool Bool :=
  fun ρ => (c1c κ m e : ℂ) • ρ + ((1 - c1c κ m e : ℝ) : ℂ) • dephaseZ ρ

/-- The integer vector `A x + b u + z` reduced modulo `q` (the output `f_{A,u}(b; (x, z))`). -/
def c1f {n m q : ℕ} (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ) (b : Bool) (x : Fin n → ℤ)
    (z : Fin m → ℤ) : Fin m → ℤ :=
  fun i => ((∑ j, A i j * x j) + (if b then u i else 0) + z i) % (q : ℤ)

/-- The binary encoding of an evaluation-randomness pair `(x, z)` (`x ∈ ℤ_q^n` in `⌈log₂ q⌉`-bit
residues, each `z_i` shifted by `B'` in `⌈log₂(2B'+1)⌉` bits) in the randomness register of
`n⌈log₂ q⌉ + m⌈log₂(2B'+1)⌉` bits. -/
def c1enc (κ n m q : ℕ) (x : Fin n → ℤ) (z : Fin m → ℤ) :
    Bits (n * Nat.clog 2 q + m * Nat.clog 2 (2 * c1B' κ m + 1)) :=
  bitsOf _ ((List.ofFn fun j => encRes (Nat.clog 2 q) (x j % (q : ℤ)).toNat).flatten ++
    (List.ofFn fun i => encRes (Nat.clog 2 (2 * c1B' κ m + 1)) (z i + c1B' κ m).toNat).flatten)

/-- **Construction 1's `Recover`** for one input bit, conditioned on the measured output `y`, with
ideal preparation: from the input `Σ_b α_b |φ_b⟩_A |b⟩` (here a vector `ψ` on `A × {0,1}`), the
evaluation produces `Σ_{(x,z) : f(b;(x,z)) = y} √(q^{-n} p(z)) |b⟩|x, z⟩`; `Recover` XORs the binary
encoding of the decoder's output `Invert(A, t_A, y − b u)` (a fixed failure encoding, all zeros, when
it fails) into the randomness register. The result is a vector on `(A × {0,1}) × (randomness
register)`. `inv` is the decoder; `x` ranges over `ℤ_q^n` (representatives `0, …, q−1`) and `z` over
`C`. -/
def c1RecVec (κ n m q : ℕ) (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ)
    (inv : (Fin m → ℤ) → Option ((Fin n → ℤ) × (Fin m → ℤ))) {Rf : Type}
    (ψ : Rf × Bool → ℂ) (y : Fin m → ℤ) :
    (Rf × Bool) × Bits (n * Nat.clog 2 q + m * Nat.clog 2 (2 * c1B' κ m + 1)) → ℂ :=
  fun p => ∑ x ∈ Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) q), ∑ z ∈ c1C κ m,
    if c1f (q := q) A u p.1.2 x z = y ∧
        p.2 = (fun k => xor (c1enc κ n m q x z k)
          (match inv (fun i => (y i - (if p.1.2 then u i else 0)) % (q : ℤ)) with
            | some xz => c1enc κ n m q xz.1 xz.2 k
            | none => false))
    then ψ p.1 * (Real.sqrt ((1 / (q : ℝ) ^ n) * c1p κ m z) : ℂ) else 0

/-- The recovered (subnormalized) state on `A × {0,1}` conditioned on `y`, after discarding the
randomness register: its trace is `Pr[y]`. -/
def c1RecState (κ n m q : ℕ) (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ)
    (inv : (Fin m → ℤ) → Option ((Fin n → ℤ) × (Fin m → ℤ))) {Rf : Type} [Fintype Rf]
    (ψ : Rf × Bool → ℂ) (y : Fin m → ℤ) : Matrix (Rf × Bool) (Rf × Bool) ℂ :=
  ptrace2 (proj (c1RecVec κ n m q A u inv ψ y))

/-- The output values `y ∈ ℤ_q^m` (representatives `0, …, q−1`). -/
def c1Y (m q : ℕ) : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q


/-- A controlled unitary `U = Σ_x U_x ⊗ |x⟩⟨x|` on `A ⊗ B` (Lemma 2), `B = {0,1}^N`. -/
def ctrlU {A : Type} {N : ℕ} (Ux : Bits N → Matrix A A ℂ) : Matrix (A × Bits N) (A × Bits N) ℂ :=
  Matrix.of fun p p' => if p.2 = p'.2 then Ux p.2 p.1 p'.1 else 0

/-- **The left-hand channel of Lemma 2**, `(I_A ⊗ Recover_td) ∘ (U ⊗ I) ∘ (I_A ⊗ Exp_pp)`: evaluate
`f_pp` coherently on `B` (ideal preparation) and measure the output `y`; apply the controlled
unitary `U` (controlled by the computational basis of `B`, the identity on the randomness register);
run `Recover_{td,y}` on `B` and the randomness register; discard `y`. Input and output on `A ⊗ B`. -/
def DMTF.l2Chan (F : DMTF G) (l : ℕ) (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)) {A : Type}
    [Fintype A] [DecidableEq A] (Ux : Bits (F.N l) → Matrix A A ℂ) :
    Superop (A × Bits (F.N l)) (A × Bits (F.N l)) :=
  fun ρ => ∑ y : Bits (F.ylen l),
    let W : Matrix (Bits (F.N l + F.rlen l) × A) (A × Bits (F.N l)) ℂ := Matrix.of fun p q =>
      let xr := splitBits (F.N l) (F.rlen l) p.1
      if p.2 = q.1 ∧ xr.1 = q.2 ∧ F.f l pp xr.1 xr.2 = y then (Real.sqrt (F.pmass l pp xr.2) : ℂ) else 0
    let Ut : Matrix (Bits (F.N l + F.rlen l) × A) (Bits (F.N l + F.rlen l) × A) ℂ := Matrix.of fun p q =>
      if p.1 = q.1 then Ux (splitBits (F.N l) (F.rlen l) p.1).1 p.2 q.2 else 0
    Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (F.recChan l td y (Ut * W * ρ * Wᴴ * Utᴴ))

/-- `id ⊗ D_Z`: dephasing of the input bit, the identity on a reference. -/
def dephase2 {Rf : Type} (M : Matrix (Rf × Bool) (Rf × Bool) ℂ) : Matrix (Rf × Bool) (Rf × Bool) ℂ :=
  Matrix.of fun p p' => if p.2 = p'.2 then M p p' else 0

end QCatCVQC


