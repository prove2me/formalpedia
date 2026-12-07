-- Prove2me | Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs
-- name    : QCatCVQC_Repair_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:55.989665+00:00
-- url     : https://prove2.me/theorems/e8027961-d52b-5c5b-bf50-ee8487afceb8
-- title:
--   Good/bad decompositions, ValEst, almost-projective measurements, repairable witnesses, Construction 6 (Definitions 20-22)
-- statement:
--   **Good/bad decomposition** (Lemmas 1, 16): $\rho=q_{good}\rho_{good}+q_{bad}\rho_{bad}$ over orthogonal states with $q_{bad}\le\theta$ and $\rho_{good}$ a convex combination of pure states accepted with probability at least a threshold.
--
--   **Binary-outcome algorithms** $V=(U_V,\Pi_V)$ with accepting operator $(I\otimes\langle0|)U_V^\dagger\Pi_VU_V(I\otimes|0\rangle)$.
--
--   **$\mathsf{ValEst}$** (as recalled in the proof of Lemma 15): with $t=\lceil64\epsilon^{-2}\ln(16/\delta)\rceil$, initialize $R=|0\rangle$ and $T=|+_{\top,\bot}\rangle$; alternate $M_G=(\Pi_G,I-\Pi_G)$, $\Pi_G=U_V^\dagger\Pi^{Accept}U_V\otimes|0\rangle\langle0|_T+I\otimes|\top\rangle\langle\top|_T$, and $M_{reset}$ (projector onto $|0,+_{\top,\bot}\rangle_{R,T}$) $t$ times; if the last reset failed, continue up to $2t$ more measurements until a reset succeeds; discard $R,T$; output $P=2\,\mathrm{NReps}(1,L_1,\dots,L_{2t})-1/2$.
--
--   **Definition 20.** A real-valued measurement is $(\epsilon,\delta)$-almost-projective if two consecutive applications give $|p-p'|\le\epsilon$ with probability $\ge1-\delta$.
--
--   **Definition 21.** $\rho\in\mathsf{Repairable}_{p,\epsilon}(x)$ iff $\Pr[p'<p-\epsilon:(p',\rho')\leftarrow\mathsf{ValEst}^{V_{\mathsf{QMA},x}}(\rho,\epsilon,\delta)]\le\sqrt{2\delta}$, $\delta=2^{-\lambda}$.
--
--   **Definition 22.** $\epsilon$-non-destructive: a negligible $\mu$ such that inputs in $\mathsf{Repairable}_{p,\epsilon}$, $p\ge a+\epsilon$, leave conditional residual witnesses in $\mathsf{Repairable}_{p-\epsilon,\epsilon}$ with probability $\ge1-\mu(\lambda)$.
--
--   **Construction 6**'s verifier runs $V'$ and then releases the base coins. **Jordan data** (Lemma 11): an orthogonal decomposition into one- and two-dimensional blocks invariant under both projectors.
--
--   **Formalization Note** Step 5 of $\mathsf{ValEst}$ discards "$R$, $R'$ and $T$"; no register $R'$ is ever introduced, and $R$ and $T$ are discarded. In Definition 22, "$=1-\mu$" is read as "$\ge1-\mu$".
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 15 (PDF 18), Lemma 1; pp. 76-87 (PDF 79-90): Lemma 11, Definition 20, ValEst in the proof of Lemma 15 (p. 80), Definitions 21, 22, Construction 6

import Mathlib
import Definitions.hex_ce.hex_14.Def_QCatCVQC_Prelim_CVQC

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # One-copy amplification by state repair (Appendix D) and the mixed-to-pure lemma (Section 3)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Lemma 1 (p. 15, PDF 18), Appendix D (pp. 74–87,
PDF 77–90): Lemma 12, Definition 20, the estimator `ValEst` recalled in the proof of Lemma 15
(p. 80, PDF 83), Definitions 21 and 22, Construction 6. -/

variable {G : GateSet}

/-! ## Orthogonal good/bad decompositions (Lemmas 1 and 16) -/

/-- `ρ = q_good ρ_good + q_bad ρ_bad`, a mixture over two orthogonal mixed states, with
`q_bad ≤ θ`, and `ρ_good` a convex combination of pure states `|ψ⟩` with `⟨ψ|V|ψ⟩ ≥ thr`.
(When `q_good = 0` or `q_bad = 0` the corresponding state is unconstrained.) -/
def GoodBadDecomp {ι : Type} [Fintype ι] [DecidableEq ι] (ρ V : Matrix ι ι ℂ) (θ thr : ℝ) : Prop :=
  ∃ (qg qb : ℝ) (ρg ρb : Matrix ι ι ℂ), 0 ≤ qg ∧ 0 ≤ qb ∧ qg + qb = 1 ∧
    ρ = (qg : ℂ) • ρg + (qb : ℂ) • ρb ∧ ((qg : ℂ) • ρg) * ((qb : ℂ) • ρb) = 0 ∧
    (0 < qb → IsDensity ρb) ∧ qb ≤ θ ∧
    (0 < qg → ∃ (k : ℕ) (wt : Fin k → ℝ) (ψ : Fin k → ι → ℂ), (∀ i, 0 ≤ wt i) ∧ ∑ i, wt i = 1 ∧
      (∀ i, IsUnitVec (ψ i)) ∧ ρg = ∑ i, (wt i : ℂ) • proj (ψ i) ∧ ∀ i, thr ≤ expect V (ψ i))

/-! ## Binary-outcome algorithms and `ValEst` -/

/-- A binary-outcome quantum algorithm (Section 3.1): a unitary `U` on `m` wires, the input on wires
`0 … h−1`, ancillas `|0⟩` on the rest, and the accepting projector `Π`. -/
structure BinAlg where
  m : ℕ
  h : ℕ
  U : Matrix (Bits m) (Bits m) ℂ
  Pacc : Matrix (Bits m) (Bits m) ℂ

/-- The accepting operator `V = (I ⊗ ⟨0|) U† Π U (I ⊗ |0⟩)` (p. 14). -/
def BinAlg.op (V : BinAlg) : Matrix (Bits V.h) (Bits V.h) ℂ :=
  (placeEmbed V.m 0 V.h)ᴴ * V.Uᴴ * V.Pacc * V.U * placeEmbed V.m 0 V.h

/-- A well-formed binary-outcome algorithm: `U` unitary, `Π` a projector, `h ≤ m`. -/
def BinAlg.Valid (V : BinAlg) : Prop :=
  V.U ∈ Matrix.unitaryGroup (Bits V.m) ℂ ∧ IsProjector V.Pacc ∧ V.h ≤ V.m

/-- The binary-outcome algorithm `V_{QMA,x}`. -/
def QMAVerifier.binAlg (Vq : QMAVerifier G) (x : Str) : BinAlg where
  m := Vq.width x
  h := Vq.wlen x.length
  U := seqU (Vq.circ x)
  Pacc := wireProj (Vq.out x) true

/-- `t = ⌈64 ε^{-2} ln(16/δ)⌉` (proof of Lemma 15). -/
def veT (ε δ : ℝ) : ℕ := ⌈64 / ε ^ 2 * Real.log (16 / δ)⌉₊

/-- The register `T` with basis `|0⟩, |⊤⟩, |⊥⟩` (`0, 1, 2`). -/
abbrev TReg := Fin 3

/-- `|+_{⊤,⊥}⟩ = (|0⟩ + |⊤/⊥⟩)/√2`, `|⊤/⊥⟩ = (|⊤⟩ + |⊥⟩)/√2`. -/
def plusTB : TReg → ℂ := fun i => if i = 0 then 1 / (Real.sqrt 2 : ℂ) else 1 / 2

/-- `Π_G = (U_V^† Π^{Accept} U_V) ⊗ |0⟩⟨0|_T + I ⊗ |⊤⟩⟨⊤|_T` on `(H, R) ⊗ T`. -/
def vePiG (V : BinAlg) : Matrix (Bits V.m × TReg) (Bits V.m × TReg) ℂ :=
  (V.Uᴴ * V.Pacc * V.U) ⊗ₖ proj (ket 0) + (1 : Matrix (Bits V.m) (Bits V.m) ℂ) ⊗ₖ proj (ket 1)

/-- The reset projector `|0, +_{⊤,⊥}⟩⟨0, +_{⊤,⊥}|_{R,T}` (identity on `H`). -/
def vePiR (V : BinAlg) : Matrix (Bits V.m × TReg) (Bits V.m × TReg) ℂ :=
  Matrix.diagonal (fun y : Bits V.m => if ∀ u : Fin V.m, V.h ≤ u.val → y u = false then (1 : ℂ) else 0)
    ⊗ₖ proj plusTB

/-- A projective measurement outcome: `Π` for outcome `1`, `I − Π` for `0`. -/
def outc {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (b : Bool) : Matrix ι ι ℂ :=
  if b then P else 1 - P

/-- The extra measurements of step 4: `j` further pairs `(M_G, M_reset)` with `M_G` outcomes `g`,
the reset outcomes `0, …, 0, s` (`s` the last). -/
def veExtra (V : BinAlg) (t : ℕ) (j : ℕ) (s : Bool) (g : Bits t) :
    Matrix (Bits V.m × TReg) (Bits V.m × TReg) ℂ :=
  (List.range j).foldl (fun K k =>
    outc (vePiR V) (if k + 1 = j then s else false) *
      outc (vePiG V) (if h : k < t then g ⟨k, h⟩ else false) * K) 1

/-- The admissible extra outcomes `(j, s, g)` after `L_{2t}`: none (`j = 0`) if `L_{2t} = 1`;
otherwise `j ∈ [1, t]` pairs, stopping at the first successful reset (`s = 1`), or `t` pairs all
failing (`s = 0`, a reset failure); unused `g` entries are `0`. -/
def veExtraSet (t : ℕ) (last : Bool) : Finset (ℕ × Bool × Bits t) :=
  if last then {(0, false, fun _ => false)}
  else (Finset.univ.filter fun e : Fin (t + 1) × Bool × Bits t =>
      1 ≤ e.1.val ∧ (e.2.1 = true ∨ e.1.val = t) ∧ ∀ k : Fin t, e.1.val ≤ k.val → e.2.2 k = false).image
    fun e => (e.1.val, e.2.1, e.2.2)

/-- The Kraus operator of steps 3–4 for main outcomes `L_1, …, L_{2t}` (`L 2i` from `M_G`,
`L (2i+1)` from `M_reset`) and extra outcomes. -/
def veKraus (V : BinAlg) (t : ℕ) (L : Bits (2 * t)) (e : ℕ × Bool × Bits t) :
    Matrix (Bits V.m × TReg) (Bits V.m × TReg) ℂ :=
  veExtra V t e.1 e.2.1 e.2.2 *
    (List.range t).foldl (fun K i =>
      outc (vePiR V) (if h : 2 * i + 1 < 2 * t then L ⟨2 * i + 1, h⟩ else false) *
        outc (vePiG V) (if h : 2 * i < 2 * t then L ⟨2 * i, h⟩ else false) * K) 1

/-- The estimate `P = 2·NReps(1, L_1, …, L_{2t}) − 1/2`, `NReps(b)` = the number of equal
consecutive pairs of `b` divided by `|b| − 1`. -/
def veEst (t : ℕ) (L : Bits (2 * t)) : ℝ :=
  let b : List Bool := true :: List.ofFn L
  2 * (((List.range (2 * t)).filter fun i => b.getD i false = b.getD (i + 1) false).length : ℝ) /
    (2 * t) - 1 / 2

/-- The last main outcome `L_{2t}`. -/
def veLast (t : ℕ) (L : Bits (2 * t)) : Bool :=
  if h : 0 < 2 * t then L ⟨2 * t - 1, by omega⟩ else true

/-- The subnormalized output state on `H` of `ValEst^V(ρ, ε, δ)` for the outcomes `(L, e)`: append
`R = |0⟩`, `T = |+_{⊤,⊥}⟩`, measure, discard `R` and `T`. -/
def veOut (V : BinAlg) (t : ℕ) (ρ : Matrix (Bits V.h) (Bits V.h) ℂ) (L : Bits (2 * t))
    (e : ℕ × Bool × Bits t) : Matrix (Bits V.h) (Bits V.h) ℂ :=
  let J := placeEmbed V.m 0 V.h
  let ρ0 := (J * ρ * Jᴴ) ⊗ₖ proj plusTB
  restrictWin0 V.m 0 V.h (ptrace2 (veKraus V t L e * ρ0 * (veKraus V t L e)ᴴ))

open Classical in
/-- `Pr[E(p) : (p, ρ) ← ValEst^V(ρ, ε, δ)]`. -/
def veProb (V : BinAlg) (ε δ : ℝ) (ρ : Matrix (Bits V.h) (Bits V.h) ℂ) (E : ℝ → Prop) : ℝ :=
  ∑ L : Bits (2 * veT ε δ), if E (veEst (veT ε δ) L) then
    ∑ e ∈ veExtraSet (veT ε δ) (veLast (veT ε δ) L), (veOut V (veT ε δ) ρ L e).trace.re else 0

/-- The residual state of `ValEst` averaged over all outcomes, including reset failures. -/
def veResidual (V : BinAlg) (ε δ : ℝ) (ρ : Matrix (Bits V.h) (Bits V.h) ℂ) :
    Matrix (Bits V.h) (Bits V.h) ℂ :=
  ∑ L : Bits (2 * veT ε δ), ∑ e ∈ veExtraSet (veT ε δ) (veLast (veT ε δ) L), veOut V (veT ε δ) ρ L e

/-- The probability of a reset failure (all `t` extra resets fail). -/
def veResetFail (V : BinAlg) (ε δ : ℝ) (ρ : Matrix (Bits V.h) (Bits V.h) ℂ) : ℝ :=
  ∑ L : Bits (2 * veT ε δ), ∑ e ∈ veExtraSet (veT ε δ) (veLast (veT ε δ) L),
    if e.1 = veT ε δ ∧ e.2.1 = false ∧ veLast (veT ε δ) L = false then
      (veOut V (veT ε δ) ρ L e).trace.re else 0

/-- `Pr[X = j]` for `X ∼ Bin(N, q)`. -/
def binomPMF (N : ℕ) (q : ℝ) (j : ℕ) : ℝ := (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j)

/-! ## Almost-projective measurements, repairable witnesses, non-destructive protocols -/

/-- A real-valued measurement on `Bits h`: outcomes `O`, real labels, Kraus operators per outcome. -/
structure RealMeas (h : ℕ) (O : Type) [Fintype O] where
  val : O → ℝ
  nk : ℕ
  K : O → Fin nk → Matrix (Bits h) (Bits h) ℂ

/-- The CP map of an outcome. -/
def RealMeas.apply {h : ℕ} {O : Type} [Fintype O] (M : RealMeas h O) (o : O)
    (ρ : Matrix (Bits h) (Bits h) ℂ) : Matrix (Bits h) (Bits h) ℂ :=
  ∑ j, M.K o j * ρ * (M.K o j)ᴴ

/-- **Definition 20**: `M` is `(ε, δ)`-almost-projective if applying it twice in a row to any state
gives outcomes `p, p'` with `Pr[|p − p'| ≤ ε] ≥ 1 − δ`. -/
def RealMeas.AlmostProjective {h : ℕ} {O : Type} [Fintype O] (M : RealMeas h O) (ε δ : ℝ) : Prop :=
  ∀ ρ : Matrix (Bits h) (Bits h) ℂ, IsDensity ρ →
    1 - δ ≤ ∑ o, ∑ o', if |M.val o - M.val o'| ≤ ε then (M.apply o' (M.apply o ρ)).trace.re else 0

/-- **Definition 21, `Repairable_{p,ε}(x)`** at the security parameter `λ` (`δ = 2^{−λ}`): the
(possibly mixed) witness states `ρ` with `Pr[p' < p − ε : (p', ρ') ← ValEst^{V_{QMA,x}}(ρ, ε, δ)] ≤ √(2δ)`. -/
def Repairable (Vq : QMAVerifier G) (l : ℕ) (x : Str) (p ε : ℝ)
    (ρ : Matrix (Bits (Vq.wlen x.length)) (Bits (Vq.wlen x.length)) ℂ) : Prop :=
  veProb (Vq.binAlg x) ε (1 / 2 ^ l) ρ (fun p' => p' < p - ε) ≤ Real.sqrt (2 * (1 / 2 ^ l))

/-- The residual witness state (normalized, mixed input) of an execution: the witness register's
reduced state conditioned on the coins and record. -/
def Protocol.residualW (Pc : Protocol G) (l : ℕ) (x : Str) (k : ℕ)
    (σ : Matrix (Bits (Pc.P l x).mem × Unit) (Bits (Pc.P l x).mem × Unit) ℂ) :
    Matrix (Bits k) (Bits k) ℂ :=
  Matrix.of fun w w' => Pc.residual l x k σ (w, ()) (w', ())

/-- **Definition 22, `ε`-non-destructive**: a negligible `μ` such that for every `λ`, every allowed
`x ∈ L_yes`, every `p ≥ a + ε` and every witness `ρ ∈ Repairable_{p,ε}(x)`, the conditional residual
witness `ρ_h` lies in `Repairable_{p−ε,ε}(x)` with probability `≥ 1 − μ(λ)`.
**Formalization Note** "`= 1 − µ(λ)`" is read as "`≥ 1 − µ(λ)`". -/
def NonDestructive (Pc : Protocol G) (Vq : QMAVerifier G) (L : PromiseLang) (a : ℕ → ℝ)
    (Al : ℕ → ℕ → Prop) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ l x, x ∈ L.yes → Al l x.length → ∀ p : ℝ, p ≤ 1 →
    a x.length + ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
      1 - μ l ≤ probEv Pc.V l x (Pc.P l x) (Pc.initMixed l x _ ρ) fun _ _ σ =>
        Repairable Vq l x (p - ε l x.length) (ε l x.length) (Pc.residualW l x _ σ)

/-- **The verifier of Construction 6** (p. 87): run `V'`, then send the base verifier's coins `r`
(the first `cb` coins of `V'`) to the prover for the repair; the verdict is `V'`'s. -/
def c6Verifier (V' : Verifier) (cb : ℕ → ℕ → ℕ) : Verifier where
  shape l n := { V'.shape l n with rounds := (V'.shape l n).rounds + 1 }
  vf s :=
    let l := unaryVal (comp s 0)
    let x := comp s 1
    let sh := V'.shape l x.length
    let i := unaryVal (comp s 3)
    let ans := (untup s).drop 4
    if i < sh.rounds then V'.vf s
    else if i = sh.rounds then (comp s 2).take (cb l x.length)
    else V'.vf (tup ([comp s 0, x, comp s 2, unary sh.rounds] ++ ans.take sh.rounds))

/-! ## Jordan's lemma data (Lemma 11, for Lemma 12) -/

/-- An orthonormal family of vectors. -/
def OrthonormalFam {ι K : Type} [Fintype ι] [DecidableEq K] (f : K → ι → ℂ) : Prop :=
  ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0

/-- **A Jordan decomposition for two projectors** (Lemma 11): orthogonal one-dimensional blocks
spanned by `v j` (`J₁`), on which `Π_A` and `Π_B` act as the identity (`aOne`, `bOne`) or zero, and
two-dimensional blocks (`J₂`) with orthonormal bases `{a1, a0}` and `{b1, b0}` of the same plane,
`Π_A` the projector onto `a1`, `Π_B` onto `b1`; together the blocks span the space. -/
structure JordanData {ι : Type} [Fintype ι] [DecidableEq ι] (PA PB : Matrix ι ι ℂ) where
  J1 : Type
  J2 : Type
  [f1 : Fintype J1]
  [f2 : Fintype J2]
  [d1 : DecidableEq J1]
  [d2 : DecidableEq J2]
  v : J1 → ι → ℂ
  aOne : J1 → Bool
  bOne : J1 → Bool
  a1 : J2 → ι → ℂ
  a0 : J2 → ι → ℂ
  b1 : J2 → ι → ℂ
  b0 : J2 → ι → ℂ
  orth : OrthonormalFam (Sum.elim v (Sum.elim a1 a0))
  span : Fintype.card J1 + 2 * Fintype.card J2 = Fintype.card ι
  orthB : ∀ j, OrthonormalFam (fun b : Bool => if b then b1 j else b0 j)
  inPlane : ∀ j, ∃ c : Fin 4 → ℂ, b1 j = c 0 • a1 j + c 1 • a0 j ∧ b0 j = c 2 • a1 j + c 3 • a0 j
  actA1 : ∀ j, PA *ᵥ v j = if aOne j then v j else 0
  actB1 : ∀ j, PB *ᵥ v j = if bOne j then v j else 0
  actA2 : ∀ j, PA *ᵥ a1 j = a1 j ∧ PA *ᵥ a0 j = 0
  actB2 : ∀ j, PB *ᵥ b1 j = b1 j ∧ PB *ᵥ b0 j = 0

end QCatCVQC


