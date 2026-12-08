-- Prove2me | Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
-- name    : NestedCollisionTS_Advice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:30.387283+00:00
-- url     : https://prove2.me/theorems/a99ac229-39fc-5f6c-b204-1de6381dad2b
-- title:
--   Section 8: algorithms 𝒜′ with S-qubit advice, the FlipTest projector, P^(k), P^{uniform,(k)}, Π_alter, and the experiments of Figures 6-9
-- statement:
--   - The full system is $XUW\,A\,R\,D\,S\,B$. Here $XUW=Q$ is the $S$-qubit advice register; $A$ is the ancilla/purification register; $R=([M]^\ell\to\{0,1\})$; $D$ holds the standard oracle $H$ or its compressed database; $S=[M]^\ell$ is the challenge register and $B$ one qubit.
--   - `AdvAlg` ($\mathcal A'$, p. 38): unitaries on $Q\times A$, $\mathsf{PhO}$ queries to $H$ and `Output` operations, each reading $x,u$ through a port. `Bounded T` means at most $T$ queries and at most $T$ outputs. `op`/`opC` is $\mathcal A'$ with $\mathsf{PhO}$ resp. $\mathsf{CPhO}$.
--   - `piFT` is $\Pi^{\mathcal A',\{y_H\}}_{\mathsf{FlipTest}}=\mathsf{Gen}^\dagger\mathsf{Store}^\dagger\mathcal A'^\dagger\mathsf{Store}\,\Pi_5\,\mathsf{Store}^\dagger\mathcal A'\mathsf{Store}\,\mathsf{Gen}$ (Figure 4). $\Pi_5$ checks $B=1$ and that the tuple in $S$ is valid with sum $y_H$. `piReset` is $\Pi_{\mathsf{reset}}$ and `piAlter k` is $(\Pi_{\mathsf{reset}}\Pi_{\mathsf{FlipTest}})^k$.
--   - `adviceVec` is $|\psi_{st}\rangle|0\rangle_A|0\rangle_S|0\rangle_B$ with $|\psi_{st}\rangle=(N^M2^{M^\ell})^{-1/2}\sum_{H,\hat r}|\psi_{H,\hat r}\rangle|\hat r\rangle|H\rangle$. `pFlip k` is $P^{(k)}_{\mathsf{FlipTest}}$; `rhoStd`, `rhoCmp` are $\rho_{\mathsf{standard}}$, $\rho_{\mathsf{compressed}}$; `pUniform k` is $P^{\mathsf{uniform},(k)}_{\mathsf{FlipTest}}$. `mixedAdvice` and `pFlipMixed` give the mixed-advice version (Corollary 8.13).
--   - Experiments (Figures 6-9). A 2-outcome step $(\Pi,I-\Pi)$ creates the branches $\rho\mapsto\Pi\rho\Pi^\dagger$ and $\rho\mapsto(I-\Pi)\rho(I-\Pi)^\dagger$, each recording a result. $\Pr[R\subseteq\mathrm{Expt}]$ is the total trace of the branches recording every result in $R$ (`exptProb`). `piAcc K` checks that some sum $y$ has $\ge K$ valid output tuples. `primed` is $\mathsf{DecompressAll}^\dagger\,\Pi\,\mathsf{DecompressAll}$. `piStructure` is the corrected $\Pi_{\le k_0}\prod_i\Pi^{i,*}_{\le k_i}$. The experiments are `exptFlipTest`, `exptStandard`, `exptCompressed` and `exptStructured`.
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Section 8 (pp. 38-51), Figures 4 and 6-9

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

/-!
# Section 8: algorithms with advice, FlipTest and the experiments

Hao, Huang, Liu, arXiv:2602.23763v3, Section 8 (pp. 38-51), Figures 4 and
6-9.

Registers (p. 38). The working register is `Wk = Q × A`: `Q` is `XUW`, the `S`-qubit register
that holds the advice (`|Q| = 2^S`), `A` the purification/ancilla register of arbitrary size,
initialized to `|a0⟩`. `R = ([M]^ℓ → {0,1})` holds one qubit per `ℓ`-tuple (output register);
`D` holds the oracle `H : [M] → [2^n]` (standard, `Fin M → [2^n]`) or its compressed database
(`Fin M → [2^n] ∪ {⊥}`); `S = [M]^ℓ` is the random-challenge register and `B` one memory qubit.

The algorithm `𝒜'` (p. 38) is a unitary on `XUWARD`: a sequence of unitaries on `Wk`, phase
queries `PhO` to `H` (in the compressed experiments `CPhO`), and `Output` operations
`|x, u⟩_{XU} |r⟩_R ↦ |x, u⟩ |r ⊕ (x, u)⟩` (here `x` an `ℓ`-tuple and `u` a bit), each query reading
`x`, `u` from `Wk` through a port. The counts `#PhO ≤ T`, `#Output ≤ T` are hypotheses of the
theorems.

All quantities are the paper's: `P^{(k)}_{FlipTest}`, `P^{uniform,(k)}_{FlipTest}`,
`Π^{(k)}_{alter} = (Π_reset Π_FlipTest)^k`, and the experiments of Figures 6-9, whose
"measurements" `(Π, I − Π)` with a non-projector `Π = Π_alter^{(k)}` are, as in the proofs
(pp. 42-43), the operations `ρ ↦ Π ρ Π†`, `ρ ↦ (I − Π) ρ (I − Π)†`; the probability of a set of
outcomes is the trace of the corresponding unnormalized branch.
-/

namespace NestedCollisionTS

open scoped Matrix

/-- One step of the algorithm `𝒜'` on the working register `Wk`: a unitary, a `PhO` query to
`H : [M] → [2^n]`, or an `Output` operation writing a bit `u` into the entry `x ∈ [M]^ℓ` of `R`. -/
inductive AStep (Wk : Type) [Fintype Wk] [DecidableEq Wk] (M l n : ℕ) : Type 1
  | unitary (U : Matrix Wk Wk ℂ) (hU : U ∈ Matrix.unitaryGroup Wk ℂ)
  | qH (p : Port Wk (Fin M) (Fin (2 ^ n)))
  | out (p : Port Wk (Tup M l) (Fin (2 ^ 1)))

/-- An algorithm `𝒜'` of Section 8 (p. 38). -/
structure AdvAlg (Q : Type) [Fintype Q] [DecidableEq Q] (M l n : ℕ) where
  /-- the purification / ancilla register `A` -/
  A : Type
  [fA : Fintype A]
  [dA : DecidableEq A]
  /-- its initial state `|0⟩_A` -/
  a0 : A
  /-- the steps, in the order applied -/
  steps : List (AStep (Q × A) M l n)

attribute [instance] AdvAlg.fA AdvAlg.dA

variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ}

/-- Is the step a `PhO` query? -/
def AStep.isQ {Wk : Type} [Fintype Wk] [DecidableEq Wk] : AStep Wk M l n → Bool
  | .qH _ => true
  | _ => false

/-- Is the step an `Output` operation? -/
def AStep.isOut {Wk : Type} [Fintype Wk] [DecidableEq Wk] : AStep Wk M l n → Bool
  | .out _ => true
  | _ => false

/-- `𝒜'` makes at most `T` oracle queries and at most `T` `Output` operations. -/
def AdvAlg.Bounded (A' : AdvAlg Q M l n) (T : ℕ) : Prop :=
  (A'.steps.filter AStep.isQ).length ≤ T ∧ (A'.steps.filter AStep.isOut).length ≤ T

/-- The full system `XUWA ⊗ R ⊗ D ⊗ S ⊗ B`, with oracle register `Dr`. -/
abbrev Sys8 (Wk Dr : Type) (M l : ℕ) := Wk × (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1))))

/-- Decidable equality on the full system (stated explicitly for instance search). -/
instance instDecEqSys8 {Wk Dr : Type} [DecidableEq Wk] [DecidableEq Dr] {M l : ℕ} :
    DecidableEq (Sys8 Wk Dr M l) :=
  instDecidableEqProd

/-- The standard oracle register. -/
abbrev DStd (M n : ℕ) := SDB (Fin M) n

/-- The compressed oracle register. -/
abbrev DCmp (M n : ℕ) := CDB (Fin M) n

/-- The bijection of `Output` on the full system. -/
def outEquivSys {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] (p : Port Wk (Tup M l) (Fin (2 ^ 1))) :
    Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l :=
  (Equiv.prodAssoc Wk (OutReg M l 1) (Dr × (Tup M l × Fin (2 ^ 1)))).symm.trans
    ((Equiv.prodCongr (writeEquiv p) (Equiv.refl _)).trans
      (Equiv.prodAssoc Wk (OutReg M l 1) (Dr × (Tup M l × Fin (2 ^ 1)))))

/-- A step of `𝒜'` as an operator on the full system, oracle register standard (`PhO`). -/
noncomputable def AStep.matStd {Wk : Type} [Fintype Wk] [DecidableEq Wk] :
    AStep Wk M l n → Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ
  | .unitary U _ => Matrix.of fun i j => if i.2 = j.2 then U i.1 j.1 else 0
  | .qH p => Matrix.diagonal fun i => match p.e i.1 with
      | Sum.inl t => sgn t.2.1 (i.2.2.1 t.1)
      | Sum.inr _ => 1
  | .out p => permMat (outEquivSys p)

/-- `StdDecomp` on the full system with compressed oracle register, addressed through a port:
`StdDecomp_x` on `D_x` for the query `x` read from `Wk` (identity on ill-formed queries). -/
noncomputable def stdDecompPort {Wk : Type} [Fintype Wk] [DecidableEq Wk]
    (p : Port Wk (Fin M) (Fin (2 ^ n))) :
    Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.2 = j.2.2.2 then
      match p.e j.1 with
      | Sum.inl t => if (∀ b, b ≠ t.1 → i.2.2.1 b = j.2.2.1 b) then
          sdMat n (i.2.2.1 t.1) (j.2.2.1 t.1) else 0
      | Sum.inr _ => if i.2.2.1 = j.2.2.1 then 1 else 0
    else 0

/-- `CPhO'` on the full system, addressed through a port. -/
noncomputable def cphoPrimePort {Wk : Type} [Fintype Wk] [DecidableEq Wk]
    (p : Port Wk (Fin M) (Fin (2 ^ n))) :
    Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ :=
  Matrix.diagonal fun i => match p.e i.1 with
    | Sum.inl t => match i.2.2.1 t.1 with
      | none => 1
      | some v => sgn t.2.1 v
    | Sum.inr _ => 1

/-- A step of `𝒜'` as an operator on the full system, compressed oracle (`CPhO`). -/
noncomputable def AStep.matCmp {Wk : Type} [Fintype Wk] [DecidableEq Wk] :
    AStep Wk M l n → Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ
  | .unitary U _ => Matrix.of fun i j => if i.2 = j.2 then U i.1 j.1 else 0
  | .qH p => stdDecompPort p * cphoPrimePort p * stdDecompPort p
  | .out p => permMat (outEquivSys p)

/-- The unitary `𝒜'` on the full system (standard oracle, `PhO`). -/
noncomputable def AdvAlg.op (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  A'.steps.foldl (fun acc s => s.matStd * acc) 1

/-- The unitary `𝒜'` on the full system with the compressed oracle (`CPhO`). -/
noncomputable def AdvAlg.opC (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DCmp M n) M l) (Sys8 (Q × A'.A) (DCmp M n) M l) ℂ :=
  A'.steps.foldl (fun acc s => s.matCmp * acc) 1

/-! ### Figure 4: the FlipTest projector -/

/-- The all-zero tuple `|0⟩_S`. -/
def tup0 [NeZero M] : Tup M l := fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩

/-- The bijection of `Store` (Figure 4, step 2): `|r⟩_R |x⟩_S |b⟩_B ↦ |r⟩ |x⟩ |b ⊕ r(x)⟩`. -/
def storeEquiv {Wk Dr : Type} : Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l where
  toFun i := (i.1, (i.2.1, (i.2.2.1, (i.2.2.2.1, bxor i.2.2.2.2 (i.2.1 i.2.2.2.1)))))
  invFun i := (i.1, (i.2.1, (i.2.2.1, (i.2.2.2.1, bxor i.2.2.2.2 (i.2.1 i.2.2.2.1)))))
  left_inv i := by
    rcases i with ⟨w, r, d, s, b⟩
    simp only [bxor, BitVec.ofFin_toFin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.toFin_ofFin]
  right_inv i := by
    rcases i with ⟨w, r, d, s, b⟩
    simp only [bxor, BitVec.ofFin_toFin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.toFin_ofFin]

/-- `Store`. -/
def storeMat {Wk Dr : Type} [DecidableEq Wk] [DecidableEq Dr] :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ := permMat storeEquiv

/-- `Gen` (Figure 4, step 1) on `S = [M]^ℓ`: a unitary mapping `|0⟩` to the uniform superposition
`|M^ℓ|^{-1/2} ∑_x |x⟩` (the paper omits the normalization). We take the Householder reflection
`I − 2|v⟩⟨v|/‖v‖²`, `v = |0⟩ − |unif⟩` (the identity when `M^ℓ = 1`). Every quantity of the paper
uses `Gen` only on `|0⟩_S` and through `Gen†` followed by `Π_reset` or a norm, so it does not
depend on this choice. -/
noncomputable def genMat [NeZero M] : Matrix (Tup M l) (Tup M l) ℂ :=
  let m : ℝ := Fintype.card (Tup M l)
  let s : ℝ := (Real.sqrt m)⁻¹
  let v : Tup M l → ℝ := fun x => (if x = tup0 then 1 else 0) - s
  Matrix.of fun x y => if m = 1 then (if x = y then 1 else 0)
    else ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s) : ℝ)

/-- `Gen` on the full system (acting on `S`). -/
noncomputable def genSys [NeZero M] {Wk Dr : Type} [DecidableEq Wk] [DecidableEq Dr] :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2 then
      genMat i.2.2.2.1 j.2.2.2.1 else 0

/-- The projector of Figure 4, step 5: `B = 1` and the tuple in `S` is valid with sum `y_H`,
where `H` is the oracle in `D`. -/
noncomputable def piStep5 {Wk : Type} (yH : DStd M n → Fin (2 ^ n)) :
    Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ := by
  classical
  exact Matrix.diagonal fun i =>
    if i.2.2.2.2.val = 1 ∧ IsValid i.2.2.2.1 ∧ tupleSum i.2.2.1 i.2.2.2.1 = yH i.2.2.1 then 1
    else 0

/-- `Π^{𝒜',{y_H}}_{FlipTest}` (Figure 4): steps 1-8 composed,
`Gen† Store† 𝒜'† Store Π₅ Store† 𝒜' Store Gen`. -/
noncomputable def piFT [NeZero M] (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  (genSys)ᴴ * (storeMat)ᴴ * (A'.op)ᴴ * storeMat * piStep5 yH * (storeMat)ᴴ * A'.op *
    storeMat * genSys

/-- `Π_reset = |0⟩⟨0|_S ⊗ |0⟩⟨0|_B` (Lemma 8.2). -/
noncomputable def piReset [NeZero M] {Wk Dr : Type} :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ := by
  classical
  exact Matrix.diagonal fun i => if i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 then 1 else 0

/-- `Π^{(k)}_{alter} = (Π_reset Π_FlipTest)^k` (p. 41). -/
noncomputable def piAlter [NeZero M] (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (k : ℕ) : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  (piReset * piFT A' yH) ^ k

/-! ### Advice states and the probabilities `P^{(k)}` -/

/-- The amplitude `⟨r'|r̂⟩` of the Hadamard-basis state `|r̂⟩ = H^{⊗M^ℓ}|r⟩` of `R`. -/
noncomputable def hadAmp (r r' : OutReg M l 1) : ℂ :=
  ((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) *
    (-1 : ℂ) ^ (∑ t, (r t).val * (r' t).val)

/-- The advice state `|ψ_st⟩|0⟩_A|0⟩_S|0⟩_B` of Section 8 (p. 38):
`|ψ_st⟩ = (N^M 2^{M^ℓ})^{-1/2} ∑_{H, r̂} |ψ_{H,r̂}⟩_{XUW} |r̂⟩_R |H⟩_D`, with `adv H r` the
`S`-qubit state `|ψ_{H,r̂}⟩`. -/
noncomputable def adviceVec [NeZero M] (A' : AdvAlg Q M l n)
    (adv : DStd M n → OutReg M l 1 → Q → ℂ) : Sys8 (Q × A'.A) (DStd M n) M l → ℂ :=
  fun i => if i.1.2 = A'.a0 ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 then
    ((Real.sqrt ((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1)))⁻¹ : ℝ) *
      ∑ r, adv i.2.2.1 r i.1.1 * hadAmp r i.2.1
    else 0

/-- Each advice state `|ψ_{H,r̂}⟩` is a unit vector of the `S`-qubit register `Q`. -/
def IsAdvice (adv : DStd M n → OutReg M l 1 → Q → ℂ) : Prop := ∀ H r, IsUnitVec (adv H r)

/-- `P^{(k)}_{FlipTest} = ‖(Π_FlipTest Π_reset)^k (|ψ_st⟩|0⟩_A|0⟩_S|0⟩_B)‖²` (Lemma 8.2);
`P^{(1)}_{FlipTest} = ‖Π_FlipTest(|ψ_st⟩|0⟩|0⟩|0⟩)‖²` (p. 39), the input being in the range of
`Π_reset`. -/
noncomputable def pFlip [NeZero M] (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (adv : DStd M n → OutReg M l 1 → Q → ℂ) (k : ℕ) : ℝ :=
  ∑ i, Complex.normSq (((piFT A' yH * piReset) ^ k).mulVec (adviceVec A' adv) i)

/-- `ρ_standard` (p. 38): `ρ_mixed = I/2^S` on `XUW`, `|0⟩_A`, `|0⟩_R`, `D` in the uniform
superposition `N^{-M/2} ∑_H |H⟩`, `|0⟩_S`, `|0⟩_B`. -/
noncomputable def rhoStd [NeZero M] (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  Matrix.of fun i j =>
    if i.1.1 = j.1.1 ∧ i.1.2 = A'.a0 ∧ j.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧
        (∀ t, (j.2.1 t).val = 0) ∧ i.2.2.2.1 = tup0 ∧ j.2.2.2.1 = tup0 ∧
        i.2.2.2.2.val = 0 ∧ j.2.2.2.2.val = 0 then
      (((Fintype.card Q : ℝ) * Fintype.card (DStd M n))⁻¹ : ℝ)
    else 0

/-- `ρ_compressed` (p. 38): as `ρ_standard` with the database `|⊥, …, ⊥⟩`. -/
noncomputable def rhoCmp [NeZero M] (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DCmp M n) M l) (Sys8 (Q × A'.A) (DCmp M n) M l) ℂ :=
  Matrix.of fun i j =>
    if i.1.1 = j.1.1 ∧ i.1.2 = A'.a0 ∧ j.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧
        (∀ t, (j.2.1 t).val = 0) ∧ (∀ a, i.2.2.1 a = none) ∧ (∀ a, j.2.2.1 a = none) ∧
        i.2.2.2.1 = tup0 ∧ j.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 ∧ j.2.2.2.2.val = 0 then
      (((Fintype.card Q : ℝ))⁻¹ : ℝ)
    else 0

/-- `P^{uniform,(k)}_{FlipTest} = Tr((Π_FlipTest Π_reset)^k ρ_standard (Π_reset Π_FlipTest)^k)`
(Lemma 8.3). -/
noncomputable def pUniform [NeZero M] (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (k : ℕ) : ℝ :=
  (Matrix.trace ((piFT A' yH * piReset) ^ k * rhoStd A' * (piReset * piFT A' yH) ^ k)).re

/-! ### The experiments of Figures 6-9 -/

/-- The possible results of the experiments. -/
inductive Outcome
  | predicatePassed
  | predicateFailed
  | accepted
  | rejected
  | accept0
  | accept1
  | rejected0
  | rejected1
  | goodStructure
  | badStructure
  deriving DecidableEq

/-- A branch of a stage of an experiment: an operator and the result it records. -/
structure Branch (ι : Type) where
  /-- the operator applied in this branch -/
  op : Matrix ι ι ℂ
  /-- the recorded result, if any -/
  lbl : Option Outcome

/-- The two branches `(Π, I − Π)` of a 2-outcome measurement. -/
def meas {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (yes no : Outcome) :
    List (Branch ι) :=
  [⟨P, some yes⟩, ⟨1 - P, some no⟩]

/-- `Pr[R ⊆ Expt]` for an experiment given by its stages, started from `ρ`: the sum over all
branch sequences whose recorded results contain `R` of the trace of the unnormalized state
`K ρ K†`. -/
noncomputable def exptGo {ι : Type} [Fintype ι] (R : List Outcome) :
    List (List (Branch ι)) → Matrix ι ι ℂ → List Outcome → ℝ
  | [], ρ, labs => if (∀ o ∈ R, o ∈ labs) then (Matrix.trace ρ).re else 0
  | st :: rest, ρ, labs =>
      (st.map fun b => exptGo R rest (b.op * ρ * (b.op)ᴴ) (labs ++ b.lbl.toList)).sum

/-- `Pr[R ⊆ Expt]` (from `ρ`). -/
noncomputable def exptProb {ι : Type} [Fintype ι] (stages : List (List (Branch ι)))
    (ρ : Matrix ι ι ℂ) (R : List Outcome) : ℝ :=
  exptGo R stages ρ []

/-- The acceptance projector of Figures 7-9 (standard oracle): there is `y ∈ [N]` such that at
least `K` distinct (valid) `ℓ`-tuples output by the algorithm (`r(x) ≠ 0`) have `H`-sum `y`. -/
noncomputable def piAcc {Wk : Type} (K : ℕ) :
    Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ := by
  classical
  exact Matrix.diagonal fun i =>
    if ∃ y : Fin (2 ^ n), K ≤ (Finset.univ.filter fun t : Tup M l =>
        IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = y).card then 1 else 0

/-- `Expt^{𝒜',{y_H}}_{FlipTest}(k)` (Figure 6), from `ρ_standard`. -/
noncomputable def exptFlipTest [NeZero M] (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (k : ℕ) (R : List Outcome) : ℝ :=
  exptProb [meas (piAlter A' yH (k - 1)) .predicatePassed .predicateFailed,
    meas (piFT A' yH) .accepted .rejected] (rhoStd A') R

/-- `Expt^{𝒜'}_{Standard}(Π_predicate, K)` (Figure 7), from `ρ_standard`: predicate test,
count (`Accept0`/`Rejected_0`), run the second stage `𝒜'` with `PhO`, count again
(`Accept1`/`Rejected_1`). -/
noncomputable def exptStandard [NeZero M] (A' : AdvAlg Q M l n)
    (Ppred : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (K : ℕ) (R : List Outcome) : ℝ :=
  exptProb [meas Ppred .predicatePassed .predicateFailed, meas (piAcc K) .accept0 .rejected0,
    [⟨A'.op, none⟩], meas (piAcc K) .accept1 .rejected1] (rhoStd A') R

/-- The standard oracle `H` read from a database without `⊥` entries. -/
def toStd (D : DCmp M n) : Option (DStd M n) :=
  if ∀ a, D a ≠ none then some (fun a => dval (D a)) else none

/-- An operator on the system with a standard oracle register, as an operator on the system
with a compressed register (databases without `⊥` are standard oracles; zero elsewhere). -/
def liftCmp {Wk : Type} (P : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) :
    Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ :=
  Matrix.of fun i j => match toStd i.2.2.1, toStd j.2.2.1 with
    | some Hi, some Hj => P (i.1, (i.2.1, (Hi, i.2.2.2))) (j.1, (j.2.1, (Hj, j.2.2.2)))
    | _, _ => 0

/-- `DecompressAll` (p. 44): `StdDecomp_x` on every entry `x ∈ [M]`. -/
noncomputable def decompressAll {Wk : Type} [DecidableEq Wk] :
    Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.2 = j.2.2.2 then
    ∏ a, sdMat n (i.2.2.1 a) (j.2.2.1 a) else 0

/-- `Π' = DecompressAll† Π DecompressAll` (Figures 8-9). -/
noncomputable def primed {Wk : Type} [Fintype Wk] [DecidableEq Wk]
    (P : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) :
    Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ :=
  (decompressAll (Wk := Wk) (M := M) (n := n) (l := l))ᴴ * liftCmp P *
    decompressAll (Wk := Wk) (M := M) (n := n) (l := l)

/-- `Expt^{𝒜'}_{Compressed}(Π_predicate, K)` (Figure 8), from `ρ_compressed`. -/
noncomputable def exptCompressed [NeZero M] (A' : AdvAlg Q M l n)
    (Ppred : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (K : ℕ) (R : List Outcome) : ℝ :=
  exptProb [meas (primed Ppred) .predicatePassed .predicateFailed,
    meas (primed (piAcc K)) .accept0 .rejected0, [⟨A'.opC, none⟩],
    meas (primed (piAcc K)) .accept1 .rejected1] (rhoCmp A') R

/-- The structure projector of Figure 9 (corrected reading, see the text after Figure 9, p. 45:
`GoodStructure` means that no `i ∈ {0, …, ℓ}` and `y` have more than `k_i` `i`-tuples of sum `y`
in the database, the `0`-tuple count being the number of non-`⊥` entries):
`Π_structure = Π_{≤k₀} ∏_{i=1}^ℓ Π^{i,*}_{≤k_i}`. The figure prints `Π_{>k₀} ∏ Π^{i,*}_{>k_i}`. -/
noncomputable def piStructure {Wk : Type} (kk : ℕ → ℕ) :
    Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ := by
  classical
  exact Matrix.diagonal fun i =>
    if dbSize i.2.2.1 ≤ kk 0 ∧ ∀ j ∈ Finset.Icc 1 l, dbMaxSameSum j i.2.2.1 ≤ kk j then 1
    else 0

/-- `Expt^{𝒜'}_{Structured}(Π_predicate, K, k₀, k₁, …, k_ℓ)` (Figure 9), from `ρ_compressed`;
`kk i = k_i`. -/
noncomputable def exptStructured [NeZero M] (A' : AdvAlg Q M l n)
    (Ppred : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (K : ℕ) (kk : ℕ → ℕ) (R : List Outcome) : ℝ :=
  exptProb [meas (primed Ppred) .predicatePassed .predicateFailed,
    meas (piStructure kk) .goodStructure .badStructure,
    meas (primed (piAcc K)) .accept0 .rejected0, [⟨A'.opC, none⟩],
    meas (primed (piAcc K)) .accept1 .rejected1] (rhoCmp A') R

/-! ### Mixed advice (Corollary 8.13) -/

/-- The mixed advice state of Corollary 8.13 (p. 51), with `|0⟩_A|0⟩_S|0⟩_B`:
`ρ_st = (N^M 2^{M^ℓ})^{-1} ∑_{H, r̂} (ρ_{H,r̂})_{XUW} ⊗ |r̂⟩⟨r̂|_R ⊗ |H⟩⟨H|_D`. -/
noncomputable def mixedAdvice [NeZero M] (A' : AdvAlg Q M l n)
    (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  Matrix.of fun i j =>
    if i.1.2 = A'.a0 ∧ j.1.2 = A'.a0 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.1 = tup0 ∧
        j.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 ∧ j.2.2.2.2.val = 0 then
      ((((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1)))⁻¹ : ℝ) *
        ∑ r, adv i.2.2.1 r i.1.1 j.1.1 * hadAmp r i.2.1 * star (hadAmp r j.2.1)
    else 0

/-- The success probability `Tr(Π_FlipTest ρ Π_FlipTest)` of `𝒜'` on an input `ρ` of the full
system. -/
noncomputable def pFlipMixed [NeZero M] (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (ρ : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) : ℝ :=
  (Matrix.trace (piFT A' yH * ρ * (piFT A' yH)ᴴ)).re

end NestedCollisionTS


