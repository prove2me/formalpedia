-- Prove2me | Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:35:16.87486+00:00
-- url     : https://prove2.me/theorems/405010ee-10e6-51e5-bb78-3686476a1614
-- title:
--   Minkowski Bound Comap Lattice
-- statement:
--   Definitions and structural lemmas for Minkowski Bound Comap Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MinkowskiBoundComapLattice.lean

import Mathlib
import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SpreadComposition
import Definitions.hex_b0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPairingGramMatrixValuesAndDefinite
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
namespace GlobalTheory.TestLat.Compare
def conjHom (E : Type) [Field E] [NumberField E] [IsCMField E] : E →+* E :=
  (IsCMField.complexConj E : E →+* E)
section Space
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Space
section Sum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι C : Type} [Fintype ι] {n N : ℕ}
end Sum
section DualSpace
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} {n : ℕ}
end DualSpace
section Nabla
variable {K : Type} [Field K] [NumberField K] {ι C : Type} [Fintype ι] {n N : ℕ}
open Classical in

def blk {F I : Type} [Zero F] (e : Fin N ≃ C × I) (M : Matrix I I F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun a b => if (e a).1 = (e b).1 then M (e a).2 (e b).2 else 0
def gramB (K : Type) [Field K] (lam : ι → DomWeight n) : Matrix (VVIdx lam) (VVIdx lam) K :=
  Matrix.of fun i j => pairBK lam (bVV K lam i) (bVV K lam j)
end Nabla
section Clauses
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] {ι C : Type} [Fintype ι] {n N : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n) (R : ℝ) (J : Matrix (Fin n) (Fin n) E)
  (L : C → Submodule (𝓞 E) (Fin n → E)) (e : Fin N ≃ C × VVIdx lam) (X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ)
def WeylClause : Prop :=
  IsMetric ((sumGram lam e (gramK emb J))⁻¹)ᵀ X →
    TestLatticeCondition N X (dualFr (sumLat lam e fun c => delAt emb lam (L c))) (bound (Fintype.card ι) n R)
def WeylClauseDual : Prop :=
  IsMetric ((sumGram lam e (gramKd emb J))⁻¹)ᵀ X →
    TestLatticeCondition N X (dualFr (sumLat lam e fun c => delAtr emb lam (L c))) (bound (Fintype.card ι) n R)
def NablaClause : Prop :=
  IsMetric (sumGram lam e (gramK emb J)) X →
    TestLatticeCondition N X (sumLat lam e fun c => nabAt emb lam (L c)) (bound (Fintype.card ι) n R)
def NablaClauseDual : Prop :=
  IsMetric (sumGram lam e (gramKd emb J)) X →
    TestLatticeCondition N X (sumLat lam e fun c => nabAtr emb lam (L c)) (bound (Fintype.card ι) n R)
end Clauses
def Under (P : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] (_ : E →+* E)
    (ι : Type) [Fintype ι] (_ : ι → E →+* K) (n : ℕ) (lam : ι → DomWeight n) (_ : ℝ) (_ : Matrix (Fin n) (Fin n) E)
    (C : Type) (_ : C → Submodule (𝓞 E) (Fin n → E)) (N : ℕ) (_ : Fin N ≃ C × VVIdx lam)
    (_ : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ), Prop) : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    (v₀ : InfinitePlace K), Formalism.DivisionValues.IsConjAt v₀ →
  ∀ (cE : E →+* E), (∀ (φ : E →+* ℂ) (x : E), φ (cE x) = starRingEnd ℂ (φ x)) →
  ∀ (ι : Type) [Fintype ι] (emb : ι → E →+* K), (∀ τ x, star (emb τ x) = emb τ (cE x)) →
  ∀ (n : ℕ) (lam : ι → DomWeight n) (R : ℝ), 1 ≤ R → SpreadLe lam R →
  ∀ (J : Matrix (Fin n) (Fin n) E), (∀ φ : E →+* ℂ, (J.map φ).PosDef) →
  ∀ (C : Type) [Nonempty C] (L : C → Submodule (𝓞 E) (Fin n → E)), (∀ c, IsSelfDualE cE J (L c)) →
  ∀ (N : ℕ) (e : Fin N ≃ C × VVIdx lam) (X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ),
    P E K cE ι emb n lam R J C L N e X
def FirstCM : Prop := Under fun E _ _ _ _ _ _ cE _ _ emb n lam R J _ L _ e X =>
  cE ≠ RingHom.id E → 1 ≤ n → WeylClause emb lam R J L e X
def First : Prop := Under fun _ _ _ _ _ _ _ _ _ _ emb _ lam R J _ L _ e X => WeylClause emb lam R J L e X
def FirstDegenerate : Prop := Under fun E _ _ _ _ _ _ cE _ _ emb n lam R J _ L _ e X =>
  cE = RingHom.id E ∨ n = 0 → WeylClause emb lam R J L e X
def SlopeCM : Prop := Under fun E _ _ _ _ _ _ cE _ _ emb n lam R J _ L _ e X =>
  cE ≠ RingHom.id E → 1 ≤ n → WeylClause emb lam R J L e X ∧ NablaClause emb lam R J L e X ∧
      WeylClauseDual emb lam R J L e X ∧ NablaClauseDual emb lam R J L e X
end GlobalTheory.TestLat.Compare


