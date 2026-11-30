-- Prove2me | solution 1 for GlobalTheory.FinTrace.pullCube_trCube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:38:15.438704+00:00
-- url     : https://prove2.me/submissions/dc3d223c-4fea-4392-bf87-39bd54a696dd

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_FinTrace_trSec_pull
import Theorems.hex_80.hex_61.Thm_GlobalTheory_FinTrace_natCast_eq_cst
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_AbLaw_SecOn_pullLE_self
import Theorems.hex_69.hex_69.Thm_GlobalTheory_AbLaw_SecOn_restrict_pullLE
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
namespace GlobalTheory.FinTrace
theorem _root_.solution (r : ℕ) (hr : ∀ V : Y.Opens, IsAffineOpen V → FinFree (f.app V).hom →
      Nontrivial Γ(Y, V) → (letI := (f.app V).hom.toAlgebra; Module.finrank Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) = r)
    (hu : IsUnit (r : R)) (L : LB Y) {κ : Type} (D : κ → Y.Opens) :
    pullCube f q L D ≫ trCube f q L D = (smulCube (secCube q L D) hu.unit).hom := by
  ext s x
  obtain ⟨y, rfl⟩ : ∃ y : SecOn L (⨅ i ∈ s, D i), y = x := ⟨x, rfl⟩
  change trSec f _ (SecOn.restrict (L.pull f) (preimage_biInf D f s).le
    (SecOn.pullLE L f _ _ (preimage_biInf D f s).ge y)) = ((hu.unit : R)) • (show SecOnR q L _ from y)
  rw [SecOn.restrict_pullLE]
  erw [SecOn.pullLE_self, trSec_pull f r hr]
  rw [IsUnit.unit_spec, SecOnR.smul_def, natCast_eq_cst]
  rfl
end GlobalTheory.FinTrace
