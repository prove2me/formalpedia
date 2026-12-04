-- Prove2me | solution 1 for GlobalTheory.QkNumberField.IsTower.exists_isPullQk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:15.567842+00:00
-- url     : https://prove2.me/submissions/47077605-fbd3-4d94-a9ff-78eef749bfe0

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_61.hex_d8.Thm_GlobalTheory_QkNumberField_gtExt_gtExt
import Theorems.hex_2a.hex_0d.Thm_GlobalTheory_QkNumberField_IsTower_isPullGtF
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_1c.hex_93.Thm_GlobalTheory_ArcPull_isPullGtF_ext
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_ArcPull_pullGt_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7c.hex_37.Thm_GlobalTheory_TauPull_tauBimult_pull
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
variable {K₀ K₁ K : Type} [Field K₀] [Field K₁] [Field K] {α : K₀ →+* K₁} {β : K₁ →+* K} {D₀ : DegPre K₀}
  {D₁ : DegPre K₁} {D : DegPre K}
variable {h₁ : IsPullDeg α D₀ D₁} {h₂ : IsPullDeg β D₁ D} {h : IsPullDeg (β.comp α) D₀ D}
namespace GlobalTheory.QkNumberField
namespace IsTower
theorem _root_.solution (C : IsTower h₁ h₂ h) (hG : GlobalFnsSt) (hB : D₀.TauBimult)
    [Algebra (FractionRing K₀) K₁] [Algebra (FractionRing K₀) (FractionRing K)]
    (hα : ∀ r, algebraMap (FractionRing K₀) K₁ (algebraMap K₀ _ r) = α r) (hF : Compat (β.comp α) (FractionRing K))
    (f : K₁ →+* FractionRing K) (hf : f.comp (algebraMap (FractionRing K₀) K₁) = algebraMap (FractionRing K₀) _)
    (e : (algebraMap K (FractionRing K)).comp β = f) {k : ℕ} (z : QkPt D₀ K₁ k) (x : QkPt D (FractionRing K) k)
    (hy : x.y = h.xe.symm z.y) (hx : IsPullGtF (β.comp α) h (FractionRing K) (gtExt D₀ f hf z.g) x.g) :
    ∃ x₂, IsPullQk h₂ x₂ x := by
  letI : Algebra (FractionRing K₀) (FractionRing K₁) :=
    ((algebraMap K₁ (FractionRing K₁)).comp (algebraMap (FractionRing K₀) K₁)).toAlgebra
  letI : Algebra (FractionRing K₁) (FractionRing K) := (fracMap β.injective).toAlgebra
  have c₁ : Compat α (FractionRing K₁) := fun r => congrArg (algebraMap K₁ (FractionRing K₁)) (hα r)
  have c₂ : Compat β (FractionRing K) := fracMap_algebraMap β.injective
  have c₃ : Compat α (FractionRing K) := fun r => (hF r).trans (c₂ (α r)).symm
  have e' : (algebraMap (FractionRing K₁) (FractionRing K)).comp (algebraMap K₁ (FractionRing K₁)) = f :=
    (RingHom.ext fun r => c₂ r).trans e
  have hf' : (algebraMap (FractionRing K₁) (FractionRing K)).comp (algebraMap (FractionRing K₀) (FractionRing K₁)) =
      algebraMap (FractionRing K₀) (FractionRing K) := by
    rw [← hf, ← e']; rfl
  have hB₁ := TauPull.tauBimult_pull hG h₁ hB
  let z' : QkPt D₀ (FractionRing K₁) k := qkExt hB (algebraMap K₁ (FractionRing K₁)) rfl z
  let x₂ := pullQk h₁ hG c₁ hB hB₁ z'
  let q := qkExt hB₁ (algebraMap (FractionRing K₁) (FractionRing K)) (RingHom.comp_id _) x₂
  have hq : QkExt (algebraMap (FractionRing K₁) (FractionRing K)) x₂ q := (qkExt_iff _ _ _ _ _).2 rfl
  have H : IsPullGtF α h₁ (FractionRing K) (qkExt hB _ hf' z').g q.g :=
    isPullGtF_ext h₁ c₃ _ (RingHom.comp_id _) (isPullGtF_pullGt h₁ hG c₁ z'.g) ((qkExt_iff _ _ _ _ _).2 rfl) hq
  have E : (qkExt hB _ hf' z').g = gtExt D₀ f hf z.g := gtExt_gtExt _ _ _ _ _ _ e' _
  rw [E] at H
  refine ⟨x₂, _, c₂, q, hq, h.xe.injective ?_, ?_⟩
  · rw [hy, AddEquiv.apply_symm_apply, ← C.xe_eq, AddEquiv.apply_symm_apply]
    exact (h₁.xe.apply_symm_apply _).symm
  · rw [pullGt_unique h hF hx (C.isPullGtF hF H (isPullGtF_pullGt h₂ hG c₂ _))]
    exact isPullGtF_pullGt h₂ hG c₂ _
end IsTower
end GlobalTheory.QkNumberField
