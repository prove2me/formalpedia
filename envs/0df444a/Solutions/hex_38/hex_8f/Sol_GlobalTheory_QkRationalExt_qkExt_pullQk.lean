-- Prove2me | solution 1 for GlobalTheory.QkRationalExt.qkExt_pullQk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:38.908415+00:00
-- url     : https://prove2.me/submissions/3392369c-50c1-4589-b0d6-61dc1fc8daa6

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_14.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrExtensionQkPointsRational
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_ArcPull_eq_pullQk_iff
import Theorems.hex_1c.hex_93.Thm_GlobalTheory_ArcPull_isPullGtF_ext
import Theorems.hex_49.hex_85.Thm_GlobalTheory_ArcPull_pullQk_y
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6f.hex_70.Thm_GlobalTheory_TauTwist_QkRel_qkExt
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open GlobalTheory GlobalTheory.QkRationalExt
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.QkNumberField
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'}
namespace GlobalTheory.QkRationalExt
theorem _root_.solution (hD : IsPullDeg φ D D') (hG : GlobalFnsSt) (hB : D.TauBimult) (hB' : D'.TauBimult)
    {F F' : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F] [Field F']
    [Algebra (FractionRing R) F'] [Algebra (FractionRing R') F'] (hF : Compat φ F) (hF' : Compat φ F') (f : F →+* F')
    (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
    (hf' : f.comp (algebraMap (FractionRing R') F) = algebraMap (FractionRing R') F') {k : ℕ} (z : QkPt D F k) :
    QkExt f (pullQk hD hG hF hB hB' z) (pullQk hD hG hF' hB hB' (qkExt hB f hf z)) := by
  have h₁ : QkExt f z (qkExt hB f hf z) := (qkExt_iff hB f hf _ _).2 rfl
  have h₂ : QkExt f (pullQk hD hG hF hB hB' z) (qkExt hB' f hf' (pullQk hD hG hF hB hB' z)) :=
    (qkExt_iff hB' f hf' _ _).2 rfl
  have h₃ : IsPullGtF φ hD F z.g (pullQk hD hG hF hB hB' z).g := ((eq_pullQk_iff hD hG hF hB hB' z _).1 rfl).2
  have h₄ := isPullGtF_ext hD hF' f hf' h₃ h₁ h₂
  have h₅ : (qkExt hB' f hf' (pullQk hD hG hF hB hB' z)).y = hD.xe.symm (qkExt hB f hf z).y := by
    rw [h₂.1, h₁.1, pullQk_y]
  rw [← (eq_pullQk_iff hD hG hF' hB hB' _ _).2 ⟨h₅, h₄⟩]
  exact h₂
end GlobalTheory.QkRationalExt
