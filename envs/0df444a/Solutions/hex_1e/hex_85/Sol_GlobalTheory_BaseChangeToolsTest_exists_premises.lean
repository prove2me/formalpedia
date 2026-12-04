-- Prove2me | solution 1 for GlobalTheory.BaseChangeToolsTest.exists_premises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:09.465742+00:00
-- url     : https://prove2.me/submissions/dac159f5-730d-4f17-bca6-a9f03e530084

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_42.hex_48.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniqueScalar
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_38.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsEllipticCurveTwoAdic
import Definitions.hex_92.hex_7b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPolPremises
import Theorems.hex_ba.hex_61.Thm_GlobalTheory_BaseChangeToolsTest_injective_of_compat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_ArcPull_eq_pullQk_iff
import Theorems.hex_0d.hex_08.Thm_GlobalTheory_ModelData_exists_strict
import Theorems.hex_c3.hex_3f.Thm_GlobalTheory_PsiSpread_exists_psiOn
import Theorems.hex_43.hex_36.Thm_GlobalTheory_StrictPull_exists_isPullDeg_of_strict
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_90.hex_57.Thm_GlobalTheory_tauBimult_of_isPullDeg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeToolsTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
  {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
namespace GlobalTheory.BaseChangeToolsTest
theorem _root_.solution (hF : ArcPull.Compat φ F) (D : DegPre R) (hB : D.TauBimult) (k : ℕ) (p : QkPt D F k) :
    ∃ (D' : DegPre R') (hD : IsPullDeg φ D D') (p' : QkPt D' F k),
      p'.y = hD.xe.symm p.y ∧ IsPullGtF φ hD F p.g p'.g := by
  obtain ⟨W, hW, hψ⟩ := PsiSpread.exists_psiOn D hB
  have hgen : (specOf φ).base (genericPoint (Spec (CommRingCat.of R'))) ∈ W := by
    have : (specOf φ).base (genericPoint (Spec (CommRingCat.of R'))) = genericPoint (Spec (CommRingCat.of R)) := by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective φ (injective_of_compat hF))
    rw [this]; exact hW
  obtain ⟨w, hw, hs⟩ := ModelData.exists_strict D.P.isLB (pullback.fst D.P.A.hom (specOf φ))
  obtain ⟨D', hD, -⟩ := StrictPull.exists_isPullDeg_of_strict R R' φ D W hψ hgen (StrictPull.polPull D.P (specOf φ))
    (pullback.fst D.P.A.hom (specOf φ)) (isGrpPullback_pullback D.P.A (specOf φ)) w hw hs
  have hB' := tauBimult_of_isPullDeg globalFns_holds R R' φ D D' hD hB
  exact ⟨D', hD, ArcPull.pullQk hD globalFns_holds hF hB hB' p,
    (ArcPull.eq_pullQk_iff hD globalFns_holds hF hB hB' p _).1 rfl⟩
end GlobalTheory.BaseChangeToolsTest
