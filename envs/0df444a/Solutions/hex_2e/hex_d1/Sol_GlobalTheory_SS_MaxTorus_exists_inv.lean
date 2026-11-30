-- Prove2me | solution 1 for GlobalTheory.SS.MaxTorus.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:58:52.56299+00:00
-- url     : https://prove2.me/submissions/72f718f1-c1ad-446a-964a-a71f2c29f025

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_6a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusImageFactorQuotientGoodOpenStatement
import Definitions.hex_ee.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCoverStatement
import Definitions.hex_29.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftOneParameterQuotientTorusStatement
import Definitions.hex_c5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusQuotientNoCocharacter
import Theorems.hex_6b.hex_98.Thm_GlobalTheory_SS_MaxTorus_surjective_of_mono
import Theorems.hex_4a.hex_b8.Thm_GlobalTheory_SS_MaxTorus_injective_of_surjective
import Theorems.hex_6c.hex_2b.Thm_GlobalTheory_SplitTorus_torusMap_comp
import Theorems.hex_52.hex_5a.Thm_GlobalTheory_SplitTorus_torusMap_id
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxTorus
open GlobalTheory.SplitTorus
namespace GlobalTheory.SS.MaxTorus
theorem _root_.solution {S : Scheme.{0}} [ConnectedSpace S] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (σ : splitTorus S X ⟶ splitTorus S Y) [IsMonHom σ] [Mono σ]
    (hr : Module.finrank ℤ Y ≤ Module.finrank ℤ X) : ∃ τ, τ ≫ σ = 𝟙 _ := by
  obtain ⟨φ, rfl⟩ := exists_eq_torusMap σ
  have hs := surjective_of_mono (S := S) φ
  let e : Y ≃+ X := AddEquiv.ofBijective φ ⟨injective_of_surjective φ hs hr, hs⟩
  refine ⟨torusMap S e.symm.toAddMonoidHom, ?_⟩
  rw [← torusMap_comp, ← torusMap_id]
  congr 1
  ext y
  exact e.symm_apply_apply y
end GlobalTheory.SS.MaxTorus
