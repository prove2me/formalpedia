-- Prove2me | solution 1 for GlobalTheory.SS.AmpIso.exists_ampleCub_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:27.066313+00:00
-- url     : https://prove2.me/submissions/6ffb8bd2-97fc-4ca8-908c-fa8e64ffb56d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Definitions.hex_ad.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubicalOfGroupSchemeIso
import Theorems.hex_66.hex_d9.Thm_GlobalTheory_SS_AmpIso_ampleCub_pull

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
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.AmpIso
open GlobalTheory.SS.AmpSub
namespace GlobalTheory.SS.AmpIso
theorem _root_.solution : ∀ (S : Scheme.{0}) (G G' : Over S) [GrpObj G] [GrpObj G'] (e : G ≅ G'), IsMonHom e.hom → ∀ L' : LB G'.left, AmpleCub G' L' → ∃ L : LB G.left, AmpleCub G L := by
  intro S G G' _ _ e he L' h
  haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  exact ⟨_, ampleCub_pull e.hom h⟩
end GlobalTheory.SS.AmpIso
