-- Prove2me | solution 1 for GlobalTheory.AbLaw.lbSheaf.triv_div_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:23:25.426004+00:00
-- url     : https://prove2.me/submissions/987c18e4-27c9-4058-b36b-46f314c739b3

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Theorems.hex_89.hex_1d.Thm_GlobalTheory_LB_lbIso_iff_nonempty_iso
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open GlobalTheory.AbLaw.lbSheaf
variable {M M' : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.lbSheaf
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) :
    Triv (LB.div M' M) ↔ Nonempty (lbSheaf M ≅ lbSheaf M') := lbIso_iff_nonempty_iso hM hM'
end GlobalTheory.AbLaw.lbSheaf
