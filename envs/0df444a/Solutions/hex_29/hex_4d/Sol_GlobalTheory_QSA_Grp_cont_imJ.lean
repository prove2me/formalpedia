-- Prove2me | solution 1 for GlobalTheory.QSA.Grp.cont_imJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:19.005457+00:00
-- url     : https://prove2.me/submissions/8a91924c-afff-4fa1-95d2-4e2fde9f2ab9

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
import Theorems.hex_9a.hex_5c.Thm_GlobalTheory_QSA_Grp_cont_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp
variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {a b : R}
namespace GlobalTheory.QSA.Grp
theorem _root_.solution : Continuous (fun x : ℍ[R, a, b] => x.imJ) := (continuous_apply 2).comp cont_coords
end GlobalTheory.QSA.Grp
