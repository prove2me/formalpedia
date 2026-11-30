-- Prove2me | solution 1 for GlobalTheory.QSA.Grp.cont_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:33:30.028042+00:00
-- url     : https://prove2.me/submissions/c21fc2da-badb-4b4f-bd27-909d7ddbf203

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
import Theorems.hex_a4.hex_d2.Thm_GlobalTheory_QSA_Grp_cont_re
import Theorems.hex_da.hex_0f.Thm_GlobalTheory_QSA_Grp_cont_imI
import Theorems.hex_29.hex_4d.Thm_GlobalTheory_QSA_Grp_cont_imJ
import Theorems.hex_77.hex_ba.Thm_GlobalTheory_QSA_Grp_cont_imK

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
theorem _root_.solution : Continuous (nrm : ℍ[R, a, b] → R) := by
  have r1 := cont_re (a := a) (b := b)
  have i1 := cont_imI (a := a) (b := b)
  have j1 := cont_imJ (a := a) (b := b)
  have k1 := cont_imK (a := a) (b := b)
  unfold nrm
  fun_prop
end GlobalTheory.QSA.Grp
