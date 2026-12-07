-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.algebraMap_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:38.014962+00:00
-- url     : https://prove2.me/submissions/f753a37d-4854-47dd-8bfd-3ab248913734

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_27.hex_0a.Thm_GroundTheory_Global_Quadratic_conj_ne_one
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_Quadratic_eq_one_or_eq_conj
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (x : K) : algebraMap ℚ K (Algebra.trace ℚ K x) = x + conj K x := by
  classical
  rw [trace_eq_sum_automorphisms, Fintype.sum_eq_add 1 (conj K) (conj_ne_one K).symm
    (fun σ hσ ↦ absurd (eq_one_or_eq_conj K σ) (by tauto)), AlgEquiv.one_apply]
end GroundTheory.Global.Quadratic
