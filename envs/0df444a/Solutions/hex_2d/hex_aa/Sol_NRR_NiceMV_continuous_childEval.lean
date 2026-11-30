-- Prove2me | solution 1 for NRR.NiceMV.continuous_childEval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:55:52.606316+00:00
-- url     : https://prove2.me/submissions/1a7c7dff-6a4d-428a-96f1-1d23e5358092

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_89.hex_93.Def_NRR_Multivalued_ChildEvaluation
import Theorems.hex_cc.hex_5e.Thm_NRR_EMP_VariableBody_continuous_child
import Theorems.hex_ca.hex_97.Thm_NRR_NiceMV_continuous_eval


set_option autoImplicit true
open NRR.Geometry
open NRR
open NRR.NiceMV
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (sites : EMP.VariableBody.SiteFamily X n)
variable (hA : 0 < A) (hn : 0 < n)
variable (φ : NiceMV (BodySpace K (A / (n : ℝ))))
namespace NRR.NiceMV
theorem _root_.solution
    (i : Fin n) :
    Continuous fun z : (BodySpace K A × X) × SignedInterval =>
      φ.childEval sites hA hn z i :=
  φ.continuous_eval.comp
    (((EMP.VariableBody.continuous_child sites hA hn i).comp continuous_fst).prodMk
      continuous_snd)
end NRR.NiceMV
