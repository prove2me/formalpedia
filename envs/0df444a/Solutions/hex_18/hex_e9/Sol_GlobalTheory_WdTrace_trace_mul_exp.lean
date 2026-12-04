-- Prove2me | solution 1 for GlobalTheory.WdTrace.trace_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:23:21.290025+00:00
-- url     : https://prove2.me/submissions/1fee6109-1ba2-410d-b111-3cf7b07767b8

import Theorems.hex_4d.hex_d6.Thm_P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0
import Mathlib
import Definitions.hex_a2.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__LocalGlobalAboveL_e35a00980d07d265
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceRMulPowEqZero
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WdTrace
open Polynomial IsNilpotent
variable {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
namespace GlobalTheory.WdTrace
theorem _root_.solution {R N : Matrix n n K} (hN : IsNilpotent N) {d : K}
    (hd : N * R = d • (R * N)) (s : K) : (R * exp (s • N)).trace = R.trace := by
  first
  | exact @_root_.P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0
  | exact _root_.P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0
  | (apply _root_.P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0 <;> assumption)
  | (intros; apply _root_.P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0 <;> assumption)
  | (intros; apply @_root_.P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0 <;> first | assumption | infer_instance)
  | (intros; exact _root_.P2M_GlobalTheory_TraceExpSmul_trace_mul_exp_smul__ab68fdf078d0 ..)
end GlobalTheory.WdTrace
