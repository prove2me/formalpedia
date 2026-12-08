-- Prove2me | solution 3 for GlobalTheory.AnPer.Charts.mp_Oc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:49:32.392333+00:00
-- url     : https://prove2.me/submissions/015dc51c-6140-4708-bd7a-a051ec9db9fa

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
open CategoryTheory GlobalTheory.CatCoh
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
open GlobalTheory.AnPer.Charts
variable {F : Fam I g Λ} (K : Charts F)
variable {K}
attribute [instance] Obj.ring Obj.alg
theorem solution {T T' : K.Obj} (f : T ⟶ T') : mp K.Oc f = f.φ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold K.Oc; first | rfl | ring | abel | norm_num | simp_all | grind)
