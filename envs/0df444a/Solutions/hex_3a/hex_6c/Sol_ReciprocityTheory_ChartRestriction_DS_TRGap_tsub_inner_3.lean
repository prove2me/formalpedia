-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.TRGap.tsub_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:46:06.368318+00:00
-- url     : https://prove2.me/submissions/49921362-d7ca-44ba-9bb2-30619594d9b8

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {S : Submodule ℂ (TensorProduct ℂ M (Fock n))}
theorem solution (x y : TSub S) : inner ℂ x y = tform (tsubVal S x) (tsubVal S y) := by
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
  | (try unfold inner; try unfold tform; try unfold tsubVal; first | rfl | ring | abel | norm_num | simp_all | grind)
