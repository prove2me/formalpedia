-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.TRGap.tsub_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:38.291549+00:00
-- url     : https://prove2.me/submissions/d17a412b-3f20-4ab8-89d8-8f2fcc343b8f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
