-- Prove2me | solution 1 for Formalism.ExponentWindows.linExt_mem_of_mem_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:25:23.710113+00:00
-- url     : https://prove2.me/submissions/47a30bad-d8fb-40fe-af87-803566b053ba

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_e3.hex_60.Thm_Formalism_ExponentWindows_linExt_cst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (g : (Fin r → O) →ₗ[O] O) (V : Submodule O (Fin r → O)) (a : O)
    (hg : ∀ v ∈ V, g v ∈ Ideal.span {a}) (u : Fin r → PowerSeries O) (hu : u ∈ ext V) :
    linExt g u ∈ Ideal.span {C a} := by
  simp only [Formalism.ExponentWindows.ext] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [linExt_cst]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hg v hv)
    rw [← ht, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ hx
end Formalism.ExponentWindows
