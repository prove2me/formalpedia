-- Prove2me | solution 1 for GlobalTheory.PDA.Model.isStd_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:16:19.647134+00:00
-- url     : https://prove2.me/submissions/9830ab0a-0a98-4823-a68e-f71953b7c380

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_2b.hex_5f.Thm_GlobalTheory_PDA_PDPoly_e_one_mem_ext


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
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution {Q : PDPoly B} {δ : DividedPowers J} {η η' : DividedPowers (Q.ext J)}
    (h : Q.IsStd δ η) (h' : Q.IsStd δ η') : η = η' := by
  refine dpow_eq_from_gens η' η (S := algebraMap B Q.P '' J ∪ Set.range fun n : ℕ ↦ Q.e (n + 1))
    (by rw [Ideal.span_union]; rfl) ?_
  rintro n _ (⟨j, hj, rfl⟩ | ⟨k, rfl⟩)
  · rw [h.dp.dpow_comp j hj, h'.dp.dpow_comp j hj]
  · beta_reduce
    conv_lhs => rw [← h'.var]
    conv_rhs => rw [← h.var]
    rw [η.dpow_comp (by omega) (Q.e_one_mem_ext J), η'.dpow_comp (by omega) (Q.e_one_mem_ext J), h.var, h'.var]
end GlobalTheory.PDA.Model
