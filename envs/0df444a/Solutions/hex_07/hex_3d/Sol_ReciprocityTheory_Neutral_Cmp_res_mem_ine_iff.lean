-- Prove2me | solution 1 for ReciprocityTheory.Neutral.Cmp.res_mem_ine_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:32:46.351076+00:00
-- url     : https://prove2.me/submissions/97826da0-4bce-437c-bc3a-62a7cc6f38ea

import Definitions.hex_ba.hex_54.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ContinuousGK
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Theorems.hex_b2.hex_d7.Thm_ReciprocityTheory_Neutral_Cmp_norm_sub_lt_one_of_dense
import Theorems.hex_51.hex_d7.Thm_ReciprocityTheory_Neutral_Cmp_Compat_valuation_le_one_iff
import Theorems.hex_02.hex_bc.Thm_ReciprocityTheory_Neutral_Cmp_Compat_valuation_lt_one_iff
import Theorems.hex_6f.hex_4f.Thm_ReciprocityTheory_Neutral_Cmp_res_mem_dec
import Theorems.hex_87.hex_ba.Thm_ReciprocityTheory_Neutral_Cmp_res_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.Neutral ReciprocityTheory.Neutral.Cmp
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {p : ℕ} [Fact p.Prime]
namespace ReciprocityTheory.Neutral.Cmp
theorem _root_.solution {A : ValuationSubring Ω} {ι : Ω →+* PadicAlgCl p} (h : Compat p A ι) (σ : GK F ι) :
    res ι σ ∈ Ine (F := F) A ↔ ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1 := by
  constructor
  · rintro ⟨-, h2⟩
    refine norm_sub_lt_one_of_dense h σ id (fun x y _ _ => le_rfl) ?_
    intro b hb
    have := (h.valuation_lt_one_iff _).1 (h2 b ((A.valuation_le_one_iff b).2 hb))
    rwa [map_sub, res_spec] at this
  · intro H
    refine ⟨res_mem_dec h σ, fun b hb => (h.valuation_lt_one_iff _).2 ?_⟩
    rw [map_sub, res_spec]
    exact H _ ((h b).1 ((A.valuation_le_one_iff b).1 hb))
end ReciprocityTheory.Neutral.Cmp
