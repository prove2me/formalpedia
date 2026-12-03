-- Prove2me | Definitions.hex_e6.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:45:17.614232+00:00
-- url     : https://prove2.me/theorems/e61f7e71-61ce-5a6d-a4f9-607fc8e87dc7
-- title:
--   Loc Compl Y
-- statement:
--   Definitions and structural lemmas for Loc Compl Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocComplY.lean

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_dc.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfAdjoinTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]
omit [NumberField E] in
theorem norm_int_le_one (j : E →+* PadicAlgCl l) (x : 𝓞 E) : ‖j (x : E)‖ ≤ 1 := by
  have h1 : IsIntegral ℤ (j (x : E)) := x.isIntegral_coe.map j.toIntAlgHom
  have h2 : IsIntegral (PadicAlgCl.valued l).v.integer (j (x : E)) := h1.tower_top
  have h3 := (Valuation.integer.integers (PadicAlgCl.valued l).v).mem_of_integral h2
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def] at h3
  exact_mod_cast h3
def indPrime (j : E →+* PadicAlgCl l) : Ideal (𝓞 E) where
  carrier := {x | ‖j (x : E)‖ < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int_le_one j c) (norm_nonneg _) hx
end KStar.IdealValuations


