-- Prove2me | solution 1 for GlobalTheory.T.exists_laurentSeries_sum_congruent_mod_p_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:13.473988+00:00
-- url     : https://prove2.me/submissions/c99da328-f759-47bd-bed4-2fd8cda5b5d0

import Mathlib
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLaurentSeriesSumCongruentModPPow
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLaurentSeriesSumCongruentModPPowStatement
import Theorems.hex_3d.hex_29.Thm_GlobalTheory_GeoFix_exists_cong_lau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (T : Tower p Ω) (n : ℕ) (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (d : ℕ) (e : Fin d → Ω) (b : Fin d → O0 p), (∀ t, IsInt p (e t)) → ∀ K : ℕ, ∃ a : Fin d → Lau p, Cong p K (∑ t, e t * ψ (b t)) (∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t))) := by
  first | exact @GlobalTheory.GeoFix.exists_cong_lau | exact GlobalTheory.GeoFix.exists_cong_lau | (intros; apply GlobalTheory.GeoFix.exists_cong_lau <;> assumption)
end _root_.GlobalTheory.T
