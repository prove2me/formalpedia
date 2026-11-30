-- Prove2me | solution 1 for GlobalTheory.T.mem_natMultipleIntegralFiniteAdeles_iff_idealFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:02:13.139448+00:00
-- url     : https://prove2.me/submissions/01c964d7-ab6f-4b03-8a6a-38922074d1aa

import Mathlib
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNatMultipleIntegralFiniteAdelesIffIdealFinite
import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_02.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNatMultipleIntegralFiniteAdelesIffIdealFiniteStatement
import Theorems.hex_29.hex_25.Thm_GlobalTheory_RSJ_natLat_iff_mem_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (N : ℕ), 0 < N → ∀ (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ), (J : FractionalIdeal (𝓞 E)⁰ E) = FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E) → ∀ z : FiniteAdeleRing (𝓞 E) E, z ∈ GlobalTheory.RSJ.natLat E N ↔ z ∈ GroundTheory.Global.idealFiniteAdeles J := by
  first | (exact @GlobalTheory.RSJ.natLat_iff_mem_idealFiniteAdeles) | (exact GlobalTheory.RSJ.natLat_iff_mem_idealFiniteAdeles) | (intros; apply GlobalTheory.RSJ.natLat_iff_mem_idealFiniteAdeles  <;> assumption)
end _root_.GlobalTheory.T
