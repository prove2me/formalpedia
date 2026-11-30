-- Prove2me | solution 1 for GlobalTheory.FrameUnif.Tests.pow_four_complementary_modEight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:15:23.455005+00:00
-- url     : https://prove2.me/submissions/c4a79daf-200d-464b-ae90-63a7002a4bd5

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.FrameUnif.Tests
theorem _root_.solution (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) :
    (∃ v : 𝓞 E, H.w0 ^ 4 + (1 - H.w0) ^ 4 = 1 + 8 * v) ∧ ∃ v : 𝓞 E, H.w0 ^ 4 * (1 - H.w0) ^ 4 = 8 * v := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, H.d = 16 * k + 7 := ⟨H.d / 16, by have := H.d_mod; omega⟩
  have h1 := H.rt_sq
  have h2 := H.two_weight_eq_one_add_root
  rw [hk] at h1
  push_cast at h1
  have h4 : (4 : 𝓞 E) * (H.w0 ^ 2 - H.w0 + (4 * k + 2)) = 0 := by
    have : H.rt = 2 * H.w0 - 1 := by linear_combination -h2
    rw [this] at h1
    linear_combination h1
  have hq : H.w0 ^ 2 - H.w0 + (4 * k + 2) = 0 := (mul_eq_zero.1 h4).resolve_left (by norm_num)
  refine ⟨⟨2 * k + 4 * k ^ 2, ?_⟩, ⟨2 * (2 * k + 1) ^ 4, ?_⟩⟩
  · linear_combination (2 * (H.w0 ^ 2 - H.w0) + 4 - 2 * (4 * k + 2)) * hq
  · have : H.w0 * (1 - H.w0) = 4 * k + 2 := by linear_combination -hq
    rw [← mul_pow, this]; ring
end GlobalTheory.FrameUnif.Tests
