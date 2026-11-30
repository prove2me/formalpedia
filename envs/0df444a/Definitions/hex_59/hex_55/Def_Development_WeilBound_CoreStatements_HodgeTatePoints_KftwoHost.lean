-- Prove2me | Definitions.hex_59.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:12.768922+00:00
-- url     : https://prove2.me/theorems/5955c262-4848-599d-aa16-38d5c7abe6bd
-- title:
--   Kftwo Host
-- statement:
--   Definitions and structural lemmas for Kftwo Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHost.lean

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Theorems.hex_a1.hex_d0.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_i
import Theorems.hex_05.hex_b4.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace PositivityTheory.HtPt.Kftwo
namespace Biq
variable {F : Type} [Field F] [NumberField F] {m : ℕ} (B : Biq F m)
def W : 𝓞 F := ⟨B.w, B.integral_w⟩
def J : 𝓞 F := ⟨B.i, B.integral_i⟩
def mk4 (v : ℤ × ℤ × ℤ × ℤ) : 𝓞 F := v.1 + v.2.1 * B.W + v.2.2.1 * B.J + v.2.2.2 * (B.W * B.J)
theorem σ_σ (x : F) : B.σ (B.σ x) = x := by
  obtain ⟨a, b, c, e, rfl⟩ := B.span x
  simp only [map_add, map_mul, map_ratCast, B.σw, B.σi, map_neg, neg_neg]
def σO : 𝓞 F ≃+* 𝓞 F :=
  RingOfIntegers.mapRingEquiv (RingEquiv.ofRingHom B.σ B.σ (RingHom.ext B.σ_σ) (RingHom.ext B.σ_σ))
variable [IsCMField F]
end Biq
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def mat (w : 𝓞 E) (v : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) (𝓞 E) :=
  !![v.1 + v.2.1 * w, -(v.2.2.1 + v.2.2.2 * w); v.2.2.1 + v.2.2.2 * w, v.1 + v.2.1 * w]
end PositivityTheory.HtPt.Kftwo


