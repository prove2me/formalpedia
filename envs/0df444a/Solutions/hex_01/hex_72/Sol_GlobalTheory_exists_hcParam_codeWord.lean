-- Prove2me | solution 1 for GlobalTheory.exists_hcParam_codeWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:41.688828+00:00
-- url     : https://prove2.me/submissions/d0f24be3-f025-4e1f-892e-a8851b98cae2

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Ranks) (G b₀ h : ℕ), 2 ≤ G → R.t + 3 ≤ h → ∃ P : (Fin R.k → Bool) → HCParam R, (∀ c i, (P c).v i = (G : ℚ) * (R.k - 1 - i.1)) ∧ (∀ c j, (P c).b j = b₀ + 2 * h * j.1) ∧ (∀ c j, (P c).e j = b₀ + 2 * h * j.1 + h) ∧ (∀ c (i : Fin R.k), (P c).u i = if i.1 = 0 then (G : ℚ) * (R.k - 1) + 1 / 2 else if i.1 = R.k - 1 then (G : ℚ) - 1 / 2 else if c i then (G : ℚ) * (R.k - i.1) - 1 / 2 else (G : ℚ) * (R.k - 1 - i.1) + 1 / 2) :=
  fun R G b₀ h hG hh =>
    ⟨hcParamOfCodeWord R G b₀ h hG hh, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
end GlobalTheory
