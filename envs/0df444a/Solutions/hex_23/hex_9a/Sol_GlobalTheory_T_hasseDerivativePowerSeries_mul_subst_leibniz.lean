-- Prove2me | solution 1 for GlobalTheory.T.hasseDerivativePowerSeries_mul_subst_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:34:07.923143+00:00
-- url     : https://prove2.me/submissions/dd37239b-f105-4021-a5a6-8a582d0cb692

import Mathlib
import Definitions.hex_09.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibniz
import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Theorems.hex_d5.hex_88.Thm_GlobalTheory_hasse_mul_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (a φ ψ : PowerSeries k) (l : ℕ), PowerSeries.constantCoeff a = 0 → ((GlobalTheory.PicDiv.hasse l (φ * ψ)).subst a : PowerSeries k) = ∑ p ∈ Finset.range (l + 1), ((GlobalTheory.PicDiv.hasse p φ).subst a : PowerSeries k) * (GlobalTheory.PicDiv.hasse (l - p) ψ).subst a := by
  first | exact @GlobalTheory.hasse_mul_subst | exact GlobalTheory.hasse_mul_subst | (intros; apply GlobalTheory.hasse_mul_subst <;> assumption)
end _root_.GlobalTheory.T
