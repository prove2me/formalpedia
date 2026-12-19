-- Prove2me | Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_IntegralHWMul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_IntegralHWMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:38:06.073436+00:00
-- url     : https://prove2.me/theorems/c78a0d68-1660-5a19-98ba-aef025814ee6
-- title:
--   Integral HWMul
-- statement:
--   Definitions and structural lemmas for Integral HWMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/IntegralHWMul.lean

import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDIsTestAndIntegralParts
import Theorems.hex_ff.hex_f0.Thm_GlobalTheory_HenQ_DetDParts_fderiv_fderiv_comm
import Theorems.hex_d0.hex_33.Thm_GlobalTheory_HenQ_DetDParts_integrable_mul_of_tsupport
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_HenQ_DetDParts_integral_partial_mul
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_HenQ_DetDParts_top_add_one_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory.HenQ.DetDParts (top_add_one_le fderiv_fderiv_comm integrable_mul_of_tsupport integral_partial_mul)
namespace UpperTheory.V.Z.Inf
section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
def hD (u : E × E) (f : E → ℂ) (x : E) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x u.1 - Complex.I * fderiv ℝ f x u.2)
def hW (w : List (E × E)) (g : E → ℂ) : E → ℂ := List.foldr hD g w
variable {μ : Measure E} [μ.IsAddHaarMeasure]
end General
section Specific
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def word (τ : K →+* ℂ) (p : Equiv.Perm (Fin n)) (l : List (Fin n)) : List (Lie K n × Lie K n) :=
  l.map fun j => (toL (single (p j) j (atEmb τ 1)), toL (single (p j) j (atEmb τ Complex.I)))
end Specific
end UpperTheory.V.Z.Inf


