-- Prove2me | Definitions.hex_5c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AmiceRiemannSumCongrDiracCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_AmiceRiemannSumCongrDiracCoefficients
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T15:22:09.286826+00:00
-- url     : https://prove2.me/theorems/5c2acebd-39e3-5218-a70f-e3bb1c193fad
-- title:
--   Amice Riemann Sum Congr Dirac Coefficients
-- statement:
--   Definitions and structural lemmas for Amice Riemann Sum Congr Dirac Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AmiceRiemannSumCongrDiracCoefficients.lean

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_1c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MapEvalOfFixCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
namespace GlobalTheory.KZ.Cmp.RiemannDirac
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.KZ.Cmp.RiemannDirac


