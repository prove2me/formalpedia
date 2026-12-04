-- Prove2me | Definitions.hex_f7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLocalizedStdLatticeIffIntegralGL
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLocalizedStdLatticeIffIntegralGL
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:02:39.825433+00:00
-- url     : https://prove2.me/theorems/f7239e15-5a02-515b-a331-c4baa8b4f7b1
-- title:
--   Mem Stab Localized Std Lattice Iff Integral GL
-- statement:
--   Definitions and structural lemmas for Mem Stab Localized Std Lattice Iff Integral GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLocalizedStdLatticeIffIntegralGL.lean

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLAtPrimeOfCongruentOneModPow
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
namespace GlobalTheory.VolBridge.StabRead
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k]
  {P : HeightOneSpectrum (𝓞 E)} {ι : E →+* k}
end GlobalTheory.VolBridge.StabRead


