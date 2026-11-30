-- Prove2me | Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T17:05:06.99932+00:00
-- url     : https://prove2.me/theorems/bf0e0045-137b-5a8c-b901-acb39fc0891d
-- title:
--   Exists Entire Lattice Sum Of Hecke LContinuation
-- statement:
--   Definitions and structural lemmas for Exists Entire Lattice Sum Of Hecke LContinuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEntireLatticeSumOfHeckeLContinuation.lean

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrderStatement
import Definitions.hex_86.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRingClassOrderUnitsEqMaxRealSubfieldUnitsStatement
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
namespace GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E] {r : HeightOneSpectrum (𝓞 E) → WithZero (Multiplicative ℤ)} {χ : HChar E}
end GlobalTheory.CMVal.LatEnt


