-- Prove2me | Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:24:57.051484+00:00
-- url     : https://prove2.me/theorems/616969f4-0e28-5b5f-9623-f4a067bf8cf0
-- title:
--   Integral Mul Conj Eq Of Lintegral
-- statement:
--   Definitions and structural lemmas for Integral Mul Conj Eq Of Lintegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralMulConjEqOfLintegral.lean

import Mathlib
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLast
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotientStatement
import Definitions.hex_b7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open scoped ENNReal NNReal ComplexConjugate
namespace GlobalTheory.MirTower
section Polar
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
end Polar
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
section Step
variable [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] (μ : Measure (GA E a)) [SFinite μ] [μ.IsMulLeftInvariant]
end Step
end GlobalTheory.MirTower


