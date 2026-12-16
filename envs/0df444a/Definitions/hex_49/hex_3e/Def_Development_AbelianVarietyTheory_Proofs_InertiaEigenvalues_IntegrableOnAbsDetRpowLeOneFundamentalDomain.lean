-- Prove2me | Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:51:36.189579+00:00
-- url     : https://prove2.me/theorems/493e1898-7f4d-5f2d-8663-6d4c587e1e16
-- title:
--   Integrable On Abs Det Rpow Le One Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Integrable On Abs Det Rpow Le One Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableOnAbsDetRpowLeOneFundamentalDomain.lean

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open GlobalTheory.UnitaryBC GlobalTheory.ShortVecDecay
open scoped ComplexConjugate nonZeroDivisors ContDiff ENNReal
namespace GlobalTheory.RSThetaLow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.RSThetaLow
end


