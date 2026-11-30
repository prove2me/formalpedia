-- Prove2me | Definitions.hex_55.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffSubstOfDegreeEqOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffSubstOfDegreeEqOne
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:37:43.460966+00:00
-- url     : https://prove2.me/theorems/55687461-6f60-49b1-ad66-b38b32a280d2
-- title:
--   Coeff Subst Of Degree Eq One
-- statement:
--   Definitions and structural lemmas for Coeff Subst Of Degree Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/CoeffSubstOfDegreeEqOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.JetsPhW.Low
variable {K : Type*} [CommRing K]
abbrev E0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
abbrev E1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
abbrev bivariateExponentMonomial : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
end PI.JetsPhW.Low


