-- Prove2me | Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:54:40.333504+00:00
-- url     : https://prove2.me/theorems/9592ccef-ea8f-5a59-9501-051146502b4a
-- title:
--   Unitary Admissible Complement Holds
-- statement:
--   Definitions and structural lemmas for Unitary Admissible Complement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubrepFixedOfUnitary
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
namespace PositivityTheory.PfBern.Props2
section General
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.PfBern.Props2


