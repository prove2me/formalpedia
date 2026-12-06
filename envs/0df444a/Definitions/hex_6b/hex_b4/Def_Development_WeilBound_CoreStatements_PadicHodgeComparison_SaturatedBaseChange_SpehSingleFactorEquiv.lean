-- Prove2me | Definitions.hex_6b.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_SpehSingleFactorEquiv
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_SpehSingleFactorEquiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:23:54.460387+00:00
-- url     : https://prove2.me/theorems/6bb49e1d-b1a1-51e9-874a-448cd397bc62
-- title:
--   Speh Single Factor Equiv
-- statement:
--   Definitions and structural lemmas for Speh Single Factor Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/SaturatedBaseChange/SpehSingleFactorEquiv.lean

import Definitions.hex_3e.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_BcBackOffTOfSat
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_66.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocCompSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.LFun GlobalTheory.PRep Formalism.UG
open GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange
end PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange
end


