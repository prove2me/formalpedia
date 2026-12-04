-- Prove2me | Definitions.hex_64.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilOnEqExOfKnownTheorem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilOnEqExOfKnownTheorem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:07:30.197964+00:00
-- url     : https://prove2.me/theorems/64af27db-e062-5e1a-8fdd-d136159a5806
-- title:
--   Weil On Eq Ex Of Known Theorem
-- statement:
--   Definitions and structural lemmas for Weil On Eq Ex Of Known Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilOnEqExOfKnownTheorem.lean

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoordSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.OrientedCoord GlobalTheory.Mem.WeilTransport
open scoped TensorProduct
namespace GlobalTheory.Mem.WeilEqRank
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.Mem.WeilEqRank
end


