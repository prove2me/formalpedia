-- Prove2me | Definitions.hex_14.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOMemLatOOfHat
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOMemLatOOfHat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:48:58.690319+00:00
-- url     : https://prove2.me/theorems/14995802-38cc-5383-9c5f-a4e906425bfa
-- title:
--   Act OMem Lat OOf Hat
-- statement:
--   Definitions and structural lemmas for Act OMem Lat OOf Hat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOMemLatOOfHat.lean

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.StdHalfLat
variable {D : D7}
end GlobalTheory.StdHalfLat
namespace GlobalTheory.StdHalfLat
open Matrix
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
variable {D : D7}
end GlobalTheory.StdHalfLat
namespace GlobalTheory.StdHalfLat
open Matrix
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
end GlobalTheory.StdHalfLat
namespace GlobalTheory.LastVertexMove
open GlobalTheory.StdHalfLat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
end GlobalTheory.LastVertexMove


