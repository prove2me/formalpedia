-- Prove2me | Definitions.hex_46.hex_d2.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnitaryLatticeExistsFrame
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_UnitaryLatticeExistsFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:12.998331+00:00
-- url     : https://prove2.me/theorems/46d21f45-8953-5699-831a-648ea3627922
-- title:
--   Unitary Lattice Exists Frame
-- statement:
--   Definitions and structural lemmas for Unitary Lattice Exists Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryLatticeExistsFrame.lean

import Definitions.hex_1b.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_BumpLat
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Theorems.hex_63.hex_d0.Thm_PositivityTheory_ThKH_Iwas_at_sg
import Theorems.hex_0f.hex_38.Thm_PositivityTheory_ThKH_Iwas_ev_sg
import Theorems.hex_2b.hex_59.Thm_PositivityTheory_ThKH_Iwas_mul_sg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA
open scoped TensorProduct
open PositivityTheory.ThKH.Iwas (at_sg ev_sg mul_sg)


