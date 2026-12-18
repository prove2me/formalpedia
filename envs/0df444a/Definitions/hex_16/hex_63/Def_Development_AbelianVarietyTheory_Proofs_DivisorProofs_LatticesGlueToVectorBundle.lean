-- Prove2me | Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticesGlueToVectorBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticesGlueToVectorBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:52:48.329004+00:00
-- url     : https://prove2.me/theorems/1663c912-8fac-51e5-aef7-d8b53250a6a9
-- title:
--   Lattices Glue To Vector Bundle
-- statement:
--   Definitions and structural lemmas for Lattices Glue To Vector Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticesGlueToVectorBundle.lean

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsToSubfieldStatement
import Definitions.hex_d2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingOfLatticeStatement
import Definitions.hex_03.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingRestrictsStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicOpenSectionScaledStatement
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingGluesOnCoverStatement
import Definitions.hex_70.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffOpCoverBasicOpenRefineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
namespace GlobalTheory.BplusDescent
end GlobalTheory.BplusDescent


