-- Prove2me | Definitions.hex_09.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscreteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscreteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:35:40.566396+00:00
-- url     : https://prove2.me/theorems/094baff1-edc6-5df8-8236-190ed9be96d9
-- title:
--   Cm Lattice Image Discrete Statement
-- statement:
--   Definitions and structural lemmas for Cm Lattice Image Discrete Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageDiscreteStatement.lean

import Mathlib
import Definitions.hex_c8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscrete
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)


