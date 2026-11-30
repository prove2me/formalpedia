-- Prove2me | Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplittingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplittingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:58:54.289071+00:00
-- url     : https://prove2.me/theorems/93cbda93-9bc8-505d-947c-eefb56537e59
-- title:
--   Special Unitary Adelic Splitting Statement
-- statement:
--   Definitions and structural lemmas for Special Unitary Adelic Splitting Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicSplittingStatement.lean

import Mathlib
import Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplitting
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf


