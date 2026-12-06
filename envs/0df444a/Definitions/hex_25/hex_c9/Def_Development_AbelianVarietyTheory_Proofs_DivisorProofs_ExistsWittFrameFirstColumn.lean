-- Prove2me | Definitions.hex_25.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:03:18.179184+00:00
-- url     : https://prove2.me/theorems/25c9af89-150b-502d-a007-5b8296b90a51
-- title:
--   Exists Witt Frame First Column
-- statement:
--   Definitions and structural lemmas for Exists Witt Frame First Column, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameFirstColumn.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.PlaneWitt
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open Formalism.UG (cT)
end GlobalTheory.PlaneWitt


