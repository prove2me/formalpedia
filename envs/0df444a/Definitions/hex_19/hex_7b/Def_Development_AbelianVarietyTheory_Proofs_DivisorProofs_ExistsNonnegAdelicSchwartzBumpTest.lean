-- Prove2me | Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegAdelicSchwartzBumpTest
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegAdelicSchwartzBumpTest
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:14:22.733228+00:00
-- url     : https://prove2.me/theorems/197b92c1-c309-5194-9676-1c5161804bfd
-- title:
--   Exists Nonneg Adelic Schwartz Bump Test
-- statement:
--   Definitions and structural lemmas for Exists Nonneg Adelic Schwartz Bump Test, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonnegAdelicSchwartzBumpTest.lean

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open Topology Filter
namespace GlobalTheory.AdelicBumpTest
end GlobalTheory.AdelicBumpTest


