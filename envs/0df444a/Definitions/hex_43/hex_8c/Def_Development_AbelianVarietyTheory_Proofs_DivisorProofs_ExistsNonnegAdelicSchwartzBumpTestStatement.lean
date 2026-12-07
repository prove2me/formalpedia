-- Prove2me | Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegAdelicSchwartzBumpTestStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegAdelicSchwartzBumpTestStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:53.635584+00:00
-- url     : https://prove2.me/theorems/438c3bfe-2a4e-5097-b4a9-17b7a57bac95
-- title:
--   Exists Nonneg Adelic Schwartz Bump Test Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonneg Adelic Schwartz Bump Test Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonnegAdelicSchwartzBumpTestStatement.lean

import Mathlib
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegAdelicSchwartzBumpTest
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


