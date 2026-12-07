-- Prove2me | Definitions.hex_3e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensorsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T22:21:33.388793+00:00
-- url     : https://prove2.me/theorems/3efbd82f-ad5a-5a34-968f-1869b69a7109
-- title:
--   Adelic Schwartz Space Mem Span Pure Tensors Statement
-- statement:
--   Definitions and structural lemmas for Adelic Schwartz Space Mem Span Pure Tensors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzSpaceMemSpanPureTensorsStatement.lean

import Mathlib
import Definitions.hex_3b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensors
import Mathlib
import Definitions.hex_e4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementHasRationalWeilOperatorAdelicFourier
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny


