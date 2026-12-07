-- Prove2me | Definitions.hex_84.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFourierInversionConstantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFourierInversionConstantStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T22:27:10.213609+00:00
-- url     : https://prove2.me/theorems/84562570-23e7-536e-a04d-d31f64b9dda8
-- title:
--   Archimedean Fourier Inversion Constant Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Fourier Inversion Constant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanFourierInversionConstantStatement.lean

import Mathlib
import Definitions.hex_f4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFourierInversionConstant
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


