-- Prove2me | Definitions.hex_35.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionUnipotentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionUnipotentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:14:04.22217+00:00
-- url     : https://prove2.me/theorems/35bc801a-31e1-52f1-bf90-d29b6d364657
-- title:
--   Seesaw Left Restriction Unipotent Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Left Restriction Unipotent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawLeftRestrictionUnipotentStatement.lean

import Mathlib
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionUnipotent
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)


