-- Prove2me | Definitions.hex_6f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictedProductChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictedProductChar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:02:40.085395+00:00
-- url     : https://prove2.me/theorems/6fb73803-c1bb-5901-aeeb-04dbc63955eb
-- title:
--   Schwartz Bruhat Restricted Product Char
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Restricted Product Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatRestrictedProductChar.lean

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_7b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrix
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.WeylTwist
open GlobalTheory.SympChange GlobalTheory.HeisSchA
end GlobalTheory.WeylTwist
end


