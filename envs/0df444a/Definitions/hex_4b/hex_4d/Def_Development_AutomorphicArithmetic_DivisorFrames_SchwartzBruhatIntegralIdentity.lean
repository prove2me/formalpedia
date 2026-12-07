-- Prove2me | Definitions.hex_4b.hex_4d.Def_Development_AutomorphicArithmetic_DivisorFrames_SchwartzBruhatIntegralIdentity
-- name    : Development_AutomorphicArithmetic_DivisorFrames_SchwartzBruhatIntegralIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:37.868736+00:00
-- url     : https://prove2.me/theorems/4b4d3df6-c321-52f5-a474-171115be1133
-- title:
--   Schwartz Bruhat Integral Identity
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Integral Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchwartzBruhatIntegralIdentity.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_a4.hex_ed.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSchwartzBruhatPreserved
import Definitions.hex_b3.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierTransformPairingTranslate
import Definitions.hex_e2.hex_39.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalUnitsHaarComparison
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


