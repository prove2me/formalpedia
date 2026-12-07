-- Prove2me | Definitions.hex_03.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ReadRes
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ReadRes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:50.274248+00:00
-- url     : https://prove2.me/theorems/03163e17-b710-5c73-afa1-9d92217c1e7f
-- title:
--   Read Res
-- statement:
--   Definitions and structural lemmas for Read Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ReadRes.lean

import Mathlib
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Host Formalism.ConjugateSelfDual Neutral.B1 ReciprocityTheory.Gal
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.Gal.TP.Chr
open scoped TensorProduct


