-- Prove2me | Definitions.hex_e4.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedCuspConstantTermVanishStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedCuspConstantTermVanishStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:58.48914+00:00
-- url     : https://prove2.me/theorems/e4db93be-f8c0-5acf-b5fe-47cae72aa97d
-- title:
--   Restricted Cusp Constant Term Vanish Statement
-- statement:
--   Definitions and structural lemmas for Restricted Cusp Constant Term Vanish Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedCuspConstantTermVanishStatement.lean

import Mathlib
import Definitions.hex_6c.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedCuspConstantTermVanish
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet


