-- Prove2me | Definitions.hex_8a.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameWittBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameWittBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:34:15.275192+00:00
-- url     : https://prove2.me/theorems/8a2eef1e-4f65-5d11-a9e9-56337766cf7b
-- title:
--   Isotropic Frame Witt Bound Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Frame Witt Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameWittBoundStatement.lean

import Mathlib
import Definitions.hex_53.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameWittBound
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


