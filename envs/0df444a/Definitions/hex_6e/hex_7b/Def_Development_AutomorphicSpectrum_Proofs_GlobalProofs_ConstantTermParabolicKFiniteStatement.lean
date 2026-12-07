-- Prove2me | Definitions.hex_6e.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFiniteStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFiniteStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:00.317751+00:00
-- url     : https://prove2.me/theorems/6e7b8ced-f429-51b7-a122-74097b19bb24
-- title:
--   Constant Term Parabolic KFinite Statement
-- statement:
--   Definitions and structural lemmas for Constant Term Parabolic KFinite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermParabolicKFiniteStatement.lean

import Mathlib
import Definitions.hex_1f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFinite
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin


