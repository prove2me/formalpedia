-- Prove2me | Definitions.hex_a0.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviDecompositionHermitianCentralizerStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviDecompositionHermitianCentralizerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:12.835737+00:00
-- url     : https://prove2.me/theorems/a0ad9f61-4e10-558c-8995-b165d49bb42d
-- title:
--   Levi Decomposition Hermitian Centralizer Statement
-- statement:
--   Definitions and structural lemmas for Levi Decomposition Hermitian Centralizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviDecompositionHermitianCentralizerStatement.lean

import Mathlib
import Definitions.hex_3f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviDecompositionHermitianCentralizer
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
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
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet


