-- Prove2me | Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_StandardThreeBlockIndexStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_StandardThreeBlockIndexStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:21.237856+00:00
-- url     : https://prove2.me/theorems/e5f639cc-a3d8-5741-a49e-4ea7704b41e5
-- title:
--   Standard Three Block Index Statement
-- statement:
--   Definitions and structural lemmas for Standard Three Block Index Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/StandardThreeBlockIndexStatement.lean

import Mathlib
import Definitions.hex_99.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_StandardThreeBlockIndex
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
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


