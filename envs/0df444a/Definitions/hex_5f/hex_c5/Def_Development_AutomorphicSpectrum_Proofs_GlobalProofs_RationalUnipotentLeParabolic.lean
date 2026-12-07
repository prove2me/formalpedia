-- Prove2me | Definitions.hex_5f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolic
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:27:33.341167+00:00
-- url     : https://prove2.me/theorems/5fc5a74b-864b-5415-a339-6689727cd67e
-- title:
--   Rational Unipotent Le Parabolic
-- statement:
--   Definitions and structural lemmas for Rational Unipotent Le Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RationalUnipotentLeParabolic.lean

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_3d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAlongSubset
import Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlag
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdParEqFlag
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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev
end GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin


