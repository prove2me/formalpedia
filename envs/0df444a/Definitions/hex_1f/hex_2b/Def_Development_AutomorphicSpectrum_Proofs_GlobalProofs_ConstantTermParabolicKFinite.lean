-- Prove2me | Definitions.hex_1f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFinite
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:13.512595+00:00
-- url     : https://prove2.me/theorems/1f2b724f-5f1e-5b1b-92da-378aeffb67ee
-- title:
--   Constant Term Parabolic KFinite
-- statement:
--   Definitions and structural lemmas for Constant Term Parabolic KFinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermParabolicKFinite.lean

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_5f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolic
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
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.TypeKeep
open MeasureTheory GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
end GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.TypeKeep


