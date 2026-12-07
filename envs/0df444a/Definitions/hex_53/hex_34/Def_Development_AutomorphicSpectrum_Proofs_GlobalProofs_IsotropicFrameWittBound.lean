-- Prove2me | Definitions.hex_53.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameWittBound
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameWittBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:12:44.099274+00:00
-- url     : https://prove2.me/theorems/533442bc-8039-5941-8066-5c8cbdd9e352
-- title:
--   Isotropic Frame Witt Bound
-- statement:
--   Definitions and structural lemmas for Isotropic Frame Witt Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameWittBound.lean

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameConjugateGramInv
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
noncomputable section
namespace GlobalTheory.CompanionTheory.IsoFrameBound
open Formalism.UG (cT)
variable {E : Type} [Field E]
end GlobalTheory.CompanionTheory.IsoFrameBound
end


