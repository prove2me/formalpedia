-- Prove2me | Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviInfUnipotentLeHermitianPart
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviInfUnipotentLeHermitianPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:19.042948+00:00
-- url     : https://prove2.me/theorems/d7cfe7d9-8112-5850-a24f-055f074ede2b
-- title:
--   Levi Inf Unipotent Le Hermitian Part
-- statement:
--   Definitions and structural lemmas for Levi Inf Unipotent Le Hermitian Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviInfUnipotentLeHermitianPart.lean

import Mathlib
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
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice.Down
section Core
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
abbrev adV {n : ℕ} (v : Fin n → E) : Fin n → AF F ⊗[F] E := fun i => inclR (F := F) (AF F) (v i)
end Core
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice.Down
end


