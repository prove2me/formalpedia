-- Prove2me | Definitions.hex_87.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanIwasawaMinimalParabolic
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanIwasawaMinimalParabolic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:22:05.974827+00:00
-- url     : https://prove2.me/theorems/87ed3c60-d510-5f53-a192-92bc78e6640e
-- title:
--   Archimedean Iwasawa Minimal Parabolic
-- statement:
--   Definitions and structural lemmas for Archimedean Iwasawa Minimal Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanIwasawaMinimalParabolic.lean

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstAlongCocompactUniqueStages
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
section Flag
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
end Flag
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
end


