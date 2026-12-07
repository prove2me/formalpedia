-- Prove2me | Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:25.208658+00:00
-- url     : https://prove2.me/theorems/f0a28e76-79e9-5604-80df-f22959830566
-- title:
--   Levi Eq ISup Parts
-- statement:
--   Definitions and structural lemmas for Levi Eq ISup Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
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
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
section Abstract
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
end Abstract
section Field
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
def blockDiag (B : Set (Fin r)) : Matrix (Fin r) (Fin r) E := diagonal (B.indicator 1)
variable (X Y : Matrix (Fin n) (Fin r) E)
def frameProj (B : Set (Fin r)) : Matrix (Fin n) (Fin n) E :=
  X * blockDiag (E := E) B * (Formalism.UG.cT (σ : E →+* E) Y * J) + Y * blockDiag (E := E) B * (Formalism.UG.cT (σ : E →+* E) X * J)
variable {σ J X Y}
end Field
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
end Adelic
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm


