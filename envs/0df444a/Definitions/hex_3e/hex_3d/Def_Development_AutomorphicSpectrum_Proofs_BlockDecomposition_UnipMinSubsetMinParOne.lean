-- Prove2me | Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:23:53.30756+00:00
-- url     : https://prove2.me/theorems/3e3d1d64-61ab-587c-8d61-48510492150a
-- title:
--   Unip Min Subset Min Par One
-- statement:
--   Definitions and structural lemmas for Unip Min Subset Min Par One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipMinSubsetMinParOne.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.ParCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
def rowOf (C : Matrix (Fin n) (Fin r) E) (i : Fin r) : Fin n → E := (cT (σ : E →+* E) C * J) i
def lineProj (C D : Matrix (Fin n) (Fin r) E) (i : Fin r) : Matrix (Fin n) (Fin n) E :=
  Matrix.vecMulVec (fun k => C k i) (rowOf σ J D i)
def projFam (X Y : Matrix (Fin n) (Fin r) E) : Fin r ⊕ Fin r → Matrix (Fin n) (Fin n) E :=
  Sum.elim (lineProj σ J X Y) (lineProj σ J Y X)
def anisoProj (X Y : Matrix (Fin n) (Fin r) E) : Matrix (Fin n) (Fin n) E :=
  1 - ∑ k, projFam σ J X Y k
def normMat (l : Fin n → E) : Matrix (Fin n) (Fin n) E := Matrix.vecMulVec (fun k => σ (l k)) l
def hermFam (X Y : Matrix (Fin n) (Fin r) E) : Option (Fin r ⊕ Fin r) → Matrix (Fin n) (Fin n) E
  | none => cT (σ : E →+* E) (anisoProj σ J X Y) * J * anisoProj σ J X Y
  | some (Sum.inl i) => normMat σ (rowOf σ J Y i)
  | some (Sum.inr i) => normMat σ (rowOf σ J X i)
variable {σ J} {X Y : Matrix (Fin n) (Fin r) E}
end GlobalTheory.CompanionTheory.ParCocompact
end


