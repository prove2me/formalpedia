-- Prove2me | Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:40.884959+00:00
-- url     : https://prove2.me/theorems/9e32751c-1da2-53af-b232-032a0045014d
-- title:
--   Loc Gram
-- statement:
--   Definitions and structural lemmas for Loc Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LocGram.lean

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
namespace GlobalTheory.CompanionTheory.IwaDbl
def HasSat {B : Type} [CommRing B] (A : Subring B) (β : Type) [Fintype β] [DecidableEq β] : Prop :=
  ∀ (C : Matrix (β ⊕ β) β B) (N : Matrix β (β ⊕ β) B), N * C = 1 →
    ∃ (t t' : Matrix β β B) (D : Matrix (β ⊕ β) β B) (M : Matrix (β ⊕ β) (β ⊕ β) B), t * t' = 1 ∧
      (∀ i j, (C * t) i j ∈ A) ∧ (∀ i j, D i j ∈ A) ∧ (∀ i j, M i j ∈ A) ∧ M * Matrix.fromCols (C * t) D = 1
def locGram {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (b : GL (Fin n) (R ⊗[F] E)) : Matrix (Fin n) (Fin n) (R ⊗[F] E) :=
  cT (sigR R σ) b.1 * JR R J * b.1
end GlobalTheory.CompanionTheory.IwaDbl
end


