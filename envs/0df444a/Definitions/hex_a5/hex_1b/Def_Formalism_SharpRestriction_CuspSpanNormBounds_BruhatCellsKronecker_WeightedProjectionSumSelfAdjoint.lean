-- Prove2me | Definitions.hex_a5.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_WeightedProjectionSumSelfAdjoint
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_WeightedProjectionSumSelfAdjoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:14:20.996069+00:00
-- url     : https://prove2.me/theorems/a51bc692-5830-5435-a28e-502143094e25
-- title:
--   Weighted Projection Sum Self Adjoint
-- statement:
--   Definitions and structural lemmas for Weighted Projection Sum Self Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/WeightedProjectionSumSelfAdjoint.lean

import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S ContinuousLinearMap
open scoped InnerProductSpace
section Toolkit
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
def t76L : (E →L[ℂ] E) →ₗ[ℂ] ℂ := (LinearMap.trace ℂ E) ∘ₗ (ContinuousLinearMap.coeLM ℂ)
def t76 (T : E →L[ℂ] E) : ℝ := (t76L T).re
structure IsOrthogonalProjection (P : E →L[ℂ] E) : Prop where
  idem : P.comp P = P
  sa : adjoint P = P
end Toolkit
section Abstract
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
end Abstract
section CorF
variable {W : Type} {C : W → Type} [∀ u, NormedAddCommGroup (C u)] [∀ u, InnerProductSpace ℂ (C u)]
  [∀ u, FiniteDimensional ℂ (C u)] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  (Ws : Finset W) (P : ∀ u, C u →L[ℂ] H) (c : W → ℝ) (Pu : ∀ u, C u →L[ℂ] C u) (Pi : H →L[ℂ] H)
def q76 (u : W) : H →L[ℂ] H := (P u).comp ((Pu u).comp (adjoint (P u)))
def weightedProjectionSum : H →L[ℂ] H := ∑ u ∈ Ws, (c u : ℂ) • q76 P Pu u
def gramBlock' (u u' : W) : C u' →L[ℂ] C u := (adjoint (P u)).comp (P u')
def compressedProjectionSum : H →L[ℂ] H :=
  ∑ u ∈ Ws, (c u : ℂ) • (Pi.comp ((P u).comp ((Pu u).comp ((adjoint (P u)).comp Pi))))
variable {P c Pu Pi}
end CorF
section CorFNum
variable {W : Type} {C : W → Type} [∀ u, NormedAddCommGroup (C u)] [∀ u, InnerProductSpace ℂ (C u)]
  [∀ u, FiniteDimensional ℂ (C u)] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  (Ws : Finset W) {P : ∀ u, C u →L[ℂ] H} {c : W → ℝ} {Pu : ∀ u, C u →L[ℂ] C u} {Pi : H →L[ℂ] H}
end CorFNum
section CorFRecord
variable (D : D7) (large₂ : SizeData₂ D)
end CorFRecord
section CorFFamily
variable {eps : ℝ} (Fm : FamP eps)
end CorFFamily
end Formalism.MainNotions.BridgeLemma
end


