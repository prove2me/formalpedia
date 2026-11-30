-- Prove2me | Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- name    : GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:05:24.060195+00:00
-- url     : https://prove2.me/theorems/64fcf85f-4aba-5c93-9f57-821c4cef5ce0
-- title:
--   Finiteness
-- statement:
--   Definitions and structural lemmas for Finiteness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Theorems.hex_55.hex_00.Thm_GroundTheory_Automorphic_linearIndependent_ratCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
section Arithmetic
variable {K : Type*} [Field K] [NumberField K]
end Arithmetic
section Cramer
end Cramer
section FiniteSets
end FiniteSets
section ShortBasis
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
end ShortBasis
section Coordinates
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [DecidableEq ι] [DecidableEq κ] in
theorem card_fin_eq_finrank {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K)) :
    Fintype.card (Fin N) = finrank ℚ ((ι × κ) × IntBasisIdx K → ℚ) := by
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hN]
def ratBasis {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K)) {x : Fin N → ι → K ⊗[K] E}
    (hli : LinearIndependent ℝ fun i => ratEmb b (x i)) :
    Basis (Fin N) ℚ ((ι × κ) × IntBasisIdx K → ℚ) :=
  basisOfCard (linearIndependent_ratCoords hli) (card_fin_eq_finrank hN)
def basisCoords {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K)) {x : Fin N → ι → K ⊗[K] E}
    (hli : LinearIndependent ℝ fun i => ratEmb b (x i)) (y : ι → K ⊗[K] E) : Fin N → ℚ :=
  fun i => (ratBasis b hN hli).repr (ratCoords b y) i
end Coordinates
section EBound
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
end EBound
end GroundTheory.Automorphic


