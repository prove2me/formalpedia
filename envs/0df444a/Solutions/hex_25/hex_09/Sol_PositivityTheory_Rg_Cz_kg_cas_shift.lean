-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kg_cas_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:19.967077+00:00
-- url     : https://prove2.me/submissions/88c557dd-5f91-4e54-b69e-db729ea3241d

import Mathlib
import Definitions.hex_ce.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgFormRTensor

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (F : Fin n → Fin n → A) (x : ℂ) :
    ∑ i, ∑ j, (F i j + (if i = j then x else 0) • (1 : A)) * (F j i + (if j = i then x else 0) • (1 : A)) =
      ∑ i, ∑ j, F i j * F j i + (2 * x) • ∑ i, F i i + ((n : ℂ) * x ^ 2) • (1 : A) := by
  have h : ∀ i j, (F i j + (if i = j then x else 0) • (1 : A)) * (F j i + (if j = i then x else 0) • (1 : A)) =
      F i j * F j i + if i = j then (2 * x) • F i i + (x ^ 2) • (1 : A) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [if_true, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    · simp [hij, Ne.symm hij]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  abel
end PositivityTheory.Rg.Cz
