-- Prove2me | solution 1 for GlobalTheory.NormDegree.natDegree_norm_of_coord_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:16.670311+00:00
-- url     : https://prove2.me/submissions/6d766b48-9b40-41ca-8e59-393e93deab82

import Mathlib
import Definitions.hex_a7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormForm
import Definitions.hex_47.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombination
import Theorems.hex_a5.hex_39.Thm_GlobalTheory_NormFormBound_norm_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NormDegree
noncomputable section
variable {k A : Type} [Field k] [CommRing A] [Algebra k[X] A] {n : ℕ}
namespace GlobalTheory.NormDegree
theorem _root_.solution : ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k[X] A] (n : ℕ) (b : Module.Basis (Fin n) k[X] A), ∃ (c : ℕ) (lam : Fin n → k),
 (∀ (d : ℕ) (p : Fin n → k[X]), (∀ i, (p i).natDegree ≤ d) → (Algebra.norm k[X] (∑ i, p i • b i)).natDegree ≤ n * d + c) ∧
 (∀ (d : ℕ) (p : Fin n → k[X]), (∀ i, (p i).degree < d) → (∑ i, (C (lam i) * X ^ d + p i) • b i) ≠ 0 ∧ (Algebra.norm k[X] (∑ i, (C (lam i) * X ^ d + p i) • b i)).natDegree = n * d + c) := by
  first
  | exact @_root_.GlobalTheory.NormFormBound.norm_degree
  | exact _root_.GlobalTheory.NormFormBound.norm_degree
  | (apply _root_.GlobalTheory.NormFormBound.norm_degree <;> assumption)
  | (intros; apply _root_.GlobalTheory.NormFormBound.norm_degree <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NormFormBound.norm_degree <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NormFormBound.norm_degree ..)
end GlobalTheory.NormDegree
