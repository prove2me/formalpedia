-- Prove2me | solution 1 for Formalism.L2.Col.supSum_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:20.905537+00:00
-- url     : https://prove2.me/submissions/2f3a7cfe-666a-41ec-9b24-cccb5d45505a

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (e : κ ≃+* k') {n a skip : ℕ} (S : Finset ℕ) (hS : ∀ x, x + 1 < a → (x ∈ S ↔ x + 1 ≠ skip))
    (M : Matrix (Fin n) (Fin n) κ) :
    e (supSum a S M) = ∑ x : Fin n, ∑ y : Fin n, if (x : ℕ) + 1 = y ∧ (y : ℕ) < a ∧ (y : ℕ) ≠ skip then (M.map e) x y else 0 := by
  unfold supSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (x : ℕ) + 1 = y ∧ (y : ℕ) < a
  · have h2 : ((x : ℕ) ∈ S ↔ (y : ℕ) ≠ skip) := by rw [← h.1]; exact hS x (by omega)
    by_cases h3 : (x : ℕ) ∈ S
    · rw [if_pos ⟨h.1, h.2, h3⟩, if_pos ⟨h.1, h.2, h2.1 h3⟩]; rfl
    · rw [if_neg (fun h' => h3 h'.2.2), if_neg (fun h' => h3 (h2.2 h'.2.2)), map_zero]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), map_zero]
end Formalism.L2.Col
