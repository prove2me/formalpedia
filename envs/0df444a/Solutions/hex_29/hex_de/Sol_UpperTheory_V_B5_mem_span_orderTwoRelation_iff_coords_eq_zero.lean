-- Prove2me | solution 1 for UpperTheory.V.B5.mem_span_orderTwoRelation_iff_coords_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:59.762794+00:00
-- url     : https://prove2.me/submissions/6f0bb9dd-ec00-49f4-900d-47fc66285982

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_08.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemSpanOrderTwoRelationIffCoordsEqZero
import Theorems.hex_00.hex_40.Thm_UpperTheory_V_B5_InPow_add
import Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_10.hex_d7.Thm_UpperTheory_V_B5_sum_rep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
private theorem single_mul_rel {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] (c : Γ) (ε : ℤ) (g : Γ) (b : A) :
    MonoidAlgebra.single g b * rel A c ε =
      MonoidAlgebra.single g (-((ε : A) * b)) + MonoidAlgebra.single (c * g) b := by
  rw [rel, MonoidAlgebra.intCast_def, mul_sub, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one, mul_one, mul_comm g c, mul_comm b,
    MonoidAlgebra.single_neg, sub_eq_add_neg, add_comm]
private theorem coeff_mul_rel {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] {c : Γ} (h2 : c * c = 1) (ε : ℤ)
    (u : MonoidAlgebra A Γ) (g : Γ) :
    (u * rel A c ε).coeff g = u.coeff (c * g) - (ε : A) * u.coeff g := by
  classical
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul]
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    ring
  | single a b =>
    rw [single_mul_rel]
    have h : (c * a = g) ↔ (a = c * g) := by
      constructor
      · rintro rfl; rw [← mul_assoc, h2, one_mul]
      · rintro rfl; rw [← mul_assoc, h2, one_mul]
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, h]
    split_ifs <;> ring
end

set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ w : MonoidAlgebra A Γ, w ∈ Ideal.span {rel A c ε} ↔ coord c ε w = 0 := by
  intro A _ Γ _ _ c ε h2 hc hε w
  classical
  letI := Fintype.ofFinite Γ
  have hε' : (ε : A) * ε = 1 := by
    have := congrArg (fun n : ℤ => (n : A)) hε
    simpa using this
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨u, rfl⟩
    funext i
    simp only [coord, coeff_mul_rel h2, Pi.zero_apply]
    rw [← mul_assoc c c, h2, one_mul]
    linear_combination (-(u.coeff (c * rep i))) * hε'
  · intro hw
    refine ⟨∑ i : Qc c, MonoidAlgebra.single (rep i) (w.coeff (c * rep i)), ?_⟩
    rw [Finset.sum_mul]
    simp only [single_mul_rel]
    apply MonoidAlgebra.ext
    conv_rhs => rw [← Finsupp.univ_sum_single w.coeff]
    rw [sum_rep h2 hc (fun g => Finsupp.single g (w.coeff g)), MonoidAlgebra.coeff_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi := congrFun hw i
    simp only [coord, Pi.zero_apply] at hi
    rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      show -((ε : A) * w.coeff (c * rep i)) = w.coeff (rep i) by linear_combination -hi]
end UpperTheory.V.B5
