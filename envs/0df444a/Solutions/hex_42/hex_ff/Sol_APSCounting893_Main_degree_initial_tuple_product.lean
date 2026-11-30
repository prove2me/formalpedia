-- Prove2me | solution 1 for APSCounting893.Main.degree_initial_tuple_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:21:39.056466+00:00
-- url     : https://prove2.me/submissions/da310d04-f63d-40cc-a3d9-fe4fd0c1a789

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma degree_initial_tuple_product_proof (d : ℕ → ℕ) (n : ℕ) :
    ∃ E : Fin (∏ i : Fin n,d i.val) ≃ ((i : Fin n) → degreeInitialSet d i.val),
      (∀ (t : Fin (∏ i : Fin n,d i.val)) (i : Fin n),
        ((E t i : degreeInitialSet d i.val) : ℚ)=
          ((degreeOffset d i.val+
            ((finPiFinEquiv (n:=fun k : Fin n=>d k.val)).symm t i).val+1 : ℕ) : ℚ)) ∧
      ∀ {R : Type} [CommMonoid R] (f : ((i : Fin n) → degreeInitialSet d i.val) → R),
        (∏ c : ((i : Fin n) → degreeInitialSet d i.val),f c)=
          ∏ t : Fin (∏ i : Fin n,d i.val),f (E t) := by
  classical
  have hProps:=degree_initial_sets_properties d
  let g (i : Fin n) : Fin (d i.val) → degreeInitialSet d i.val:=
    fun a=>⟨((degreeOffset d i.val+a.val+1 : ℕ) : ℚ),hProps.2.2.1 i.val a⟩
  have hBij (i : Fin n) : Function.Bijective (g i) := by
    constructor
    · intro a b hab
      have he : degreeOffset d i.val+a.val+1=degreeOffset d i.val+b.val+1:=
        Nat.cast_injective (congrArg Subtype.val hab)
      exact Fin.ext (by omega)
    · intro c
      obtain ⟨a,ha,hac⟩:=Finset.mem_image.mp c.property
      exact ⟨a,Subtype.ext hac⟩
  let e (i : Fin n) : Fin (d i.val) ≃ degreeInitialSet d i.val:=Equiv.ofBijective (g i) (hBij i)
  let E : Fin (∏ i : Fin n,d i.val) ≃ ((i : Fin n) → degreeInitialSet d i.val):=
    (finPiFinEquiv (n:=fun i : Fin n=>d i.val)).symm.trans (Equiv.piCongrRight e)
  refine ⟨E,?_,?_⟩
  · intro t i
    rfl
  · intro R _ f
    exact (Fintype.prod_equiv E (fun t=>f (E t)) f (fun _=>rfl)).symm
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution (d : ℕ → ℕ) (n : ℕ) :
    ∃ E : Fin (∏ i : Fin n,d i.val) ≃ ((i : Fin n) → degreeInitialSet d i.val),
      (∀ (t : Fin (∏ i : Fin n,d i.val)) (i : Fin n),
        ((E t i : degreeInitialSet d i.val) : ℚ)=
          ((degreeOffset d i.val+
            ((finPiFinEquiv (n:=fun k : Fin n=>d k.val)).symm t i).val+1 : ℕ) : ℚ)) ∧
      ∀ {R : Type} [CommMonoid R] (f : ((i : Fin n) → degreeInitialSet d i.val) → R),
        (∏ c : ((i : Fin n) → degreeInitialSet d i.val),f c)=
          ∏ t : Fin (∏ i : Fin n,d i.val),f (E t) := by
  exact degree_initial_tuple_product_proof d n
