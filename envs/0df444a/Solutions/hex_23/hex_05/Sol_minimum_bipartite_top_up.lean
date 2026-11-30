-- Prove2me | solution 1 for minimum_bipartite_top_up
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:37:57.866338+00:00
-- url     : https://prove2.me/submissions/1ddc11d4-40b5-4907-b273-fca6a5fd7625

import Definitions.hex_19.hex_58.Def_B66S0203
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open BipartiteTopUp
private theorem weighted {h n a b : ℕ} (G : Fin h → Finset (Fin n))
    (hall : ∀ A : Finset (Fin h), A.card*b≤(neighbors G A).card*a)
    (w : Fin h → ℝ) (y : Fin n → ℝ) (hy : ∀ j,0≤y j) (edge : ∀ i, ∀ j∈G i,w i≤y j) :
    (b:ℝ)*(∑ i,w i) ≤ (a:ℝ)*(∑ j,y j) := by
  classical
  let T := fun u : Fin h × Fin b => (G u.1) ×ˢ (Finset.univ : Finset (Fin a))
  have H (U : Finset (Fin h × Fin b)) : U.card≤(U.biUnion T).card := by
    let A := U.image Prod.fst
    have sub : U ⊆ A ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro u hu; exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,Finset.mem_univ _⟩
    have repl : (neighbors G A) ×ˢ (Finset.univ : Finset (Fin a)) ⊆ U.biUnion T := by
      intro z hz; obtain ⟨i,hi,hz'⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp hz).1
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_product.mpr ⟨hz',Finset.mem_univ _⟩⟩
    exact (Finset.card_le_card sub).trans (by simpa using (hall A).trans (by simpa using Finset.card_le_card repl))
  obtain ⟨f,inj,valid⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).1 H
  have h1 : (∑ u : Fin h × Fin b,w u.1) ≤ ∑ v : Fin n × Fin a,y v.1 := calc
    _ ≤ ∑ u : Fin h × Fin b, y (f u).1 := Finset.sum_le_sum fun u _ => edge _ _ (Finset.mem_product.mp (valid u)).1
    _ = ∑ v ∈ Finset.univ.image f,y v.1 := by rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hy j.1)
  simpa [Fintype.sum_prod_type,Finset.mul_sum] using h1
private theorem indSum {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) (v : ℝ) :
    (∑ i : α, if i∈A then v else 0)=A.card*v := by rw [←Finset.sum_filter]; simp

theorem solution (h n : ℕ) (hh : 2≤h) (G : Fin h → Finset (Fin n))
    (matching : ∃ f : Fin h → Fin n, Function.Injective f ∧ ∀ i, f i∈G i) (e d : ℝ) (hd : 0≤d) (he : d≤e) :
    ∃ κ : ℝ, IsLeast {u : ℝ | ∃ A : Finset (Fin h), A.Nonempty ∧ u=BipartiteTopUp.expansion G A} κ ∧
      1≤κ ∧ IsLeast {v : ℝ | BipartiteTopUp.feasible G e d v} ((h:ℝ)*e+(1-1/κ)*d) := by
  classical
  let sets := Finset.univ.filter (fun A : Finset (Fin h) => A.Nonempty)
  have active : sets.Nonempty := by
    let i : Fin h := ⟨0,by omega⟩; exact ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _⟩⟩
  obtain ⟨A,hA,opt⟩ := Finset.exists_min_image sets (expansion G) active
  have ha := (Finset.mem_filter.mp hA).2
  let B := neighbors G A; let a := A.card; let b := B.card; let κ := expansion G A
  have ap : 0<a := Finset.card_pos.mpr ha
  have ab : a≤b := (Finset.all_card_le_biUnion_card_iff_existsInjective' G).2 matching A
  have ra : (0:ℝ)<a := by exact_mod_cast ap
  have rb : (0:ℝ)<b := by exact_mod_cast (ap.trans_le ab)
  have ratio : κ=(b:ℝ)/a := rfl
  have ge : 1≤κ := (one_le_div ra).mpr (by exact_mod_cast ab)
  have kp : 0<κ := lt_of_lt_of_le zero_lt_one ge
  have arg (S : Finset (Fin h)) (hs : S.Nonempty) := opt S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
  have hall (S : Finset (Fin h)) : S.card*b≤(neighbors G S).card*a := by
    rcases S.eq_empty_or_nonempty with eq|hs
    · simp [eq]
    · have ps : (0:ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr hs
      have h := (div_le_div_iff₀ ra ps).mp (arg S hs)
      exact_mod_cast (show (S.card:ℝ)*b≤(neighbors G S).card*a by linarith)
  refine ⟨κ,⟨⟨A,ha,rfl⟩,?_⟩,ge,⟨?_,?_⟩⟩
  · rintro _ ⟨S,hs,rfl⟩; exact arg S hs
  · let δ := d/(b:ℝ)
    have dp : 0≤δ := div_nonneg hd rb.le
    have rb1 : (1:ℝ)≤b := by exact_mod_cast (ap.trans_le ab)
    have de : δ≤e := (div_le_self hd rb1).trans he
    let x := fun i => e-(if i∈A then δ else 0)
    let y := fun j => if j∈B then δ else 0
    have sb : (b:ℝ)*δ=d := by dsimp [δ]; field_simp
    have costx : (∑ i,x i)=(h:ℝ)*e-(a:ℝ)*δ := by simp [x,Finset.sum_sub_distrib,indSum,a]
    have costy : (∑ j,y j)=d := by rw [show (∑ j,y j)=(b:ℝ)*δ from indSum B δ,sb]
    have ad : (a:ℝ)*δ=d/κ := by rw [ratio]; dsimp [δ]; field_simp
    have le : (a:ℝ)*δ≤d := by rw [ad]; exact div_le_self hd ge
    have h2 : (2:ℝ)≤h := by exact_mod_cast hh
    refine ⟨x,y,fun i => ?_,fun j => ?_,?_,?_,costy.ge,?_⟩
    · dsimp [x]; split <;> linarith
    · dsimp [y]; split <;> linarith
    · intro i j edge; by_cases hi : i∈A
      · have hj : j∈B := Finset.mem_biUnion.mpr ⟨i,hi,edge⟩; simp [x,y,hi,hj]
      · dsimp [x,y]; rw [if_neg hi]; split <;> linarith
    · rw [costx]; nlinarith [mul_le_mul_of_nonneg_right h2 (hd.trans he)]
    · rw [costx,costy,ad]; ring
  · rintro T ⟨x,y,hx,hy,edge,xd,yd,rfl⟩
    have H := weighted G hall (fun i => e-x i) y hy (fun i j hj => by have := edge i j hj; linarith)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have L : (h:ℝ)*e-(∑ i,x i) ≤ (∑ j,y j)/κ := by
      apply (le_div_iff₀ kp).mpr; rw [ratio,←mul_div_assoc]; exact (div_le_iff₀ ra).mpr (by linarith)
    have c : 0≤1-1/κ := sub_nonneg.mpr ((div_le_one kp).mpr ge)
    have u := mul_le_mul_of_nonneg_left yd c
    simp only [div_eq_mul_inv,one_mul] at L u ⊢; nlinarith
