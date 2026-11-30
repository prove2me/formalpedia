-- Prove2me | solution 1 for S0309.normalized_ratio_support_iff_no_negative_walk
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:41:43.804062+00:00
-- url     : https://prove2.me/submissions/7dfe6f53-118e-4045-9e8c-3199e2b5eda9

import Definitions.hex_22.hex_05.Def_B66S0309
open S0309
section
variable {V : Type} {E : V → V → Prop} (c : V → V → ℝ)

private theorem splitWalk {a b t : V} (p : Walk E a b) (ht : t ∈ vertices p)
    (hn : (vertices p).Nodup) : ∃ (pre : Walk E a t) (post : Walk E t b),
      cost c p = cost c pre + cost c post ∧ (vertices post).Nodup := by
  induction p with
  | nil a =>
    have e : t = a := by simpa [vertices] using ht
    subst t; exact ⟨.nil a,.nil a,by simp [cost],hn⟩
  | @cons a d b edge tail ih =>
    by_cases e : t=a
    · subst t; exact ⟨.nil a,.cons edge tail,by simp [cost],hn⟩
    · have ht' : t ∈ vertices tail := (List.mem_cons.mp ht).resolve_left e
      obtain ⟨u,v,he,hv⟩ := ih ht' (List.nodup_cons.mp hn).2
      exact ⟨.cons edge u,v,by simp only [cost]; rw [he]; abel,hv⟩

private theorem shorten (hc : NoNegative E c) {a b : V} (p : Walk E a b) :
    ∃ q : Walk E a b, (vertices q).Nodup ∧ cost c q ≤ cost c p := by
  classical
  induction p with
  | nil a => exact ⟨.nil a, by simp [vertices],le_rfl⟩
  | @cons a d b edge tail ih =>
    obtain ⟨q,hq,hle⟩ := ih
    by_cases h : a ∈ vertices q
    · obtain ⟨pre,post,hs,hpost⟩ := splitWalk c q h hq
      have cycle := hc a (.cons edge pre); simp only [cost] at cycle ⊢
      exact ⟨post,hpost,by linarith⟩
    · exact ⟨.cons edge q,List.nodup_cons.mpr ⟨h,hq⟩,add_le_add_right hle _⟩

private theorem along (x : V → ℝ) (h : ∀ a b, E a b → x b-x a ≤ c a b)
    {a b : V} (p : Walk E a b) : x b-x a ≤ cost c p := by
  induction p with
  | nil a => simp [cost]
  | @cons a d b edge tail ih => simp only [cost]; linarith [h a d edge]

private theorem potentials [Fintype V] (hc : NoNegative E c) :
    ∃ x : V → ℝ, ∀ a b, E a b → x b-x a ≤ c a b := by
  classical
  let L : ℝ := ∑ a : V, ∑ b : V, |c a b|
  have L0 : 0 ≤ L := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have cap (a b : V) : -L ≤ c a b := by
    have h1 : |c a b| ≤ ∑ j : V, |c a j| := Finset.single_le_sum (f:=fun j : V => |c a j|) (fun i _ => abs_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ j : V, |c a j|) ≤ L := Finset.single_le_sum (f:=fun v : V => ∑ j : V, |c v j|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)
    linarith [neg_abs_le (c a b)]
  have bound {a b : V} (p : Walk E a b) : -(vertices p).length * L ≤ cost c p := by
    induction p with
    | nil a => simpa [vertices,cost] using L0
    | @cons a d b e w ih => simp only [vertices,List.length_cons,Nat.cast_add,Nat.cast_one,cost]; linarith [cap a d]
  let S (a : V) : Set ℝ := {r | ∃ (b : V) (p : Walk E a b), cost c p = r}
  have nonempty (a : V) : (S a).Nonempty := ⟨0,a,.nil a,rfl⟩
  have bdd (a : V) : BddBelow (S a) := by
    refine ⟨-(Fintype.card V : ℝ)*L,?_⟩
    rintro _ ⟨b,p,rfl⟩; obtain ⟨q,nd,le⟩ := shorten c hc p
    have len : ((vertices q).length : ℝ) ≤ Fintype.card V := by exact_mod_cast nd.length_le_card
    exact (mul_le_mul_of_nonneg_right (neg_le_neg len) L0).trans ((bound q).trans le)
  refine ⟨fun a => -sInf (S a),?_⟩
  intro a b e
  have h : sInf (S a) - c a b ≤ sInf (S b) := by
    apply le_csInf (nonempty b); rintro _ ⟨z,p,rfl⟩
    have hz := csInf_le (bdd a) (show c a b + cost c p ∈ S a from ⟨z,.cons e p,rfl⟩)
    linarith
  linarith
end

theorem solution {V : Type} [Fintype V] (E : V → V → Prop) (c : V → V → ℝ)
    (P : V → Prop) (hne : ∃ a, P a) (pos : ∀ a b, E a b → 0 < c a b) :
    (∃ w : V → ℝ, (∀ a, 0 ≤ w a) ∧ (∀ a, 0 < w a ↔ P a) ∧ (∑ a, w a) = 1 ∧
      ∀ a b, E a b → w b ≤ c a b * w a) ↔
    S0309.PredecessorClosed E P ∧ S0309.NoNegative (S0309.internal E P) (fun a b => Real.log (c a.val b.val)) := by
  classical
  constructor
  · rintro ⟨w,hw,hs,_,he⟩
    constructor
    · intro a b e pb; apply (hs a).mp
      by_contra! hn; have az := le_antisymm hn (hw a); have := he a b e
      rw [az,mul_zero] at this; exact (not_lt_of_ge this) ((hs b).mpr pb)
    · intro v p
      have dh (a b : Subtype P) (e : internal E P a b) :
          Real.log (w b.val)-Real.log (w a.val) ≤ Real.log (c a.val b.val) := by
        have ha := (hs a.val).2 a.property; have hb := (hs b.val).2 b.property
        have h := Real.log_le_log hb (he a.val b.val e)
        rw [Real.log_mul (pos _ _ e).ne' ha.ne'] at h; linarith
      simpa using along (fun a b : Subtype P => Real.log (c a.val b.val)) (fun a => Real.log (w a.val)) dh p
  · rintro ⟨cl,hn⟩
    obtain ⟨x,hx⟩ := potentials (fun a b : Subtype P => Real.log (c a.val b.val)) hn
    let z (v : V) : ℝ := if hv : P v then Real.exp (x ⟨v,hv⟩) else 0
    have hz (v : V) : 0 ≤ z v := by by_cases h : P v <;> simp [z,h,Real.exp_nonneg]
    let total := ∑ i, z i
    obtain ⟨v,hv⟩ := hne
    have ht : 0 < total := (show 0 < z v by simp [z,hv,Real.exp_pos]).trans_le (Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ v))
    refine ⟨fun i => z i / total,fun i => div_nonneg (hz i) ht.le,?_,?_,?_⟩
    · intro i; by_cases h : P i <;> simp [z,h,div_pos_iff_of_pos_right ht,Real.exp_pos]
    · simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ ht.ne'
    · intro a b e; rw [← mul_div_assoc]; apply (div_le_div_iff_of_pos_right ht).2
      by_cases hb : P b
      · have ha := cl e hb
        have hd := hx ⟨a,ha⟩ ⟨b,hb⟩ e
        have he : x ⟨b,hb⟩ ≤ Real.log (c a b) + x ⟨a,ha⟩ := by linarith
        simpa [z,ha,hb,Real.exp_add,Real.exp_log (pos _ _ e)] using Real.exp_le_exp.mpr he
      · simpa [z,hb] using mul_nonneg (pos a b e).le (hz a)
