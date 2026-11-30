-- Prove2me | solution 1 for BddExp3SUM.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-28T21:18:18.616224+00:00
-- url     : https://prove2.me/submissions/e3980af7-966e-4685-971e-f74c49d639cb

import Mathlib
import Definitions.hex_6f.hex_12.Def_BddExp3SUM_Hash

namespace Sol_BX_lemma_4
open BddExp3SUM

/-- Counting ratio as a card of a subtype. -/
lemma uniformProb_eq_natCard {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    uniformProb E = (Nat.card {x // E x} : ℝ) / Nat.card Ω := by
  classical
  unfold uniformProb
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- Fibres of a homomorphism are uniform over its range. -/
lemma prob_hom {G T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup T] (f : G →+ T) (a : T) :
    uniformProb (fun u => f u = a) = if a ∈ f.range then 1 / (Nat.card f.range : ℝ) else 0 := by
  classical
  split_ifs with ha
  · obtain ⟨u0, rfl⟩ := ha
    rw [uniformProb_eq_natCard]
    have e : {x // f x = f u0} ≃ f.ker :=
      { toFun := fun x => ⟨x.1 - u0, by simp [AddMonoidHom.mem_ker, x.2]⟩
        invFun := fun y => ⟨y.1 + u0, by
          have := y.2; rw [AddMonoidHom.mem_ker] at this; simp [this]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
    rw [Nat.card_congr e, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    have h1 : (0 : ℝ) < Nat.card f.ker := by exact_mod_cast Nat.card_pos
    have h2 : (0 : ℝ) < Nat.card f.range := by exact_mod_cast Nat.card_pos
    push_cast
    field_simp
  · unfold uniformProb
    rw [Finset.card_eq_zero.mpr]
    · simp
    · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hx; exact ha ⟨x, hx⟩

/-- Independence of coordinates. -/
lemma prob_pi {Ω : Type*} [Fintype Ω] (n : ℕ) (E : Fin n → Ω → Prop) :
    uniformProb (fun u : Fin n → Ω => ∀ j, E j (u j)) = ∏ j, uniformProb (E j) := by
  classical
  unfold uniformProb
  have : (Finset.univ.filter fun u : Fin n → Ω => ∀ j, E j (u j)) =
      Fintype.piFinset (fun j => Finset.univ.filter (E j)) := by
    ext u; simp [Fintype.mem_piFinset]
  rw [Finset.prod_div_distrib]
  congr 1
  · norm_cast
    rw [← Fintype.card_piFinset]
    congr 1
    ext u; simp [Fintype.mem_piFinset]
  · rw [Fintype.card_pi]; push_cast; rfl

variable {M r : ℕ}

lemma rowHom_apply (u v : Grp M r) : rowHom u v = ∑ j, u j * v j := rfl

/-- `u ↦ ⟨u, v⟩` as a homomorphism. -/
def phi (v : Grp M r) : Grp M r →+ ZMod M :=
  AddMonoidHom.mk' (fun u => rowHom u v) (by
    intro a b; simp [rowHom_apply, add_mul, Finset.sum_add_distrib])

lemma phi_apply (u v : Grp M r) : phi v u = rowHom u v := rfl

lemma card_range [NeZero M] (v : Grp M r) : Nat.card (phi v).range = addOrderOf v := by
  rw [← IsAddCyclic.exponent_eq_card]
  apply Nat.dvd_antisymm
  · apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    rintro ⟨a, u, rfl⟩
    ext
    simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero, phi_apply]
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    funext j
    have hm : v j ∈ (phi v).range := ⟨Pi.single j 1, by
      simp [phi_apply, rowHom_apply, Pi.single_apply]⟩
    have := AddMonoid.exponent_nsmul_eq_zero (⟨v j, hm⟩ : (phi v).range)
    have := congrArg Subtype.val this
    simpa using this

lemma part1 [NeZero M] (v : Grp M r) : ∃ A : AddSubgroup (ZMod M), Nat.card A = addOrderOf v ∧
      ∀ a : ZMod M,
        (a ∈ A → uniformProb (fun u : Grp M r => rowHom u v = a) = 1 / (addOrderOf v : ℝ)) ∧
        (a ∉ A → uniformProb (fun u : Grp M r => rowHom u v = a) = 0) := by
  refine ⟨(phi v).range, card_range v, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have := prob_hom (phi v) a
    simp only [phi_apply, if_pos ha, card_range] at this
    exact this
  · have := prob_hom (phi v) a
    simp only [phi_apply, if_neg ha] at this
    exact this

lemma prob_zero [NeZero M] (v : Grp M r) :
    uniformProb (fun u : Grp M r => rowHom u v = 0) = 1 / (addOrderOf v : ℝ) := by
  obtain ⟨A, -, h⟩ := part1 v
  exact (h 0).1 A.zero_mem

lemma reduce_eq_zero_iff [NeZero M] {p : ℕ} (hp0 : 0 < p) (hp : p ∣ M) (x : ZMod M) :
    reduceHom hp x = 0 ↔ p • x = 0 := by
  have hx : p • x = ((p * x.val : ℕ) : ZMod M) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    simp [nsmul_eq_mul]
  have hr : reduceHom hp x = ((x.val : ℕ) : ZMod (M / p)) := by
    show (x.cast : ZMod (M / p)) = _
    exact ZMod.cast_eq_val x
  rw [hx, hr, CharP.cast_eq_zero_iff (ZMod (M / p)) (M / p),
    CharP.cast_eq_zero_iff (ZMod M) M]
  obtain ⟨c, hc⟩ := hp
  subst hc
  rw [Nat.mul_div_cancel_left c hp0]
  exact (Nat.mul_dvd_mul_iff_left hp0).symm

lemma prob_reduce [NeZero M] {p : ℕ} (hp0 : 0 < p) (hp : p ∣ M) (v : Grp M r) :
    uniformProb (fun u : Grp M r => reduceHom hp (rowHom u v) = 0) =
      1 / (addOrderOf (p • v) : ℝ) := by
  have : (fun u : Grp M r => reduceHom hp (rowHom u v) = 0) =
      fun u => rowHom u (p • v) = 0 := by
    funext u; rw [reduce_eq_zero_iff hp0 hp, map_nsmul]
  rw [this, prob_zero]

lemma KHash_eq_zero_iff {k q e : ℕ} (u : Fin (k + q) → Grp M r) (v : Grp M r) :
    KHash e u v = 0 ↔ v ∈ H M r e ∧ ∀ j, rowHom (u j) v = 0 := by
  change ((v : Grp M r ⧸ H M r e), fun j => rowHom (u j) v) = 0 ↔ _
  rw [Prod.ext_iff, funext_iff]
  simp [QuotientAddGroup.eq_zero_iff]

lemma piHash_eq_zero_iff {k q e p : ℕ} (hp : p ∣ M) (u : Fin (k + q) → Grp M r) (v : Grp M r) :
    piHash hp e u v = 0 ↔ v ∈ H M r e ∧ ∀ j : Fin (k + q),
      (Fin.addCases (fun _ => fun w : Grp M r => rowHom w v = 0)
        (fun _ => fun w : Grp M r => reduceHom hp (rowHom w v) = 0) j : Grp M r → Prop) (u j) := by
  change ((v : Grp M r ⧸ H M r e), (fun j => rowHom (u (Fin.castAdd q j)) v),
      fun j => (reduceHom hp).comp (rowHom (u (Fin.natAdd k j))) v) = 0 ↔ _
  rw [Fin.forall_fin_add]
  simp only [Prod.ext_iff, funext_iff, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    QuotientAddGroup.eq_zero_iff, Fin.addCases_left, Fin.addCases_right, AddMonoidHom.coe_comp,
    Function.comp_apply]

lemma prob_false {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (h : ∀ x, ¬ E x) : uniformProb E = 0 := by
  classical
  unfold uniformProb
  rw [Finset.card_eq_zero.mpr]
  · simp
  · ext x; simp [h x]

end Sol_BX_lemma_4

open BddExp3SUM Sol_BX_lemma_4 in
theorem solution {M r k q e p : ℕ} [NeZero M] (he : e ∈ Dvs M) (hp : p.Prime) (hpe : p ∣ e)
    (hpM : p ∣ M) :
    (∀ v : Grp M r, ∃ A : AddSubgroup (ZMod M), Nat.card A = addOrderOf v ∧
      ∀ a : ZMod M,
        (a ∈ A → uniformProb (fun u : Grp M r => rowHom u v = a) = 1 / (addOrderOf v : ℝ)) ∧
        (a ∉ A → uniformProb (fun u : Grp M r => rowHom u v = a) = 0)) ∧
    (∀ v ∈ H M r e, v ≠ 0 →
      uniformProb (fun u : Fin (k + q) → Grp M r => KHash e u v = 0) =
        ((addOrderOf v : ℝ) ^ (k + q))⁻¹ ∧
      uniformProb (fun u : Fin (k + q) → Grp M r => piHash hpM e u v = 0) =
        (Nat.gcd (addOrderOf v) p : ℝ) ^ q * ((addOrderOf v : ℝ) ^ (k + q))⁻¹ ∧
      (Nat.gcd (addOrderOf v) p : ℝ) ^ q * ((addOrderOf v : ℝ) ^ (k + q))⁻¹ ≤
        (p : ℝ) ^ q * ((addOrderOf v : ℝ) ^ (k + q))⁻¹) ∧
    ∀ v : Grp M r, v ∉ H M r e →
      uniformProb (fun u : Fin (k + q) → Grp M r => KHash e u v = 0) = 0 ∧
      uniformProb (fun u : Fin (k + q) → Grp M r => piHash hpM e u v = 0) = 0 := by
  have hp0 : 0 < p := hp.pos
  refine ⟨part1, fun v hv _ => ?_, fun v hv => ?_⟩
  · have hd : 0 < addOrderOf v := addOrderOf_pos v
    have hdR : (0 : ℝ) < addOrderOf v := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_⟩
    · have : (fun u : Fin (k + q) → Grp M r => KHash e u v = 0) =
          fun u => ∀ j, (fun _ : Fin (k + q) => fun w : Grp M r => rowHom w v = 0) j (u j) := by
        funext u; simp [KHash_eq_zero_iff, hv]
      rw [this, prob_pi (k + q) (fun _ w => rowHom w v = 0)]
      simp only [prob_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [one_div, inv_pow]
    · have : (fun u : Fin (k + q) → Grp M r => piHash hpM e u v = 0) =
          fun u => ∀ j : Fin (k + q),
            (Fin.addCases (fun _ => fun w : Grp M r => rowHom w v = 0)
              (fun _ => fun w : Grp M r => reduceHom hpM (rowHom w v) = 0) j :
                Grp M r → Prop) (u j) := by
        funext u; simp only [piHash_eq_zero_iff, hv, true_and]
      rw [this, prob_pi, Fin.prod_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, prob_zero, prob_reduce hp0 hpM,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [addOrderOf_nsmul' v hp0.ne', Nat.cast_div (Nat.gcd_dvd_left _ _)
        (by exact_mod_cast (Nat.gcd_pos_of_pos_right _ hp0).ne')]
      have hg : (0 : ℝ) < (Nat.gcd (addOrderOf v) p : ℝ) := by
        exact_mod_cast Nat.gcd_pos_of_pos_right _ hp0
      field_simp
      simp only [div_pow, one_pow, pow_add]
      field_simp
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.gcd_le_right _ hp0
  · refine ⟨prob_false _ fun u h => hv ((KHash_eq_zero_iff u v).1 h).1,
      prob_false _ fun u h => hv ((piHash_eq_zero_iff hpM u v).1 h).1⟩
