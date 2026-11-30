-- Prove2me | solution 1 for MaoLowDegree.Counterexample.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:56:38.987293+00:00
-- url     : https://prove2.me/submissions/35c1bc70-bf23-46fd-bc45-9a9edaf5cb49

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec

open Classical Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem UNI_prob_eq_sum' {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) :
    prob p E = ∑ x, if E x then (p x).toReal else 0 := by
  unfold prob probE
  rw [ENNReal.toReal_sum]
  · congr 1; funext x; split_ifs <;> simp
  · intro x _; split_ifs
    · exact PMF.apply_ne_top p x
    · simp

theorem UNI_bind_toReal {α β : Type} [Fintype α] (p : PMF α) (f : α → PMF β) (y : β) :
    ((p.bind f) y).toReal = ∑ a, (p a).toReal * (f a y).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp [ENNReal.toReal_mul]
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top _ _)

theorem UNI_prob_bind {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β)
    (E : β → Prop) : prob (p.bind f) E = ∑ a, (p a).toReal * prob (f a) E := by
  rw [UNI_prob_eq_sum']
  simp_rw [UNI_prob_eq_sum', UNI_bind_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; funext y; split_ifs <;> simp

theorem UNI_prob_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (g : α → β)
    (E : β → Prop) : prob (p.map g) E = prob p (fun a => E (g a)) := by
  rw [← PMF.bind_pure_comp, UNI_prob_bind, UNI_prob_eq_sum']
  congr 1; funext a
  rw [UNI_prob_eq_sum', Finset.sum_eq_single (g a)]
  · simp only [Function.comp, PMF.pure_apply, if_true]
    split_ifs <;> simp
  · intro y _ hy; simp [Function.comp, PMF.pure_apply, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem UNI_prob_uniform {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    prob (PMF.uniformOfFintype α) E =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [UNI_prob_eq_sum']
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem UNI_altForm_symm {K : ℕ} (c : FormBits K) (u w : Vec K) :
    alternatingForm c u w = alternatingForm c w u := by
  unfold alternatingForm
  congr 1; funext e; ring

theorem UNI_sum_pairs {K : ℕ} (G : Fin K × Fin K → F₂) :
    ∑ p, G p = ∑ f : Edge K, (G f.val + G f.val.swap) + ∑ i, G (i, i) := by
  have h1 : ∑ p, G p = ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.1 < p.2), G p +
      ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => ¬ p.1 < p.2), G p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => ¬ p.1 < p.2), G p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.2 < p.1), G p +
      ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2), G p := by
    rw [← Finset.sum_union]
    · apply Finset.sum_congr
      · ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h; rcases lt_or_eq_of_le (not_lt.mp h) with h | h
          · left; exact h
          · right; exact h.symm
        · rintro (h | h)
          · exact not_lt.mpr h.le
          · exact not_lt.mpr h.ge
      · intros; rfl
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h2] at h1; exact lt_irrefl _ h1
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.2 < p.1), G p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.1 < p.2), G p.swap := by
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro p hp; simpa using hp
    · intro p hp; simpa using hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  have h4 : ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2), G p = ∑ i, G (i, i) := by
    apply Finset.sum_nbij' (fun p => p.1) (fun i => (i, i))
    · intro p _; simp
    · intro i _; simp
    · intro p hp; simp only [Finset.mem_filter] at hp; ext <;> simp [hp.2]
    · intro i _; rfl
    · intro p hp; simp only [Finset.mem_filter] at hp
      show G p = G (p.1, p.1); conv_lhs => rw [show p = (p.1, p.1) by ext <;> simp [hp.2]]
  rw [h1, h2, h3, h4, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.filter (fun p : Fin K × Fin K => p.1 < p.2))
    (p := fun p : Fin K × Fin K => p.1 < p.2) (by intro x; simp)]

def UNI_cf {K : ℕ} (α β : (Fin K → F₂) →ₗ[F₂] F₂) : FormBits K := fun f =>
  α (Pi.single f.val.1 1) * β (Pi.single f.val.2 1) + β (Pi.single f.val.1 1) * α (Pi.single f.val.2 1)

theorem UNI_two_eq_zero (x : F₂) : x + x = 0 := by
  fin_cases x <;> decide

theorem UNI_cf_spec {K : ℕ} (α β : (Fin K → F₂) →ₗ[F₂] F₂) (u w : Vec K) :
    alternatingForm (UNI_cf α β) u w = α u * β w + β u * α w := by
  have hα : ∀ x : Vec K, α x = ∑ i, x i * α (Pi.single i 1) := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ]; congr 1; funext i; rw [smul_eq_mul]; congr 2
    funext j; simp [Pi.single_apply, eq_comm]
  have hβ : ∀ x : Vec K, β x = ∑ i, x i * β (Pi.single i 1) := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ]; congr 1; funext i; rw [smul_eq_mul]; congr 2
    funext j; simp [Pi.single_apply, eq_comm]
  set A : Fin K → F₂ := fun i => α (Pi.single i 1)
  set Bv : Fin K → F₂ := fun i => β (Pi.single i 1)
  have hR : α u * β w + β u * α w =
      ∑ p : Fin K × Fin K, u p.1 * w p.2 * (A p.1 * Bv p.2 + Bv p.1 * A p.2) := by
    rw [hα u, hβ w, hβ u, hα w, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      Fintype.sum_prod_type]
    congr 1; funext i; rw [← Finset.sum_add_distrib]; congr 1; funext j; simp only [A, Bv]; ring
  rw [hR, UNI_sum_pairs]
  have hdiag : ∑ i, u (i, i).1 * w (i, i).2 * (A (i, i).1 * Bv (i, i).2 + Bv (i, i).1 * A (i, i).2) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    simp only
    rw [mul_comm (Bv i) (A i), UNI_two_eq_zero, mul_zero]
  rw [hdiag, add_zero]
  unfold alternatingForm UNI_cf
  congr 1; funext f
  simp only [Prod.fst_swap, Prod.snd_swap, A, Bv]
  ring


theorem UNI_fiber_prob {V W : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
    [Fintype V] [Fintype W] [Nonempty V] (L : V →ₗ[F₂] W) (hL : Function.Surjective L) (t : W) :
    prob (PMF.uniformOfFintype V) (fun c => L c = t) = 1 / (Fintype.card W : ℝ) := by
  rw [UNI_prob_uniform]
  have hfib : ∀ t' : W, (Finset.univ.filter (fun c => L c = t')).card =
      (Finset.univ.filter (fun c => L c = 0)).card := by
    intro t'
    obtain ⟨c0, hc0⟩ := hL t'
    apply Finset.card_bij' (fun c _ => c - c0) (fun c _ => c + c0)
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [map_sub, hc, hc0, sub_self]
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [map_add, hc, hc0, zero_add]
    · intro c _; simp
    · intro c _; simp
  have hcard : Fintype.card V = Fintype.card W * (Finset.univ.filter (fun c => L c = 0)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib]; rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hk : 0 < (Finset.univ.filter (fun c => L c = 0)).card :=
    Finset.card_pos.mpr ⟨0, by simp⟩
  rw [hfib t, hcard]
  have hW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

theorem UNI_ite_mul (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then 1 else 0 : F₂) * (if B then 1 else 0)) = if A ∧ B then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem UNI_dec_iff (x : F₂) (b : Bool) : decide (x = 1) = b ↔ x = if b then 1 else 0 := by
  have h01 : (0 : F₂) ≠ 1 := by decide
  fin_cases x <;> cases b <;> simp <;>
    first | exact iff_of_true h01 rfl | exact iff_of_false (fun h => h rfl) h01.symm

theorem UNI_orderedEdge_val' {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (orderedEdge i j h).val = if i < j then (i, j) else (j, i) := by
  unfold orderedEdge; split_ifs <;> rfl

theorem UNI_vecGraph_oe {n K : ℕ} (v : Fin n → Vec K) (c : FormBits K) (i j : Fin n) (h : i ≠ j) :
    vecGraph v c (orderedEdge i j h) = decide (alternatingForm c (v i) (v j) = 1) := by
  unfold vecGraph
  rw [UNI_orderedEdge_val' i j h]
  split_ifs
  · rfl
  · simp only; rw [UNI_altForm_symm]

def UNI_L {ι : Type} {n K : ℕ} (v : Fin n → Vec K) (a b : ι → Fin n) : FormBits K →ₗ[F₂] (ι → F₂) where
  toFun c := fun e => alternatingForm c (v (a e)) (v (b e))
  map_add' c c' := by
    funext e; simp only [Pi.add_apply]; unfold alternatingForm
    rw [← Finset.sum_add_distrib]; congr 1; funext f; simp only [Pi.add_apply]; ring
  map_smul' x c := by
    funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; unfold alternatingForm
    rw [Finset.mul_sum]; congr 1; funext f; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem UNI_surj_of_delta {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F₂ V]
    (L : V →ₗ[F₂] (ι → F₂)) (h : ∀ e', ∃ c, L c = fun e => if e' = e then 1 else 0) :
    Function.Surjective L := by
  intro t
  choose c hc using h
  refine ⟨∑ e', t e' • c e', ?_⟩
  rw [map_sum]; simp_rw [map_smul, hc]
  exact (pi_eq_sum_univ t).symm

theorem UNI_vecLaw_uniform {n K : ℕ} (v : Fin n → Vec K) (D : ℕ)
    (hv : WiseIndependent v (2 * D)) : MarginalUniform (vecLaw v) D := by
  intro S hS z
  have key : ∀ π : Equiv.Perm (Fin n),
      prob (PMF.uniformOfFintype (FormBits K))
        (fun c => ∀ e : S, relabel π (vecGraph v c) e.val = z e) = (2 : ℝ) ^ (-(S.card : ℤ)) := by
    intro π
    let a : S → Fin n := fun e => π.symm e.val.val.1
    let b : S → Fin n := fun e => π.symm e.val.val.2
    have hab : ∀ e, a e ≠ b e := fun e h => (ne_of_lt e.val.property) (π.symm.injective h)
    let t : S → F₂ := fun e => if z e then 1 else 0
    have hiff : ∀ c, (∀ e : S, relabel π (vecGraph v c) e.val = z e) ↔ UNI_L v a b c = t := by
      intro c
      constructor
      · intro h; funext e; have := h e
        simp only [relabel] at this
        rw [UNI_vecGraph_oe, UNI_dec_iff] at this
        exact this
      · intro h e; have := congrFun h e
        simp only [relabel]; rw [UNI_vecGraph_oe, UNI_dec_iff]; exact this
    have hcongr : (fun c => ∀ e : S, relabel π (vecGraph v c) e.val = z e) =
        (fun c => UNI_L v a b c = t) := by funext c; exact propext (hiff c)
    rw [hcongr]
    let U : Finset (Fin n) := S.image (fun e => π.symm e.val.1) ∪ S.image (fun e => π.symm e.val.2)
    have hU : U.card ≤ 2 * D := by
      calc U.card ≤ (S.image (fun e => π.symm e.val.1)).card + (S.image (fun e => π.symm e.val.2)).card :=
            Finset.card_union_le _ _
        _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 * D := by omega
    have hli := hv U hU
    let Vm : (U → F₂) →ₗ[F₂] (Fin K → F₂) := Fintype.linearCombination F₂ (fun i : U => v i.val)
    have hinj : Function.Injective Vm := hli.fintypeLinearCombination_injective
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Vm (LinearMap.ker_eq_bot.mpr hinj)
    let α : U → ((Fin K → F₂) →ₗ[F₂] F₂) := fun x => (LinearMap.proj x) ∘ₗ g
    have hα : ∀ x y : U, α x (v y.val) = if x = y then 1 else 0 := by
      intro x y
      have hvy : v y.val = Vm (Pi.single y 1) := by
        simp only [Vm, Fintype.linearCombination_apply]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [Pi.single_apply, hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [α, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [hvy, ← LinearMap.comp_apply g Vm, hg, LinearMap.id_apply, Pi.single_apply]
    have haU : ∀ e : S, a e ∈ U := fun e =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property)
    have hbU : ∀ e : S, b e ∈ U := fun e =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property)
    have hsurj : Function.Surjective (UNI_L v a b) := by
      apply UNI_surj_of_delta
      intro e'
      refine ⟨UNI_cf (α ⟨a e', haU e'⟩) (α ⟨b e', hbU e'⟩), ?_⟩
      funext e
      show alternatingForm _ (v (a e)) (v (b e)) = _
      rw [UNI_cf_spec]
      have h1 := hα ⟨a e', haU e'⟩ ⟨a e, haU e⟩
      have h2 := hα ⟨b e', hbU e'⟩ ⟨b e, hbU e⟩
      have h3 := hα ⟨b e', hbU e'⟩ ⟨a e, haU e⟩
      have h4 := hα ⟨a e', haU e'⟩ ⟨b e, hbU e⟩
      simp only at h1 h2 h3 h4
      rw [h1, h2, h3, h4, UNI_ite_mul, UNI_ite_mul]
      by_cases hee : e' = e
      · subst hee
        have : ¬ (⟨b e', hbU e'⟩ : U) = ⟨a e', haU e'⟩ := fun h => hab e' (congrArg Subtype.val h).symm
        rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => this h.1), if_pos rfl, add_zero]
      · rw [if_neg hee]
        have hA : ¬ ((⟨a e', haU e'⟩ : U) = ⟨a e, haU e⟩ ∧ (⟨b e', hbU e'⟩ : U) = ⟨b e, hbU e⟩) := by
          rintro ⟨h1, h2⟩
          apply hee
          have e1 : e'.val.val.1 = e.val.val.1 := π.symm.injective (congrArg Subtype.val h1)
          have e2 : e'.val.val.2 = e.val.val.2 := π.symm.injective (congrArg Subtype.val h2)
          exact Subtype.ext (Subtype.ext (Prod.ext e1 e2))
        have hB : ¬ ((⟨b e', hbU e'⟩ : U) = ⟨a e, haU e⟩ ∧ (⟨a e', haU e'⟩ : U) = ⟨b e, hbU e⟩) := by
          rintro ⟨h1, h2⟩
          have e1 : e'.val.val.2 = e.val.val.1 := π.symm.injective (congrArg Subtype.val h1)
          have e2 : e'.val.val.1 = e.val.val.2 := π.symm.injective (congrArg Subtype.val h2)
          have l1 := e.val.property
          have l2 := e'.val.property
          rw [← e1, ← e2] at l1
          exact lt_asymm l1 l2
        rw [if_neg hA, if_neg hB, add_zero]
    rw [UNI_fiber_prob _ hsurj t]
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]; push_cast
    rw [zpow_neg, zpow_natCast, one_div]
  unfold vecLaw
  rw [UNI_prob_bind]
  simp_rw [UNI_prob_map, UNI_prob_eq_sum' (PMF.uniformOfFintype (Equiv.Perm (Fin n))), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun π _ => ?_)).trans (b := ∑ π : Equiv.Perm (Fin n),
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal * (2 : ℝ) ^ (-(S.card : ℤ))) ?_
  · rw [← key π, UNI_prob_eq_sum', Finset.mul_sum]
    congr 1; funext c; split_ifs <;> ring
  rw [← Finset.sum_mul]
  have hsum : ∑ π : Equiv.Perm (Fin n), ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal = 1 := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
    field_simp
  rw [hsum, one_mul]


theorem UNI_cf_true {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (hQ : ∀ b, Q b) :
    (Finset.univ.filter Q).card = Fintype.card α := by
  rw [Finset.filter_true_of_mem (fun b _ => hQ b)]; rfl

theorem UNI_cf_false {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (hQ : ∀ b, ¬ Q b) :
    (Finset.univ.filter Q).card = 0 := by
  rw [Finset.filter_false_of_mem (fun b _ => hQ b)]; rfl

theorem UNI_cf_one {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (b0 : α)
    (hQ : ∀ b, Q b ↔ b = b0) : (Finset.univ.filter Q).card = 1 := by
  rw [Finset.card_eq_one]; exact ⟨b0, by ext b; simp [hQ]⟩

theorem UNI_prob_const {α : Type} [Fintype α] (p : PMF α) (Q : Prop) [Decidable Q] :
    prob p (fun _ => Q) = if Q then 1 else 0 := by
  rw [UNI_prob_eq_sum']
  have h1 : ∑ x, (p x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (s := Finset.univ) (f := fun x => p x) (fun x _ => PMF.apply_ne_top p x)]
    have := p.tsum_coe
    rw [tsum_fintype] at this
    rw [this, ENNReal.toReal_one]
  by_cases hQ : Q
  · simp only [hQ, if_true]; exact h1
  · simp [hQ]

theorem UNI_prob_bool_pt (b0 : Bool) (Q : Prop) [Decidable Q] :
    prob (PMF.uniformOfFintype Bool) (fun bit => bit = b0 ∧ Q) = if Q then 1 / 2 else 0 := by
  rw [UNI_prob_eq_sum', Fintype.sum_bool]
  by_cases hQ : Q <;> cases b0 <;> simp [hQ, PMF.uniformOfFintype_apply]

theorem UNI_marg_mono {n : ℕ} (P : GraphLaw n) {D D' : ℕ} (h : D' ≤ D) (hP : MarginalUniform P D) :
    MarginalUniform P D' := fun S hS z => hP S (hS.trans h) z

theorem UNI_bern_toReal (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    ((PMF.bernoulli p hp) b).toReal = if b then (p : ℝ) else 1 - p := by
  rw [PMF.bernoulli_apply]
  cases b
  · simp only [cond_false, Bool.false_eq_true, if_false]
    rw [ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
  · simp

theorem UNI_resample_marg {n : ℕ} (ε : Rate) (e : Edge n) (P : GraphLaw n) (D : ℕ)
    (hP : MarginalUniform P D) : MarginalUniform (resampleEdge ε e P) D := by
  intro S hS z
  have hb : ∀ b, ((PMF.bernoulli (⟨ε.val, ε.property.1⟩ : ℝ≥0) ε.property.2) b).toReal =
      if b then ε.val else 1 - ε.val := fun b => UNI_bern_toReal _ _ b
  unfold resampleEdge
  rw [UNI_prob_bind]
  simp_rw [UNI_prob_bind, UNI_prob_map, hb]
  by_cases he : e ∈ S
  · -- the coordinate e is in S
    let S' : Finset (Edge n) := S.erase e
    let z' : S' → Bool := fun f => z ⟨f.val, Finset.mem_of_mem_erase f.property⟩
    have hS' : S'.card ≤ D := (Finset.card_erase_le).trans hS
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one he
    have hfalse : ∀ x : Graph n, prob (PMF.uniformOfFintype Bool)
        (fun bit => ∀ f : S, (if false = true then Function.update x e bit else x) f.val = z f) =
        if (∀ f : S, x f.val = z f) then 1 else 0 := by
      intro x
      simp only [Bool.false_eq_true, if_false]
      exact UNI_prob_const _ _
    have htrue : ∀ x : Graph n, prob (PMF.uniformOfFintype Bool)
        (fun bit => ∀ f : S, (if true = true then Function.update x e bit else x) f.val = z f) =
        if (∀ f : S', x f.val = z' f) then 1 / 2 else 0 := by
      intro x
      simp only [if_true]
      have hiff : ∀ bit : Bool, (∀ f : S, Function.update x e bit f.val = z f) ↔
          (bit = z ⟨e, he⟩ ∧ ∀ f : S', x f.val = z' f) := by
        intro bit
        constructor
        · intro h
          refine ⟨?_, fun f => ?_⟩
          · have := h ⟨e, he⟩; simpa using this
          · have := h ⟨f.val, Finset.mem_of_mem_erase f.property⟩
            rwa [Function.update_of_ne (Finset.ne_of_mem_erase f.property)] at this
        · rintro ⟨hb, h⟩ f
          by_cases hfe : f.val = e
          · have : f = ⟨e, he⟩ := Subtype.ext hfe
            subst this; simpa using hb
          · rw [Function.update_of_ne hfe]
            exact h ⟨f.val, Finset.mem_erase.mpr ⟨hfe, f.property⟩⟩
      simp_rw [hiff]
      exact UNI_prob_bool_pt _ _
    have hsum : ∀ x : Graph n, (∑ rep : Bool, (if rep then ε.val else 1 - ε.val) *
        prob (PMF.uniformOfFintype Bool)
          (fun bit => ∀ f : S, (if rep = true then Function.update x e bit else x) f.val = z f)) =
        (1 - ε.val) * (if (∀ f : S, x f.val = z f) then 1 else 0) +
          ε.val * (if (∀ f : S', x f.val = z' f) then 1 / 2 else 0) := by
      intro x
      rw [Fintype.sum_bool, hfalse, htrue]
      simp only [if_true, Bool.false_eq_true, if_false]; ring
    simp_rw [hsum]
    calc ∑ x, (P x).toReal * ((1 - ε.val) * (if (∀ f : S, x f.val = z f) then 1 else 0) +
          ε.val * (if (∀ f : S', x f.val = z' f) then 1 / 2 else 0))
        = (1 - ε.val) * prob P (fun x => ∀ f : S, x f.val = z f) +
          ε.val / 2 * prob P (fun x => ∀ f : S', x f.val = z' f) := by
          rw [UNI_prob_eq_sum', UNI_prob_eq_sum', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1; funext x; split_ifs <;> ring
      _ = (2 : ℝ) ^ (-(S.card : ℤ)) := by
          rw [hP S hS z, hP S' hS' z', ← hcard]
          push_cast
          rw [zpow_neg, zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          field_simp
          ring
  · -- e ∉ S: unchanged
    have hsum : ∀ x : Graph n, (∑ rep : Bool, (if rep then ε.val else 1 - ε.val) *
        prob (PMF.uniformOfFintype Bool)
          (fun bit => ∀ f : S, (if rep = true then Function.update x e bit else x) f.val = z f)) =
        if (∀ f : S, x f.val = z f) then 1 else 0 := by
      intro x
      have hc : ∀ (rep bit : Bool), (∀ f : S, (if rep = true then Function.update x e bit else x) f.val = z f)
          ↔ (∀ f : S, x f.val = z f) := by
        intro rep bit
        cases rep
        · simp
        · simp only [if_true]
          constructor
          · intro h f; have := h f
            rwa [Function.update_of_ne (fun h' => he (by rw [← h']; exact f.property))] at this
          · intro h f; rw [Function.update_of_ne (fun h' => he (by rw [← h']; exact f.property))]; exact h f
      simp_rw [hc, UNI_prob_const]
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      split_ifs <;> ring
    simp_rw [hsum]
    rw [← hP S hS z, UNI_prob_eq_sum']
    congr 1; funext x; split_ifs <;> ring

theorem UNI_noise_marg {n : ℕ} (ε : Rate) (P : GraphLaw n) (D : ℕ)
    (hP : MarginalUniform P D) : MarginalUniform (noise ε P) D := by
  unfold noise
  generalize (Finset.univ : Finset (Edge n)).toList = l
  induction l generalizing P with
  | nil => exact hP
  | cons e l ih =>
      simp only [List.foldl_cons]
      exact ih _ (UNI_resample_marg ε e P D hP)


theorem UNI_prob_eq_sum_adv {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) :
    prob p E = ∑ x, if E x then (p x).toReal else 0 := by
  unfold prob probE
  rw [ENNReal.toReal_sum]
  · congr 1; funext x; split_ifs <;> simp
  · intro x _; split_ifs
    · exact PMF.apply_ne_top p x
    · simp

theorem UNI_character_expand {n : ℕ} (S : Finset (Edge n)) (x : Graph n) :
    character S x = ∑ z : S → Bool, (if ∀ e : S, x e.val = z e then (1 : ℝ) else 0) *
      ∏ e : S, (if z e then (-1 : ℝ) else 1) := by
  rw [Finset.sum_eq_single (fun e : S => x e.val)]
  · simp only [implies_true, if_true, one_mul]
    unfold character
    rw [← Finset.prod_coe_sort]
  · intro z _ hz
    have : ¬ ∀ e : S, x e.val = z e := by
      intro h; apply hz; funext e; exact (h e).symm
    rw [if_neg this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem UNI_expect_character {n : ℕ} (P : GraphLaw n) (D : ℕ) (hP : MarginalUniform P D)
    (S : Finset (Edge n)) (hS : S.card ≤ D) :
    expect P (character S) = if S = ∅ then 1 else 0 := by
  unfold expect
  simp_rw [UNI_character_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hz : ∀ z : S → Bool, (∑ x : Graph n, (P x).toReal *
      ((if ∀ e : S, x e.val = z e then (1 : ℝ) else 0) * ∏ e : S, (if z e then (-1 : ℝ) else 1)))
      = (2 : ℝ) ^ (-(S.card : ℤ)) * ∏ e : S, (if z e then (-1 : ℝ) else 1) := by
    intro z
    rw [← hP S hS z, UNI_prob_eq_sum_adv, Finset.sum_mul]
    congr 1; funext x; split_ifs <;> ring
  simp_rw [hz, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (e : S) (b : Bool) => if b then (-1 : ℝ) else 1)]
  by_cases h : S = ∅
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨e, he⟩)
    simp

theorem UNI_proj_one {n : ℕ} (P : GraphLaw n) (D : ℕ)
    (hP : MarginalUniform P D) : ∀ x, lowDegreeProjection P D x = 1 := by
  intro x
  unfold lowDegreeProjection
  rw [Finset.sum_eq_single (∅ : Finset (Edge n))]
  · rw [UNI_expect_character P D hP ∅ (by simp)]; simp [character]
  · intro S hS hne
    rw [Finset.mem_filter] at hS
    rw [UNI_expect_character P D hP S hS.2, if_neg hne, zero_mul]
  · intro h; exfalso; apply h; simp

theorem UNI_advantage_zero {n : ℕ} (P : GraphLaw n) (D : ℕ)
    (hP : MarginalUniform P D) : advantage P D = 0 := by
  have hproj := UNI_proj_one P D hP
  unfold advantage l2Norm PlantedSubgraphLD.l2NormSq
  simp [hproj]


theorem UNI_orderedEdge_valP {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (orderedEdge i j h).val = if i < j then (i, j) else (j, i) := by
  unfold orderedEdge; split_ifs <;> rfl

theorem UNI_orderedEdge_symm {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    orderedEdge i j h = orderedEdge j i h.symm := by
  apply Subtype.ext
  rw [UNI_orderedEdge_valP, UNI_orderedEdge_valP]
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, not_lt.mpr hij.le]
  · exact absurd hij h
  · simp [hij, not_lt.mpr hij.le]

theorem UNI_orderedEdge_eq {n : ℕ} (i j i' j' : Fin n) (h : i ≠ j) (h' : i' ≠ j')
    (hx : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) : orderedEdge i j h = orderedEdge i' j' h' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact UNI_orderedEdge_symm _ _ _

theorem UNI_relabel_relabel {n : ℕ} (τ π : Equiv.Perm (Fin n)) (x : Graph n) :
    relabel τ (relabel π x) = relabel (τ * π) x := by
  funext e
  simp only [relabel]
  congr 1
  apply UNI_orderedEdge_eq
  rw [UNI_orderedEdge_valP]
  split_ifs with hlt
  · left; simp [Equiv.Perm.mul_def]
  · right; simp [Equiv.Perm.mul_def]

theorem UNI_map_uniform_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α ≃ β) : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (f.symm b)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr f]
  · intro a ha
    have : b ≠ f a := by intro hb; apply ha; rw [hb]; simp
    simp [this]

theorem UNI_vecLaw_perm {n K : ℕ} (v : Fin n → Vec K) :
    PermutationInvariant (vecLaw v) := by
  intro τ
  unfold vecLaw
  rw [PMF.map_bind]
  congr 1
  funext c
  rw [PMF.map_comp]
  have : (relabel τ ∘ fun π => relabel π (vecGraph v c)) =
      (fun π => relabel π (vecGraph v c)) ∘ (Equiv.mulLeft τ) := by
    funext π; simp [UNI_relabel_relabel]
  rw [this, ← PMF.map_comp, UNI_map_uniform_equiv]


theorem UNI_sum_null {n : ℕ} : ∑ x : Graph n, (nullLaw n x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (s := Finset.univ) (f := fun x => nullLaw n x) (fun x _ => PMF.apply_ne_top _ x)]
  have := (nullLaw n).tsum_coe
  rw [tsum_fintype] at this
  rw [this, ENNReal.toReal_one]

theorem UNI_prop_2_6 (r : ℕ) (β₁ β₂ b κ : ℝ)
    (hparams : Admissible r β₁ β₂ b κ) (C : Construction r b κ)
    (hC : ValidConstruction β₁ C) (n : ℕ) (hn : C.n₀ ≤ n) :
    MarginalUniform (constructedFamily C n) (starDegree r b κ n) ∧
      ∀ ε : Rate, MarginalUniform (noise ε (constructedFamily C n)) (starDegree r b κ n) := by
  have hw := (hC.2 n hn).2.2.2
  have hm : MarginalUniform (constructedFamily C n) (starDegree r b κ n) := by
    rw [constructedFamily, dif_pos hn]
    show MarginalUniform (vecLaw (evaluations (C.data n hn))) _
    apply UNI_vecLaw_uniform
    intro I hI
    exact hw I (hI.trans (by unfold starDegree; exact Nat.mul_div_le _ _))
  exact ⟨hm, fun ε => UNI_noise_marg ε _ _ hm⟩

theorem UNI_cor_2_7 (r : ℕ) (β₁ β₂ b κ : ℝ)
    (hparams : Admissible r β₁ β₂ b κ) (C : Construction r b κ)
    (hC : ValidConstruction β₁ C) (n : ℕ) (hn : C.n₀ ≤ n)
    (d : ℕ) (hd : d ≤ starDegree r b κ n) :
    advantage (constructedFamily C n) d = 0 ∧
      lowDegreeProjection (constructedFamily C n) d = (fun _ => 1) ∧
      l2Norm (lowDegreeProjection (constructedFamily C n) d) = 1 := by
  have hm := UNI_marg_mono _ hd (UNI_prop_2_6 r β₁ β₂ b κ hparams C hC n hn).1
  have hp : lowDegreeProjection (constructedFamily C n) d = (fun _ => 1) :=
    funext (UNI_proj_one _ d hm)
  refine ⟨UNI_advantage_zero _ d hm, hp, ?_⟩
  rw [hp]
  unfold l2Norm PlantedSubgraphLD.l2NormSq
  simp only [one_pow, mul_one]
  rw [UNI_sum_null, Real.sqrt_one]

end MaoLowDegree.Counterexample

open MaoLowDegree.Counterexample

theorem solution (r : ℕ) (β₁ β₂ b κ : ℝ)
    (hparams : Admissible r β₁ β₂ b κ) (C : Construction r b κ)
    (hC : ValidConstruction β₁ C) (n : ℕ) (hn : C.n₀ ≤ n)
    (d : ℕ) (hd : d ≤ starDegree r b κ n) :
    advantage (constructedFamily C n) d = 0 ∧
      lowDegreeProjection (constructedFamily C n) d = (fun _ => 1) ∧
      l2Norm (lowDegreeProjection (constructedFamily C n) d) = 1 :=
  UNI_cor_2_7 r β₁ β₂ b κ hparams C hC n hn d hd
