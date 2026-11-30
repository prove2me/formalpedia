-- Prove2me | solution 1 for MaoLowDegree.Counterexample.tl_null
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:19:05.772961+00:00
-- url     : https://prove2.me/submissions/97c06856-3906-460a-93ba-11c399cf0149

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Finset
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample
namespace NUL

def liftT (B s : ℕ) (z : Fin (s * (2 ^ B - 1)) → Bool) : (Fin s → Fin (2 ^ B)) → F₂ :=
  tlLift B s (fun i => if h : i < s * (2 ^ B - 1) then (if z ⟨i, h⟩ then 1 else 0) else 0)

def idxN (B : ℕ) (b c : ℕ) : ℕ := b * (2 ^ B - 1) + c - 1

lemma idxN_lt {B s : ℕ} (b : Fin s) (c : Fin (2 ^ B)) (hc : c.val ≠ 0) :
    idxN B b.val c.val < s * (2 ^ B - 1) := by
  unfold idxN
  have hc' : c.val ≤ 2 ^ B - 1 := by have := c.isLt; omega
  have hb : b.val + 1 ≤ s := b.isLt
  have : (b.val + 1) * (2 ^ B - 1) ≤ s * (2 ^ B - 1) := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul] at this
  omega

lemma idxN_inj {B : ℕ} {b b' c c' : ℕ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hct : c ≤ 2 ^ B - 1)
    (hct' : c' ≤ 2 ^ B - 1) (h : idxN B b c = idxN B b' c') : b = b' ∧ c = c' := by
  unfold idxN at h
  set t := 2 ^ B - 1 with ht
  have ht0 : 0 < t := by omega
  have e1 : b * t + c - 1 = b * t + (c - 1) := by omega
  have e2 : b' * t + c' - 1 = b' * t + (c' - 1) := by omega
  rw [e1, e2] at h
  have hd : (b * t + (c - 1)) / t = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt (by omega)]; simp
  have hd' : (b' * t + (c' - 1)) / t = b' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt (by omega)]; simp
  have hbb : b = b' := by rw [← hd, ← hd', h]
  subst hbb
  constructor
  · rfl
  · omega

lemma liftT_apply {B s : ℕ} (z : Fin (s * (2 ^ B - 1)) → Bool) (c : Fin s → Fin (2 ^ B)) :
    liftT B s z c = ∏ b : Fin s, if h : (c b).val = 0 then 1 else
      (if z ⟨idxN B b.val (c b).val, idxN_lt b (c b) h⟩ then 1 else 0) := by
  unfold liftT tlLift
  refine Finset.prod_congr rfl (fun b _ => ?_)
  by_cases hc : (c b).val = 0
  · rw [dif_pos hc, if_pos hc]
  · rw [dif_neg hc, if_neg hc]
    have := idxN_lt b (c b) hc
    unfold idxN at this
    dsimp only
    rw [dif_pos this]
    rfl

def inX {B s : ℕ} (X : Finset (Fin (s * (2 ^ B - 1)))) (b : Fin s) (c : Fin (2 ^ B)) : Prop :=
  c.val ≠ 0 ∧ idxN B b.val c.val ∈ X.image Fin.val

def Cs {B s : ℕ} (X : Finset (Fin (s * (2 ^ B - 1)))) : Finset (Fin s → Fin (2 ^ B)) :=
  Fintype.piFinset (fun b => univ.filter (fun c : Fin (2 ^ B) => c.val = 0 ∨ inX X b c))

def Pat {B s : ℕ} (c' c : Fin s → Fin (2 ^ B)) : Prop := ∀ b, (c' b).val = 0 ∨ c' b = c b

lemma pat_family_li {B s : ℕ} (X : Finset (Fin (s * (2 ^ B - 1)))) :
    LinearIndependent F₂ (fun c : (Cs X) => fun c' : (Cs X) =>
      (if Pat (c'.val) (c.val) then (1 : F₂) else 0)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  have hnon : (univ.filter (fun c : Cs X => g c ≠ 0)).Nonempty := by
    obtain ⟨c, hc⟩ := hne; exact ⟨c, by simp [hc]⟩
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image _
    (fun c : Cs X => (univ.filter (fun b => (c.val b).val ≠ 0)).card) hnon
  have h0 := congrFun hg c₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single c₀] at h0
  · have : Pat c₀.val c₀.val := fun b => Or.inr rfl
    simp only [this, if_true, mul_one] at h0
    simp at hc₀
    exact hc₀ h0
  · intro c _ hcne
    by_cases hgc : g c = 0
    · simp [hgc]
    by_cases hp : Pat c₀.val c.val
    · exfalso
      have hle := hmax c (by simp [hgc])
      have hsub : univ.filter (fun b => (c₀.val b).val ≠ 0) ⊆
          univ.filter (fun b => (c.val b).val ≠ 0) := by
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        rcases hp b with h | h
        · exact absurd h hb
        · rw [← h]; exact hb
      have heq := Finset.eq_of_subset_of_card_le hsub hle
      apply hcne
      apply Subtype.ext
      funext b
      rcases hp b with h | h
      · -- c₀ b = 0 so b ∉ support of c₀ hence not in support of c
        have : b ∉ univ.filter (fun b => (c.val b).val ≠ 0) := by
          rw [← heq]; simp only [mem_filter, mem_univ, true_and, not_not]; exact h
        simp only [mem_filter, mem_univ, true_and, not_not] at this
        exact Fin.ext (by omega)
      · exact h.symm
    · simp [hp]
  · intro h; exact absurd (mem_univ _) h

lemma card_Cs {B s : ℕ} (X : Finset (Fin (s * (2 ^ B - 1)))) :
    (Cs X).card = ∏ b : Fin s, (1 + (univ.filter (fun c : Fin (2 ^ B) => inX X b c)).card) := by
  unfold Cs
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [Finset.filter_or]
  rw [Finset.card_union_of_disjoint]
  · congr 1
    have : univ.filter (fun c : Fin (2 ^ B) => c.val = 0) = {⟨0, Nat.pos_of_ne_zero (by positivity)⟩} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]
    rw [this]; rfl
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    exact h2.1 h1

lemma shatter_card_le {B s : ℕ} (S : Submodule F₂ ((Fin s → Fin (2 ^ B)) → F₂))
    (X : Finset (Fin (s * (2 ^ B - 1))))
    (hsh : ((univ.filter (fun z => liftT B s z ∈ S)).image
      (fun z : Fin (s * (2 ^ B - 1)) → Bool => univ.filter (fun i => z i = true))).Shatters X) :
    (Cs X).card ≤ Module.finrank F₂ S := by
  have key : ∀ c : Cs X, ∃ z : Fin (s * (2 ^ B - 1)) → Bool, liftT B s z ∈ S ∧
      ∀ c' : Cs X, liftT B s z c'.val = if Pat c'.val c.val then 1 else 0 := by
    intro c
    let W : Finset (Fin (s * (2 ^ B - 1))) := X.filter (fun i =>
      ∃ b : Fin s, (c.val b).val ≠ 0 ∧ i.val = idxN B b.val (c.val b).val)
    obtain ⟨u, hu, hXu⟩ := hsh (Finset.filter_subset _ X : W ⊆ X)
    simp only [mem_image, mem_filter, mem_univ, true_and] at hu
    obtain ⟨z, hzS, rfl⟩ := hu
    refine ⟨z, hzS, fun c' => ?_⟩
    have hc' := c'.property
    unfold Cs at hc'
    rw [Fintype.mem_piFinset] at hc'
    rw [liftT_apply]
    have hfac : ∀ b : Fin s, (if h : (c'.val b).val = 0 then (1 : F₂) else
        (if z ⟨idxN B b.val (c'.val b).val, idxN_lt b (c'.val b) h⟩ then 1 else 0)) =
        if ((c'.val b).val = 0 ∨ c'.val b = c.val b) then 1 else 0 := by
      intro b
      by_cases h0 : (c'.val b).val = 0
      · simp [h0]
      · rw [dif_neg h0]
        simp only [h0, false_or]
        have hb := hc' b
        simp only [mem_filter, mem_univ, true_and, h0, false_or] at hb
        obtain ⟨_, hmem⟩ := hb
        simp only [mem_image] at hmem
        obtain ⟨i, hiX, hival⟩ := hmem
        have hi : (⟨idxN B b.val (c'.val b).val, idxN_lt b (c'.val b) h0⟩ :
            Fin (s * (2 ^ B - 1))) = i := Fin.ext hival.symm
        have hiff : z i = true ↔ c'.val b = c.val b := by
          have h1 : (z i = true) ↔ i ∈ X ∩ univ.filter (fun i => z i = true) := by
            simp [hiX]
          rw [h1, hXu]
          simp only [W, mem_filter, hiX, true_and]
          constructor
          · rintro ⟨b', hb'0, hb'eq⟩
            rw [hival] at hb'eq
            have ht1 : (c'.val b).val ≤ 2 ^ B - 1 := by have := (c'.val b).isLt; omega
            have ht2 : (c.val b').val ≤ 2 ^ B - 1 := by have := (c.val b').isLt; omega
            obtain ⟨hbb, hcc⟩ := idxN_inj h0 hb'0 ht1 ht2 hb'eq
            have : b = b' := Fin.ext hbb
            subst this
            exact Fin.ext hcc
          · intro heq
            refine ⟨b, ?_, ?_⟩
            · rw [← heq]; exact h0
            · rw [hival, heq]
        rw [hi]
        by_cases hz : z i = true
        · simp [hz, hiff.mp hz]
        · have : ¬ (c'.val b = c.val b) := fun h => hz (hiff.mpr h)
          simp [hz, this]
    rw [Finset.prod_congr rfl (fun b _ => hfac b)]
    by_cases hp : Pat c'.val c.val
    · rw [if_pos hp]
      refine Finset.prod_eq_one (fun b _ => ?_)
      rw [if_pos]
      rcases hp b with h | h
      · left; exact h
      · right; exact h
    · rw [if_neg hp]
      unfold Pat at hp
      push Not at hp
      obtain ⟨b, hb⟩ := hp
      exact Finset.prod_eq_zero (mem_univ b) (by simp [hb.1, hb.2])
  choose zc hzS hzc using key
  let h : Cs X → S := fun c => ⟨liftT B s (zc c), hzS c⟩
  let π : ((Fin s → Fin (2 ^ B)) → F₂) →ₗ[F₂] (Cs X → F₂) :=
    LinearMap.funLeft F₂ F₂ (fun c : Cs X => c.val)
  have hli : LinearIndependent F₂ ((π.comp S.subtype) ∘ h) := by
    have : (π.comp S.subtype) ∘ h = (fun c : (Cs X) => fun c' : (Cs X) =>
        (if Pat (c'.val) (c.val) then (1 : F₂) else 0)) := by
      funext c c'
      simp [π, h, LinearMap.funLeft_apply, hzc]
    rw [this]; exact pat_family_li X
  have := (LinearIndependent.of_comp _ hli).fintype_card_le_finrank
  simpa using this

lemma sum_blocks_eq {B s : ℕ} (hB : 1 ≤ B) (X : Finset (Fin (s * (2 ^ B - 1)))) :
    ∑ b : Fin s, (univ.filter (fun c : Fin (2 ^ B) => inX X b c)).card = X.card := by
  rw [← Finset.card_sigma]
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have ht0 : 0 < 2 ^ B - 1 := by omega
  have decomp : ∀ i : ℕ, i / (2 ^ B - 1) * (2 ^ B - 1) + (i % (2 ^ B - 1) + 1) - 1 = i := by
    intro i
    have h := Nat.div_add_mod i (2 ^ B - 1)
    rw [Nat.mul_comm] at h
    omega
  refine Finset.card_bij (fun p hp => (⟨idxN B p.1.val p.2.val, idxN_lt p.1 p.2
    (by simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp; exact hp.1)⟩ :
      Fin (s * (2 ^ B - 1)))) ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    obtain ⟨_, hmem⟩ := hp
    simp only [mem_image] at hmem
    obtain ⟨i, hi, hival⟩ := hmem
    have : (⟨idxN B p.1.val p.2.val, idxN_lt p.1 p.2 (by assumption)⟩ : Fin (s * (2 ^ B - 1))) = i :=
      Fin.ext hival.symm
    rw [this]; exact hi
  · intro p hp p' hp' heq
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp hp'
    have hv := congrArg Fin.val heq
    simp only at hv
    have ht1 : p.2.val ≤ 2 ^ B - 1 := by have := p.2.isLt; omega
    have ht2 : p'.2.val ≤ 2 ^ B - 1 := by have := p'.2.isLt; omega
    obtain ⟨hb, hc⟩ := idxN_inj hp.1 hp'.1 ht1 ht2 hv
    rcases p with ⟨b, c⟩
    rcases p' with ⟨b', c'⟩
    simp only at hb hc
    have e1 : b = b' := Fin.ext hb
    subst e1
    have e2 : c = c' := Fin.ext hc
    subst e2
    rfl
  · intro i hi
    have hb : i.val / (2 ^ B - 1) < s := by
      rw [Nat.div_lt_iff_lt_mul ht0]; exact i.isLt
    have hc : i.val % (2 ^ B - 1) + 1 < 2 ^ B := by
      have := Nat.mod_lt i.val ht0; omega
    have hidx : idxN B (i.val / (2 ^ B - 1)) (i.val % (2 ^ B - 1) + 1) = i.val := by
      unfold idxN; exact decomp i.val
    refine ⟨⟨⟨i.val / (2 ^ B - 1), hb⟩, ⟨i.val % (2 ^ B - 1) + 1, hc⟩⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, mem_filter, true_and]
      unfold inX
      refine And.intro (by simp) ?_
      simp only [mem_image]
      exact ⟨i, hi, hidx.symm⟩
    · exact Fin.ext hidx

lemma natBern (x t : ℕ) (hx : x ≤ t) : (t + 1) ^ x ≤ (1 + x) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : x = 0 := by omega
    subst this; simp
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hb := rpow_one_add_le_one_add_mul_self (s := (t : ℝ)) (by linarith) (p := (x : ℝ) / t)
    (by positivity) (by rw [div_le_one htR]; exact_mod_cast hx)
  have e1 : (x : ℝ) / t * t = x := by field_simp
  rw [e1] at hb
  have h0 : (0 : ℝ) ≤ (1 + (t : ℝ)) ^ ((x : ℝ) / t) := by positivity
  have h2 := pow_le_pow_left₀ h0 hb t
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ htR.ne',
    Real.rpow_natCast] at h2
  have : (((t + 1) ^ x : ℕ) : ℝ) ≤ (((1 + x) ^ t : ℕ) : ℝ) := by
    push_cast; rw [add_comm (t : ℝ) 1]; exact h2
  exact_mod_cast this

lemma prod_bound {s : ℕ} (B q : ℕ) (hB : 1 ≤ B) (x : Fin s → ℕ) (hx : ∀ b, x b ≤ 2 ^ B - 1)
    (hsum : (2 ^ B - 1) * q ≤ B * ∑ b, x b) : 2 ^ q ≤ ∏ b, (1 + x b) := by
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have ht : 2 ^ B - 1 ≠ 0 := by omega
  rw [← Nat.pow_le_pow_iff_left ht]
  calc (2 ^ q) ^ (2 ^ B - 1) = 2 ^ ((2 ^ B - 1) * q) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (B * ∑ b, x b) := Nat.pow_le_pow_right (by norm_num) hsum
    _ = ∏ b, (2 ^ B - 1 + 1) ^ x b := by
        rw [Nat.sub_add_cancel (by omega), pow_mul, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ b, (1 + x b) ^ (2 ^ B - 1) :=
        Finset.prod_le_prod' (fun b _ => natBern (x b) (2 ^ B - 1) (hx b))
    _ = (∏ b, (1 + x b)) ^ (2 ^ B - 1) := by rw [Finset.prod_pow]

lemma sum_choose_bound (T d : ℕ) :
    (∑ i ∈ Finset.range d, T.choose i) * 3 ^ T ≤ 3 ^ d * 4 ^ T := by
  rw [Finset.sum_mul]
  have h4 : (4 : ℕ) ^ T = ∑ i ∈ Finset.range (T + 1), T.choose i * 3 ^ (T - i) := by
    have := add_pow (1 : ℕ) 3 T
    rw [show (1 : ℕ) + 3 = 4 by norm_num] at this
    rw [this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Nat.mul_comm]
  rw [h4, Finset.mul_sum]
  calc ∑ i ∈ Finset.range d, T.choose i * 3 ^ T
      ≤ ∑ i ∈ Finset.range d, 3 ^ d * (T.choose i * 3 ^ (T - i)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rcases Nat.lt_or_ge T i with hTi | hTi
        · simp [Nat.choose_eq_zero_of_lt hTi]
        · calc T.choose i * 3 ^ T = T.choose i * (3 ^ (T - i) * 3 ^ i) := by
                rw [← pow_add, Nat.sub_add_cancel hTi]
            _ ≤ T.choose i * (3 ^ (T - i) * 3 ^ d) := by
                gcongr
                · omega
            _ = 3 ^ d * (T.choose i * 3 ^ (T - i)) := by ring
    _ = ∑ i ∈ (Finset.range d).filter (fun i => i ≤ T), 3 ^ d * (T.choose i * 3 ^ (T - i)) := by
        rw [Finset.sum_filter_of_ne]
        intro i _ hne
        by_contra h
        push Not at h
        simp [Nat.choose_eq_zero_of_lt h] at hne
    _ ≤ ∑ i ∈ Finset.range (T + 1), 3 ^ d * (T.choose i * 3 ^ (T - i)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega

lemma card_lift_mem_le {B s : ℕ} (hB : 1 ≤ B) (q d : ℕ) (hd : (2 ^ B - 1) * q ≤ B * d)
    (S : Submodule F₂ ((Fin s → Fin (2 ^ B)) → F₂)) (hS : Module.finrank F₂ S < 2 ^ q) :
    (univ.filter (fun z : Fin (s * (2 ^ B - 1)) → Bool => liftT B s z ∈ S)).card ≤
      ∑ i ∈ Finset.range d, (s * (2 ^ B - 1)).choose i := by
  set 𝒜 := (univ.filter (fun z => liftT B s z ∈ S)).image
      (fun z : Fin (s * (2 ^ B - 1)) → Bool => univ.filter (fun i => z i = true)) with h𝒜
  have hinj : Set.InjOn (fun z : Fin (s * (2 ^ B - 1)) → Bool => univ.filter (fun i => z i = true))
      ↑(univ.filter (fun z => liftT B s z ∈ S)) := by
    intro z _ z' _ h
    funext i
    have := congrArg (fun F : Finset _ => i ∈ F) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases hz : z i <;> cases hz' : z' i <;> simp_all
  have hcard : (univ.filter (fun z => liftT B s z ∈ S)).card = 𝒜.card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  refine le_trans (Finset.card_le_card_shatterer 𝒜) ?_
  have hsub : 𝒜.shatterer ⊆ (Finset.range d).biUnion (fun i => Finset.powersetCard i univ) := by
    intro X hX
    rw [Finset.mem_shatterer] at hX
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, subset_univ, true_and]
    refine ⟨X.card, ?_, rfl⟩
    by_contra hge
    push Not at hge
    have h1 := shatter_card_le S X hX
    rw [card_Cs] at h1
    have h2 : 2 ^ q ≤ ∏ b : Fin s, (1 + (univ.filter (fun c : Fin (2 ^ B) => inX X b c)).card) := by
      apply prod_bound B q hB
      · intro b
        have : (univ.filter (fun c : Fin (2 ^ B) => inX X b c)) ⊆ univ.erase ⟨0, by positivity⟩ := by
          intro c hc
          rw [Finset.mem_filter] at hc
          have hc1 := hc.2.1
          simp only [mem_erase, mem_univ, and_true]
          intro h; exact hc1 (by rw [h])
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at this
        exact this
      · rw [sum_blocks_eq hB X]
        calc (2 ^ B - 1) * q ≤ B * d := hd
          _ ≤ B * X.card := Nat.mul_le_mul_left _ hge
    omega
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma exists_mem_span_prev {V : Type*} [AddCommGroup V] [Module F₂ V] :
    ∀ (N : ℕ) (f : Fin N → V), ¬ LinearIndependent F₂ f →
      ∃ j : Fin N, f j ∈ Submodule.span F₂
        (Set.range (fun j' : Fin j.val => f ⟨j'.val, lt_trans j'.isLt j.isLt⟩)) := by
  intro N
  induction N with
  | zero => intro f hf; exact absurd (linearIndependent_empty_type) hf
  | succ N ih =>
    intro f hf
    rw [linearIndependent_finSucc'] at hf
    by_cases h1 : LinearIndependent F₂ (Fin.init f)
    · have h2 : f (Fin.last N) ∈ Submodule.span F₂ (Set.range (Fin.init f)) := by
        by_contra h; exact hf ⟨h1, h⟩
      refine ⟨Fin.last N, ?_⟩
      have hs : Set.range (fun j' : Fin (Fin.last N).val => f ⟨j'.val, lt_trans j'.isLt (Fin.last N).isLt⟩)
          = Set.range (Fin.init f) := by
        ext x
        simp only [Set.mem_range, Fin.init]
        constructor
        · rintro ⟨j', rfl⟩
          exact ⟨⟨j'.val, by simpa using j'.isLt⟩, rfl⟩
        · rintro ⟨j', rfl⟩
          exact ⟨⟨j'.val, by simp⟩, rfl⟩
      rw [hs]; exact h2
    · obtain ⟨j, hj⟩ := ih (Fin.init f) h1
      refine ⟨Fin.castSucc j, ?_⟩
      have hs : Set.range (fun j' : Fin (Fin.castSucc j).val =>
            f ⟨j'.val, lt_trans j'.isLt (Fin.castSucc j).isLt⟩)
          = Set.range (fun j' : Fin j.val => Fin.init f ⟨j'.val, lt_trans j'.isLt j.isLt⟩) := by
        ext x
        simp only [Set.mem_range, Fin.init]
        constructor
        · rintro ⟨j', rfl⟩
          exact ⟨⟨j'.val, by simpa using j'.isLt⟩, rfl⟩
        · rintro ⟨j', rfl⟩
          exact ⟨⟨j'.val, by simp⟩, rfl⟩
      rw [hs]; exact hj

lemma split_count {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ} (e : Fin T → α)
    (he : Function.Injective e) (P : (Fin T → Bool) → (α → Bool) → Prop)
    (hP : ∀ z Y Y', (∀ a, a ∉ Set.range e → Y a = Y' a) → (P z Y ↔ P z Y'))
    (K : ℕ) (hK : ∀ Y, (univ.filter (fun z => P z Y)).card ≤ K) :
    (univ.filter (fun Y : α → Bool => P (fun i => Y (e i)) Y)).card * 2 ^ T ≤
      K * 2 ^ Fintype.card α := by
  let R := {a : α // a ∉ Set.range e}
  have hex : ∀ a : α, ∀ h : ∃ i, e i = a, e h.choose = a := fun a h => h.choose_spec
  let E : (α → Bool) ≃ (Fin T → Bool) × (R → Bool) :=
    { toFun := fun Y => (fun i => Y (e i), fun a => Y a.val)
      invFun := fun p a => if h : ∃ i, e i = a then p.1 h.choose else p.2 ⟨a, by simpa using h⟩
      left_inv := by
        intro Y; funext a
        by_cases h : ∃ i, e i = a
        · simp only [dif_pos h]; rw [hex a h]
        · simp only [dif_neg h]
      right_inv := by
        intro p
        ext x
        · simp only
          have h : ∃ i, e i = e x := ⟨x, rfl⟩
          rw [dif_pos h]
          rw [he (hex _ h)]
        · simp only
          have h : ¬ ∃ i, e i = x.val := by simpa using x.property
          rw [dif_neg h] }
  have hcard := Finset.card_equiv E (s := univ.filter (fun Y : α → Bool => P (fun i => Y (e i)) Y))
    (t := univ.filter (fun p : (Fin T → Bool) × (R → Bool) => P p.1 (E.symm p))) (by
      intro Y
      simp only [mem_filter, mem_univ, true_and]
      rw [E.symm_apply_apply]; rfl)
  rw [hcard]
  let Y0 : (R → Bool) → (α → Bool) := fun w => E.symm (fun _ => false, w)
  have hdep : ∀ p : (Fin T → Bool) × (R → Bool), P p.1 (E.symm p) ↔ P p.1 (Y0 p.2) := by
    intro p
    apply hP
    intro a ha
    simp only [Y0, E, Equiv.coe_fn_symm_mk]
    have h : ¬ ∃ i, e i = a := by simpa using ha
    rw [dif_neg h, dif_neg h]
  have hR : 2 ^ T * Fintype.card (R → Bool) = 2 ^ Fintype.card α := by
    have := Fintype.card_congr E
    rw [Fintype.card_prod] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this ⊢
    exact this.symm
  calc (univ.filter (fun p : (Fin T → Bool) × (R → Bool) => P p.1 (E.symm p))).card * 2 ^ T
      = (∑ w : R → Bool, (univ.filter (fun z => P z (Y0 w))).card) * 2 ^ T := by
        congr 1
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        simp only [hdep (z, w)]
    _ ≤ (∑ _w : R → Bool, K) * 2 ^ T := by
        gcongr with w; exact hK _
    _ = K * 2 ^ Fintype.card α := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hR]; ring

def colEdge {n : ℕ} (T j : ℕ) (hj : T + j < n) (i : Fin T) : Edge n :=
  ⟨(⟨i.val, by omega⟩, ⟨T + j, hj⟩), Fin.mk_lt_mk.mpr (by omega)⟩

lemma colEdge_inj {n T j : ℕ} (hj : T + j < n) : Function.Injective (colEdge (n := n) T j hj) := by
  intro i i' h
  have := congrArg (fun e : Edge n => e.val.1.val) h
  exact Fin.ext this

lemma colEdge_ne {n T j j' : ℕ} (hj : T + j < n) (hj' : T + j' < n) (hne : j ≠ j') (i i' : Fin T) :
    colEdge (n := n) T j hj i ≠ colEdge T j' hj' i' := by
  intro h
  have := congrArg (fun e : Edge n => e.val.2.val) h
  simp only [colEdge] at this
  omega

lemma tlLift_congr (B s : ℕ) (y y' : ℕ → F₂) (h : ∀ i < s * (2 ^ B - 1), y i = y' i) :
    tlLift B s y = tlLift B s y' := by
  funext c
  unfold tlLift
  refine Finset.prod_congr rfl (fun b _ => ?_)
  by_cases hc : (c b).val = 0
  · simp [hc]
  · rw [if_neg hc, if_neg hc]
    exact h _ (idxN_lt b (c b) hc)

lemma column_lift {n : ℕ} (B : ℕ) (Y : Graph n) (j : ℕ) (hj : tlAnchors B n + j < n) :
    tlLift B (tlS B n) (tlColumn B Y j) =
      liftT B (tlS B n) (fun i => Y (colEdge (tlAnchors B n) j hj i)) := by
  unfold liftT
  apply tlLift_congr
  intro i hi
  have hi' : i < tlAnchors B n := hi
  rw [dif_pos hi]
  unfold tlColumn edgeAt
  have h1 : i < n := by omega
  rw [dif_pos h1, dif_pos hj]
  have h3 : i ≠ tlAnchors B n + j := by omega
  rw [dif_pos h3]
  unfold orderedEdge
  have h4 : (⟨i, h1⟩ : Fin n) < ⟨tlAnchors B n + j, hj⟩ := Fin.mk_lt_mk.mpr (by omega)
  rw [dif_pos h4]
  rfl

lemma bad_count {n : ℕ} (B : ℕ) (hB : 1 ≤ B) (hg : tlAnchors B n + tlCols n ≤ n) (q d : ℕ)
    (hq : tlCols n = 2 ^ q) (hd : (2 ^ B - 1) * q ≤ B * d) :
    (univ.filter (fun Y : Graph n => tlTest B Y = true)).card * 2 ^ (tlAnchors B n) ≤
      tlCols n * (∑ i ∈ Finset.range d, (tlAnchors B n).choose i) * 2 ^ Fintype.card (Edge n) := by
  set T := tlAnchors B n with hT
  set N0 := tlCols n with hN0
  have hjn : ∀ j : Fin N0, T + j.val < n := fun j => by have := j.isLt; omega
  let L : Fin N0 → Graph n → ((Fin (tlS B n) → Fin (2 ^ B)) → F₂) :=
    fun j Y => liftT B (tlS B n) (fun i => Y (colEdge T j.val (hjn j) i))
  let A : Fin N0 → Finset (Graph n) := fun j => univ.filter (fun Y =>
    L j Y ∈ Submodule.span F₂ (Set.range (fun j' : Fin j.val => L ⟨j'.val, lt_trans j'.isLt j.isLt⟩ Y)))
  have hsub : univ.filter (fun Y : Graph n => tlTest B Y = true) ⊆ univ.biUnion A := by
    intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY
    unfold tlTest at hY
    rw [if_pos hg] at hY
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hY
    have hfam : (fun j : Fin N0 => tlLift B (tlS B n) (tlColumn B Y j.val)) = fun j => L j Y := by
      funext j; exact column_lift B Y j.val (hjn j)
    rw [hfam] at hY
    obtain ⟨j, hj⟩ := exists_mem_span_prev N0 (fun j => L j Y) hY
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨j, by simp only [A, mem_filter, mem_univ, true_and]; exact hj⟩
  have hA : ∀ j : Fin N0, (A j).card * 2 ^ T ≤
      (∑ i ∈ Finset.range d, T.choose i) * 2 ^ Fintype.card (Edge n) := by
    intro j
    have := split_count (colEdge T j.val (hjn j)) (colEdge_inj (hjn j))
      (fun z Y => liftT B (tlS B n) z ∈ Submodule.span F₂
        (Set.range (fun j' : Fin j.val => L ⟨j'.val, lt_trans j'.isLt j.isLt⟩ Y)))
      (by
        intro z Y Y' hYY
        have : (fun j' : Fin j.val => L ⟨j'.val, lt_trans j'.isLt j.isLt⟩ Y) =
            (fun j' : Fin j.val => L ⟨j'.val, lt_trans j'.isLt j.isLt⟩ Y') := by
          funext j'
          simp only [L]
          congr 1
          funext i
          apply hYY
          rintro ⟨i', hi'⟩
          exact colEdge_ne (hjn j) _ (by have := j'.isLt; omega) i' i hi'
        rw [this])
      (∑ i ∈ Finset.range d, T.choose i)
      (by
        intro Y
        apply card_lift_mem_le hB q d hd
        have h1 := finrank_range_le_card (R := F₂)
          (fun j' : Fin j.val => L ⟨j'.val, lt_trans j'.isLt j.isLt⟩ Y)
        unfold Set.finrank at h1
        rw [Fintype.card_fin] at h1
        have := j.isLt
        omega)
    exact this
  calc (univ.filter (fun Y : Graph n => tlTest B Y = true)).card * 2 ^ T
      ≤ (univ.biUnion A).card * 2 ^ T := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ j, (A j).card) * 2 ^ T := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ j, (A j).card * 2 ^ T := Finset.sum_mul _ _ _
    _ ≤ ∑ _j : Fin N0, (∑ i ∈ Finset.range d, T.choose i) * 2 ^ Fintype.card (Edge n) :=
        Finset.sum_le_sum (fun j _ => hA j)
    _ = N0 * (∑ i ∈ Finset.range d, T.choose i) * 2 ^ Fintype.card (Edge n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]

lemma prob_null {n : ℕ} (E : Graph n → Prop) :
    prob (nullLaw n) E = ((univ.filter E).card : ℝ) / 2 ^ Fintype.card (Edge n) := by
  unfold prob probE nullLaw
  simp only [PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

lemma two_pow_ge (B : ℕ) (hB : 3 ≤ B) : 2 * B + 2 ≤ 2 ^ B := by
  induction B with
  | zero => omega
  | succ B ih =>
    rcases Nat.lt_or_ge B 3 with h | h
    · have : B = 2 := by omega
      subst this; norm_num
    · have := ih h; rw [pow_succ]; omega

lemma numeric_core (B ℓ k s q d t T : ℕ) (hB : 3 ≤ B) (hℓ : 1000 * B ≤ ℓ) (hk : 100 * k ≤ ℓ)
    (htB : 2 * B + 1 ≤ t) (h1 : ℓ + 1 ≤ B * s + B) (h2 : 5 * q ≤ ℓ) (h3 : B * d ≤ t * q + B)
    (hT : T = s * t) :
    2 ^ q * (∑ i ∈ Finset.range d, T.choose i) * 2 ^ k ≤ 2 ^ T := by
  have P1 : t * (ℓ + 1) ≤ t * (B * s + B) := Nat.mul_le_mul_left _ h1
  have P2 : t * (5 * q) ≤ t * ℓ := Nat.mul_le_mul_left _ h2
  have P3 : B * (5 * q) ≤ B * ℓ := Nat.mul_le_mul_left _ h2
  have P4 : B * (100 * k) ≤ B * ℓ := Nat.mul_le_mul_left _ hk
  have P5 : (2 * B + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right _ htB
  have P6 : t * (1000 * B) ≤ t * ℓ := Nat.mul_le_mul_left _ hℓ
  have P7 : 1 * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
  have key0 : B * (7 * d + 5 * q + 5 * k + 28) ≤ B * (2 * T) := by
    have e : B * (2 * T) = 2 * (t * (B * s)) := by rw [hT]; ring
    rw [e]
    have e2 : B * (7 * d + 5 * q + 5 * k + 28) = 7 * (B * d) + 5 * (B * q) + 5 * (B * k) + 28 * B := by ring
    rw [e2]
    have q1 : t * (ℓ + 1) = t * ℓ + t := by ring
    have q2 : t * (B * s + B) = t * (B * s) + t * B := by ring
    have q3 : t * (5 * q) = 5 * (t * q) := by ring
    have q4 : B * (5 * q) = 5 * (B * q) := by ring
    have q5 : B * (100 * k) = 100 * (B * k) := by ring
    have q6 : (2 * B + 1) * ℓ = 2 * (B * ℓ) + ℓ := by ring
    have q7 : t * (1000 * B) = 1000 * (t * B) := by ring
    rw [q1, q2] at P1; rw [q3] at P2; rw [q4] at P3; rw [q5] at P4; rw [q6] at P5; rw [q7] at P6
    generalize t * (B * s) = X1 at *
    generalize t * q = X2 at *
    generalize B * q = X3 at *
    generalize B * k = X4 at *
    generalize t * ℓ = X5 at *
    generalize B * ℓ = X6 at *
    generalize t * B = X7 at *
    generalize B * d = X8 at *
    omega
  have key : 7 * d + 5 * q + 5 * k + 28 ≤ 2 * T := Nat.le_of_mul_le_mul_left key0 (by omega)
  have h35 : 2 ^ (q + T + k) * 3 ^ d ≤ 3 ^ T := by
    obtain ⟨u, hTu⟩ : ∃ u, T = d + u := ⟨T - d, by omega⟩
    have h7 : q + T + k ≤ 7 * (u / 5) := by omega
    calc 2 ^ (q + T + k) * 3 ^ d ≤ 2 ^ (7 * (u / 5)) * 3 ^ d :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h7)
      _ = 128 ^ (u / 5) * 3 ^ d := by rw [pow_mul]; norm_num
      _ ≤ 243 ^ (u / 5) * 3 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 3 ^ (5 * (u / 5)) * 3 ^ d := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ u * 3 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 3 ^ T := by rw [← pow_add, hTu, Nat.add_comm]
  have hsum := sum_choose_bound T d
  generalize (∑ i ∈ Finset.range d, T.choose i) = Cb at *
  have h3pos : 0 < 3 ^ T := by positivity
  have : 2 ^ q * Cb * 2 ^ k * 3 ^ T ≤ 2 ^ T * 3 ^ T := by
    calc 2 ^ q * Cb * 2 ^ k * 3 ^ T = 2 ^ q * 2 ^ k * (Cb * 3 ^ T) := by ring
      _ ≤ 2 ^ q * 2 ^ k * (3 ^ d * 4 ^ T) := Nat.mul_le_mul_left _ hsum
      _ = (2 ^ (q + T + k) * 3 ^ d) * 2 ^ T := by
          rw [show (4 : ℕ) ^ T = 2 ^ T * 2 ^ T by rw [← mul_pow]; norm_num]
          rw [pow_add, pow_add]; ring
      _ ≤ 3 ^ T * 2 ^ T := Nat.mul_le_mul_right _ h35
      _ = 2 ^ T * 3 ^ T := by ring
  exact Nat.le_of_mul_le_mul_right this h3pos

lemma prob_lower {n : ℕ} (B : ℕ) (hB : 3 ≤ B) (k : ℕ) (hℓ : 1000 * B ≤ Nat.log2 n)
    (hk : 100 * k ≤ Nat.log2 n) :
    1 - (1 / 2 : ℝ) ^ k ≤ prob (nullLaw n) (fun Y => tlTest B Y = false) := by
  have hfun : (fun Y : Graph n => tlTest B Y = false) = fun Y => ¬ (tlTest B Y = true) := by
    funext Y; simp
  rw [hfun, prob_null]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Graph n)))
    (fun Y => tlTest B Y = true)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hsplit
  set E := Fintype.card (Edge n)
  set c1 := (univ.filter (fun Y : Graph n => tlTest B Y = true)).card
  have hc1 : c1 * 2 ^ k ≤ 2 ^ E := by
    by_cases hg : tlAnchors B n + tlCols n ≤ n
    · have h2 : (2 ^ B - 1) * (Nat.log2 n / 5) ≤
          B * (((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) / B) := by
        have := Nat.div_add_mod ((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) B
        have := Nat.mod_lt ((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) (show 0 < B by omega)
        omega
      have hbc := bad_count B (by omega) hg (Nat.log2 n / 5) _ rfl h2
      have hnum := numeric_core B (Nat.log2 n) k (Nat.log2 n / B) (Nat.log2 n / 5)
        (((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) / B) (2 ^ B - 1) (tlAnchors B n) hB hℓ hk
        (by have := two_pow_ge B hB; omega)
        (by have := Nat.div_add_mod (Nat.log2 n) B
            have := Nat.mod_lt (Nat.log2 n) (show 0 < B by omega)
            omega)
        (by omega)
        (by have := Nat.div_add_mod ((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) B
            omega)
        rfl
      have hpos : 0 < 2 ^ tlAnchors B n := by positivity
      have : c1 * 2 ^ k * 2 ^ tlAnchors B n ≤ 2 ^ E * 2 ^ tlAnchors B n := by
        calc c1 * 2 ^ k * 2 ^ tlAnchors B n = (c1 * 2 ^ tlAnchors B n) * 2 ^ k := by ring
          _ ≤ (tlCols n * (∑ i ∈ Finset.range (((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) / B),
                (tlAnchors B n).choose i) * 2 ^ E) * 2 ^ k := Nat.mul_le_mul_right _ hbc
          _ = (2 ^ (Nat.log2 n / 5) * (∑ i ∈ Finset.range (((2 ^ B - 1) * (Nat.log2 n / 5) + B - 1) / B),
                (tlAnchors B n).choose i) * 2 ^ k) * 2 ^ E := by unfold tlCols; ring
          _ ≤ 2 ^ tlAnchors B n * 2 ^ E := Nat.mul_le_mul_right _ hnum
          _ = 2 ^ E * 2 ^ tlAnchors B n := by ring
      exact Nat.le_of_mul_le_mul_right this hpos
    · have : c1 = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Y _
        unfold tlTest; rw [if_neg hg]; simp
      rw [this]; simp
  have hcnt : ((univ.filter (fun Y : Graph n => ¬ tlTest B Y = true)).card : ℝ) = 2 ^ E - c1 := by
    have : ((c1 + (univ.filter (fun Y : Graph n => ¬ tlTest B Y = true)).card : ℕ) : ℝ) = (2 ^ E : ℕ) := by
      rw [hsplit]
    push_cast at this
    linarith
  have hEpos : (0 : ℝ) < 2 ^ E := by positivity
  have hc1R : (c1 : ℝ) * 2 ^ k ≤ 2 ^ E := by exact_mod_cast hc1
  have hkpos : (0 : ℝ) < 2 ^ k := by positivity
  have : (c1 : ℝ) / 2 ^ E ≤ 1 / 2 ^ k := by
    rw [div_le_div_iff₀ hEpos hkpos]; linarith
  have key : 1 - (1 / 2 : ℝ) ^ k ≤
      ((univ.filter (fun Y : Graph n => ¬ tlTest B Y = true)).card : ℝ) / 2 ^ E := by
    rw [hcnt, sub_div, div_self hEpos.ne', one_div_pow]
    linarith
  convert key using 4
  ext Y; simp

end NUL

open NUL in
theorem tl_null_proof : ∃ B₁ : ℕ, ∀ B ≥ B₁,
    Filter.Tendsto (fun n => prob (nullLaw n) (fun Y => tlTest B Y = false)) Filter.atTop (nhds 1) := by
  refine ⟨3, fun B hB => ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ha) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ (1000 * B + 100 * k0), fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 1000 * B + 100 * k0); omega
    have hL : 1000 * B + 100 * k0 ≤ Nat.log2 n := (Nat.le_log2 hn0).mpr hn
    have h1 := prob_lower (n := n) B hB (Nat.log2 n / 100) (by omega) (by omega)
    have hk : k0 ≤ Nat.log2 n / 100 := by omega
    have : (1 / 2 : ℝ) ^ (Nat.log2 n / 100) ≤ (1 / 2) ^ k0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  · intro b hb
    refine Filter.Eventually.of_forall (fun n => lt_of_le_of_lt ?_ hb)
    rw [prob_null]
    rw [div_le_one (by positivity)]
    have h : ∀ s : Finset (Graph n), (s.card : ℝ) ≤ 2 ^ Fintype.card (Edge n) := fun s => by
      have := Finset.card_le_univ s
      rw [Fintype.card_fun, Fintype.card_bool] at this
      exact_mod_cast this
    exact h _

end MaoLowDegree.Counterexample

open Filter
open scoped ENNReal Topology
open MaoLowDegree.Counterexample

theorem solution : ∃ B₁ : ℕ, ∀ B ≥ B₁,
    Tendsto (fun n => prob (nullLaw n) (fun Y => tlTest B Y = false)) atTop (nhds 1) :=
  tl_null_proof
