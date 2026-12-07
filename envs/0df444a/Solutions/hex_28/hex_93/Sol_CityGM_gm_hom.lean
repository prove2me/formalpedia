-- Prove2me | solution 1 for CityGM.gm_hom
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:04:35.985998+00:00
-- url     : https://prove2.me/submissions/399a4c84-7a93-478f-9b5f-e04b71d5c244

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

-- ===== Basic =====
namespace CityGM

variable (k : Key)

lemma Key.p_dvd : k.p ∣ k.N := ⟨k.q, rfl⟩
lemma Key.q_dvd : k.q ∣ k.N := ⟨k.p, by rw [Key.N, mul_comm]⟩
lemma Key.cop : Nat.Coprime k.p k.q := (Nat.coprime_primes k.hp k.hq).2 k.hpq

/-- reduction mod p as a ring hom -/
def rp : ZMod k.N →+* ZMod k.p := ZMod.castHom k.p_dvd _
def rq : ZMod k.N →+* ZMod k.q := ZMod.castHom k.q_dvd _

lemma rp_apply (a : ZMod k.N) : rp k a = red k.p a := ZMod.cast_eq_val a
lemma rq_apply (a : ZMod k.N) : rq k a = red k.q a := ZMod.cast_eq_val a

lemma red_mul_p (a b : ZMod k.N) : red k.p (a * b) = red k.p a * red k.p b := by
  rw [← rp_apply, ← rp_apply, ← rp_apply, map_mul]
lemma red_mul_q (a b : ZMod k.N) : red k.q (a * b) = red k.q a * red k.q b := by
  rw [← rq_apply, ← rq_apply, ← rq_apply, map_mul]
lemma red_pow_p (a : ZMod k.N) (n : ℕ) : red k.p (a ^ n) = red k.p a ^ n := by
  rw [← rp_apply, ← rp_apply, map_pow]
lemma red_pow_q (a : ZMod k.N) (n : ℕ) : red k.q (a ^ n) = red k.q a ^ n := by
  rw [← rq_apply, ← rq_apply, map_pow]
lemma red_one_p : red k.p (1 : ZMod k.N) = 1 := by rw [← rp_apply, map_one]
lemma red_one_q : red k.q (1 : ZMod k.N) = 1 := by rw [← rq_apply, map_one]
lemma red_neg_p (a : ZMod k.N) : red k.p (-a) = - red k.p a := by
  rw [← rp_apply, ← rp_apply, map_neg]
lemma red_neg_q (a : ZMod k.N) : red k.q (-a) = - red k.q a := by
  rw [← rq_apply, ← rq_apply, map_neg]
lemma red_sub_p (a b : ZMod k.N) : red k.p (a - b) = red k.p a - red k.p b := by
  rw [← rp_apply, ← rp_apply, ← rp_apply, map_sub]
lemma red_sub_q (a b : ZMod k.N) : red k.q (a - b) = red k.q a - red k.q b := by
  rw [← rq_apply, ← rq_apply, ← rq_apply, map_sub]
lemma red_zero_p : red k.p (0 : ZMod k.N) = 0 := by rw [← rp_apply, map_zero]
lemma red_zero_q : red k.q (0 : ZMod k.N) = 0 := by rw [← rq_apply, map_zero]

lemma ext_red {a b : ZMod k.N} (hp : red k.p a = red k.p b) (hq : red k.q a = red k.q b) :
    a = b := by
  unfold red at hp hq
  rw [ZMod.natCast_eq_natCast_iff] at hp hq
  have h : a.val ≡ b.val [MOD k.p * k.q] := (Nat.modEq_and_modEq_iff_modEq_mul k.cop).1 ⟨hp, hq⟩
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

lemma crt_exists (s : ZMod k.p) (t : ZMod k.q) :
    ∃ a : ZMod k.N, red k.p a = s ∧ red k.q a = t := by
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder k.cop s.val t.val
  refine ⟨(x : ZMod k.N), ?_, ?_⟩
  · rw [← rp_apply, map_natCast, ← ZMod.natCast_zmod_val s]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hx1
  · rw [← rq_apply, map_natCast, ← ZMod.natCast_zmod_val t]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hx2

lemma isUnit_iff_red (a : ZMod k.N) : IsUnit a ↔ red k.p a ≠ 0 ∧ red k.q a ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← rp_apply]; exact (h.map (rp k)).ne_zero
    · rw [← rq_apply]; exact (h.map (rq k)).ne_zero
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb1, hb2⟩ := crt_exists k (red k.p a)⁻¹ (red k.q a)⁻¹
    refine IsUnit.of_mul_eq_one (b := b) (ext_red k ?_ ?_)
    · rw [red_mul_p, hb1, red_one_p, mul_inv_cancel₀ h1]
    · rw [red_mul_q, hb2, red_one_q, mul_inv_cancel₀ h2]

lemma unit_red_p_ne (u : (ZMod k.N)ˣ) : red k.p (u : ZMod k.N) ≠ 0 :=
  ((isUnit_iff_red k _).1 u.isUnit).1
lemma unit_red_q_ne (u : (ZMod k.N)ˣ) : red k.q (u : ZMod k.N) ≠ 0 :=
  ((isUnit_iff_red k _).1 u.isUnit).2

lemma units_ext_red {u v : (ZMod k.N)ˣ} (hp : red k.p (u : ZMod k.N) = red k.p (v : ZMod k.N))
    (hq : red k.q (u : ZMod k.N) = red k.q (v : ZMod k.N)) : u = v :=
  Units.ext (ext_red k hp hq)

/-- units with prescribed nonzero components -/
lemma unit_exists (s : ZMod k.p) (t : ZMod k.q) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ u : (ZMod k.N)ˣ, red k.p (u : ZMod k.N) = s ∧ red k.q (u : ZMod k.N) = t := by
  obtain ⟨a, h1, h2⟩ := crt_exists k s t
  have hu : IsUnit a := (isUnit_iff_red k a).2 ⟨h1 ▸ hs, h2 ▸ ht⟩
  exact ⟨hu.unit, by simpa using h1, by simpa using h2⟩

/-- squares of units are componentwise squares -/
lemma isSquare_unit_iff (u : (ZMod k.N)ˣ) :
    IsSquare u ↔ IsSquare (red k.p (u : ZMod k.N)) ∧ IsSquare (red k.q (u : ZMod k.N)) := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨⟨red k.p (r : ZMod k.N), ?_⟩, ⟨red k.q (r : ZMod k.N), ?_⟩⟩
    · rw [Units.val_mul, red_mul_p]
    · rw [Units.val_mul, red_mul_q]
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hs0 : s ≠ 0 := by rintro rfl; exact unit_red_p_ne k u (by rw [hs, mul_zero])
    have ht0 : t ≠ 0 := by rintro rfl; exact unit_red_q_ne k u (by rw [ht, mul_zero])
    obtain ⟨r, h1, h2⟩ := unit_exists k s t hs0 ht0
    refine ⟨r, units_ext_red k ?_ ?_⟩
    · rw [Units.val_mul, red_mul_p, h1, hs]
    · rw [Units.val_mul, red_mul_q, h2, ht]

lemma p_odd : k.p % 2 = 1 := by
  rcases Nat.even_or_odd k.p with h' | h'
  · exact absurd ((Nat.Prime.even_iff k.hp).1 h') k.hp2
  · exact Nat.odd_iff.1 h'
lemma q_odd : k.q % 2 = 1 := by
  rcases Nat.even_or_odd k.q with h' | h'
  · exact absurd ((Nat.Prime.even_iff k.hq).1 h') k.hq2
  · exact Nat.odd_iff.1 h'

lemma p_gt2 : 2 < k.p := by have := k.hp.two_le; have := k.hp2; omega
lemma q_gt2 : 2 < k.q := by have := k.hq.two_le; have := k.hq2; omega
lemma neg_one_ne_one_p : (-1 : ZMod k.p) ≠ 1 := by
  haveI : Fact (2 < k.p) := ⟨p_gt2 k⟩
  exact ZMod.neg_one_ne_one
lemma neg_one_ne_one_q : (-1 : ZMod k.q) ≠ 1 := by
  haveI : Fact (2 < k.q) := ⟨q_gt2 k⟩
  exact ZMod.neg_one_ne_one

end CityGM

-- ===== Res =====
namespace CityGM

variable (k : Key)

lemma half_p : (k.p - 1) / 2 = k.p / 2 := by have := p_odd k; omega
lemma half_q : (k.q - 1) / 2 = k.q / 2 := by have := q_odd k; omega

lemma leg_p (u : (ZMod k.N)ˣ) :
    legendreSym k.p ((u : ZMod k.N).val : ℤ) = if IsSquare (red k.p (u : ZMod k.N)) then 1 else -1 := by
  have hc : (((u : ZMod k.N).val : ℤ) : ZMod k.p) = red k.p (u : ZMod k.N) := by
    simp [red]
  split_ifs with h
  · rw [legendreSym.eq_one_iff _ (by rw [hc]; exact unit_red_p_ne k u), hc]; exact h
  · rw [legendreSym.eq_neg_one_iff, hc]; exact h

lemma leg_q (u : (ZMod k.N)ˣ) :
    legendreSym k.q ((u : ZMod k.N).val : ℤ) = if IsSquare (red k.q (u : ZMod k.N)) then 1 else -1 := by
  have hc : (((u : ZMod k.N).val : ℤ) : ZMod k.q) = red k.q (u : ZMod k.N) := by
    simp [red]
  split_ifs with h
  · rw [legendreSym.eq_one_iff _ (by rw [hc]; exact unit_red_q_ne k u), hc]; exact h
  · rw [legendreSym.eq_neg_one_iff, hc]; exact h

theorem qr_crt' (u : (ZMod k.N)ˣ) :
    IsSquare u ↔ legendreSym k.p ((u : ZMod k.N).val : ℤ) = 1 ∧
      legendreSym k.q ((u : ZMod k.N).val : ℤ) = 1 := by
  rw [isSquare_unit_iff, leg_p, leg_q]
  split_ifs <;> simp_all

lemma mem_qrSet (u : (ZMod k.N)ˣ) : u ∈ qrSet k ↔ IsSquare u := by
  classical
  unfold qrSet; simp

lemma mem_jSet (u : (ZMod k.N)ˣ) :
    u ∈ jSet k ↔ (IsSquare (red k.p (u : ZMod k.N)) ↔ IsSquare (red k.q (u : ZMod k.N))) := by
  classical
  unfold jSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : NeZero k.p := ⟨k.hp.ne_zero⟩
  have : NeZero k.q := ⟨k.hq.ne_zero⟩
  have hj : jacobiSym ((u : ZMod k.N).val : ℤ) k.N =
      jacobiSym ((u : ZMod k.N).val : ℤ) k.p * jacobiSym ((u : ZMod k.N).val : ℤ) k.q :=
    jacobiSym.mul_right _ k.p k.q
  rw [hj, ← jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.legendreSym.to_jacobiSym, leg_p, leg_q]
  split_ifs <;> simp_all

lemma mem_pqrSet (u : (ZMod k.N)ˣ) :
    u ∈ pqrSet k ↔ ¬ IsSquare (red k.p (u : ZMod k.N)) ∧ ¬ IsSquare (red k.q (u : ZMod k.N)) := by
  unfold pqrSet
  rw [Finset.mem_sdiff, mem_jSet, mem_qrSet, isSquare_unit_iff]
  tauto

lemma mem_qrSet' (u : (ZMod k.N)ˣ) :
    u ∈ qrSet k ↔ IsSquare (red k.p (u : ZMod k.N)) ∧ IsSquare (red k.q (u : ZMod k.N)) := by
  rw [mem_qrSet, isSquare_unit_iff]

/-- Euler value is ±1 -/
lemma euler_pm (a : ZMod k.p) (ha : a ≠ 0) :
    a ^ ((k.p - 1) / 2) = 1 ∨ a ^ ((k.p - 1) / 2) = -1 := by
  rw [half_p]; exact ZMod.pow_div_two_eq_neg_one_or_one _ ha

lemma gmDec_eq (c : ZMod k.N) (hc : red k.p c ≠ 0) :
    gmDec k c = !decide (IsSquare (red k.p c)) := by
  unfold gmDec
  rw [half_p]
  have := ZMod.euler_criterion _ hc
  by_cases h : IsSquare (red k.p c) <;> simp_all

lemma gmDec_unit (c : (ZMod k.N)ˣ) :
    gmDec k (c : ZMod k.N) = !decide (IsSquare (red k.p (c : ZMod k.N))) :=
  gmDec_eq k _ (unit_red_p_ne k c)

lemma isSquare_mul_sq {F : Type*} [Field F] (a r : F) (hr : r ≠ 0) :
    IsSquare (a * r ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s / r, ?_⟩
    have : a = s * s / r ^ 2 := by rw [← hs]; field_simp
    rw [this]; field_simp
  · rintro ⟨s, rfl⟩
    exact ⟨s * r, by ring⟩

theorem gm_correct' (x : (ZMod k.N)ˣ) (hx : x ∈ pqrSet k) (b : Bool)
    (r : (ZMod k.N)ˣ) : gmDec k (gmEncBit x b r) = b := by
  rw [mem_pqrSet] at hx
  unfold gmEncBit
  rw [gmDec_unit]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, red_mul_p, red_pow_p]
  have h := isSquare_mul_sq (red k.p (x : ZMod k.N) ^ (if b then 1 else 0)) _ (unit_red_p_ne k r)
  simp only [h]
  cases b
  · simp
  · simp [hx.1]

theorem gm_hom' (x : (ZMod k.N)ˣ) (b₁ b₂ : Bool) (r₁ r₂ : (ZMod k.N)ˣ) :
    gmEncBit x b₁ r₁ * gmEncBit x b₂ r₂ =
        gmEncBit x (xor b₁ b₂) (r₁ * r₂ * x ^ (if b₁ && b₂ then 1 else 0)) ∧
      ∀ c₁ c₂ : (ZMod k.N)ˣ, gmDec k ((c₁ * c₂ : (ZMod k.N)ˣ) : ZMod k.N) =
        xor (gmDec k (c₁ : ZMod k.N)) (gmDec k (c₂ : ZMod k.N)) := by
  refine ⟨?_, ?_⟩
  · unfold gmEncBit
    cases b₁ <;> cases b₂ <;> simp [mul_pow] <;> ring
  · intro c₁ c₂
    unfold gmDec
    rw [Units.val_mul, red_mul_p, mul_pow]
    have hn := neg_one_ne_one_p k
    rcases euler_pm k _ (unit_red_p_ne k c₁) with h1 | h1 <;>
    rcases euler_pm k _ (unit_red_p_ne k c₂) with h2 | h2 <;>
    simp [h1, h2, hn]

end CityGM

-- ===== Count =====
namespace CityGM

open Finset

/-- generic: uniform pushforward with constant fibers -/
lemma prob_fiber {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (f : β → γ) (c : ℕ) (hc : 0 < c)
    (hf : ∀ z, (univ.filter (fun b => f b = z)).card = c) (E : α → γ → Prop) :
    prob (fun w : α × β => E w.1 (f w.2)) = prob (fun w : α × γ => E w.1 w.2) := by
  classical
  unfold prob
  have key : ∀ (P : α × γ → Prop) [DecidablePred P],
      (univ.filter (fun w : α × β => P (w.1, f w.2))).card = c * (univ.filter P).card := by
    intro P _
    rw [card_eq_sum_card_fiberwise (f := fun w : α × β => (w.1, f w.2)) (t := univ.filter P)
      (by intro w hw; simpa using hw)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro z hz
    rw [mem_filter] at hz
    have : (univ.filter (fun w : α × β => P (w.1, f w.2))).filter
        (fun w : α × β => (w.1, f w.2) = z) = ({z.1} : Finset α) ×ˢ (univ.filter (fun b => f b = z.2)) := by
      ext ⟨a, b⟩
      obtain ⟨z1, z2⟩ := z
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; refine ⟨?_, h1, h2⟩; subst h1; rw [h2]; exact hz.2
    rw [this, card_product, card_singleton, one_mul, hf]
  have h1 := key (fun w => E w.1 w.2)
  have h2 := key (fun _ => True)
  simp only [filter_true_of_mem (fun _ _ => trivial), card_univ] at h2
  simp only at h1
  rw [h1, h2]
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  rw [mul_div_mul_left _ _ this]

variable (k : Key)

abbrev G := (ZMod k.N)ˣ

lemma sq_one_iff_field {F : Type*} [Field F] (a : F) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
  rw [sq]; exact mul_self_eq_one_iff

def sgnp (b : Bool) : ZMod k.p := if b then -1 else 1
def sgnq (b : Bool) : ZMod k.q := if b then -1 else 1

lemma sgnp_ne (b : Bool) : sgnp k b ≠ 0 := by cases b <;> simp [sgnp]
lemma sgnq_ne (b : Bool) : sgnq k b ≠ 0 := by cases b <;> simp [sgnq]

lemma sgnp_inj : Function.Injective (sgnp k) := by
  intro a b h; have := neg_one_ne_one_p k
  cases a <;> cases b <;> simp_all [sgnp, eq_comm]
lemma sgnq_inj : Function.Injective (sgnq k) := by
  intro a b h; have := neg_one_ne_one_q k
  cases a <;> cases b <;> simp_all [sgnq, eq_comm]

noncomputable def kel (b : Bool × Bool) : G k :=
  Classical.choose (unit_exists k (sgnp k b.1) (sgnq k b.2) (sgnp_ne k _) (sgnq_ne k _))

lemma kel_p (b) : red k.p ((kel k b : G k) : ZMod k.N) = sgnp k b.1 :=
  (Classical.choose_spec (unit_exists k (sgnp k b.1) (sgnq k b.2) (sgnp_ne k _) (sgnq_ne k _))).1
lemma kel_q (b) : red k.q ((kel k b : G k) : ZMod k.N) = sgnq k b.2 :=
  (Classical.choose_spec (unit_exists k (sgnp k b.1) (sgnq k b.2) (sgnp_ne k _) (sgnq_ne k _))).2

lemma kel_inj : Function.Injective (kel k) := by
  intro a b h
  have h1 := kel_p k a; have h2 := kel_q k a
  rw [h, kel_p] at h1; rw [h, kel_q] at h2
  exact Prod.ext (sgnp_inj k h1.symm) (sgnq_inj k h2.symm)

lemma sq_one_iff (v : G k) : v ^ 2 = 1 ↔ ∃ b, kel k b = v := by
  constructor
  · intro h
    have hp : red k.p (v : ZMod k.N) ^ 2 = 1 := by
      rw [← red_pow_p, ← Units.val_pow_eq_pow_val, h, Units.val_one, red_one_p]
    have hq : red k.q (v : ZMod k.N) ^ 2 = 1 := by
      rw [← red_pow_q, ← Units.val_pow_eq_pow_val, h, Units.val_one, red_one_q]
    rw [sq_one_iff_field] at hp hq
    refine ⟨(decide (red k.p (v : ZMod k.N) = -1), decide (red k.q (v : ZMod k.N) = -1)), ?_⟩
    apply units_ext_red k
    · rw [kel_p]; rcases hp with h' | h' <;> simp [sgnp, h', neg_one_ne_one_p k, (neg_one_ne_one_p k).symm]
    · rw [kel_q]; rcases hq with h' | h' <;> simp [sgnq, h', neg_one_ne_one_q k, (neg_one_ne_one_q k).symm]
  · rintro ⟨b, rfl⟩
    apply units_ext_red k
    · rw [Units.val_pow_eq_pow_val, red_pow_p, kel_p, Units.val_one, red_one_p]
      cases b.1 <;> simp [sgnp]
    · rw [Units.val_pow_eq_pow_val, red_pow_q, kel_q, Units.val_one, red_one_q]
      cases b.2 <;> simp [sgnq]

lemma card_ker : (univ.filter (fun v : G k => v ^ 2 = 1)).card = 4 := by
  classical
  have : univ.filter (fun v : G k => v ^ 2 = 1) = univ.image (kel k) := by
    ext v; simp [sq_one_iff]
  rw [this, card_image_of_injective _ (kel_inj k)]
  rfl

lemma card_fiber_sq (y : G k) (hy : IsSquare y) :
    (univ.filter (fun r : G k => r ^ 2 = y)).card = 4 := by
  classical
  obtain ⟨s, rfl⟩ := hy
  rw [← card_ker k]
  apply card_bij (fun r _ => s⁻¹ * r)
  · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [mul_pow, hr, ← sq]; group
  · intro a _ b _ h; simpa using h
  · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv
    refine ⟨s * v, ?_, by group⟩
    simp only [mem_filter, mem_univ, true_and]; rw [mul_pow, hv, sq]; group

theorem sqrt_four' (y : G k) (hy : IsSquare y) :
    (univ.filter (fun r : (ZMod k.N)ˣ => r ^ 2 = y)).card = 4 := card_fiber_sq k y hy

lemma card_G_eq : Fintype.card (G k) = 4 * (qrSet k).card := by
  classical
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun r : G k => r ^ 2) (t := qrSet k)
    (by intro r _; show r ^ 2 ∈ qrSet k; rw [mem_qrSet]; exact ⟨r, sq r⟩)]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro y hy
  rw [mem_qrSet] at hy
  simpa using card_fiber_sq k y hy

/-- squares in a field: product rule -/
lemma isSquare_mul_iff_p (a b : ZMod k.p) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [ZMod.euler_criterion _ hab, ZMod.euler_criterion _ ha, ZMod.euler_criterion _ hb, mul_pow]
  have hn := neg_one_ne_one_p k
  rcases ZMod.pow_div_two_eq_neg_one_or_one _ ha with h1 | h1 <;>
  rcases ZMod.pow_div_two_eq_neg_one_or_one _ hb with h2 | h2 <;>
  simp [h1, h2, hn, hn.symm]

lemma isSquare_mul_iff_q (a b : ZMod k.q) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [ZMod.euler_criterion _ hab, ZMod.euler_criterion _ ha, ZMod.euler_criterion _ hb, mul_pow]
  have hn := neg_one_ne_one_q k
  rcases ZMod.pow_div_two_eq_neg_one_or_one _ ha with h1 | h1 <;>
  rcases ZMod.pow_div_two_eq_neg_one_or_one _ hb with h2 | h2 <;>
  simp [h1, h2, hn, hn.symm]

lemma exists_pqr : ∃ x : G k, x ∈ pqrSet k := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod k.p) (by
    rw [ZMod.ringChar_zmod_n]; exact k.hp2)
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod k.q) (by
    rw [ZMod.ringChar_zmod_n]; exact k.hq2)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  obtain ⟨u, h1, h2⟩ := unit_exists k a b ha0 hb0
  exact ⟨u, (mem_pqrSet k u).2 ⟨h1 ▸ ha, h2 ▸ hb⟩⟩

lemma mul_mem_class (y z : G k) :
    ((y ∈ qrSet k → (y * z ∈ qrSet k ↔ z ∈ qrSet k)) ∧
     (y ∈ pqrSet k → (y * z ∈ pqrSet k ↔ z ∈ qrSet k))) := by
  simp only [mem_qrSet', mem_pqrSet, Units.val_mul, red_mul_p, red_mul_q]
  rw [isSquare_mul_iff_p _ _ _ (unit_red_p_ne k y) (unit_red_p_ne k z),
    isSquare_mul_iff_q _ _ _ (unit_red_q_ne k y) (unit_red_q_ne k z)]
  constructor
  · intro h; tauto
  · intro h; tauto

lemma card_pqr : (pqrSet k).card = (qrSet k).card := by
  classical
  obtain ⟨x, hx⟩ := exists_pqr k
  symm
  apply card_bij (fun r _ => x * r)
  · intro r hr; exact ((mul_mem_class k x r).2 hx).2 hr
  · intro a _ b _ h; simpa using h
  · intro v hv
    refine ⟨x⁻¹ * v, ((mul_mem_class k x (x⁻¹ * v)).2 hx).1 (by simpa using hv), by simp⟩

lemma jSet_eq : jSet k = qrSet k ∪ pqrSet k := by
  ext u
  rw [mem_union, mem_jSet, mem_qrSet', mem_pqrSet]
  tauto

theorem card_qr' :
    4 * (qrSet k).card = Nat.totient k.N ∧ 2 * (jSet k).card = Nat.totient k.N ∧
      4 * (pqrSet k).card = Nat.totient k.N := by
  classical
  have hG : Fintype.card (G k) = Nat.totient k.N := ZMod.card_units_eq_totient _
  have h4 := card_G_eq k
  have hd : Disjoint (qrSet k) (pqrSet k) := by
    rw [disjoint_left]; intro u h1 h2; unfold pqrSet at h2; rw [mem_sdiff] at h2; exact h2.2 h1
  refine ⟨by omega, ?_, by rw [card_pqr]; omega⟩
  rw [jSet_eq, card_union_of_disjoint hd, card_pqr]; omega

end CityGM

-- ===== Rsr =====
namespace CityGM

open Finset

variable (k : Key)

lemma fiber_mul_sq (y z : G k) (h : IsSquare (y⁻¹ * z)) :
    (univ.filter (fun r : G k => y * r ^ 2 = z)).card = 4 := by
  classical
  rw [← card_fiber_sq k _ h]
  congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; group
  · intro hr; rw [hr]; group

lemma prob_class (B : QRDist k.N) (y : G k) (S : Finset (G k))
    (hS : ∀ z, z ∈ S ↔ y⁻¹ * z ∈ qrSet k) :
    prob (fun w : B.Ω × (ZMod k.N)ˣ => B.guess w.1 ((y * w.2 ^ 2 : (ZMod k.N)ˣ) : ZMod k.N) = true) =
      prob (fun w : B.Ω × {u // u ∈ S} => B.guess w.1 ((w.2 : (ZMod k.N)ˣ) : ZMod k.N) = true) := by
  classical
  have hmem : ∀ r : G k, y * r ^ 2 ∈ S := by
    intro r; rw [hS, mem_qrSet]; exact ⟨r, by rw [inv_mul_cancel_left, sq]⟩
  have := prob_fiber (α := B.Ω) (f := fun r : G k => (⟨y * r ^ 2, hmem r⟩ : {u // u ∈ S})) 4
    (by norm_num) (by
      intro z
      rw [← fiber_mul_sq k y z.1 (by rw [← mem_qrSet, ← hS]; exact z.2)]
      congr 1; ext r; simp [Subtype.ext_iff])
    (fun w z => B.guess w ((z : (ZMod k.N)ˣ) : ZMod k.N) = true)
  exact this

theorem qr_rsr' (B : QRDist k.N) (y : (ZMod k.N)ˣ) (hy : y ∈ jSet k) :
    prob (fun w : B.Ω × (ZMod k.N)ˣ => B.guess w.1 ((y * w.2 ^ 2 : (ZMod k.N)ˣ) : ZMod k.N) = true) =
      if y ∈ qrSet k then probQR k B else probPQR k B := by
  split_ifs with h
  · apply prob_class
    intro z
    have hy' : y⁻¹ ∈ qrSet k := by
      rw [mem_qrSet] at h ⊢; obtain ⟨s, rfl⟩ := h; exact ⟨s⁻¹, by group⟩
    have := (mul_mem_class k y⁻¹ z).1 hy'
    rw [this]
  · have hp : y ∈ pqrSet k := by unfold pqrSet; rw [mem_sdiff]; exact ⟨hy, h⟩
    apply prob_class
    intro z
    have := (mul_mem_class k y (y⁻¹ * z)).2 hp
    rw [← this]; simp
end CityGM

-- ===== Rabin =====
namespace CityGM

open Finset

variable (k : Key)

lemma two_ne_p : (2 : ZMod k.p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod k.p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this; have := p_gt2 k; omega
lemma two_ne_q : (2 : ZMod k.q) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod k.q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this; have := q_gt2 k; omega

lemma red_eq_zero_iff (m : ℕ) (c : ZMod k.N) : red m c = 0 ↔ m ∣ c.val := by
  unfold red; exact ZMod.natCast_eq_zero_iff _ _

lemma gcd_eq_p (c : ZMod k.N) (h1 : red k.p c = 0) (h2 : red k.q c ≠ 0) :
    IsNontrivialFactor k.N (Nat.gcd c.val k.N) := by
  rw [red_eq_zero_iff] at h1; rw [Ne, red_eq_zero_iff] at h2
  have hp : k.p ∣ Nat.gcd c.val k.N := Nat.dvd_gcd h1 k.p_dvd
  have hg : Nat.gcd c.val k.N ∣ k.p * k.q := Nat.gcd_dvd_right _ _
  obtain ⟨t, ht⟩ := hp
  have ht' : t ∣ k.q := by
    rw [ht] at hg; exact (Nat.mul_dvd_mul_iff_left k.hp.pos).1 hg
  rcases (Nat.dvd_prime k.hq).1 ht' with rfl | rfl
  · rw [mul_one] at ht; rw [ht]
    refine ⟨k.hp.one_lt, ?_, k.p_dvd⟩
    show k.p < k.p * k.q
    have := q_gt2 k; nlinarith [k.hp.pos]
  · exfalso; apply h2
    have : k.q ∣ Nat.gcd c.val k.N := ⟨k.p, by rw [ht, mul_comm]⟩
    exact this.trans (Nat.gcd_dvd_left _ _)

lemma gcd_eq_q (c : ZMod k.N) (h1 : red k.p c ≠ 0) (h2 : red k.q c = 0) :
    IsNontrivialFactor k.N (Nat.gcd c.val k.N) := by
  rw [Ne, red_eq_zero_iff] at h1; rw [red_eq_zero_iff] at h2
  have hq : k.q ∣ Nat.gcd c.val k.N := Nat.dvd_gcd h2 k.q_dvd
  have hg : Nat.gcd c.val k.N ∣ k.q * k.p := by
    rw [mul_comm]; exact Nat.gcd_dvd_right _ _
  obtain ⟨t, ht⟩ := hq
  have ht' : t ∣ k.p := by
    rw [ht] at hg; exact (Nat.mul_dvd_mul_iff_left k.hq.pos).1 hg
  rcases (Nat.dvd_prime k.hp).1 ht' with rfl | rfl
  · rw [mul_one] at ht; rw [ht]
    refine ⟨k.hq.one_lt, ?_, k.q_dvd⟩
    show k.q < k.p * k.q
    have := p_gt2 k; nlinarith [k.hq.pos]
  · exfalso; apply h1
    have : k.p ∣ Nat.gcd c.val k.N := ⟨k.q, by rw [ht, mul_comm]⟩
    exact this.trans (Nat.gcd_dvd_left _ _)

lemma sq_eq_sq_field {F : Type*} [Field F] (a b : F) (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b :=
  sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- epsilon: components (1, -1) -/
noncomputable def eps : G k := kel k (false, true)
lemma eps_p : red k.p ((eps k : G k) : ZMod k.N) = 1 := by rw [eps, kel_p]; simp [sgnp]
lemma eps_q : red k.q ((eps k : G k) : ZMod k.N) = -1 := by rw [eps, kel_q]; simp [sgnq]
lemma eps_sq : (eps k) ^ 2 = 1 := (sq_one_iff k _).2 ⟨_, rfl⟩

lemma key_step (z : ZMod k.N) (r : G k) (h : z ^ 2 = (r : ZMod k.N) ^ 2) :
    IsNontrivialFactor k.N (Nat.gcd (z - (r : ZMod k.N)).val k.N) ∨
    IsNontrivialFactor k.N (Nat.gcd (z - ((eps k * r : G k) : ZMod k.N)).val k.N) := by
  have hp : red k.p z ^ 2 = red k.p (r : ZMod k.N) ^ 2 := by rw [← red_pow_p, h, red_pow_p]
  have hq : red k.q z ^ 2 = red k.q (r : ZMod k.N) ^ 2 := by rw [← red_pow_q, h, red_pow_q]
  have rp0 := unit_red_p_ne k r
  have rq0 := unit_red_q_ne k r
  have t2p := two_ne_p k
  have t2q := two_ne_q k
  rcases sq_eq_sq_field _ _ hp with h1 | h1 <;> rcases sq_eq_sq_field _ _ hq with h2 | h2
  · right; apply gcd_eq_p
    · rw [red_sub_p, Units.val_mul, red_mul_p, eps_p, h1]; ring
    · rw [red_sub_q, Units.val_mul, red_mul_q, eps_q, h2]
      intro h0; apply mul_ne_zero t2q rq0; linear_combination h0
  · left; apply gcd_eq_p
    · rw [red_sub_p, h1, sub_self]
    · rw [red_sub_q, h2]; intro h0; apply mul_ne_zero t2q rq0; linear_combination -h0
  · left; apply gcd_eq_q
    · rw [red_sub_p, h1]; intro h0; apply mul_ne_zero t2p rp0; linear_combination -h0
    · rw [red_sub_q, h2, sub_self]
  · right; apply gcd_eq_q
    · rw [red_sub_p, Units.val_mul, red_mul_p, eps_p, h1]
      intro h0; apply mul_ne_zero t2p rp0; linear_combination -h0
    · rw [red_sub_q, Units.val_mul, red_mul_q, eps_q, h2]; ring

theorem rabin_fac' (A : SqrtAlg k.N) :
    advSQRT k A / 2 ≤ advFAC k (rabinRed A) := by
  classical
  unfold advSQRT advFAC prob
  set good : A.Ω × G k → Prop := fun w =>
    IsNontrivialFactor k.N (Nat.gcd (A.run w.1 ((w.2 : ZMod k.N) ^ 2) - (w.2 : ZMod k.N)).val k.N)
  have hsq : ∀ r : G k, ((eps k * r : G k) : ZMod k.N) ^ 2 = (r : ZMod k.N) ^ 2 := by
    intro r
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, mul_pow, eps_sq, one_mul]
  have hsub : univ.filter (fun w : A.Ω × G k =>
      (A.run w.1 ((w.2 : ZMod k.N) ^ 2)) ^ 2 = (w.2 : ZMod k.N) ^ 2) ⊆
      univ.filter good ∪ (univ.filter good).image (fun w => (w.1, (eps k)⁻¹ * w.2)) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rcases key_step k _ w.2 hw with h | h
    · exact mem_union_left _ (by simpa [good] using h)
    · apply mem_union_right
      rw [mem_image]
      refine ⟨(w.1, eps k * w.2), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, good]
      rw [hsq]; exact h
  have hc := card_le_card hsub
  have hc2 := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hpos : (0 : ℝ) < Fintype.card (A.Ω × (ZMod k.N)ˣ) := by exact_mod_cast Fintype.card_pos
  have hT : ((univ.filter good).card : ℝ) =
      ((univ.filter (fun ω : (rabinRed A).Ω => IsNontrivialFactor k.N ((rabinRed A).run ω))).card : ℝ) := by
    congr 2
  have hR : ((univ.filter (fun w : A.Ω × G k =>
      (A.run w.1 ((w.2 : ZMod k.N) ^ 2)) ^ 2 = (w.2 : ZMod k.N) ^ 2)).card : ℝ) ≤
        2 * ((univ.filter good).card : ℝ) := by
    have : (univ.filter (fun w : A.Ω × G k =>
      (A.run w.1 ((w.2 : ZMod k.N) ^ 2)) ^ 2 = (w.2 : ZMod k.N) ^ 2)).card ≤
        2 * (univ.filter good).card := by omega
    exact_mod_cast this
  rw [hT] at hR
  have hc0 : (Fintype.card ((rabinRed A).Ω) : ℝ) = Fintype.card (A.Ω × (ZMod k.N)ˣ) := rfl
  rw [hc0, div_div]
  generalize (Fintype.card (A.Ω × (ZMod k.N)ˣ) : ℝ) = C at hpos ⊢
  have fin : ∀ a b : ℝ, a ≤ 2 * b → a / (C * 2) ≤ b / C := by
    intro a b h; rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith
  convert fin _ _ hR using 3
  all_goals congr
end CityGM

-- ===== Blum =====
namespace CityGM

open Finset

variable (k : BlumKey)

lemma crt_fst (a : ZMod k.p) (b : ZMod k.q) :
    red k.p ((ZMod.chineseRemainder ((Nat.coprime_primes k.hp k.hq).2 k.hpq)).symm (a, b) :
      ZMod k.N) = a := by
  set e := ZMod.chineseRemainder ((Nat.coprime_primes k.hp k.hq).2 k.hpq)
  have h : (RingHom.fst (ZMod k.p) (ZMod k.q)).comp (e : ZMod (k.p * k.q) →+* _) = rp k.toKey :=
    RingHom.ext_zmod _ _
  have := congrArg (fun f => f (e.symm (a, b))) h
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, RingHom.coe_fst] at this
  exact (rp_apply k.toKey _).symm.trans this.symm

lemma crt_snd (a : ZMod k.p) (b : ZMod k.q) :
    red k.q ((ZMod.chineseRemainder ((Nat.coprime_primes k.hp k.hq).2 k.hpq)).symm (a, b) :
      ZMod k.N) = b := by
  set e := ZMod.chineseRemainder ((Nat.coprime_primes k.hp k.hq).2 k.hpq)
  have h : (RingHom.snd (ZMod k.p) (ZMod k.q)).comp (e : ZMod (k.p * k.q) →+* _) = rq k.toKey :=
    RingHom.ext_zmod _ _
  have := congrArg (fun f => f (e.symm (a, b))) h
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, RingHom.coe_snd] at this
  exact (rq_apply k.toKey _).symm.trans this.symm

lemma bs_p (y : ZMod k.N) : red k.p (blumSqrt k y) = red k.p y ^ ((k.p + 1) / 4) :=
  crt_fst k _ _
lemma bs_q (y : ZMod k.N) : red k.q (blumSqrt k y) = red k.q y ^ ((k.q + 1) / 4) :=
  crt_snd k _ _

/-- field-level Blum root -/
lemma blum_field (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (a : ZMod p) (ha : a ≠ 0)
    (hs : IsSquare a) :
    (a ^ ((p + 1) / 4)) ^ 2 = a ∧ IsSquare (a ^ ((p + 1) / 4)) ∧ a ^ ((p + 1) / 4) ≠ 0 := by
  have he := (ZMod.euler_criterion p ha).1 hs
  refine ⟨?_, ?_, pow_ne_zero _ ha⟩
  · rw [← pow_mul]
    have : (p + 1) / 4 * 2 = p / 2 + 1 := by omega
    rw [this, pow_succ, he, one_mul]
  · obtain ⟨c, rfl⟩ := hs
    exact ⟨c ^ ((p + 1) / 4), by rw [← mul_pow]⟩

lemma sq_unique_field (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (s t : ZMod p)
    (hs0 : s ≠ 0) (hs : IsSquare s) (ht : IsSquare t) (h : t ^ 2 = s ^ 2) : t = s := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h' | h'
  · exact h'
  · exfalso
    have hm : IsSquare (-1 : ZMod p) := by
      obtain ⟨a, ha⟩ := hs; obtain ⟨b, hb⟩ := ht
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hs0 ha
      refine ⟨b / a, ?_⟩
      have : (-1 : ZMod p) = t / s := by rw [h']; field_simp
      rw [this, ha, hb]; field_simp
    exact (ZMod.exists_sq_eq_neg_one_iff.1 hm) hp3

theorem blum' (y : (ZMod k.N)ˣ) (hy : IsSquare y) :
    ∃ s : (ZMod k.N)ˣ, (s : ZMod k.N) = blumSqrt k (y : ZMod k.N) ∧ IsSquare s ∧ s ^ 2 = y ∧
      ∀ t : (ZMod k.N)ˣ, IsSquare t → t ^ 2 = y → t = s := by
  have hyc := (isSquare_unit_iff k.toKey y).1 hy
  obtain ⟨P1, P2, P3⟩ := blum_field k.p k.hp3 _ (unit_red_p_ne k.toKey y) hyc.1
  obtain ⟨Q1, Q2, Q3⟩ := blum_field k.q k.hq3 _ (unit_red_q_ne k.toKey y) hyc.2
  have hu : IsUnit (blumSqrt k (y : ZMod k.N)) := by
    rw [isUnit_iff_red k.toKey]
    rw [bs_p, bs_q]; exact ⟨P3, Q3⟩
  set s := hu.unit with hsdef
  have sp : red k.p (s : ZMod k.N) = red k.p (y : ZMod k.N) ^ ((k.p + 1) / 4) := by
    rw [hsdef, IsUnit.unit_spec, bs_p]
  have sq' : red k.q (s : ZMod k.N) = red k.q (y : ZMod k.N) ^ ((k.q + 1) / 4) := by
    rw [hsdef, IsUnit.unit_spec, bs_q]
  have hss : s ^ 2 = y := by
    apply units_ext_red k.toKey
    · rw [Units.val_pow_eq_pow_val, red_pow_p, sp, P1]
    · rw [Units.val_pow_eq_pow_val, red_pow_q, sq', Q1]
  refine ⟨s, IsUnit.unit_spec hu, ?_, hss, ?_⟩
  · rw [isSquare_unit_iff, sp, sq']; exact ⟨P2, Q2⟩
  · intro t ht hty
    have htc := (isSquare_unit_iff k.toKey t).1 ht
    apply units_ext_red k.toKey
    · apply sq_unique_field k.p k.hp3 _ _ (sp ▸ P3) (sp ▸ P2) htc.1
      rw [← red_pow_p, ← red_pow_p, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hty, hss]
    · apply sq_unique_field k.q k.hq3 _ _ (sq' ▸ Q3) (sq' ▸ Q2) htc.2
      rw [← red_pow_q, ← red_pow_q, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hty, hss]

end CityGM

-- ===== Cpa =====
namespace CityGM

open Finset

variable (k : Key)

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (E : β → Prop) :
    prob (fun a => E (e a)) = prob E := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact card_equiv e (by intro a; simp)

/-- PQR side equals the real game. -/
lemma probPQR_gmRed {ℓ : ℕ} (A : CPAAdv k.N ℓ) :
    probPQR k (gmRed A) = prob (cpaWin k A) := by
  classical
  unfold probPQR
  change prob (fun w : (A.Ω × Bool × (Fin ℓ → (ZMod k.N)ˣ)) × {u // u ∈ pqrSet k} =>
    (gmRed A).guess w.1 ((w.2 : (ZMod k.N)ˣ) : ZMod k.N) = true) = _
  rw [← prob_equiv (Equiv.prodComm {u // u ∈ pqrSet k} (A.Ω × Bool × (Fin ℓ → (ZMod k.N)ˣ)))]
  congr 1
  funext w
  obtain ⟨x, ω, b, r⟩ := w
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, gmRed, cpaWin]
  rw [dif_pos (Units.isUnit (x : (ZMod k.N)ˣ))]
  have : (Units.isUnit (x : (ZMod k.N)ˣ)).unit = (x : (ZMod k.N)ˣ) := Units.ext rfl
  rw [this]; simp

lemma count_half {R Ω : Type*} [Fintype R] [Group R] (f : Bool → R → Bool) (c : R)
    (hf : ∀ r, f true (c * r) = f false r) :
    (univ.filter (fun w : Bool × R => f w.1 w.2 = w.1)).card = Fintype.card R := by
  classical
  have h1 : (univ.filter (fun r : R => f true r = true)).card =
      (univ.filter (fun r : R => f false r = true)).card := by
    symm
    apply card_bij (fun r _ => c * r)
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢; rw [hf]; exact hr
    · intro a _ b _ h; simpa using h
    · intro v hv; refine ⟨c⁻¹ * v, ?_, by group⟩
      simp only [mem_filter, mem_univ, true_and] at hv ⊢; rw [← hf]; simpa using hv
  have hsplit : (univ.filter (fun w : Bool × R => f w.1 w.2 = w.1)).card =
      (univ.filter (fun r : R => f false r = false)).card +
        (univ.filter (fun r : R => f true r = true)).card := by
    rw [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, ← card_filter, ← card_filter, add_comm]
  rw [hsplit, h1, ← card_univ, ← card_filter_add_card_filter_not
    (s := univ) (fun r : R => f false r = false)]
  congr 2; ext r; simp

lemma one_mem_qr : (1 : G k) ∈ qrSet k := by rw [mem_qrSet]; exact ⟨1, by simp⟩

lemma probQR_gmRed {ℓ : ℕ} (A : CPAAdv k.N ℓ) : probQR k (gmRed A) = 1 / 2 := by
  classical
  unfold probQR prob
  set Q := {u // u ∈ qrSet k}
  set R := Fin ℓ → (ZMod k.N)ˣ
  -- count for each ω, z
  have key : ∀ (ω : A.Ω) (z : Q),
      (univ.filter (fun w : Bool × R => (gmRed A).guess (ω, w)
        (((z : (ZMod k.N)ˣ)) : ZMod k.N) = true)).card = Fintype.card R := by
    intro ω z
    obtain ⟨s, hs⟩ := (mem_qrSet k _).1 z.2
    set m := A.choose ω (((z : (ZMod k.N)ˣ)) : ZMod k.N)
    let f : Bool → R → Bool := fun b r =>
      A.guess ω (((z : (ZMod k.N)ˣ)) : ZMod k.N) (gmEnc (z : (ZMod k.N)ˣ) (if b then m.2 else m.1) r)
    let c : R := fun i => if m.1 i then (if m.2 i then 1 else s) else (if m.2 i then s⁻¹ else 1)
    have hc : ∀ r : R, f true (c * r) = f false r := by
      intro r
      simp only [f, if_true, Bool.false_eq_true, if_false]
      congr 1
      funext i
      unfold gmEnc gmEncBit
      rw [Pi.mul_apply]
      congr 1
      simp only [c]
      rw [hs]
      cases h1 : m.1 i <;> cases h2 : m.2 i <;> simp only [h1, h2, if_true, if_false, Bool.false_eq_true, pow_one, pow_zero, one_mul, mul_one, mul_pow] <;> (try simp only [sq]) <;> group
    rw [← count_half (Ω := Unit) f _ hc]
    congr 1; ext ⟨b, r⟩
    simp only [mem_filter, mem_univ, true_and, gmRed, f]
    have hx : IsUnit (((z : (ZMod k.N)ˣ)) : ZMod k.N) := Units.isUnit _
    rw [dif_pos hx]
    have : hx.unit = (z : (ZMod k.N)ˣ) := Units.ext rfl
    rw [this]
    cases b <;> simp [m]
  have hnum : (univ.filter (fun w : (gmRed A).Ω × {u // u ∈ qrSet k} =>
      (gmRed A).guess w.1 (((w.2 : (ZMod k.N)ˣ)) : ZMod k.N) = true)).card =
      Fintype.card A.Ω * Fintype.card Q * Fintype.card R := by
    have inner : ∀ (ω : A.Ω) (z : Q), (∑ x : Bool × R,
        if (gmRed A).guess (ω, x) (((z : (ZMod k.N)ˣ)) : ZMod k.N) = true then 1 else 0) =
        Fintype.card R := by
      intro ω z; rw [← card_filter]; exact key ω z
    rw [card_filter, Fintype.sum_prod_type]
    change (∑ x : A.Ω × Bool × R, _) = _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun ω _ => Finset.sum_comm)]
    simp only [inner, sum_const, card_univ, smul_eq_mul]; ring
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨⟨1, one_mem_qr k⟩⟩
  have hden : (Fintype.card ((gmRed A).Ω × {u // u ∈ qrSet k}) : ℝ) =
      Fintype.card A.Ω * 2 * Fintype.card R * Fintype.card Q := by
    rw [Fintype.card_prod]
    change ((Fintype.card (A.Ω × Bool × R) * Fintype.card Q : ℕ) : ℝ) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  have h1 : (0 : ℝ) < Fintype.card A.Ω := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
  have final : ∀ X : ℕ, X = Fintype.card A.Ω * Fintype.card Q * Fintype.card R →
      (X : ℝ) / (Fintype.card A.Ω * 2 * Fintype.card R * Fintype.card Q) = 1 / 2 := by
    intro X hX; subst hX; rw [div_eq_iff (by positivity)]; push_cast; ring
  rw [hden]; apply final
  convert hnum using 2
  congr

theorem gm_cpa' (ℓ : ℕ) (A : CPAAdv k.N ℓ) :
    advCPA k A = 2 * advQR k (gmRed A) := by
  unfold advCPA advQR
  rw [probQR_gmRed, probPQR_gmRed]
  rw [show (2 : ℝ) * prob (cpaWin k A) - 1 = 2 * (prob (cpaWin k A) - 1 / 2) by ring, abs_mul,
    abs_sub_comm]
  norm_num
end CityGM

open CityGM in
/-- Solution for `CityGM.gm_hom`. -/
theorem solution (k : Key) (x : (ZMod k.N)ˣ) (b₁ b₂ : Bool) (r₁ r₂ : (ZMod k.N)ˣ) :
    gmEncBit x b₁ r₁ * gmEncBit x b₂ r₂ =
        gmEncBit x (xor b₁ b₂) (r₁ * r₂ * x ^ (if b₁ && b₂ then 1 else 0)) ∧
      ∀ c₁ c₂ : (ZMod k.N)ˣ, gmDec k ((c₁ * c₂ : (ZMod k.N)ˣ) : ZMod k.N) =
        xor (gmDec k (c₁ : ZMod k.N)) (gmDec k (c₂ : ZMod k.N)) := by
  apply CityGM.gm_hom' <;> assumption
