-- Prove2me | solution 1 for GongMSD.construction_4_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:40:39.164501+00:00
-- url     : https://prove2.me/submissions/8e0e9c30-9628-4f16-b288-f34187977e71

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions
import Theorems.hex_1f.hex_c0.Thm_GongMSD_lemma_A_1
import Theorems.hex_09.hex_9e.Thm_GongMSD_gate_packaging

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace G416

abbrev F4 := BinField 2

lemma card_F4 : Fintype.card (F4) = 4 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num)

lemma two_eq_zero_F4 : (2 : F4) = 0 := by
  have := CharTwo.add_self_eq_zero (1 : F4); rw [← this]; norm_num

lemma cube_F4 (x : F4) (hx : x ≠ 0) : x ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx; rwa [card_F4] at h

lemma tr_formula (x : F4) : algebraMap (ZMod 2) (F4) (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ, Nat.card_zmod]

lemma exists_omega : ∃ ω : F4, ω ^ 2 = ω + 1 := by
  have hex : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (F4)) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, card_F4] at h1
    have h2 : ({0, 1} : Finset (F4)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ω, h0, h1⟩ := hex
  refine ⟨ω, ?_⟩
  have h3 := cube_F4 ω h0
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  have hne : ω - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h4 := (mul_eq_zero.mp hfac).resolve_left hne
  linear_combination h4 - (ω + 1) * two_eq_zero_F4

/-- The coordinate map `(a, b) ↦ a + b ω`. -/
def fω (ω : F4) (p : ZMod 2 × ZMod 2) : F4 :=
  algebraMap (ZMod 2) (F4) p.1 + algebraMap (ZMod 2) (F4) p.2 * ω

/-- Multiplication table of `GF(4)` in the basis `(1, ω)`, `ω² = ω + 1`. -/
def mulT (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

lemma fω_add (ω : F4) (p q : ZMod 2 × ZMod 2) : fω ω (p + q) = fω ω p + fω ω q := by
  simp only [fω, Prod.fst_add, Prod.snd_add, map_add]; ring

lemma fω_mul (ω : F4) (hω : ω ^ 2 = ω + 1) (p q : ZMod 2 × ZMod 2) :
    fω ω (mulT p q) = fω ω p * fω ω q := by
  simp only [fω, mulT, map_add, map_mul]
  linear_combination (-(algebraMap (ZMod 2) (F4) p.2 * algebraMap (ZMod 2) (F4) q.2)) * hω

lemma bit_sq (a : ZMod 2) : algebraMap (ZMod 2) (F4) a ^ 2 = algebraMap (ZMod 2) (F4) a := by
  rw [← map_pow]; congr 1; fin_cases a <;> rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fω_eq_zero (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    fω ω p = 0 ↔ p = 0 := by
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω; simp at hω
  have hω1 : ω ≠ 1 := by
    intro h; rw [h] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero_F4)
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    simp only [fω] at h
    rcases zmod2_cases b with rfl | rfl
    · simp only [map_zero, zero_mul, add_zero] at h
      have : a = 0 := (algebraMap (ZMod 2) (F4)).injective (by rw [h, map_zero])
      rw [this]; rfl
    · exfalso
      simp only [map_one, one_mul] at h
      rcases zmod2_cases a with rfl | rfl
      · simp only [map_zero, zero_add] at h; exact hω0 h
      · simp only [map_one] at h
        apply hω1
        have h' : ω = -1 := by linear_combination h
        rw [h', neg_eq_iff_add_eq_zero]; exact CharTwo.add_self_eq_zero 1
  · intro h; simp only [Prod.mk_eq_zero] at h; rw [h.1, h.2]; simp [fω]

lemma fω_inj (ω : F4) (hω : ω ^ 2 = ω + 1) : Function.Injective (fω ω) := by
  intro p q h
  have h2 : fω ω (p - q) = 0 := by
    have := fω_add ω (p - q) q
    rw [sub_add_cancel, h] at this
    linear_combination -this
  rw [fω_eq_zero ω hω] at h2
  exact sub_eq_zero.mp h2

lemma fω_surj (ω : F4) (hω : ω ^ 2 = ω + 1) : Function.Surjective (fω ω) := by
  have hb : Function.Bijective (fω ω) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fω_inj ω hω, ?_⟩
    rw [card_F4]; simp [Fintype.card_prod, ZMod.card]
  exact hb.2

lemma tr_fω (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) : tr (fω ω p) = p.2 := by
  apply (algebraMap (ZMod 2) (F4)).injective
  rw [tr_formula]
  simp only [fω]
  have hA := bit_sq p.1
  have hB := bit_sq p.2
  set A := algebraMap (ZMod 2) (F4) p.1
  set B := algebraMap (ZMod 2) (F4) p.2
  linear_combination hA + ω ^ 2 * hB + B * hω + (A + B * ω + A * B * ω) * two_eq_zero_F4

lemma toBit_fω (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    toBit (fω ω p ^ 3) = if p = 0 then 0 else 1 := by
  unfold toBit
  by_cases hp : p = 0
  · have h0 : fω ω p ^ 3 = 0 := by rw [(fω_eq_zero ω hω p).mpr hp]; ring
    rw [if_pos h0, if_pos hp]
  · have h0 : fω ω p ^ 3 ≠ 0 := pow_ne_zero _ (fun h => hp ((fω_eq_zero ω hω p).mp h))
    rw [if_neg h0, if_neg hp]


lemma lift_add (b d : ZMod 2) :
    liftBit 4 (b + d) = liftBit 4 b + liftBit 4 d + 2 * liftBit 4 b * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma lift_mul (b d : ZMod 2) : liftBit 4 (b * d) = liftBit 4 b * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma lift_zero : liftBit 4 (0 : ZMod 2) = 0 := by decide

lemma two_lift_add (b d : ZMod 2) : 2 * liftBit 4 (b + d) = 2 * liftBit 4 b + 2 * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma two_lift_sum {γ : Type*} (s : Finset γ) (c : γ → ZMod 2) :
    2 * ∑ i ∈ s, liftBit 4 (c i) = 2 * liftBit 4 (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftBit]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih, two_lift_add]

lemma four_z4 : (2 : ZMod 4) * 2 = 0 := by decide

lemma even_z4 (n : ZMod 4) (h : 2 * n = 0) : ∃ e : ZMod 4, n = 2 * e := by
  revert n; decide

section Cliff

variable {β : Type*} [Fintype β]

/-- Diagonal Clifford exponents mod 4. -/
def Cl (c : (β → ZMod 2) → ZMod 4) : Prop :=
  ∃ (c₀ : ZMod 4) (a : β → ZMod 4) (b : β → β → ZMod 4), ∀ w,
    c w = c₀ + ∑ j, a j * liftBit 4 (w j) + 2 * ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l)

lemma cl_iff (c : (β → ZMod 2) → ZMod 4) : IsDiagCliffordExp 4 c ↔ Cl c := by
  unfold IsDiagCliffordExp Cl
  have h1 : ((4 / 4 : ℕ) : ZMod 4) = 1 := by decide
  have h2 : ((4 / 2 : ℕ) : ZMod 4) = 2 := by decide
  simp only [h1, h2, one_mul]

lemma cl_congr {c d : (β → ZMod 2) → ZMod 4} (h : ∀ w, c w = d w) (hd : Cl d) : Cl c := by
  obtain ⟨c₀, a, b, hb⟩ := hd
  exact ⟨c₀, a, b, fun w => (h w).trans (hb w)⟩

lemma cl_const (k : ZMod 4) : Cl (fun _ : β → ZMod 2 => k) :=
  ⟨k, 0, 0, fun w => by simp⟩

lemma cl_add {c d : (β → ZMod 2) → ZMod 4} (hc : Cl c) (hd : Cl d) : Cl (fun w => c w + d w) := by
  obtain ⟨c₀, a, b, hc⟩ := hc
  obtain ⟨d₀, a', b', hd⟩ := hd
  refine ⟨c₀ + d₀, fun j => a j + a' j, fun j l => b j l + b' j l, fun w => ?_⟩
  have e1 : ∑ j, (a j + a' j) * liftBit 4 (w j) =
      ∑ j, a j * liftBit 4 (w j) + ∑ j, a' j * liftBit 4 (w j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j, ∑ l, (b j l + b' j l) * liftBit 4 (w j) * liftBit 4 (w l) =
      ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l) +
        ∑ j, ∑ l, b' j l * liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
  show c w + d w = _
  simp only []
  rw [hc w, hd w, e1, e2]; ring

lemma cl_smul (k : ZMod 4) {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) : Cl (fun w => k * c w) := by
  obtain ⟨c₀, a, b, hc⟩ := hc
  refine ⟨k * c₀, fun j => k * a j, fun j l => k * b j l, fun w => ?_⟩
  have e1 : ∑ j, (k * a j) * liftBit 4 (w j) = k * ∑ j, a j * liftBit 4 (w j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j, ∑ l, (k * b j l) * liftBit 4 (w j) * liftBit 4 (w l) =
      k * ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
  show k * c w = _
  simp only []
  rw [hc w, e1, e2]; ring

lemma cl_neg {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) : Cl (fun w => -c w) :=
  cl_congr (fun w => by ring) (cl_smul (-1) hc)

lemma cl_sub {c d : (β → ZMod 2) → ZMod 4} (hc : Cl c) (hd : Cl d) : Cl (fun w => c w - d w) :=
  cl_congr (fun w => sub_eq_add_neg _ _) (cl_add hc (cl_neg hd))

lemma cl_sum {γ : Type*} (s : Finset γ) (c : γ → (β → ZMod 2) → ZMod 4) (h : ∀ x ∈ s, Cl (c x)) :
    Cl (fun w => ∑ x ∈ s, c x w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cl_congr (fun w => by simp) (cl_const 0)
  | insert a s ha ih =>
    refine cl_congr (fun w => Finset.sum_insert ha) (cl_add (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma cl_var (j : β) : Cl (fun w : β → ZMod 2 => liftBit 4 (w j)) := by
  classical
  refine ⟨0, fun j' => if j' = j then 1 else 0, 0, fun w => ?_⟩
  simp

lemma cl_two_var_var (j l : β) :
    Cl (fun w : β → ZMod 2 => 2 * liftBit 4 (w j) * liftBit 4 (w l)) := by
  classical
  refine ⟨0, 0, fun j' l' => if j' = j then (if l' = l then 1 else 0) else 0, fun w => ?_⟩
  have : ∑ x, ∑ y, (if x = j then (if y = l then (1 : ZMod 4) else 0) else 0) *
      liftBit 4 (w x) * liftBit 4 (w y) = liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
    simp
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [this]; ring

lemma cl_two_lift_prod (t : ZMod 2) (j l : β) :
    Cl (fun w : β → ZMod 2 => 2 * liftBit 4 (t * w j * w l)) :=
  cl_congr (fun w => by rw [lift_mul, lift_mul]; ring)
    (cl_smul (liftBit 4 t) (cl_two_var_var j l))

lemma cl_lift_lin (s : Finset β) (c : β → ZMod 2) :
    Cl (fun w : β → ZMod 2 => liftBit 4 (∑ j ∈ s, c j * w j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cl_congr (fun w => by simp [liftBit]) (cl_const 0)
  | insert a s ha ih =>
    have e : ∀ w : β → ZMod 2, liftBit 4 (∑ j ∈ insert a s, c j * w j) =
        liftBit 4 (c a) * liftBit 4 (w a) + liftBit 4 (∑ j ∈ s, c j * w j) +
          ∑ l ∈ s, (liftBit 4 (c a) * liftBit 4 (c l)) * (2 * liftBit 4 (w a) * liftBit 4 (w l)) := by
      intro w
      rw [Finset.sum_insert ha, lift_add, lift_mul]
      have h2 : 2 * liftBit 4 (∑ j ∈ s, c j * w j) =
          ∑ l ∈ s, 2 * (liftBit 4 (c l) * liftBit 4 (w l)) := by
        rw [← two_lift_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by rw [lift_mul])
      have h3 : 2 * (liftBit 4 (c a) * liftBit 4 (w a)) * liftBit 4 (∑ j ∈ s, c j * w j) =
          ∑ l ∈ s, (liftBit 4 (c a) * liftBit 4 (c l)) * (2 * liftBit 4 (w a) * liftBit 4 (w l)) := by
        rw [show 2 * (liftBit 4 (c a) * liftBit 4 (w a)) * liftBit 4 (∑ j ∈ s, c j * w j) =
          (liftBit 4 (c a) * liftBit 4 (w a)) * (2 * liftBit 4 (∑ j ∈ s, c j * w j)) by ring, h2,
          Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [← h3]
    refine cl_congr e (cl_add (cl_add (cl_smul _ (cl_var a)) ih) ?_)
    exact cl_sum s _ (fun l _ => cl_smul _ (cl_two_var_var a l))

end Cliff

section F4part

lemma toBit_cube_mul (x y : F4) : toBit ((x * y) ^ 3) = toBit (x ^ 3) * toBit (y ^ 3) := by
  unfold toBit
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [if_neg (pow_ne_zero _ (mul_ne_zero hx hy)), if_neg (pow_ne_zero _ hx),
    if_neg (pow_ne_zero _ hy), one_mul]

lemma algebraMap_toBit_cube (x : F4) : algebraMap (ZMod 2) F4 (toBit (x ^ 3)) = x ^ 3 := by
  unfold toBit
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg (pow_ne_zero _ hx), map_one, cube_F4 x hx]

lemma tr_smul' (u : ZMod 2) (K : F4) : tr (algebraMap (ZMod 2) F4 u * K) = u * tr K := by
  unfold tr
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

lemma tr_add' (x y : F4) : tr (x + y) = tr x + tr y := by
  unfold tr; exact map_add _ x y

lemma tr_zero' : tr (0 : F4) = 0 := by unfold tr; exact map_zero _

lemma tr_sum' {γ : Type*} (s : Finset γ) (f : γ → F4) : tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  unfold tr; exact map_sum _ f s

lemma z2_idem (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

lemma sum_z2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

variable (ω : F4) (hω : ω ^ 2 = ω + 1)

/-- The field element `w₀ ω + w₁ ω²` of the two bits of row `a`. -/
def zz {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) : F4 :=
  algebraMap (ZMod 2) F4 (w (a, 0)) * ω + algebraMap (ZMod 2) F4 (w (a, 1)) * ω ^ 2

include hω in
lemma zz_eq_fω {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) :
    zz ω w a = fω ω (w (a, 1), w (a, 0) + w (a, 1)) := by
  unfold zz fω
  simp only [map_add]
  rw [hω]; ring

include hω in
lemma lift_toBit_zz {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) :
    liftBit 4 (toBit (zz ω w a ^ 3)) =
      liftBit 4 (w (a, 0)) + liftBit 4 (w (a, 1)) - liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) := by
  rw [zz_eq_fω ω hω, toBit_fω ω hω]
  rcases zmod2_cases (w (a, 0)) with h0 | h0 <;> rcases zmod2_cases (w (a, 1)) with h1 | h1 <;>
    rw [h0, h1] <;> decide

include hω in
lemma zz_sq {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) :
    zz ω w a ^ 2 = algebraMap (ZMod 2) F4 (w (a, 0)) * ω ^ 2 +
      algebraMap (ZMod 2) F4 (w (a, 1)) * ω := by
  unfold zz
  have hA := bit_sq (w (a, 0))
  have hB := bit_sq (w (a, 1))
  have h4 : ω ^ 4 = ω := by
    have : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
    rw [this, hω]; linear_combination hω + (ω + 1) * two_eq_zero_F4
  set A := algebraMap (ZMod 2) F4 (w (a, 0))
  set B := algebraMap (ZMod 2) F4 (w (a, 1))
  linear_combination ω ^ 2 * hA + ω ^ 4 * hB + B * h4 + A * B * ω ^ 3 * two_eq_zero_F4

/-- The pair kernel. -/
def Θ (x y c : F4) : ZMod 4 :=
  2 * liftBit 4 (toBit (x ^ 3)) * liftBit 4 (toBit (y ^ 3)) * liftBit 4 (toBit (c ^ 3)) +
    liftBit 4 (tr (x ^ 2 * y * c))

include hω in
lemma Θ_fω (p q r : ZMod 2 × ZMod 2) :
    Θ (fω ω p) (fω ω q) (fω ω r) =
      2 * liftBit 4 (if p = 0 then 0 else 1) * liftBit 4 (if q = 0 then 0 else 1) *
        liftBit 4 (if r = 0 then 0 else 1) + liftBit 4 (mulT (mulT (mulT p p) q) r).2 := by
  unfold Θ
  rw [toBit_fω ω hω, toBit_fω ω hω, toBit_fω ω hω]
  have e : fω ω p ^ 2 * fω ω q * fω ω r = fω ω (mulT (mulT (mulT p p) q) r) := by
    rw [fω_mul ω hω, fω_mul ω hω, fω_mul ω hω, sq]
  rw [e, tr_fω ω hω]

include hω in
lemma Θ_sum (x y : F4) : Θ x y 1 + Θ x y ω + Θ x y (ω ^ 2) = 0 := by
  obtain ⟨p, rfl⟩ := fω_surj ω hω x
  obtain ⟨q, rfl⟩ := fω_surj ω hω y
  have h1 : fω ω (1, 0) = 1 := by simp [fω]
  have h2 : fω ω (0, 1) = ω := by simp [fω]
  have h3 : fω ω (1, 1) = ω ^ 2 := by simp [fω]; rw [hω]; ring
  have e1 : Θ (fω ω p) (fω ω q) 1 = Θ (fω ω p) (fω ω q) (fω ω (1, 0)) := by rw [h1]
  have e2 : Θ (fω ω p) (fω ω q) ω = Θ (fω ω p) (fω ω q) (fω ω (0, 1)) := by rw [h2]
  have e3 : Θ (fω ω p) (fω ω q) (ω ^ 2) = Θ (fω ω p) (fω ω q) (fω ω (1, 1)) := by rw [h3]
  rw [e1, e2, e3, Θ_fω ω hω, Θ_fω ω hω, Θ_fω ω hω]
  clear e1 e2 e3 h1 h2 h3
  revert p q; decide

lemma Θ_zero (x y : F4) : Θ x y 0 = 0 := by
  unfold Θ; simp [toBit, tr_zero', liftBit]


include hω in
lemma cl_two_lift_tr {m : ℕ} (a b : Fin m) (c : F4) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 => 2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * c))) := by
  have e : ∀ w : Fin m × Fin 2 → ZMod 2, 2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * c)) =
      2 * liftBit 4 (tr (ω ^ 2 * ω * c) * w (a, 0) * w (b, 0)) +
      2 * liftBit 4 (tr (ω ^ 2 * ω ^ 2 * c) * w (a, 0) * w (b, 1)) +
      2 * liftBit 4 (tr (ω * ω * c) * w (a, 1) * w (b, 0)) +
      2 * liftBit 4 (tr (ω * ω ^ 2 * c) * w (a, 1) * w (b, 1)) := by
    intro w
    rw [zz_sq ω hω]
    unfold zz
    have hexp : (algebraMap (ZMod 2) F4 (w (a, 0)) * ω ^ 2 + algebraMap (ZMod 2) F4 (w (a, 1)) * ω) *
        (algebraMap (ZMod 2) F4 (w (b, 0)) * ω + algebraMap (ZMod 2) F4 (w (b, 1)) * ω ^ 2) * c =
        algebraMap (ZMod 2) F4 (w (a, 0) * w (b, 0)) * (ω ^ 2 * ω * c) +
        algebraMap (ZMod 2) F4 (w (a, 0) * w (b, 1)) * (ω ^ 2 * ω ^ 2 * c) +
        algebraMap (ZMod 2) F4 (w (a, 1) * w (b, 0)) * (ω * ω * c) +
        algebraMap (ZMod 2) F4 (w (a, 1) * w (b, 1)) * (ω * ω ^ 2 * c) := by
      simp only [map_mul]; ring
    rw [hexp, tr_add', tr_add', tr_add', tr_smul', tr_smul', tr_smul', tr_smul', two_lift_add,
      two_lift_add, two_lift_add]
    simp only [mul_comm (w (a, _) * w (b, _)) _, mul_assoc]
  refine cl_congr e (cl_add (cl_add (cl_add ?_ ?_) ?_) ?_) <;> exact cl_two_lift_prod _ _ _

include hω in
lemma group_sum {ι : Type*} [Fintype ι] (x y : F4) (c : ι → F4) :
    ∑ i, Θ x y (c i) = ∑ p : ZMod 2 × ZMod 2,
      ((Finset.univ.filter (fun i => c i = fω ω p)).card : ZMod 4) * Θ x y (fω ω p) := by
  classical
  set e := Equiv.ofBijective (fω ω) ⟨fω_inj ω hω, fω_surj ω hω⟩ with he
  have hc : ∀ i, c i = fω ω (e.symm (c i)) := by
    intro i
    have : e (e.symm (c i)) = c i := e.apply_symm_apply _
    exact this.symm
  calc ∑ i, Θ x y (c i) = ∑ i, Θ x y (fω ω (e.symm (c i))) :=
        Finset.sum_congr rfl (fun i _ => by rw [← hc i])
    _ = ∑ p, ∑ i ∈ Finset.univ.filter (fun i => e.symm (c i) = p), Θ x y (fω ω p) :=
        (Finset.sum_fiberwise' Finset.univ (fun i => e.symm (c i)) (fun p => Θ x y (fω ω p))).symm
    _ = _ := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        have hf : Finset.univ.filter (fun i => e.symm (c i) = p) =
            Finset.univ.filter (fun i => c i = fω ω p) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [hc i, h]
          · intro h; rw [h]; exact e.symm_apply_apply p
        rw [hf, Finset.sum_const, nsmul_eq_mul]

lemma fω_sum (ω : F4) {ι : Type*} (s : Finset ι) (f : ι → ZMod 2 × ZMod 2) :
    fω ω (∑ i ∈ s, f i) = ∑ i ∈ s, fω ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fω]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fω_add, ih]

lemma natCast_even (N : ℕ) (h : (N : ZMod 2) = 0) : 2 * (N : ZMod 4) = 0 := by
  rw [ZMod.natCast_eq_zero_iff] at h
  obtain ⟨t, rfl⟩ := h
  push_cast
  rw [← mul_assoc, four_z4, zero_mul]

include hω in
lemma counts_even {ι : Type*} [Fintype ι] (c : ι → F4) (hc : ∑ i, c i = 0) :
    2 * (((Finset.univ.filter (fun i => c i = fω ω (1, 0))).card : ZMod 4) -
      ((Finset.univ.filter (fun i => c i = fω ω (1, 1))).card : ZMod 4)) = 0 ∧
    2 * (((Finset.univ.filter (fun i => c i = fω ω (0, 1))).card : ZMod 4) -
      ((Finset.univ.filter (fun i => c i = fω ω (1, 1))).card : ZMod 4)) = 0 := by
  classical
  set e := Equiv.ofBijective (fω ω) ⟨fω_inj ω hω, fω_surj ω hω⟩ with he
  have hci : ∀ i, c i = fω ω (e.symm (c i)) := by
    intro i
    have : e (e.symm (c i)) = c i := e.apply_symm_apply _
    exact this.symm
  set n : ZMod 2 × ZMod 2 → ℕ := fun p => (Finset.univ.filter (fun i => c i = fω ω p)).card with hn
  have hfib : ∀ p, Finset.univ.filter (fun i => e.symm (c i) = p) =
      Finset.univ.filter (fun i => c i = fω ω p) := by
    intro p
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [hci i, h]
    · intro h; rw [h]; exact e.symm_apply_apply p
  have hsum : ∑ i, e.symm (c i) = 0 := by
    rw [← fω_eq_zero ω hω, fω_sum]
    rw [← hc]
    exact Finset.sum_congr rfl (fun i _ => (hci i).symm)
  have hsum2 : ∑ p : ZMod 2 × ZMod 2, n p • p = 0 := by
    rw [← hsum, ← Finset.sum_fiberwise' Finset.univ (fun i => e.symm (c i)) (fun p => p)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_const, hfib]
  rw [Fintype.sum_prod_type, sum_z2, sum_z2, sum_z2] at hsum2
  have h1 := congrArg Prod.fst hsum2
  have h2 := congrArg Prod.snd hsum2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  simp only [nsmul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at h1 h2
  have h4 : (4 : ZMod 4) = 0 := by decide
  constructor
  · have hh : ((n (1, 0) + n (1, 1) : ℕ) : ZMod 2) = 0 := by push_cast; exact h1
    have := natCast_even _ hh
    push_cast at this
    linear_combination this - (n (1, 1) : ZMod 4) * h4
  · have hh : ((n (0, 1) + n (1, 1) : ℕ) : ZMod 2) = 0 := by push_cast; exact h2
    have := natCast_even _ hh
    push_cast at this
    linear_combination this - (n (1, 1) : ZMod 4) * h4


include hω in
lemma pair_cl {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (a b : Fin m)
    (hab : ∑ i, G a i * G a i * G b i = 0) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 => ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i)) := by
  set c : ι → F4 := fun i => G a i * G a i * G b i with hcdef
  set n : ZMod 2 × ZMod 2 → ZMod 4 :=
    fun p => ((Finset.univ.filter (fun i => c i = fω ω p)).card : ZMod 4) with hn
  obtain ⟨h1, h2⟩ := counts_even ω hω c hab
  obtain ⟨e1, he1⟩ := even_z4 _ h1
  obtain ⟨e2, he2⟩ := even_z4 _ h2
  have hf1 : fω ω (1, 0) = 1 := by simp [fω]
  have hf2 : fω ω (0, 1) = ω := by simp [fω]
  have hf3 : fω ω (1, 1) = ω ^ 2 := by simp [fω]; rw [hω]; ring
  have hf0 : fω ω (0, 0) = 0 := by simp [fω]
  have key : ∀ w : Fin m × Fin 2 → ZMod 2,
      ∑ i, Θ (zz ω w a) (zz ω w b) (c i) =
        e1 * (2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * 1))) +
        e2 * (2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * ω))) := by
    intro w
    set x := zz ω w a
    set y := zz ω w b
    rw [group_sum ω hω x y c, Fintype.sum_prod_type, sum_z2, sum_z2, sum_z2]
    show n (0, 0) * Θ x y (fω ω (0, 0)) + n (0, 1) * Θ x y (fω ω (0, 1)) +
      (n (1, 0) * Θ x y (fω ω (1, 0)) + n (1, 1) * Θ x y (fω ω (1, 1))) = _
    rw [hf0, hf1, hf2, hf3, Θ_zero]
    have hs := Θ_sum ω hω x y
    have ht : ∀ z : F4, 2 * Θ x y z = 2 * liftBit 4 (tr (x ^ 2 * y * z)) := by
      intro z; unfold Θ
      have : (2 : ZMod 4) * 2 = 0 := four_z4
      linear_combination (liftBit 4 (toBit (x ^ 3)) * liftBit 4 (toBit (y ^ 3)) *
        liftBit 4 (toBit (z ^ 3))) * this
    have hn10 : n (1, 0) = n (1, 1) + 2 * e1 := by rw [← he1]; ring
    have hn01 : n (0, 1) = n (1, 1) + 2 * e2 := by rw [← he2]; ring
    rw [hn10, hn01]
    rw [show (n (1, 1) + 2 * e2) * Θ x y ω = n (1, 1) * Θ x y ω + e2 * (2 * Θ x y ω) by ring,
      show (n (1, 1) + 2 * e1) * Θ x y 1 = n (1, 1) * Θ x y 1 + e1 * (2 * Θ x y 1) by ring,
      ht 1, ht ω]
    linear_combination n (1, 1) * hs
  exact cl_congr key (cl_add (cl_smul _ (cl_two_lift_tr ω hω a b 1))
    (cl_smul _ (cl_two_lift_tr ω hω a b ω)))


include hω in
lemma csExp_eq {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4)
    (w : Fin m × Fin 2 → ZMod 2) :
    csExponent ω G w = ∑ i, (liftBit 4 (toBit ((∑ a, zz ω w a * G a i) ^ 3)) -
      liftBit 4 (tr (∑ a, zz ω w a * G a i))) := by
  unfold csExponent binExponent
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hcw : codeword G (fun a => bitsVal ![ω, ω ^ 2] fun j => w (a, j)) i =
      ∑ a, zz ω w a * G a i := by
    simp only [codeword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bitsVal, Fin.sum_univ_two,
      zz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [sdCoords, hcw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact gate_packaging.1 ω hω _

lemma S1_eq {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, ∑ a, liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) =
      ∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [toBit_cube_mul, lift_mul]

lemma theta_eq (x y g h : F4) :
    2 * (liftBit 4 (toBit ((x * g) ^ 3)) * liftBit 4 (toBit ((y * h) ^ 3))) +
      liftBit 4 (tr ((x * g) ^ 2 * (y * h))) = Θ x y (g * g * h) := by
  unfold Θ
  have e1 : (x * g) ^ 2 * (y * h) = x ^ 2 * y * (g * g * h) := by ring
  rw [e1, toBit_cube_mul x g, toBit_cube_mul y h, toBit_cube_mul (g * g) h, toBit_cube_mul g g,
    z2_idem]
  simp only [lift_mul]; ring

lemma pair_eq {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, 2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
        liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
      ∑ i, ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
        else 0) =
      ∑ a, ∑ b, (if a < b then ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i) else 0) := by
  rw [← Finset.sum_add_distrib]
  have hi : ∀ i, 2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
        liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
      ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
        else 0) =
      ∑ a, ∑ b, (if a < b then Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i) else 0) := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a < b
    · rw [if_pos hab, if_pos hab, if_pos hab, theta_eq]
    · rw [if_neg hab, if_neg hab, if_neg hab]; ring
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a < b
  · simp only [if_pos hab]
  · simp only [if_neg hab, Finset.sum_const_zero]

lemma triple_zero {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ) (hG : ThreeOrth G k)
    (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, 2 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else 0) = 0 := by
  have hre : ∀ i a b c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else (0 : ZMod 4)) =
      (if a < b ∧ b < c then liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i)))
        else 0) := by
    intro i a b c
    congr 2
    ring_nf
  simp_rw [hre]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : Fin m, ∑ i, ∑ b, ∑ c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i))) else (0 : ZMod 4)) =
      ∑ b, ∑ c, ∑ i, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i))) else (0 : ZMod 4)) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
  simp_rw [this, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero
    (fun c _ => ?_)))
  by_cases h : a < b ∧ b < c
  · simp only [if_pos h]
    rw [← Finset.mul_sum, two_lift_sum, ← tr_sum', ← Finset.mul_sum, hG a b c]
    rw [if_neg (fun h' => (ne_of_lt h.1) h'.1), mul_zero, tr_zero', lift_zero, mul_zero]
  · simp only [if_neg h, Finset.sum_const_zero, mul_zero]


lemma S5_cl {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 => ∑ i, liftBit 4 (tr (∑ a, zz ω w a * G a i))) := by
  refine cl_sum _ _ (fun i _ => ?_)
  set coef : Fin m × Fin 2 → ZMod 2 := fun x => tr (![ω, ω ^ 2] x.2 * G x.1 i) with hcoef
  refine cl_congr (fun w => ?_) (cl_lift_lin Finset.univ coef)
  congr 1
  rw [tr_sum', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fin.sum_univ_two]
  simp only [hcoef, zz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [add_mul, tr_add', mul_assoc, mul_assoc, tr_smul', tr_smul']
  ring

include hω in
lemma single_cl {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ) (hG : ThreeOrth G k) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 =>
      ∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) -
        ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) := by
  have hev : ∀ a : Fin m, ∃ e : ZMod 4,
      ∑ i, liftBit 4 (toBit (G a i ^ 3)) + (if a.val < k then 1 else 0) = 2 * e := by
    intro a
    apply even_z4
    have hsum : ∑ i, toBit (G a i ^ 3) = if a.val < k then 1 else 0 := by
      apply (algebraMap (ZMod 2) F4).injective
      rw [map_sum]
      simp only [algebraMap_toBit_cube]
      have := hG a a a
      simp only [true_and] at this
      rw [show (∑ i, G a i ^ 3) = ∑ i, G a i * G a i * G a i by
        exact Finset.sum_congr rfl (fun i _ => by ring), this]
      split_ifs <;> simp
    rw [mul_add, two_lift_sum, hsum]
    split_ifs <;> decide
  choose e he using hev
  have key : ∀ w : Fin m × Fin 2 → ZMod 2,
      ∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) -
        ∑ a : Fin m, (if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) =
      ∑ a, ((∑ i, liftBit 4 (toBit (G a i ^ 3))) * liftBit 4 (w (a, 0)) +
        (∑ i, liftBit 4 (toBit (G a i ^ 3))) * liftBit 4 (w (a, 1)) -
        e a * (2 * liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)))) := by
    intro w
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [lift_toBit_zz ω hω]
    have hea := he a
    split_ifs with hk
    · rw [if_pos hk] at hea
      linear_combination (-(liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)))) * hea
    · rw [if_neg hk] at hea
      linear_combination (-(liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)))) * hea
  refine cl_congr key (cl_sum _ _ (fun a _ => ?_))
  exact cl_sub (cl_add (cl_smul _ (cl_var _)) (cl_smul _ (cl_var _)))
    (cl_smul _ (cl_two_var_var _ _))

include hω in
theorem implements_of_threeOrth {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ)
    (hG : ThreeOrth G k) :
    ImplementsUpToClifford 4 (csExponent ω G)
      (fun w => ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) := by
  unfold ImplementsUpToClifford
  rw [cl_iff]
  have key : ∀ w : Fin m × Fin 2 → ZMod 2,
      csExponent ω G w -
        (∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) =
      (∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) -
        ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) +
      ∑ a, ∑ b, (if a < b then ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i) else 0) -
      ∑ i, liftBit 4 (tr (∑ a, zz ω w a * G a i)) := by
    intro w
    rw [csExp_eq ω hω G w, Finset.sum_sub_distrib]
    have hA : ∀ i, liftBit 4 (toBit ((∑ a, zz ω w a * G a i) ^ 3)) =
        ∑ a, liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) +
        2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
          liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
        ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
          else 0) +
        2 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
          liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else 0) :=
      fun i => lemma_A_1 m (fun a => zz ω w a * G a i)
    rw [Finset.sum_congr rfl (fun i _ => hA i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, S1_eq ω G w, triple_zero ω G k hG w]
    rw [show ∀ (A B C D E : ZMod 4), A + B + C + 0 - D - E = (A - E) + (B + C) - D by
      intros; ring, pair_eq ω G w]
  refine cl_congr key (cl_sub (cl_add (single_cl ω hω G k hG) ?_) (S5_cl ω G))
  refine cl_sum _ _ (fun a _ => cl_sum _ _ (fun b _ => ?_))
  by_cases hab : a < b
  · simp only [if_pos hab]
    refine pair_cl ω hω G a b ?_
    rw [hG a a b, if_neg (fun h => (ne_of_lt hab) h.2.1)]
  · simp only [if_neg hab]
    exact cl_const 0

end F4part

section Mat

variable (ω : F4) (hω : ω ^ 2 = ω + 1)

/-- The entries of `mat416` as a function of natural-number indices. -/
def gN (k r n : ℕ) : F4 :=
  if r = k then 1
  else
    if n / 2 = 0 then (if n % 2 = 0 then 0 else 1)
    else if n / 2 ≤ r then 1
    else if n / 2 = r + 1 then (if n % 2 = 0 then ω else ω ^ 2)
    else 0

lemma mat_eq (k : ℕ) (a : Fin (k + 1)) (c : Fin (2 * k + 2)) :
    mat416 ω k a c = gN ω k a.val c.val := rfl

lemma sum_range_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), f n = ∑ p ∈ Finset.range m, (f (2 * p) + f (2 * p + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

lemma sum_cols {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ c : Fin (2 * k + 2), f c.val = ∑ p ∈ Finset.range (k + 1), (f (2 * p) + f (2 * p + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => f n) (2 * k + 2),
    show 2 * k + 2 = 2 * (k + 1) by ring, sum_range_pairs]

-- row values on pairs
lemma gN_stab (k p e : ℕ) : gN ω k k (2 * p + e) = 1 := by
  unfold gN; rw [if_pos rfl]

lemma gN_p0 (k r : ℕ) (hr : r ≠ k) : gN ω k r (2 * 0) = 0 ∧ gN ω k r (2 * 0 + 1) = 1 := by
  unfold gN; simp [hr]

lemma gN_mid (k r p : ℕ) (hp1 : 1 ≤ p) (hpr : p ≤ r) :
    gN ω k r (2 * p) = 1 ∧ gN ω k r (2 * p + 1) = 1 := by
  unfold gN
  have h1 : 2 * p / 2 = p := by omega
  have h2 : (2 * p + 1) / 2 = p := by omega
  by_cases hr : r = k
  · simp [hr]
  · rw [if_neg hr, if_neg hr, h1, h2, if_neg (by omega), if_pos hpr, if_neg (by omega), if_pos hpr]
    exact ⟨rfl, rfl⟩

lemma gN_edge (k r : ℕ) (hr : r ≠ k) :
    gN ω k r (2 * (r + 1)) = ω ∧ gN ω k r (2 * (r + 1) + 1) = ω ^ 2 := by
  unfold gN
  have h1 : 2 * (r + 1) / 2 = r + 1 := by omega
  have h2 : (2 * (r + 1) + 1) / 2 = r + 1 := by omega
  have h3 : 2 * (r + 1) % 2 = 0 := by omega
  have h4 : (2 * (r + 1) + 1) % 2 = 1 := by omega
  rw [if_neg hr, if_neg hr, h1, h2, h3, h4]
  simp

lemma gN_far (k r p : ℕ) (hr : r ≠ k) (hp : r + 2 ≤ p) :
    gN ω k r (2 * p) = 0 ∧ gN ω k r (2 * p + 1) = 0 := by
  unfold gN
  have h1 : 2 * p / 2 = p := by omega
  have h2 : (2 * p + 1) / 2 = p := by omega
  rw [if_neg hr, if_neg hr, h1, h2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact ⟨rfl, rfl⟩


lemma gN_stab' (k n : ℕ) : gN ω k k n = 1 := by unfold gN; rw [if_pos rfl]

lemma gN_y0 (k r : ℕ) : gN ω k r (2 * 0 + 1) = 1 := by
  by_cases hr : r = k
  · rw [hr, gN_stab']
  · exact (gN_p0 ω k r hr).2

lemma gN_ge (k r p : ℕ) (hp1 : 1 ≤ p) (hpr : p ≤ r) :
    gN ω k r (2 * p) = 1 ∧ gN ω k r (2 * p + 1) = 1 := by
  by_cases hr : r = k
  · rw [hr, gN_stab', gN_stab']; exact ⟨rfl, rfl⟩
  · exact gN_mid ω k r p hp1 hpr

include hω in
lemma sorted_sum (k A B C : ℕ) (hAB : A ≤ B) (hBC : B ≤ C) (hC : C ≤ k) :
    ∑ p ∈ Finset.range (k + 1), (gN ω k A (2 * p) * gN ω k B (2 * p) * gN ω k C (2 * p) +
      gN ω k A (2 * p + 1) * gN ω k B (2 * p + 1) * gN ω k C (2 * p + 1)) =
      if A = B ∧ B = C ∧ A < k then 1 else 0 := by
  have h2 : (2 : F4) = 0 := two_eq_zero_F4
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω; simp at hω
  have hω3 : ω ^ 3 = 1 := cube_F4 ω hω0
  by_cases hA : A = k
  · have hB : B = k := by omega
    have hCk : C = k := by omega
    subst hB hCk hA
    rw [if_neg (by omega)]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    simp only [gN_stab']
    linear_combination h2
  have hAk : A < k := by omega
  set δ : F4 := if B = A ∧ C = A then 0 else 1 with hδ
  have hT : ∀ p ∈ Finset.range (k + 1),
      (gN ω k A (2 * p) * gN ω k B (2 * p) * gN ω k C (2 * p) +
        gN ω k A (2 * p + 1) * gN ω k B (2 * p + 1) * gN ω k C (2 * p + 1)) =
      (if p = 0 then 1 else 0) + (if p = A + 1 then δ else 0) := by
    intro p hp
    rw [Finset.mem_range] at hp
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      rw [(gN_p0 ω k A hA).1, gN_y0, gN_y0, gN_y0, if_pos rfl, if_neg (by omega)]
      ring
    by_cases hpA : p ≤ A
    · obtain ⟨a1, a2⟩ := gN_ge ω k A p hpos hpA
      obtain ⟨b1, b2⟩ := gN_ge ω k B p hpos (by omega)
      obtain ⟨c1, c2⟩ := gN_ge ω k C p hpos (by omega)
      rw [a1, a2, b1, b2, c1, c2, if_neg (by omega), if_neg (by omega)]
      linear_combination h2
    by_cases hpe : p = A + 1
    · subst hpe
      obtain ⟨a1, a2⟩ := gN_edge ω k A hA
      rw [a1, a2, if_neg (by omega), if_pos rfl, zero_add]
      by_cases hBA : B = A
      · subst hBA
        rw [a1, a2]
        by_cases hCA : C = B
        · subst hCA
          rw [a1, a2, hδ, if_pos ⟨rfl, rfl⟩]
          linear_combination (ω ^ 3 + 2) * hω3 + h2
        · obtain ⟨c1, c2⟩ := gN_ge ω k C (B + 1) (by omega) (by omega)
          rw [c1, c2, hδ, if_neg (fun h => hCA h.2)]
          linear_combination hω + ω * hω3 + ω * h2
      · obtain ⟨b1, b2⟩ := gN_ge ω k B (A + 1) (by omega) (by omega)
        obtain ⟨c1, c2⟩ := gN_ge ω k C (A + 1) (by omega) (by omega)
        rw [b1, b2, c1, c2, hδ, if_neg (fun h => hBA h.1)]
        linear_combination hω + ω * h2
    · obtain ⟨a1, a2⟩ := gN_far ω k A p hA (by omega)
      rw [a1, a2, if_neg (by omega), if_neg hpe]
      ring
  rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega))]
  by_cases hBC' : B = A ∧ C = A
  · rw [hδ, if_pos hBC', if_pos ⟨hBC'.1.symm, by omega, hAk⟩, add_zero]
  · rw [hδ, if_neg hBC', if_neg (fun h => hBC' ⟨h.1.symm, by omega⟩)]
    linear_combination h2


/-- The pair sum. -/
def Fs (k x y z : ℕ) : F4 :=
  ∑ p ∈ Finset.range (k + 1), (gN ω k x (2 * p) * gN ω k y (2 * p) * gN ω k z (2 * p) +
      gN ω k x (2 * p + 1) * gN ω k y (2 * p + 1) * gN ω k z (2 * p + 1))

lemma Fs_swap12 (k x y z : ℕ) : Fs ω k x y z = Fs ω k y x z := by
  unfold Fs; exact Finset.sum_congr rfl (fun p _ => by ring)

lemma Fs_swap23 (k x y z : ℕ) : Fs ω k x y z = Fs ω k x z y := by
  unfold Fs; exact Finset.sum_congr rfl (fun p _ => by ring)

include hω in
lemma Fs_sorted (k A B C : ℕ) (hAB : A ≤ B) (hBC : B ≤ C) (hC : C ≤ k) :
    Fs ω k A B C = if A = B ∧ B = C ∧ A < k then 1 else 0 :=
  sorted_sum ω hω k A B C hAB hBC hC

include hω in
lemma Fs_val (k A B C : ℕ) (hA : A ≤ k) (hB : B ≤ k) (hC : C ≤ k) :
    Fs ω k A B C = if A = B ∧ B = C ∧ A < k then 1 else 0 := by
  rcases le_total A B with hAB | hBA <;> rcases le_total B C with hBC | hCB <;>
    rcases le_total A C with hAC | hCA
  · exact Fs_sorted ω hω k A B C hAB hBC hC
  · exact Fs_sorted ω hω k A B C hAB hBC hC
  · rw [Fs_swap23, Fs_sorted ω hω k A C B hAC hCB hB]
    exact if_congr (by omega) rfl rfl
  · rw [Fs_swap23, Fs_swap12, Fs_sorted ω hω k C A B hCA hAB hB]
    exact if_congr (by omega) rfl rfl
  · rw [Fs_swap12, Fs_sorted ω hω k B A C hBA hAC hC]
    exact if_congr (by omega) rfl rfl
  · rw [Fs_swap12, Fs_swap23, Fs_sorted ω hω k B C A hBC hCA hA]
    exact if_congr (by omega) rfl rfl
  · rw [Fs_swap12, Fs_swap23, Fs_sorted ω hω k B C A (by omega) (by omega) hA]
    exact if_congr (by omega) rfl rfl
  · have e : Fs ω k A B C = Fs ω k C B A := by
      rw [Fs_swap12, Fs_swap23, Fs_swap12]
    rw [e, Fs_sorted ω hω k C B A hCB hBA hA]
    exact if_congr (by omega) rfl rfl

include hω in
lemma three416 (k : ℕ) : ThreeOrth (mat416 ω k) k := by
  intro a b c
  simp only [mat_eq]
  rw [show (∑ i : Fin (2 * k + 2), gN ω k a.val i.val * gN ω k b.val i.val * gN ω k c.val i.val) =
    Fs ω k a.val b.val c.val from
      sum_cols k (fun n => gN ω k a.val n * gN ω k b.val n * gN ω k c.val n)]
  rw [Fs_val ω hω k a.val b.val c.val (by omega) (by omega) (by omega)]
  simp only [Fin.ext_iff]


include hω in
lemma xgen416 (k : ℕ) (hk : 1 ≤ k) : IsXGenerator (mat416 ω k) k := by
  have h2 : (2 : F4) = 0 := two_eq_zero_F4
  refine ⟨hk, by omega, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcol : ∀ n (hn : n < 2 * k + 2), ∑ a, g a * gN ω k a.val n = 0 := by
    intro n hn
    have := congrFun hg ⟨n, hn⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa only [mat_eq] using this
  have hlast : g (Fin.last k) = 0 := by
    have h0 := hcol 0 (by omega)
    rw [Finset.sum_eq_single (Fin.last k)] at h0
    · rw [Fin.val_last, gN_stab', mul_one] at h0; exact h0
    · intro b _ hb
      have hbk : b.val ≠ k := fun h => hb (Fin.ext (by rw [h, Fin.val_last]))
      have := (gN_p0 ω k b.val hbk).1
      simp only [mul_zero] at this
      rw [this, mul_zero]
    · simp
  have hlog : ∀ r (hr : r < k), g ⟨r, by omega⟩ = 0 := by
    intro r hr
    have e1 := hcol (2 * (r + 1)) (by omega)
    have e2 := hcol (2 * (r + 1) + 1) (by omega)
    have hd : ∑ a, g a * (gN ω k a.val (2 * (r + 1)) - gN ω k a.val (2 * (r + 1) + 1)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, e1, e2, sub_zero]
    rw [Finset.sum_eq_single ⟨r, by omega⟩] at hd
    · obtain ⟨a1, a2⟩ := gN_edge ω k r (by omega)
      simp only at hd
      rw [a1, a2] at hd
      have hωω : ω - ω ^ 2 = 1 := by linear_combination -hω - h2
      rw [hωω, mul_one] at hd
      exact hd
    · intro b _ hb
      have hbr : b.val ≠ r := fun h => hb (Fin.ext h)
      by_cases hbk : b.val = k
      · rw [hbk, gN_stab', gN_stab', sub_self, mul_zero]
      by_cases hgt : r < b.val
      · obtain ⟨b1, b2⟩ := gN_ge ω k b.val (r + 1) (by omega) (by omega)
        rw [b1, b2, sub_self, mul_zero]
      · obtain ⟨b1, b2⟩ := gN_far ω k b.val (r + 1) hbk (by omega)
        rw [b1, b2, sub_self, mul_zero]
    · simp
  intro a
  by_cases hak : a.val = k
  · have : a = Fin.last k := Fin.ext (by rw [hak, Fin.val_last])
    rw [this]; exact hlast
  · have := hlog a.val (by omega)
    simpa using this

lemma orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

lemma zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

include hω in
lemma zdist416 (k : ℕ) (hk : 1 ≤ k) : zDistance (mat416 ω k) k = 2 := by
  classical
  have h2 : (2 : F4) = 0 := two_eq_zero_F4
  have hrow : ∀ c, mat416 ω k (Fin.last k) c = 1 := by
    intro c; rw [mat_eq, Fin.val_last, gN_stab']
  unfold zDistance
  have hstab : ∀ v : Fin (2 * k + 2) → F4,
      IsOrthTo v (stabSpace (mat416 ω k) k) ↔ ∑ x, v x = 0 := by
    intro v
    unfold stabSpace
    rw [orth_span]
    constructor
    · intro h
      have := h (mat416 ω k (Fin.last k)) ⟨Fin.last k, by simp, rfl⟩
      simpa [dotProduct, hrow] using this
    · rintro h _ ⟨a, ha, rfl⟩
      have : a = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      subst this
      simpa [dotProduct, hrow] using h
  apply zdist_eq _ _ 2
  · intro v h1 h2'
    rw [hstab] at h1
    by_contra hlt
    apply h2'
    have hv : v = 0 := by
      by_contra hv
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra hh; push_neg at hh; exact hv (funext hh)
      have hothers : ∀ y, y ≠ x → v y = 0 := by
        intro y hy
        by_contra hvy
        apply hlt
        unfold hammingNorm
        have : 1 < (Finset.univ.filter fun i => v i ≠ 0).card := by
          rw [Finset.one_lt_card]
          exact ⟨y, by simp [hvy], x, by simp [hx], hy⟩
        exact this
      rw [Finset.sum_eq_single x (fun y _ hy => hothers y hy) (by simp)] at h1
      exact hx h1
    rw [hv]
    intro w _; simp
  · show IsOrthTo (fun c : Fin (2 * k + 2) => if c.val < 2 then (1 : F4) else 0) _
    rw [hstab]
    rw [show (∑ x : Fin (2 * k + 2), (if x.val < 2 then (1 : F4) else 0)) =
      ∑ p ∈ Finset.range (k + 1), ((if 2 * p < 2 then (1 : F4) else 0) +
        (if 2 * p + 1 < 2 then (1 : F4) else 0)) from sum_cols k (fun n => if n < 2 then (1:F4) else 0)]
    rw [Finset.sum_eq_single 0]
    · simp only [mul_zero, zero_add, Nat.ofNat_pos, if_true, Nat.one_lt_ofNat]
      linear_combination h2
    · intro p _ hp
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    · simp
  · intro h
    have := h (mat416 ω k ⟨0, by omega⟩) (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
    simp only [dotProduct, mat_eq] at this
    rw [show (∑ x : Fin (2 * k + 2), (if x.val < 2 then (1 : F4) else 0) * gN ω k 0 x.val) =
      ∑ p ∈ Finset.range (k + 1), ((if 2 * p < 2 then (1 : F4) else 0) * gN ω k 0 (2 * p) +
        (if 2 * p + 1 < 2 then (1 : F4) else 0) * gN ω k 0 (2 * p + 1)) from
        sum_cols k (fun n => (if n < 2 then (1:F4) else 0) * gN ω k 0 n)] at this
    rw [Finset.sum_eq_single 0] at this
    · have hk0 : (0 : ℕ) ≠ k := by omega
      obtain ⟨g1, g2⟩ := gN_p0 ω k 0 hk0
      simp only [mul_zero] at g1 g2
      simp only [mul_zero, zero_add, Nat.ofNat_pos, if_true, Nat.one_lt_ofNat, one_mul, g1, g2] at this
      exact one_ne_zero this
    · intro p _ hp
      rw [if_neg (by omega), if_neg (by omega), zero_mul, zero_mul, add_zero]
    · simp
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun i : Fin (2 * k + 2) =>
        (if i.val < 2 then (1 : F4) else 0) ≠ 0) ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

end Mat

end G416

open G416 in
/-- **Construction 4.16** (`(2k+2)CS → kCS` at `d = 2`; arXiv:2608.09727v1, p. 33). For every
`k ≥ 1`, the `F_4` matrix (70) (`ω² = ω + 1`) is an X-generator matrix with `k` logical rows,
satisfies Eq. (67), transversal `CS` implements `⊗_{a<k} CS` on the logical qubit pairs up to Clifford
corrections, and its Z-distance is `2`. -/
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (k : ℕ) (hk : 1 ≤ k) :
    IsXGenerator (mat416 ω k) k ∧ ThreeOrth (mat416 ω k) k ∧
      ImplementsUpToClifford 4 (csExponent ω (mat416 ω k))
        (fun w => ∑ a : Fin (k + 1), if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) ∧
      zDistance (mat416 ω k) k = 2 := by
  exact ⟨xgen416 ω hω k hk, three416 ω hω k,
    implements_of_threeOrth ω hω (mat416 ω k) k (three416 ω hω k), zdist416 ω hω k hk⟩
