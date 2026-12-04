-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P30.commutantDimension
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:42:20.749149+00:00
-- url     : https://prove2.me/submissions/286fd2f7-b0cb-429a-9728-7d6291e6908f

import Mathlib
import Definitions.hex_39.hex_87.Def_QAlgorithms_Papers_Independent_Extend50_P30

section
noncomputable section

open scoped BigOperators ComplexConjugate Matrix
open Matrix

namespace QuantumHMMR.Dev.Comm

open QAlgorithms.Papers.Independent.Extend50.P30
open QAlgorithms.Papers.Independent.Information100.P63 (tensorPower)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {d n : ℕ} [NeZero d] [Fact (Nat.Prime d)]

/-! ### Phases -/

abbrev χ : AddChar (ZMod d) ℂ := ZMod.stdAddChar

lemma tau_sq : weylPhase d ^ 2 = χ (d := d) 1 := by
  have h := ZMod.stdAddChar_coe (N := d) 1
  rw [Int.cast_one] at h
  unfold χ
  rw [h]
  unfold weylPhase
  rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, neg_one_sq, one_pow, one_mul,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma chi_nat (k : ℕ) : χ (d := d) (k : ZMod d) = (χ (d := d) 1) ^ k := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one]

lemma chi_val (a : ZMod d) : χ (d := d) a = (weylPhase d ^ 2) ^ a.val := by
  rw [tau_sq, ← chi_nat, ZMod.natCast_zmod_val]

lemma tau_2d : weylPhase d ^ (2 * d) = 1 := by
  rw [pow_mul, tau_sq, ← chi_nat, ZMod.natCast_self, AddChar.map_zero_eq_one]

lemma tau_dd : weylPhase d ^ (d * d) = 1 := by
  rcases (Fact.out : Nat.Prime d).eq_two_or_odd' with h | h
  · have e : d * d = 2 * d := by rw [h]
    rw [e, tau_2d]
  · have h1 : weylPhase d ^ d = 1 := by
      have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
      unfold weylPhase
      rw [mul_pow, ← pow_mul, (h.mul h).neg_one_pow, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
      ring
    rw [pow_mul, h1, one_pow]

def IsTau (d : ℕ) (s : ℂ) : Prop := ∃ k : ℕ, s = weylPhase d ^ k

lemma isTau_pow (k : ℕ) : IsTau d (weylPhase d ^ k) := ⟨k, rfl⟩

lemma isTau_one : IsTau d 1 := ⟨0, (pow_zero _).symm⟩

lemma IsTau.mul {s s' : ℂ} (h : IsTau d s) (h' : IsTau d s') : IsTau d (s * s') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k + l, (pow_add _ _ _).symm⟩

lemma isTau_chi (a : ZMod d) : IsTau d (χ (d := d) a) :=
  ⟨2 * a.val, by rw [chi_val, pow_mul]⟩

lemma IsTau.norm {s : ℂ} (h : IsTau d s) : ‖s‖ = 1 := by
  obtain ⟨k, rfl⟩ := h
  have : weylPhase d ^ (2 * d) = 1 := tau_2d
  have h1 : ‖weylPhase d‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one this (mul_ne_zero two_ne_zero (NeZero.ne d))
  rw [norm_pow, h1, one_pow]

lemma IsTau.ne_zero {s : ℂ} (h : IsTau d s) : s ≠ 0 := by
  intro h0
  have := h.norm
  rw [h0, norm_zero] at this
  exact zero_ne_one this

lemma IsTau.mul_conj {s : ℂ} (h : IsTau d s) : s * conj s = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm]
  simp

lemma IsTau.inv {s : ℂ} (h : IsTau d s) : IsTau d s⁻¹ := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * (2 * d - 1), inv_eq_of_mul_eq_one_right ?_⟩
  rw [← pow_add]
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have e : k + k * (2 * d - 1) = (2 * d) * k := by
    obtain ⟨m, hm⟩ : ∃ m, 2 * d = m + 1 := ⟨2 * d - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]; ring
  rw [e, pow_mul, tau_2d, one_pow]

/-! ### Symplectic form -/

abbrev V (d n : ℕ) := DiscretePhaseSpace d n

def Bf : LinearMap.BilinForm (ZMod d) (V d n) :=
  LinearMap.mk₂ (ZMod d) (fun x y => x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun r a c => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
    (fun r a c => by
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)

lemma Bf_apply (x y : V d n) : Bf x y = x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1 := rfl

lemma Bf_self (x : V d n) : Bf x x = 0 := by
  rw [Bf_apply, dotProduct_comm, sub_self]

lemma Bf_neg (x y : V d n) : Bf x y = -Bf y x := by
  rw [Bf_apply, Bf_apply, dotProduct_comm x.1, dotProduct_comm x.2]; ring

lemma Bf_refl : (Bf (d := d) (n := n)).IsRefl := fun x y h => by
  rw [Bf_neg, h, neg_zero]

lemma Bf_left (x : V d n) (hx : ∀ y, Bf x y = 0) : x = 0 := by
  refine Prod.ext ?_ ?_
  · funext j
    have := hx (0, Pi.single j 1)
    simpa [Bf_apply] using this
  · funext j
    have := hx (Pi.single j 1, 0)
    simpa [Bf_apply] using this

lemma Bf_nondeg : (Bf (d := d) (n := n)).Nondegenerate :=
  ⟨Bf_left, fun y hy => Bf_left y fun x => Bf_refl _ _ (hy x)⟩

lemma finrank_V : Module.finrank (ZMod d) (V d n) = n + n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]

/-! ### Weyl operators -/

abbrev Op (d n : ℕ) := QuditOperator d n

def Em (x : V d n) : Op d n :=
  fun a b => if a = b + x.2 then χ (d := d) (x.1 ⬝ᵥ a) else 0

abbrev W (x : V d n) : Op d n := cyclicWeyl d n x

lemma W_eq (x : V d n) : ∃ k : ℂ, IsTau d k ∧ W x = k • Em x := by
  refine ⟨(weylPhase d ^ (∑ j, (x.1 j).val * (x.2 j).val))⁻¹, (isTau_pow _).inv, ?_⟩
  ext a b
  have hr : weylRoot d = χ (d := d) 1 := by
    have h := ZMod.stdAddChar_coe (N := d) 1
    rw [Int.cast_one] at h
    unfold χ weylRoot
    rw [h]; congr 1; push_cast; ring
  have e : weylRoot d ^ (∑ j, (x.1 j).val * (a j).val) = χ (d := d) (x.1 ⬝ᵥ a) := by
    rw [hr, ← chi_nat]
    congr 1
    simp [dotProduct]
  simp only [W, cyclicWeyl, Em, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    _root_.zpow_neg, zpow_natCast, e]

lemma Em_mul (x y : V d n) :
    Em x * Em y = χ (d := d) (-(y.1 ⬝ᵥ x.2)) • Em (x + y) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a - x.2)]
  · simp only [Em, sub_add_cancel, if_true, Matrix.smul_apply, smul_eq_mul, Prod.snd_add,
      Prod.fst_add]
    have e : (a - x.2 = b + y.2) ↔ a = b + (x.2 + y.2) := by
      rw [sub_eq_iff_eq_add, add_assoc, add_comm y.2]
    by_cases h : a = b + (x.2 + y.2)
    · rw [if_pos (e.2 h), if_pos h, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      rw [dotProduct_sub, add_dotProduct]; ring
    · rw [if_neg (mt e.1 h), if_neg h, mul_zero, mul_zero]
  · intro c _ hc
    have : ¬ a = c + x.2 := fun h => hc (by rw [h, add_sub_cancel_right])
    simp only [Em, if_neg this, zero_mul]
  · simp

lemma Em_zero : Em (0 : V d n) = 1 := by
  ext a b
  simp [Em, Matrix.one_apply]

lemma Em_unitary (x : V d n) : Em x * (Em x)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a - x.2)]
  · rw [conjTranspose_apply, Matrix.one_apply]
    simp only [Em, sub_add_cancel, if_true]
    by_cases h : a = b
    · subst h
      simp only [sub_add_cancel, if_true, RCLike.star_def]
      exact (isTau_chi _).mul_conj
    · simp [h, Ne.symm h]
  · intro c _ hc
    have : ¬ a = c + x.2 := fun h => hc (by rw [h, add_sub_cancel_right])
    simp only [Em, if_neg this, zero_mul]
  · simp

lemma W_unitary (x : V d n) : W x * (W x)ᴴ = 1 := by
  obtain ⟨k, hk, e⟩ := W_eq x
  rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Em_unitary,
    RCLike.star_def, hk.mul_conj, one_smul]

lemma W_ne (x : V d n) : W x ≠ 0 := by
  intro h
  have := W_unitary x
  rw [h, Matrix.zero_mul] at this
  exact zero_ne_one this

lemma W_zero : W (0 : V d n) = 1 := by
  ext a b
  simp [W, cyclicWeyl, Matrix.one_apply]

/-- structure constant of the Weyl operators -/
lemma W_mul_ex (x y : V d n) : ∃ b : ℂ, IsTau d b ∧ W x * W y = b • W (x + y) := by
  obtain ⟨k, hk, e⟩ := W_eq x
  obtain ⟨l, hl, e'⟩ := W_eq y
  obtain ⟨m, hm, e''⟩ := W_eq (x + y)
  refine ⟨k * l * χ (d := d) (-(y.1 ⬝ᵥ x.2)) * m⁻¹,
    ((hk.mul hl).mul (isTau_chi _)).mul hm.inv, ?_⟩
  rw [e, e', e'', Matrix.smul_mul, Matrix.mul_smul, Em_mul, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hm.ne_zero]

def β (x y : V d n) : ℂ := Classical.choose (W_mul_ex x y)

lemma β_tau (x y : V d n) : IsTau d (β x y) := (Classical.choose_spec (W_mul_ex x y)).1

lemma W_mul (x y : V d n) : W x * W y = β x y • W (x + y) :=
  (Classical.choose_spec (W_mul_ex x y)).2

lemma W_comm (x y : V d n) : W x * W y = χ (d := d) (Bf x y) • (W y * W x) := by
  obtain ⟨k, _, e⟩ := W_eq x
  obtain ⟨l, _, e'⟩ := W_eq y
  rw [e, e']
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Em_mul]
  rw [add_comm y x]
  congr 1
  have : χ (d := d) (-(y.1 ⬝ᵥ x.2)) = χ (d := d) (Bf x y) * χ (d := d) (-(x.1 ⬝ᵥ y.2)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [Bf_apply, dotProduct_comm x.2]; ring
  rw [this]; ring

lemma W_conj (y x : V d n) : W y * W x * (W y)ᴴ = χ (d := d) (Bf y x) • W x := by
  rw [W_comm, Matrix.smul_mul, Matrix.mul_assoc, W_unitary, Matrix.mul_one]

/-! ### Tensor families and the Weyl basis -/

variable {t : ℕ}

def tens (M : Fin t → Op d n) : Matrix (QuditCopies d n t) (QuditCopies d n t) ℂ :=
  fun a b => ∏ i, M i (a i) (b i)

lemma tens_mul (M N : Fin t → Op d n) : tens M * tens N = tens (fun i => M i * N i) := by
  ext a b
  simp only [tens, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun c _ => (Finset.prod_mul_distrib).symm

lemma tens_smul (c : Fin t → ℂ) (M : Fin t → Op d n) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext a b
  simp only [tens, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma tens_one : tens (fun _ : Fin t => (1 : Op d n)) = 1 := by
  ext a b
  simp only [tens, Matrix.one_apply]
  by_cases h : a = b
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tens_star (M : Fin t → Op d n) : (tens M)ᴴ = tens (fun i => (M i)ᴴ) := by
  ext a b
  simp only [tens, conjTranspose_apply, star_prod]

abbrev T (x : Fin t → V d n) := tens (fun i => W (x i))

lemma T_ne (x : Fin t → V d n) : T x ≠ 0 := by
  intro h
  have : T x * (T x)ᴴ = 1 := by
    rw [tens_star, tens_mul]
    rw [show (fun i => W (x i) * (W (x i))ᴴ) = fun _ => (1 : Op d n) from
      funext fun i => W_unitary _, tens_one]
  rw [h, Matrix.zero_mul] at this
  exact zero_ne_one this

lemma exists_chi_ne (z : V d n) (hz : z ≠ 0) : ∃ y : V d n, χ (d := d) (Bf y z) ≠ 1 := by
  obtain ⟨y, hy⟩ : ∃ y : V d n, Bf y z ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Bf_left z fun y => Bf_refl _ _ (h y))
  refine ⟨y, fun h => hy (ZMod.injective_stdAddChar ?_)⟩
  rw [AddChar.map_zero_eq_one]
  exact h

lemma char_sum (z : Fin t → V d n) (hz : z ≠ 0) :
    ∑ y : Fin t → V d n, ∏ i, χ (d := d) (Bf (y i) (z i)) = 0 := by
  let ψ : AddChar (Fin t → V d n) ℂ :=
    { toFun := fun y => ∏ i, χ (d := d) (Bf (y i) (z i))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply, map_add, LinearMap.add_apply, AddChar.map_add_eq_mul] }
  have hψ : ψ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    obtain ⟨y, hy⟩ := exists_chi_ne (z i) hi
    rw [AddChar.ne_zero_iff]
    refine ⟨Pi.single i y, ?_⟩
    change (∏ j, χ (d := d) (Bf ((Pi.single i y : Fin t → V d n) j) (z j))) ≠ 1
    rw [Finset.prod_eq_single i]
    · rwa [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, LinearMap.zero_apply, AddChar.map_zero_eq_one]
    · simp
  exact AddChar.sum_eq_zero_iff_ne_zero.2 hψ

lemma T_conj (y x : Fin t → V d n) :
    T y * T x * (T y)ᴴ = (∏ i, χ (d := d) (Bf (y i) (x i))) • T x := by
  rw [tens_star, tens_mul, tens_mul, ← tens_smul]
  congr 1
  funext i
  exact W_conj _ _

lemma T_indep : LinearIndependent ℂ (fun x : Fin t → V d n => T x) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha x0
  have key : ∑ y : Fin t → V d n, (∏ i, χ (d := d) (Bf (y i) (-x0 i))) •
      (T y * (∑ x, a x • T x) * (T y)ᴴ) = 0 := by
    rw [ha]; simp
  have e : ∀ y : Fin t → V d n, (∏ i, χ (d := d) (Bf (y i) (-x0 i))) •
      (T y * (∑ x, a x • T x) * (T y)ᴴ)
      = ∑ x, (∏ i, χ (d := d) (Bf (y i) ((x - x0) i))) • (a x • T x) := by
    intro y
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, T_conj, smul_comm (a x), smul_smul]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← AddChar.map_add_eq_mul, ← map_add, Pi.sub_apply, neg_add_eq_sub]
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_comm] at key
  rw [Finset.sum_eq_single x0] at key
  · rw [← Finset.sum_smul] at key
    have h1 : (∑ y : Fin t → V d n, ∏ i, χ (d := d) (Bf (y i) ((x0 - x0) i)))
        = (Fintype.card (Fin t → V d n) : ℂ) := by
      simp
    rw [h1, smul_eq_zero, smul_eq_zero] at key
    rcases key with h | h | h
    · exact absurd h (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    · exact h
    · exact absurd h (T_ne _)
  · intro x _ hx
    rw [← Finset.sum_smul, char_sum _ (sub_ne_zero.2 hx), zero_smul]
  · simp

def Tbasis : Module.Basis (Fin t → V d n) ℂ
    (Matrix (QuditCopies d n t) (QuditCopies d n t) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank T_indep (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    simp only [QuditCopies, QAlgorithms.Papers.Independent.Gap48.P20.Copies,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [mul_pow])

lemma Tbasis_apply (x : Fin t → V d n) : Tbasis x = T x := by
  rw [Tbasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-! ### Cliffords acting on labels -/

def Act (C : Op d n) (M : V d n ≃ₗ[ZMod d] V d n) (s : V d n → ℂ) : Prop :=
  IsClifford C ∧ ∀ x, C * W x * Cᴴ = s x • W (M x)

lemma mem_pauli (P : Op d n) :
    P ∈ cyclicPauliGroup d n ↔ ∃ s x, IsTau d s ∧ P = s • W x := by
  unfold cyclicPauliGroup
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k, x⟩, _, rfl⟩
    exact ⟨_, x, isTau_pow k, rfl⟩
  · rintro ⟨s, x, ⟨k, rfl⟩, rfl⟩
    have hN : 0 < phaseModulus d := by
      have := Nat.pos_of_ne_zero (NeZero.ne d)
      unfold phaseModulus; split <;> omega
    have h1 : weylPhase d ^ phaseModulus d = 1 := by
      unfold phaseModulus
      split
      · exact tau_2d
      · rename_i h
        rcases (Fact.out : Nat.Prime d).eq_two_or_odd' with h2 | h2
        · exact absurd (h2 ▸ even_two) h
        · have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
          unfold weylPhase
          rw [mul_pow, ← pow_mul, (h2.mul h2).neg_one_pow, ← Complex.exp_nat_mul,
            mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
          ring
    refine ⟨(k % phaseModulus d, x), Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.mod_lt _ hN), Finset.mem_univ _⟩, ?_⟩
    change weylPhase d ^ (k % phaseModulus d) • W x = _
    rw [← pow_eq_pow_mod k h1]

lemma isClifford_of (C : Op d n) (hu : C * Cᴴ = 1)
    (h : ∀ x : V d n, ∃ s y, IsTau d s ∧ C * W x * Cᴴ = s • W y) : IsClifford C := by
  refine ⟨mem_unitaryGroup_iff.2 hu, ?_⟩
  have hu' : Cᴴ * C = 1 := mul_eq_one_comm.1 hu
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro X hX
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨s, x, hs, rfl⟩ := (mem_pauli _).1 hP
    obtain ⟨s', y, hs', e⟩ := h x
    refine (mem_pauli _).2 ⟨s * s', y, hs.mul hs', ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, e, smul_smul]
  · rw [Finset.card_image_of_injective]
    intro P Q hPQ
    have := congrArg (fun X => Cᴴ * X * C) hPQ
    simp only [Matrix.mul_assoc] at this
    rwa [hu', Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hu', Matrix.one_mul, Matrix.one_mul] at this

lemma smul_W_inj {a b : ℂ} {x y : V d n} (ha : a ≠ 0) (h : a • W x = b • W y) :
    x = y ∧ a = b := by
  have hT : LinearIndependent ℂ (fun x : Fin 1 → V d n => T x) := T_indep
  have hW : LinearIndependent ℂ (fun x : V d n => W x) := by
    let L : Op d n →ₗ[ℂ] Matrix (QuditCopies d n 1) (QuditCopies d n 1) ℂ :=
      { toFun := fun M => tens (fun _ => M)
        map_add' := fun M N => by ext a b; simp [tens]
        map_smul' := fun c M => by ext a b; simp [tens] }
    refine LinearIndependent.of_comp L ?_
    exact hT.comp (fun x _ => x) (fun a b h => congrFun h 0)
  have hxy : x = y := by
    by_contra hne
    have := hW.comp ![x, y] (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hne | exact absurd h.symm hne)
    have := Fintype.linearIndependent_iff.1 this ![a, -b] (by
      simp [Fin.sum_univ_two, h]) 0
    exact ha this
  subst hxy
  refine ⟨rfl, ?_⟩
  have : (a - b) • W x = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd h' (W_ne _)

lemma Act.s_ne {C : Op d n} {M s} (h : Act C M s) (x : V d n) : s x ≠ 0 := by
  intro h0
  have e := h.2 x
  rw [h0, zero_smul] at e
  have hu : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 h.1.1
  have := congrArg (fun X => Cᴴ * X * C) e
  simp only [Matrix.mul_assoc] at this
  rw [hu, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero] at this
  exact W_ne x this

lemma conj_mul {C : Op d n} (hu : Cᴴ * C = 1) (P Q : Op d n) :
    C * (P * Q) * Cᴴ = (C * P * Cᴴ) * (C * Q * Cᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Cᴴ C, hu, Matrix.one_mul]

lemma exists_act (C : Op d n) (hC : IsClifford C) : ∃ M s, Act C M s := by
  have hu : C * Cᴴ = 1 := mem_unitaryGroup_iff.1 hC.1
  have hu' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC.1
  have h : ∀ x : V d n, ∃ s y, IsTau d s ∧ C * W x * Cᴴ = s • W y := by
    intro x
    have hx : W x ∈ cyclicPauliGroup d n :=
      (mem_pauli _).2 ⟨1, x, isTau_one, (one_smul _ _).symm⟩
    have : C * W x * Cᴴ ∈ cyclicPauliGroup d n := by
      have h := Finset.mem_image_of_mem (fun P => C * P * Cᴴ) hx
      rwa [hC.2] at h
    obtain ⟨s, y, hs, e⟩ := (mem_pauli _).1 this
    exact ⟨s, y, hs, e⟩
  choose s f hs e using h
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    have h1 : C * (W x * W y) * Cᴴ = (β x y * s (x + y)) • W (f (x + y)) := by
      rw [W_mul, Matrix.mul_smul, Matrix.smul_mul, e, smul_smul]
    have h2 : C * (W x * W y) * Cᴴ = (s x * s y * β (f x) (f y)) • W (f x + f y) := by
      rw [conj_mul hu', e, e, Matrix.smul_mul, Matrix.mul_smul, W_mul, smul_smul, smul_smul]
    exact (smul_W_inj (mul_ne_zero (β_tau _ _).ne_zero (hs _).ne_zero) (h1.symm.trans h2)).1
  let g : V d n →+ V d n := AddMonoidHom.mk' f hadd
  let L : V d n →ₗ[ZMod d] V d n := g.toZModLinearMap d
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change f x = 0 at hx
    have h1 := e x
    rw [hx, W_zero] at h1
    have h2 : W x = s x • (1 : Op d n) := by
      have := congrArg (fun X => Cᴴ * X * C) h1
      simp only [Matrix.mul_assoc] at this
      rw [hu', Matrix.mul_one, ← Matrix.mul_assoc, hu', Matrix.one_mul] at this
      rw [this, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hu']
    rw [← W_zero] at h2
    exact (smul_W_inj (a := 1) (b := s x) one_ne_zero (by rw [one_smul]; exact h2)).1
  let M := LinearEquiv.ofInjectiveEndo L hinj
  refine ⟨M, s, hC, fun x => ?_⟩
  exact e x

lemma Act.form {C : Op d n} {M s} (h : Act C M s) (x y : V d n) : Bf (M x) (M y) = Bf x y := by
  have hu' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 h.1.1
  apply ZMod.injective_stdAddChar
  have h1 : C * (W x * W y) * Cᴴ = (s x * s y) • (W (M x) * W (M y)) := by
    rw [conj_mul hu', h.2, h.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : C * (W x * W y) * Cᴴ
      = (χ (d := d) (Bf x y) * (s x * s y)) • (W (M y) * W (M x)) := by
    rw [W_comm, Matrix.mul_smul, Matrix.smul_mul, conj_mul hu', h.2, h.2, Matrix.smul_mul,
      Matrix.mul_smul]
    simp only [smul_smul]
    congr 1; ring
  rw [h1, W_comm (M x), smul_smul, W_mul, smul_smul, smul_smul] at h2
  have := (smul_W_inj (mul_ne_zero (mul_ne_zero (mul_ne_zero (h.s_ne x) (h.s_ne y))
    (isTau_chi _).ne_zero) (β_tau _ _).ne_zero) h2).2
  have h3 : s x * s y * β (M y) (M x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (h.s_ne x) (h.s_ne y)) (β_tau _ _).ne_zero
  refine mul_right_cancel₀ h3 ?_
  change χ (d := d) _ * _ = χ (d := d) _ * _
  linear_combination this

lemma act_one : Act (1 : Op d n) (LinearEquiv.refl _ _) (fun _ => 1) := by
  refine ⟨isClifford_of _ (by simp) (fun x => ⟨1, x, isTau_one, by simp⟩), fun x => by simp⟩

lemma act_pauli (y : V d n) :
    Act (W y) (LinearEquiv.refl _ _) (fun x => χ (d := d) (Bf y x)) :=
  ⟨isClifford_of _ (W_unitary y) (fun x => ⟨_, x, isTau_chi _, W_conj y x⟩),
    fun x => W_conj y x⟩

lemma isClifford_mul {C C' : Op d n} (h : IsClifford C) (h' : IsClifford C') :
    IsClifford (C * C') := by
  refine ⟨mul_mem h.1 h'.1, ?_⟩
  have e : (fun P => C * C' * P * (C * C')ᴴ)
      = (fun P => C * P * Cᴴ) ∘ (fun P => C' * P * C'ᴴ) := by
    funext P
    simp only [Function.comp, conjTranspose_mul, Matrix.mul_assoc]
  rw [e, ← Finset.image_image, h'.2, h.2]

lemma isClifford_star {C : Op d n} (h : IsClifford C) : IsClifford Cᴴ := by
  have hu' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 h.1
  refine ⟨Unitary.star_mem h.1, ?_⟩
  conv_lhs => rw [← h.2]
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := cyclicPauliGroup d n)]
  refine Finset.image_congr fun P _ => ?_
  simp only [Function.comp, conjTranspose_conjTranspose, id, Matrix.mul_assoc]
  rw [hu', Matrix.mul_one, ← Matrix.mul_assoc, hu', Matrix.one_mul]

lemma Act.mul {C C' : Op d n} {M s M' s'} (h : Act C M s) (h' : Act C' M' s') :
    Act (C * C') (M'.trans M) (fun x => s' x * s (M' x)) := by
  refine ⟨isClifford_mul h.1 h'.1, fun x => ?_⟩
  have : C * C' * W x * (C * C')ᴴ = C * (C' * W x * C'ᴴ) * Cᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [this, h'.2, Matrix.mul_smul, Matrix.smul_mul, h.2, smul_smul]
  rfl

lemma Act.inv {C : Op d n} {M s} (h : Act C M s) :
    Act Cᴴ M.symm (fun x => (s (M.symm x))⁻¹) := by
  have hu' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 h.1.1
  refine ⟨isClifford_star h.1, fun x => ?_⟩
  have e := h.2 (M.symm x)
  rw [M.apply_symm_apply] at e
  have := congrArg (fun X => Cᴴ * X * C) e
  simp only [Matrix.mul_assoc] at this
  rw [hu', Matrix.mul_one, ← Matrix.mul_assoc, hu', Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul] at this
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc]
  conv_rhs => rw [this]
  rw [smul_smul, inv_mul_cancel₀ (h.s_ne _), one_smul]

/-! ### Transvections -/

def φ (μ j : ZMod d) : ℂ := weylPhase d ^ (μ.val * j.val ^ 2)

lemma φ_tau (μ j : ZMod d) : IsTau d (φ μ j) := isTau_pow _

lemma tau_sq_mod (a s : ℕ) :
    weylPhase d ^ (a * (s % d) ^ 2) = weylPhase d ^ (a * s ^ 2) := by
  have e : a * s ^ 2 = a * (s % d) ^ 2 + ((2 * d) * (a * (s % d) * (s / d))
      + (d * d) * (a * (s / d) ^ 2)) := by
    conv_lhs => rw [← Nat.mod_add_div s d]
    ring
  rw [e, pow_add _ (a * (s % d) ^ 2), pow_add _ ((2 * d) * _), pow_mul _ (2 * d),
    pow_mul _ (d * d), tau_2d, tau_dd, one_pow, one_pow, mul_one, mul_one]

lemma φ_add (μ j k : ZMod d) : φ μ (j + k) = φ μ j * φ μ k * χ (d := d) (μ * j * k) := by
  have hc : χ (d := d) (μ * j * k) = (weylPhase d ^ 2) ^ (μ.val * j.val * k.val) := by
    rw [tau_sq, ← chi_nat]
    simp
  unfold φ
  rw [hc, ZMod.val_add, tau_sq_mod, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

lemma φ_zero (μ : ZMod d) : φ μ 0 = 1 := by
  simp [φ]

section Trans

variable (v : V d n)

def Um (j : ZMod d) : Op d n := φ (-(v.1 ⬝ᵥ v.2)) j • Em (j • v)

lemma Um_add (j k : ZMod d) : Um v j * Um v k = Um v (j + k) := by
  unfold Um
  rw [Matrix.smul_mul, Matrix.mul_smul, Em_mul, smul_smul, smul_smul, ← add_smul, φ_add]
  congr 1
  congr 2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma Um_zero : Um v 0 = 1 := by
  unfold Um
  rw [φ_zero, zero_smul, Em_zero, one_smul]

lemma Um_star (j : ZMod d) : (Um v j)ᴴ = Um v (-j) := by
  have h1 : (Um v j)ᴴ * Um v j = 1 := by
    refine mul_eq_one_comm.1 ?_
    unfold Um
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Em_unitary,
      RCLike.star_def, (φ_tau _ _).mul_conj, one_smul]
  calc (Um v j)ᴴ = (Um v j)ᴴ * (Um v j * Um v (-j)) := by
        rw [Um_add, add_neg_cancel, Um_zero, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

def Pm (k : ZMod d) : Op d n := (d : ℂ)⁻¹ • ∑ j, χ (d := d) (-(j * k)) • Um v j

lemma chi_sum (a : ZMod d) : ∑ k : ZMod d, χ (d := d) (k * a) = if a = 0 then (d : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar d)
  unfold χ
  rw [h, ZMod.card]
  split <;> simp

lemma Um_Pm (m k : ZMod d) : Um v m * Pm v k = χ (d := d) (m * k) • Pm v k := by
  unfold Pm
  rw [Matrix.mul_smul, smul_comm (χ (d := d) (m * k))]
  congr 1
  rw [Matrix.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft m) _ _ fun j => ?_
  rw [Matrix.mul_smul, Um_add, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [Equiv.coe_addLeft]
  ring

lemma sum_Pm : ∑ k, Pm v k = 1 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold Pm
  rw [← Finset.smul_sum, Finset.sum_comm]
  have : ∀ j : ZMod d, ∑ k : ZMod d, χ (d := d) (-(j * k)) • Um v j
      = (if j = 0 then (d : ℂ) else 0) • Um v j := by
    intro j
    rw [← Finset.sum_smul]
    congr 1
    have := chi_sum (-j)
    simp only [neg_eq_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Um_zero, smul_smul, inv_mul_cancel₀ hd, one_smul]

lemma Pm_star (k : ZMod d) : (Pm v k)ᴴ = Pm v k := by
  unfold Pm
  rw [conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
  rw [conjTranspose_smul, Um_star]
  simp only [Equiv.neg_apply, neg_mul, neg_neg]
  congr 1
  rw [RCLike.star_def, AddChar.map_neg_eq_conj, Complex.conj_conj]

lemma Pm_mul (k l : ZMod d) : Pm v k * Pm v l = if k = l then Pm v l else 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  conv_lhs => arg 1; unfold Pm
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have : ∀ j : ZMod d, (χ (d := d) (-(j * k)) • Um v j) * Pm v l
      = χ (d := d) (j * (l - k)) • Pm v l := by
    intro j
    rw [Matrix.smul_mul, Um_Pm, smul_smul, ← AddChar.map_add_eq_mul]
    congr 2; ring
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_smul, chi_sum, smul_smul]
  by_cases h : k = l
  · rw [if_pos h, if_pos (sub_eq_zero.2 h.symm), inv_mul_cancel₀ hd, one_smul]
  · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.1 h').symm), mul_zero, zero_smul]

lemma Um_eq_sum (m : ZMod d) : Um v m = ∑ j, χ (d := d) (m * j) • Pm v j := by
  conv_lhs => rw [← Matrix.mul_one (Um v m), ← sum_Pm v, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Um_Pm v m j

lemma Um_Em (j : ZMod d) (x : V d n) :
    Um v j * Em x = χ (d := d) (j * Bf v x) • (Em x * Um v j) := by
  unfold Um
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm (χ (d := d) (j * Bf v x))]
  congr 1
  rw [Em_mul, Em_mul, smul_smul, ← AddChar.map_add_eq_mul, add_comm x]
  congr 2
  rw [Bf_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm x.1 v.2]
  ring

lemma Pm_Em (k : ZMod d) (x : V d n) : Pm v k * Em x = Em x * Pm v (k - Bf v x) := by
  unfold Pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Um_Em, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2; ring

def Cm (μ : ZMod d) : Op d n := ∑ k, φ μ k • Pm v k

lemma Cm_star (μ : ZMod d) : (Cm v μ)ᴴ = ∑ k, conj (φ μ k) • Pm v k := by
  unfold Cm
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, Pm_star]
  rfl

lemma diag_mul (a b : ZMod d → ℂ) :
    (∑ k, a k • Pm v k) * (∑ k, b k • Pm v k) = ∑ k, (a k * b k) • Pm v k := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single k]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Pm_mul, if_pos rfl, smul_smul]
  · intro l _ hl
    rw [Matrix.smul_mul, Matrix.mul_smul, Pm_mul, if_neg (Ne.symm hl), smul_zero, smul_zero]
  · simp

lemma Cm_unitary (μ : ZMod d) : Cm v μ * (Cm v μ)ᴴ = 1 := by
  rw [Cm_star]
  unfold Cm
  rw [diag_mul, ← sum_Pm v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(φ_tau _ _).mul_conj, one_smul]

lemma Cm_conj (μ : ZMod d) (x : V d n) :
    Cm v μ * Em x * (Cm v μ)ᴴ = φ μ (Bf v x) • (Em x * Um v (μ * Bf v x)) := by
  set c := Bf v x with hc
  have h1 : Cm v μ * Em x = Em x * ∑ j, φ μ (j + c) • Pm v j := by
    unfold Cm
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight c) _ _ fun k => ?_
    rw [Matrix.smul_mul, Pm_Em, Matrix.mul_smul, ← hc]
    simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [h1, Matrix.mul_assoc, Cm_star, diag_mul, ← Matrix.mul_smul, Um_eq_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  rw [φ_add, show μ * j * c = μ * c * j by ring]
  have := (φ_tau μ j).mul_conj
  linear_combination (φ μ c * χ (d := d) (μ * c * j)) * this

lemma transvection (lam : ZMod d) :
    ∃ C M s, Act (d := d) (n := n) C M s ∧ ∀ x, M x = x + (lam * Bf x v) • v := by
  set C := Cm v (-lam) with hC
  have hu : C * Cᴴ = 1 := Cm_unitary v _
  have h : ∀ x : V d n, ∃ s, IsTau d s ∧ C * W x * Cᴴ = s • W (x + (lam * Bf x v) • v) := by
    intro x
    obtain ⟨k, hk, e⟩ := W_eq x
    have hm : -lam * Bf v x = lam * Bf x v := by rw [Bf_neg v x]; ring
    set m := lam * Bf x v with hmm
    obtain ⟨l, hl, e'⟩ := W_eq (x + m • v)
    refine ⟨k * φ (-lam) (Bf v x) * φ (-(v.1 ⬝ᵥ v.2)) m
      * χ (d := d) (-((m • v).1 ⬝ᵥ x.2)) * l⁻¹,
      (((hk.mul (φ_tau _ _)).mul (φ_tau _ _)).mul (isTau_chi _)).mul hl.inv, ?_⟩
    rw [e, e', Matrix.mul_smul, Matrix.smul_mul, hC, Cm_conj, hm]
    unfold Um
    rw [Matrix.mul_smul, Em_mul]
    simp only [smul_smul]
    congr 1
    field_simp [hl.ne_zero]
  have hCl : IsClifford C := isClifford_of C hu (fun x => by
    obtain ⟨s, hs, e⟩ := h x
    exact ⟨s, _, hs, e⟩)
  obtain ⟨M, s, hA⟩ := exists_act C hCl
  refine ⟨C, M, s, hA, fun x => ?_⟩
  obtain ⟨s', _, e⟩ := h x
  exact (smul_W_inj (hA.s_ne x) ((hA.2 x).symm.trans e)).1

end Trans

/-! ### Transitivity -/

abbrev Perp (U : Submodule (ZMod d) (V d n)) := (Bf (d := d) (n := n)).orthogonal U

lemma mem_perp (U : Submodule (ZMod d) (V d n)) (e : V d n) :
    e ∈ Perp U ↔ ∀ y ∈ U, Bf y e = 0 := Iff.rfl

lemma exists_perp (U : Submodule (ZMod d) (V d n)) {u : V d n} (hu : u ∉ U) :
    ∃ e ∈ Perp U, Bf u e ≠ 0 := by
  by_contra h
  push Not at h
  refine hu ?_
  have : u ∈ Perp (Perp U) := by
    intro e he
    exact Bf_refl _ _ (h e he)
  rwa [Perp, Perp, LinearMap.BilinForm.orthogonal_orthogonal Bf_nondeg Bf_refl] at this

lemma one_step (U : Submodule (ZMod d) (V d n)) (u w : V d n)
    (h : ∀ y ∈ U, Bf y u = Bf y w) (h0 : Bf u w ≠ 0) :
    ∃ C M s, Act C M s ∧ (∀ y ∈ U, M y = y) ∧ M u = w := by
  obtain ⟨C, M, s, hA, hM⟩ := transvection (w - u) (Bf u w)⁻¹
  refine ⟨C, M, s, hA, fun y hy => ?_, ?_⟩
  · rw [hM, map_sub, h y hy, sub_self, mul_zero, zero_smul, add_zero]
  · rw [hM, map_sub, Bf_self, sub_zero, inv_mul_cancel₀ h0, one_smul, add_sub_cancel]

lemma transitive (U : Submodule (ZMod d) (V d n)) (u w : V d n) (hu : u ∉ U) (hw : w ∉ U)
    (h : ∀ y ∈ U, Bf y u = Bf y w) :
    ∃ C M s, Act C M s ∧ (∀ y ∈ U, M y = y) ∧ M u = w := by
  by_cases h0 : Bf u w ≠ 0
  · exact one_step U u w h h0
  push Not at h0
  obtain ⟨e, he, h1, h2⟩ : ∃ e ∈ Perp U, Bf u e ≠ 0 ∧ Bf w e ≠ 0 := by
    obtain ⟨a, ha, ha'⟩ := exists_perp U hu
    obtain ⟨b, hb, hb'⟩ := exists_perp U hw
    by_cases c1 : Bf w a ≠ 0
    · exact ⟨a, ha, ha', c1⟩
    by_cases c2 : Bf u b ≠ 0
    · exact ⟨b, hb, c2, hb'⟩
    push Not at c1 c2
    refine ⟨a + b, add_mem ha hb, ?_, ?_⟩
    · rwa [map_add, c2, add_zero]
    · rwa [map_add, c1, zero_add]
  have k1 : ∀ y ∈ U, Bf y u = Bf y (u + e) := fun y hy => by
    rw [map_add, (mem_perp U e).1 he y hy, add_zero]
  have k2 : ∀ y ∈ U, Bf y (u + e) = Bf y w := fun y hy => by rw [← k1 y hy, h y hy]
  have n1 : Bf u (u + e) ≠ 0 := by rwa [map_add, Bf_self, zero_add]
  have n2 : Bf (u + e) w ≠ 0 := by
    rw [map_add, LinearMap.add_apply, h0, zero_add, Bf_neg]
    exact neg_ne_zero.2 h2
  obtain ⟨C, M, s, hA, hf, hm⟩ := one_step U u (u + e) k1 n1
  obtain ⟨C', M', s', hA', hf', hm'⟩ := one_step U (u + e) w k2 n2
  refine ⟨C' * C, M.trans M', _, hA'.mul hA, fun y hy => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hf y hy, hf' y hy]
  · rw [LinearEquiv.trans_apply, hm, hm']

lemma realize (U : Submodule (ZMod d) (V d n)) (hr : Module.finrank (ZMod d) U < n)
    (f : Module.Dual (ZMod d) U) : ∃ u, u ∉ U ∧ ∀ y : U, Bf (y : V d n) u = f y := by
  let L : V d n →ₗ[ZMod d] Module.Dual (ZMod d) U := U.subtype.dualMap ∘ₗ (Bf (d := d) (n := n)).flip
  have hL : ∀ u (y : U), L u y = Bf (y : V d n) u := fun u y => rfl
  have hker : LinearMap.ker L = Perp U := by
    ext u
    rw [LinearMap.mem_ker, mem_perp]
    constructor
    · intro h y hy
      have := LinearMap.congr_fun h ⟨y, hy⟩
      simpa [hL] using this
    · intro h
      ext y
      rw [hL, h _ y.2, LinearMap.zero_apply]
  have hperp : Module.finrank (ZMod d) (Perp U) = (n + n) - Module.finrank (ZMod d) U := by
    rw [Perp, LinearMap.BilinForm.finrank_orthogonal Bf_nondeg, finrank_V]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, hperp, finrank_V] at h1
    rw [Subspace.dual_finrank_eq]
    omega
  obtain ⟨u0, h0⟩ := hsurj f
  have hu0 : ∀ y : U, Bf (y : V d n) u0 = f y := fun y => by rw [← hL, h0]
  by_cases c : u0 ∉ U
  · exact ⟨u0, c, hu0⟩
  push Not at c
  have : ¬ Perp U ≤ U := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [hperp] at this
    omega
  obtain ⟨e, he, heU⟩ := SetLike.not_le_iff_exists.1 this
  refine ⟨u0 + e, fun h => heU ?_, fun y => ?_⟩
  · simpa using sub_mem h c
  · rw [map_add, hu0, (mem_perp U e).1 he y y.2, add_zero]

/-! ### Orbits of tuples -/

variable {m : ℕ}

def orb (m : ℕ) : Setoid (Fin m → V d n) where
  r v w := ∃ C M s, Act C M s ∧ ∀ i, M (v i) = w i
  iseqv :=
    { refl := fun v => ⟨1, _, _, act_one, fun _ => rfl⟩
      symm := by
        rintro v w ⟨C, M, s, hA, h⟩
        exact ⟨_, _, _, hA.inv, fun i => by rw [← h i, M.symm_apply_apply]⟩
      trans := by
        rintro u v w ⟨C, M, s, hA, h⟩ ⟨C', M', s', hA', h'⟩
        exact ⟨_, _, _, hA'.mul hA, fun i => by rw [LinearEquiv.trans_apply, h, h']⟩ }

abbrev Q (d n m : ℕ) [NeZero d] [Fact (Nat.Prime d)] := Quotient (orb (d := d) (n := n) m)

abbrev sp (v : Fin m → V d n) : Submodule (ZMod d) (V d n) :=
  Submodule.span (ZMod d) (Set.range v)

def rk : Q d n m → ℕ :=
  Quotient.lift (fun v => Module.finrank (ZMod d) (sp v)) (by
    rintro v w ⟨C, M, s, hA, h⟩
    have : sp w = (sp v).map (M : V d n →ₗ[ZMod d] V d n) := by
      rw [sp, sp, Submodule.map_span, ← Set.range_comp]
      congr 2
      funext i
      exact (h i).symm
    change _ = _
    rw [this, LinearEquiv.finrank_map_eq])

lemma rk_mk (v : Fin m → V d n) :
    rk (Quotient.mk (orb m) v) = Module.finrank (ZMod d) (sp v) := rfl

instance : Finite (Q d n m) := Quotient.finite _

instance : Fintype (Q d n m) := Fintype.ofFinite _

lemma orb_exact {v w : Fin m → V d n} (h : Quotient.mk (orb m) v = Quotient.mk (orb m) w) :
    ∃ C M s, Act C M s ∧ ∀ i, M (v i) = w i := Quotient.exact h

lemma orb_sound {v w : Fin m → V d n} {C M s} (h : Act C M s) (e : ∀ i, M (v i) = w i) :
    Quotient.mk (orb m) v = Quotient.mk (orb m) w := Quotient.sound ⟨C, M, s, h, e⟩

def res : Q d n (m + 1) → Q d n m :=
  Quotient.map (fun v => Fin.init v) (by
    rintro v w ⟨C, M, s, hA, h⟩
    exact ⟨C, M, s, hA, fun i => h i.castSucc⟩)

lemma sp_snoc (v : Fin m → V d n) (u : V d n) :
    sp (Fin.snoc (α := fun _ => V d n) v u) = Submodule.span (ZMod d) (insert u (Set.range v)) := by
  rw [sp, Fin.range_snoc]

lemma rank_in (v : Fin m → V d n) (u : V d n) (hu : u ∈ sp v) :
    Module.finrank (ZMod d) (sp (Fin.snoc (α := fun _ => V d n) v u))
      = Module.finrank (ZMod d) (sp v) := by
  rw [sp_snoc, Submodule.span_insert_eq_span hu]

lemma rank_out (v : Fin m → V d n) (u : V d n) (hu : u ∉ sp v) :
    Module.finrank (ZMod d) (sp (Fin.snoc (α := fun _ => V d n) v u))
      = Module.finrank (ZMod d) (sp v) + 1 := by
  rw [sp_snoc, Submodule.span_insert, sup_comm]
  have hu0 : u ≠ 0 := fun h => hu (h ▸ zero_mem _)
  have hinf : sp v ⊓ Submodule.span (ZMod d) {u} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hu0).2 hu)
  have := Submodule.finrank_sup_add_finrank_inf_eq (sp v) (Submodule.span (ZMod d) {u})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu0] at this
  exact this

open Classical in
lemma fiber_sum (hm : m < n) (o : Q d n m) (z : ℂ) :
    ∑ p ∈ Finset.univ.filter (fun p : Q d n (m + 1) => res p = o), z ^ rk p
      = (d : ℂ) ^ rk o * (z ^ rk o + z ^ (rk o + 1)) := by
  classical
  obtain ⟨v, rfl⟩ := Quotient.exists_rep o
  have hr : Module.finrank (ZMod d) (sp v) < n := by
    refine lt_of_le_of_lt ?_ hm
    exact (finrank_range_le_card (R := ZMod d) v).trans (by simp)
  have hch := realize (sp v) hr
  choose c hc1 hc2 using hch
  let g : (sp v) ⊕ Module.Dual (ZMod d) (sp v) → Q d n (m + 1) :=
    Sum.elim (fun y => Quotient.mk _ (Fin.snoc (α := fun _ => V d n) v y.1))
      (fun f => Quotient.mk _ (Fin.snoc (α := fun _ => V d n) v (c f)))
  have : Finite (Module.Dual (ZMod d) (sp v)) :=
    Finite.of_injective (fun f => (f : sp v → ZMod d)) DFunLike.coe_injective
  have : Fintype (Module.Dual (ZMod d) (sp v)) := Fintype.ofFinite _
  have : Fintype (sp v) := Fintype.ofFinite _
  -- stabilisers of v fix its span
  have fix : ∀ (M : V d n ≃ₗ[ZMod d] V d n), (∀ i, M (v i) = v i) → ∀ y ∈ sp v, M y = y := by
    intro M h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => exact map_zero M
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  have snoc_eq : ∀ a b : V d n,
      Quotient.mk (orb (m + 1)) (Fin.snoc (α := fun _ => V d n) v a)
        = Quotient.mk (orb (m + 1)) (Fin.snoc (α := fun _ => V d n) v b) →
      ∃ C M s, Act C M s ∧ (∀ y ∈ sp v, M y = y) ∧ M a = b := by
    intro a b h
    obtain ⟨C, M, s, hA, h⟩ := orb_exact h
    refine ⟨C, M, s, hA, fix M fun i => ?_, ?_⟩
    · simpa using h i.castSucc
    · simpa using h (Fin.last m)
  have ginj : Function.Injective g := by
    rintro (y | f) (y' | f') h
    · obtain ⟨C, M, s, hA, hf, hab⟩ := snoc_eq _ _ h
      rw [hf _ y.2] at hab
      rw [Subtype.ext hab]
    · obtain ⟨C, M, s, hA, hf, hab⟩ := snoc_eq _ _ h
      rw [hf _ y.2] at hab
      exact absurd (hab ▸ y.2) (hc1 f')
    · obtain ⟨C, M, s, hA, hf, hab⟩ := snoc_eq _ _ h.symm
      rw [hf _ y'.2] at hab
      exact absurd (hab ▸ y'.2) (hc1 f)
    · obtain ⟨C, M, s, hA, hf, hab⟩ := snoc_eq _ _ h
      congr 1
      ext y
      rw [← hc2 f y, ← hc2 f' y, ← hab]
      conv_rhs => rw [← hf _ y.2]
      rw [hA.form]
  have gimg : Finset.univ.filter (fun p : Q d n (m + 1) => res p = Quotient.mk (orb m) v)
      = Finset.univ.image g := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨w, rfl⟩ := Quotient.exists_rep p
      obtain ⟨C, M, s, hA, h⟩ := orb_exact (m := m) hp
      set u := M (w (Fin.last m)) with hu
      have e1 : Quotient.mk (orb (m + 1)) w
          = Quotient.mk (orb (m + 1)) (Fin.snoc (α := fun _ => V d n) v u) := by
        refine orb_sound hA fun i => ?_
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]
        | cast i => rw [Fin.snoc_castSucc]; exact h i
      by_cases c0 : u ∈ sp v
      · exact ⟨Sum.inl ⟨u, c0⟩, e1.symm⟩
      · let f : Module.Dual (ZMod d) (sp v) := (Bf (d := d) (n := n)).flip u ∘ₗ (sp v).subtype
        refine ⟨Sum.inr f, ?_⟩
        rw [e1]
        obtain ⟨C', M', s', hA', hf, hab⟩ := transitive (sp v) u (c f) c0 (hc1 f)
          (fun y hy => (hc2 f ⟨y, hy⟩).symm)
        refine (orb_sound (v := Fin.snoc (α := fun _ => V d n) v u) hA' fun i => ?_).symm
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, Fin.snoc_last]; exact hab
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hf _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro ⟨(y | f), rfl⟩
      · change Quotient.mk (orb m) (Fin.init (Fin.snoc (α := fun _ => V d n) v y.1)) = _
        rw [Fin.init_snoc]
      · change Quotient.mk (orb m) (Fin.init (Fin.snoc (α := fun _ => V d n) v (c f))) = _
        rw [Fin.init_snoc]
  rw [gimg, Finset.sum_image (fun a _ b _ h => ginj h), Fintype.sum_sum_type]
  have h1 : ∀ y : sp v, z ^ rk (g (Sum.inl y)) = z ^ Module.finrank (ZMod d) (sp v) := by
    intro y
    change z ^ Module.finrank (ZMod d) (sp (Fin.snoc (α := fun _ => V d n) v y.1)) = _
    rw [rank_in v y.1 y.2]
  have h2 : ∀ f, z ^ rk (g (Sum.inr f)) = z ^ (Module.finrank (ZMod d) (sp v) + 1) := by
    intro f
    change z ^ Module.finrank (ZMod d) (sp (Fin.snoc (α := fun _ => V d n) v (c f))) = _
    rw [rank_out v _ (hc1 f)]
  have c1 : Fintype.card (sp v) = d ^ Module.finrank (ZMod d) (sp v) := by
    rw [Module.card_eq_pow_finrank (K := ZMod d), ZMod.card]
  have c2 : Fintype.card (Module.Dual (ZMod d) (sp v)) = d ^ Module.finrank (ZMod d) (sp v) := by
    rw [Module.card_eq_pow_finrank (K := ZMod d), ZMod.card, Subspace.dual_finrank_eq]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_congr rfl fun f _ => h2 f,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, c1, c2,
    rk_mk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, mul_add]

lemma orbit_poly (hm : m ≤ n) (z : ℂ) :
    ∑ o : Q d n m, z ^ rk o = ∏ k ∈ Finset.range m, (1 + (d : ℂ) ^ k * z) := by
  induction m generalizing z with
  | zero =>
    have : Subsingleton (Q d n 0) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by rw [Subsingleton.elim x y]⟩
    let o : Q d n 0 := Quotient.mk _ Fin.elim0
    rw [Finset.range_zero, Finset.prod_empty, Fintype.sum_subsingleton _ o]
    have : rk o = 0 := by
      change Module.finrank (ZMod d) (sp (Fin.elim0 : Fin 0 → V d n)) = 0
      rw [sp, Set.range_eq_empty, Submodule.span_empty, finrank_bot]
    rw [this, pow_zero]
  | succ m ih =>
    classical
    rw [← Finset.sum_fiberwise Finset.univ (res (m := m)),
      Finset.sum_congr rfl fun o _ => fiber_sum (by omega) o z]
    have : ∀ o : Q d n m, (d : ℂ) ^ rk o * (z ^ rk o + z ^ (rk o + 1))
        = (1 + z) * ((d : ℂ) * z) ^ rk o := by
      intro o; rw [mul_pow, pow_succ]; ring
    rw [Finset.sum_congr rfl fun o _ => this o, ← Finset.mul_sum, ih (by omega),
      Finset.prod_range_succ', pow_zero, one_mul, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by rw [pow_succ, mul_assoc]

lemma card_orbits (hm : m ≤ n) : Fintype.card (Q d n m) = ∏ k ∈ Finset.range m, (d ^ k + 1) := by
  have h := orbit_poly (d := d) hm 1
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have : (Fintype.card (Q d n m) : ℂ) = ((∏ k ∈ Finset.range m, (d ^ k + 1) : ℕ) : ℂ) := by
    rw [h]
    push_cast
    exact Finset.prod_congr rfl fun k _ => add_comm _ _
  exact_mod_cast this

/-! ### The commutant -/

def full (v : Fin m → V d n) : Fin (m + 1) → V d n :=
  Fin.snoc (α := fun _ => V d n) v (-∑ i, v i)

lemma sum_full (v : Fin m → V d n) : ∑ i, full v i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [full, Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]

lemma full_map (M : V d n ≃ₗ[ZMod d] V d n) (v : Fin m → V d n) :
    full (fun i => M (v i)) = fun i => M (full v i) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [full, Fin.snoc_last, map_neg, map_sum]
  | cast i => simp only [full, Fin.snoc_castSucc]

lemma full_init (x : Fin (m + 1) → V d n) (hx : ∑ i, x i = 0) : full (Fin.init x) = x := by
  rw [Fin.sum_univ_castSucc] at hx
  unfold full
  have : -∑ i, Fin.init x i = x (Fin.last m) := neg_eq_of_add_eq_zero_right hx
  rw [this, Fin.snoc_init_self]

def S (s : V d n → ℂ) (v : Fin m → V d n) : ℂ := ∏ i, s (full v i)

lemma S_ne {C : Op d n} {M s} (h : Act C M s) (v : Fin m → V d n) : S s v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => h.s_ne _

lemma S_mul (s s' : V d n → ℂ) (M' : V d n ≃ₗ[ZMod d] V d n) (v : Fin m → V d n) :
    S (fun x => s' x * s (M' x)) v = S s' v * S s (fun i => M' (v i)) := by
  unfold S
  rw [Finset.prod_mul_distrib, full_map]

lemma S_stab {C : Op d n} {M s} (h : Act C M s) (v : Fin m → V d n) (hv : ∀ i, M (v i) = v i) :
    S s v = 1 := by
  have hu' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 h.1.1
  have mulc : ∀ x y, M x = x → M y = y → s (x + y) = s x * s y := by
    intro x y hx hy
    have h1 : C * (W x * W y) * Cᴴ = (β x y * s (x + y)) • W (x + y) := by
      rw [W_mul, Matrix.mul_smul, Matrix.smul_mul, h.2, smul_smul, map_add, hx, hy]
    have h2 : C * (W x * W y) * Cᴴ = (s x * s y * β x y) • W (x + y) := by
      rw [conj_mul hu', h.2, h.2, hx, hy, Matrix.smul_mul, Matrix.mul_smul, W_mul, smul_smul,
        smul_smul]
    have := (smul_W_inj (mul_ne_zero (β_tau _ _).ne_zero (h.s_ne _)) (h1.symm.trans h2)).2
    refine mul_left_cancel₀ (β_tau (d := d) x y).ne_zero ?_
    rw [this]; ring
  have s0 : s 0 = 1 := by
    have := mulc 0 0 (map_zero _) (map_zero _)
    rw [add_zero] at this
    exact mul_left_cancel₀ (h.s_ne (0 : V d n)) (by rw [mul_one]; exact this.symm)
  have hf : ∀ i, M (full v i) = full v i := by
    intro i
    have := congrFun (full_map M v) i
    rw [show (fun j => M (v j)) = v from funext hv] at this
    exact this.symm
  have key : ∀ A : Finset (Fin (m + 1)),
      M (∑ i ∈ A, full v i) = ∑ i ∈ A, full v i ∧
      s (∑ i ∈ A, full v i) = ∏ i ∈ A, s (full v i) := by
    intro A
    induction A using Finset.induction with
    | empty => simp [s0]
    | insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, map_add, hf a, ih.1]
      exact ⟨rfl, by rw [mulc _ _ (hf a) ih.1, ih.2]⟩
  have := (key Finset.univ).2
  rw [sum_full, s0] at this
  exact this.symm

lemma S_welldef {C₁ C₂ : Op d n} {M₁ s₁ M₂ s₂} (h₁ : Act C₁ M₁ s₁) (h₂ : Act C₂ M₂ s₂)
    (v : Fin m → V d n) (h : ∀ i, M₁ (v i) = M₂ (v i)) : S s₁ v = S s₂ v := by
  have h3 := h₂.inv.mul h₁
  have e : ∀ i, M₂.symm (M₁ (v i)) = v i := fun i => by rw [h i, M₂.symm_apply_apply]
  have := S_stab h3 v (fun i => by rw [LinearEquiv.trans_apply]; exact e i)
  rw [S_mul (fun y => (s₂ (M₂.symm y))⁻¹) s₁ M₁] at this
  have e2 : S (fun y => (s₂ (M₂.symm y))⁻¹) (fun i => M₁ (v i)) = (S s₂ v)⁻¹ := by
    rw [show (fun i => M₁ (v i)) = fun i => M₂ (v i) from funext h]
    unfold S
    rw [full_map, ← Finset.prod_inv_distrib]
    simp only [LinearEquiv.symm_apply_apply]
  rw [e2] at this
  exact (mul_inv_eq_one₀ (S_ne h₂ v)).1 this

def Lsp (d n m : ℕ) [NeZero d] [Fact (Nat.Prime d)] : Submodule ℂ ((Fin m → V d n) → ℂ) where
  carrier := {b | ∀ C M s, Act (d := d) (n := n) C M s → ∀ v, b (fun i => M (v i)) = S s v * b v}
  zero_mem' := by intro C M s _ v; simp
  add_mem' := by
    intro a b ha hb C M s h v
    simp only [Pi.add_apply, ha C M s h v, hb C M s h v, mul_add]
  smul_mem' := by
    intro c b hb C M s h v
    simp only [Pi.smul_apply, hb C M s h v, smul_eq_mul]; ring

lemma finrank_Lsp : Module.finrank ℂ (Lsp d n m) = Fintype.card (Q d n m) := by
  classical
  let F : Lsp d n m →ₗ[ℂ] (Q d n m → ℂ) :=
    { toFun := fun b q => b.1 q.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have out_rel : ∀ v : Fin m → V d n, ∃ C M s, Act C M s ∧
      ∀ i, M ((Quotient.mk (orb m) v).out i) = v i :=
    fun v => orb_exact (Quotient.out_eq _)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    apply Subtype.ext
    funext v
    obtain ⟨C, M, s, hA, h⟩ := out_rel v
    have h0 : b.1 (Quotient.mk (orb m) v).out = 0 := congrFun hb _
    have := b.2 C M s hA (Quotient.mk (orb m) v).out
    rw [h0, mul_zero, show (fun i => M ((Quotient.mk (orb m) v).out i)) = v from funext h] at this
    exact this
  have hsurj : Function.Surjective F := by
    intro f
    choose Cv Mv sv hA hv using out_rel
    let b : (Fin m → V d n) → ℂ := fun v =>
      S (sv v) (Quotient.mk (orb m) v).out * f (Quotient.mk (orb m) v)
    have hb : b ∈ Lsp d n m := by
      intro C M s h v
      have hq : Quotient.mk (orb m) (fun i => M (v i)) = Quotient.mk (orb m) v :=
        (orb_sound (v := v) h fun _ => rfl).symm
      have h1 := hA (fun i => M (v i))
      have h2 := hv (fun i => M (v i))
      change S (sv (fun i => M (v i))) _ * f _ = S s v * (S (sv v) _ * f _)
      rw [hq] at h2 ⊢
      have h3 := h.mul (hA v)
      have := S_welldef h1 h3 (Quotient.mk (orb m) v).out (fun i => by
        rw [h2 i, LinearEquiv.trans_apply, hv v i])
      rw [this, S_mul s (sv v) (Mv v),
        show (fun i => Mv v ((Quotient.mk (orb m) v).out i)) = v from funext (hv v)]
      ring
    refine ⟨⟨b, hb⟩, ?_⟩
    funext q
    change S (sv q.out) (Quotient.mk (orb m) q.out).out * f (Quotient.mk (orb m) q.out) = f q
    rw [Quotient.out_eq]
    have h2 := hv q.out
    rw [Quotient.out_eq] at h2
    have := S_welldef (hA q.out) act_one q.out (fun i => by rw [h2 i]; rfl)
    rw [this]
    simp [S]
  rw [(LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

lemma comm_iff (C : Op d n) (hC : IsClifford C) {M s} (h : Act C M s)
    (a : (Fin t → V d n) → ℂ) :
    (∑ x, a x • T x) * tensorPower t C = tensorPower t C * (∑ x, a x • T x)
      ↔ ∀ x, a (fun i => M (x i)) = (∏ i, s (x i)) * a x := by
  have hu : C * Cᴴ = 1 := mem_unitaryGroup_iff.1 hC.1
  have hu' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC.1
  have htp : tensorPower t C = tens (fun _ : Fin t => C) := rfl
  set A := ∑ x, a x • T x with hA
  set U := tensorPower t C with hU
  have h1 : U * Uᴴ = 1 := by
    rw [htp, tens_star, tens_mul, hu, tens_one]
  have h2 : Uᴴ * U = 1 := mul_eq_one_comm.1 h1
  have e1 : A * U = U * A ↔ U * A * Uᴴ = A := by
    constructor
    · intro e; rw [← e, Matrix.mul_assoc, h1, Matrix.mul_one]
    · intro e
      conv_lhs => rw [← e]
      rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hconj : ∀ x : Fin t → V d n, U * T x * Uᴴ = (∏ i, s (x i)) • T (fun i => M (x i)) := by
    intro x
    rw [htp, tens_star, tens_mul, tens_mul, ← tens_smul]
    congr 1
    funext i
    exact h.2 _
  let π : (Fin t → V d n) ≃ (Fin t → V d n) := Equiv.arrowCongr (Equiv.refl _) M.toEquiv
  have hπ : ∀ x, π x = fun i => M (x i) := fun x => rfl
  have e2 : U * A * Uᴴ = ∑ y, (a (π.symm y) * ∏ i, s (π.symm y i)) • T y := by
    rw [hA, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv π _ _ fun x => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj, smul_smul, π.symm_apply_apply, hπ]
  rw [e1, e2]
  constructor
  · intro e x
    have := (Fintype.linearIndependent_iffₛ.1 (T_indep (d := d) (n := n) (t := t)))
      _ a e (π x)
    rw [π.symm_apply_apply] at this
    rw [← hπ, ← this, mul_comm]
  · intro e
    rw [hA]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    have := e (π.symm y)
    rw [← hπ, π.apply_symm_apply] at this
    rw [this, mul_comm]

lemma finrank_comm : Module.finrank ℂ (cliffordCommutant d n (m + 1))
    = Module.finrank ℂ (Lsp d n m) := by
  classical
  let E : ((Fin (m + 1) → V d n) → ℂ) →ₗ[ℂ]
      Matrix (QuditCopies d n (m + 1)) (QuditCopies d n (m + 1)) ℂ :=
    (Tbasis (d := d) (n := n) (t := m + 1)).equivFun.symm.toLinearMap
  have hE : ∀ a, E a = ∑ x, a x • T x := by
    intro a
    change Tbasis.equivFun.symm a = _
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [Tbasis_apply]
  have Einj : Function.Injective E := (Tbasis (d := d) (n := n)).equivFun.symm.injective
  let J : Lsp d n m →ₗ[ℂ] ((Fin (m + 1) → V d n) → ℂ) :=
    { toFun := fun b x => if ∑ i, x i = 0 then b.1 (Fin.init x) else 0
      map_add' := fun a b => by
        funext x
        simp only [Submodule.coe_add, Pi.add_apply]
        split <;> simp
      map_smul' := fun c b => by
        funext x
        simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
        split <;> simp }
  have J_apply : ∀ b x, J b x = if ∑ i, x i = 0 then b.1 (Fin.init x) else 0 := fun _ _ => rfl
  have J_full : ∀ (b : Lsp d n m) v, J b (full v) = b.1 v := by
    intro b v
    rw [J_apply, if_pos (sum_full v)]
    unfold full
    rw [Fin.init_snoc]
  have Jinj : Function.Injective J := by
    intro a b h
    apply Subtype.ext
    funext v
    rw [← J_full a, ← J_full b, h]
  have hrange : LinearMap.range (E ∘ₗ J) = cliffordCommutant d n (m + 1) := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩ C hC
      obtain ⟨M, s, h⟩ := exists_act C hC
      rw [LinearMap.comp_apply, hE]
      refine (comm_iff C hC h _).2 fun x => ?_
      have hsum : ∑ i, M (x i) = 0 ↔ ∑ i, x i = 0 := by
        rw [← map_sum, LinearEquiv.map_eq_zero_iff]
      rw [J_apply, J_apply]
      by_cases hx : ∑ i, x i = 0
      · rw [if_pos hx, if_pos (hsum.2 hx)]
        have := b.2 C M s h (Fin.init x)
        change b.1 (fun i => M (Fin.init x i)) = _
        rw [this]
        unfold S
        rw [full_init x hx]
      · rw [if_neg hx, if_neg (mt hsum.1 hx), mul_zero]
    · intro A hA
      set a := (Tbasis (d := d) (n := n) (t := m + 1)).equivFun A with ha
      have hAa : E a = A := by
        change Tbasis.equivFun.symm a = A
        rw [ha, LinearEquiv.symm_apply_apply]
      have inv : ∀ C M s, Act (d := d) (n := n) C M s → ∀ x,
          a (fun i => M (x i)) = (∏ i, s (x i)) * a x := by
        intro C M s h
        refine (comm_iff C h.1 h a).1 ?_
        rw [← hE, hAa]
        exact hA C h.1
      have supp : ∀ x, ∑ i, x i ≠ 0 → a x = 0 := by
        intro x hx
        obtain ⟨y, hy⟩ := exists_chi_ne _ hx
        have := inv _ _ _ (act_pauli y) x
        have e : ∏ i, χ (d := d) (Bf y (x i)) = χ (d := d) (Bf y (∑ i, x i)) := by
          rw [map_sum]
          exact (map_prod (χ (d := d)).toMonoidHom
            (fun i => Multiplicative.ofAdd (Bf y (x i))) Finset.univ).symm
        rw [e] at this
        change a x = _ at this
        have h0 : (χ (d := d) (Bf y (∑ i, x i)) - 1) * a x = 0 := by
          rw [sub_mul, one_mul, ← this, sub_self]
        exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hy)
      have hb : (fun v => a (full v)) ∈ Lsp d n m := by
        intro C M s h v
        change a (full (fun i => M (v i))) = _
        rw [full_map, inv C M s h]
        rfl
      refine ⟨⟨_, hb⟩, ?_⟩
      rw [LinearMap.comp_apply, ← hAa]
      congr 1
      funext x
      rw [J_apply]
      split
      · next hx =>
        change a (full (Fin.init x)) = a x
        rw [full_init x hx]
      · next hx => exact (supp x hx).symm
  rw [← hrange, LinearMap.finrank_range_of_inj]
  exact Einj.comp Jinj

end QuantumHMMR.Dev.Comm

open QAlgorithms.Papers.Independent.Extend50.P30 in
theorem QAlgorithms.Papers.Independent.Extend50.P30.chk_commutantDimension (d n t : ℕ) [NeZero d] [Fact (Nat.Prime d)]
    (ht : 1 ≤ t) (hn : t - 1 ≤ n) :
    Module.finrank ℂ (cliffordCommutant d n t) = commutantCount d t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm : m ≤ n := by omega
  rw [QuantumHMMR.Dev.Comm.finrank_comm, QuantumHMMR.Dev.Comm.finrank_Lsp,
    QuantumHMMR.Dev.Comm.card_orbits hm]
  rfl

end
end

theorem solution : type_of% @QAlgorithms.Papers.Independent.Extend50.P30.chk_commutantDimension := @QAlgorithms.Papers.Independent.Extend50.P30.chk_commutantDimension
