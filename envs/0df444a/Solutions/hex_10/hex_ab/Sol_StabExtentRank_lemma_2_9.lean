-- Prove2me | solution 1 for StabExtentRank.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T23:17:08.329937+00:00
-- url     : https://prove2.me/submissions/ff39e861-f504-4dca-82d5-6403d95327e6

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_2_9` (10abbe09-3911-5989-83d9-e7b40b461db8).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_0_ne_1 : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_1_add_1 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_val_0 : ZMod.val (0 : ZMod 2) = 0 := rfl
private lemma zmod2_val_1 : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod2_eq_0_or_1 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; match v, hv with | 0, _ => left; rfl | 1, _ => right; rfl

private def toBits {n : ℕ} (f : Fin n → ZMod 2) : Bits n := fun i => decide (f i = 1)

private lemma bit_decide_eq (a : ZMod 2) : bit (decide (a = 1)) = a := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;> simp [bit, zmod2_0_ne_1]

private lemma decide_bit_eq (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> simp [bit, zmod2_0_ne_1]

private lemma I_pow_mod_four (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma prod_ite_neg_one {α : Type*} [Fintype α] (p : α → Bool) :
    (∏ i : α, if p i then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (Finset.univ.filter fun i => p i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma prod_ite_eq_zero {n : ℕ} (y z : Bits n) (f : Fin n → ℂ) :
    (∏ i : Fin n, if y i = z i then f i else 0) = if y = z then ∏ i : Fin n, f i else 0 := by
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin n, y i ≠ z i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma sigma1_factor (a b : ZMod 2) (y x : Bool) :
    sigma1 a b y x =
      Complex.I ^ (a.val * b.val) *
        (if y = xor (decide (a = 1)) x then (if decide (b = 1) && x then (-1 : ℂ) else 1) else 0) := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_eq_smul_pauliMatrix {n : ℕ} (p : PBar n) :
    ∃ c : Fin 4, pauliW p = Complex.I ^ c.val • pauliMatrix (toBits p.1) (toBits p.2) := by
  let k := (∑ i : Fin n, (p.1 i).val * (p.2 i).val) % 4
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext y x
  simp only [pauliW, pauliMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp_rw [sigma1_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, I_pow_mod_four]
  congr 1
  change (∏ i : Fin n, if y i = xor (toBits p.1 i) (x i) then (if toBits p.2 i && x i then (-1 : ℂ) else 1) else 0) = _
  rw [prod_ite_eq_zero y (fun i => xor (toBits p.1 i) (x i))]
  by_cases h : y = fun i => xor (toBits p.1 i) (x i)
  · rw [if_pos h, if_pos h]; exact prod_ite_neg_one (fun i => toBits p.2 i && x i)
  · rw [if_neg h, if_neg h]

private lemma pauliW_mem_pauliGroupSet {n : ℕ} (p : PBar n) :
    pauliW p ∈ pauliGroupSet n := by
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  exact ⟨c, toBits p.1, toBits p.2, hc⟩

private lemma pauliGroupSet_eq_pauliGroup (n : ℕ) : pauliGroupSet n = pauliGroup n := by
  ext P
  constructor
  · rintro ⟨c, a, b, rfl⟩
    let p : PBar n := (bitVec a, bitVec b)
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    have ha : toBits p.1 = a := funext fun i => decide_bit_eq (a i)
    have hb : toBits p.2 = b := funext fun i => decide_bit_eq (b i)
    rw [ha, hb] at hd
    let e : Fin 4 := ⟨(c.val + (4 - d.val)) % 4, Nat.mod_lt _ (by omega)⟩
    refine ⟨e, p, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four (e.val + d.val)]
    congr 1
    have hmod : (e.val + d.val) % 4 = c.val % 4 := by
      change ((c.val + (4 - d.val)) % 4 + d.val) % 4 = c.val % 4
      omega
    rw [hmod, ← I_pow_mod_four]
  · rintro ⟨c, p, rfl⟩
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    refine ⟨⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, toBits p.1, toBits p.2, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four]

private lemma sigma1_conj (a b : ZMod 2) (y x : Bool) :
    conj (sigma1 a b x y) = sigma1 a b y x := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_conjTranspose {n : ℕ} (p : PBar n) : (pauliW p)ᴴ = pauliW p := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, pauliW, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => sigma1_conj (p.1 i) (p.2 i) (y i) (x i)

private lemma pauliW_ne_zero {n : ℕ} (p : PBar n) : pauliW p ≠ 0 := by
  intro h
  have h0 : pauliW p (toBits p.1) (fun _ => false) = 0 := by rw [h]; rfl
  simp only [pauliW, Matrix.of_apply, toBits] at h0
  have hnz : (∏ i : Fin n, sigma1 (p.1 i) (p.2 i) (decide (p.1 i = 1)) false) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [sigma1_factor]
    simp [Complex.I_ne_zero]
  exact hnz h0

private lemma isCliffordUnitary_one (n : ℕ) : IsCliffordUnitary (1 : Op n) := by
  refine ⟨OneMemClass.one_mem _, fun P hP => ?_⟩
  simpa using hP

private lemma isCliffordUnitary_mul {n : ℕ} {U V : Op n}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    simp [star_mul, Matrix.mul_assoc]
  rw [h1]
  exact hU.2 _ (hV.2 P hP)

private lemma pauliGroupSet_finite (n : ℕ) : (pauliGroupSet n).Finite := by
  have hsub : pauliGroupSet n ⊆
      Set.range (fun t : Fin 4 × Bits n × Bits n => Complex.I ^ (t.1 : ℕ) • pauliMatrix t.2.1 t.2.2) := by
    rintro P ⟨c, a, b, rfl⟩
    exact ⟨(c, a, b), rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma isCliffordUnitary_star {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary (star U) := by
  have hU_mem := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mem' := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hstar_unitary : star U ∈ Matrix.unitaryGroup (Bits n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_star] using hU_mem'
  refine ⟨hstar_unitary, fun Q hQ => ?_⟩
  haveI : Finite (pauliGroupSet n) := (pauliGroupSet_finite n).to_subtype
  let f : pauliGroupSet n → pauliGroupSet n := fun P => ⟨U * P.1 * star U, hU.2 P.1 P.2⟩
  have hinj : Function.Injective f := by
    intro P₁ P₂ h
    have heq : U * P₁.1 * star U = U * P₂.1 * star U := congrArg Subtype.val h
    apply Subtype.ext
    have h1 := congrArg (fun M => star U * M * U) heq
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul] at h1
    simpa only [Matrix.mul_assoc, hU_mem', Matrix.mul_one] using h1
  obtain ⟨P, hP⟩ := Finite.surjective_of_injective hinj ⟨Q, hQ⟩
  have hQeq : U * P.1 * star U = Q := congrArg Subtype.val hP
  have hres : star U * Q * star (star U) = P.1 := by
    rw [← hQeq, star_star]
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU_mem', Matrix.mul_one]
  rw [hres]
  exact P.2

private lemma isSignedPauli_conj {n : ℕ} {U g : Op n}
    (hU : IsCliffordUnitary U) (hg : IsSignedPauli g) :
    IsSignedPauli (Uᴴ * g * U) := by
  obtain ⟨p, hp⟩ := hg
  have hg_mem : g ∈ pauliGroupSet n := by
    rw [pauliGroupSet_eq_pauliGroup]
    rcases hp with rfl | rfl
    · exact ⟨0, p, by simp⟩
    · exact ⟨2, p, by simp [Complex.I_sq]⟩
  have hg_herm : gᴴ = g := by
    rcases hp with rfl | rfl
    · exact pauliW_conjTranspose p
    · rw [Matrix.conjTranspose_neg, pauliW_conjTranspose]
  have hstar := isCliffordUnitary_star hU
  have hconj_mem : Uᴴ * g * U ∈ pauliGroup n := by
    rw [← pauliGroupSet_eq_pauliGroup]
    simpa [Matrix.star_eq_conjTranspose, star_star] using hstar.2 g hg_mem
  obtain ⟨c, q, hcq⟩ := hconj_mem
  have hconj_herm : (Uᴴ * g * U)ᴴ = Uᴴ * g * U := by
    simp [Matrix.conjTranspose_mul, hg_herm, Matrix.mul_assoc]
  have hphase : conj (Complex.I ^ c.val) = Complex.I ^ c.val := by
    have h1 : conj (Complex.I ^ c.val) • pauliW q = Complex.I ^ c.val • pauliW q := by
      calc conj (Complex.I ^ c.val) • pauliW q
          = (Complex.I ^ c.val • pauliW q)ᴴ := by rw [Matrix.conjTranspose_smul, pauliW_conjTranspose]; rfl
        _ = (Uᴴ * g * U)ᴴ := by rw [← hcq]
        _ = Uᴴ * g * U := hconj_herm
        _ = Complex.I ^ c.val • pauliW q := hcq
    have hne : ∃ y x, pauliW q y x ≠ 0 := by
      by_contra hall; push Not at hall
      exact pauliW_ne_zero q (Matrix.ext hall)
    rcases hne with ⟨y, x, hyx⟩
    have h2 : conj (Complex.I ^ c.val) * pauliW q y x = Complex.I ^ c.val * pauliW q y x := by
      simpa using congrArg (fun M : Op n => M y x) h1
    exact mul_right_cancel₀ hyx h2
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨q, Or.inl (by simpa using hcq)⟩
  | 1, _ =>
    exfalso
    simp only [pow_one, Complex.conj_I] at hphase
    have := congrArg Complex.im hphase; norm_num at this
  | 2, _ => exact ⟨q, Or.inr (by simpa [Complex.I_sq] using hcq)⟩
  | 3, _ =>
    exfalso
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
    rw [h3, map_neg, Complex.conj_I, neg_neg] at hphase
    have := congrArg Complex.im hphase; norm_num at this

/-! ### Elementary Clifford gates: `H_gate`, `S_gate`, `fanoutCNOT` -/

private lemma sum_bits_update {n : ℕ} (i₀ : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z : Bits n, (¬ ∀ j, j ≠ i₀ → z j = x j) → f z = 0) :
    (∑ z : Bits n, f z) = f (Function.update x i₀ false) + f (Function.update x i₀ true) := by
  have hne : Function.update x i₀ false ≠ Function.update x i₀ true := by
    intro h; have := congrFun h i₀; simp at this
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x i₀ false, Function.update x i₀ true} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hz0 : z i₀
    · left; ext j; by_cases hj : j = i₀
      · subst hj; simp [hz0]
      · simp [hj, hall j hj]
    · right; ext j; by_cases hj : j = i₀
      · subst hj; simp [hz0]
      · simp [hj, hall j hj]

private noncomputable def hGate {n : ℕ} (i₀ : Fin n) : Op n :=
  Matrix.of fun y x =>
    if ∀ j, j ≠ i₀ → y j = x j then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if y i₀ && x i₀ then -1 else 1)
    else 0

private lemma hGate_conjTranspose {n : ℕ} (i₀ : Fin n) : (hGate i₀)ᴴ = hGate i₀ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, hGate, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i₀ → x j = y j
  · have h' : ∀ j, j ≠ i₀ → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h, if_pos h']
    cases y i₀ <;> cases x i₀ <;> simp
  · have h' : ¬ ∀ j, j ≠ i₀ → y j = x j := fun hh => h fun j hj => (hh j hj).symm
    rw [if_neg h, if_neg h', star_zero]

private lemma hGate_unitary {n : ℕ} (i₀ : Fin n) : hGate i₀ ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, hGate_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hother : ∀ j, j ≠ i₀ → y j = x j
  · rw [sum_bits_update i₀ x _ (fun z hz => by
      simp only [hGate, Matrix.of_apply]
      rw [if_neg hz, mul_zero])]
    have hf1 : ∀ j, j ≠ i₀ → y j = Function.update x i₀ false j := fun j hj => by simp [hj, hother j hj]
    have hf2 : ∀ j, j ≠ i₀ → Function.update x i₀ false j = x j := fun j hj => by simp [hj]
    have ht1 : ∀ j, j ≠ i₀ → y j = Function.update x i₀ true j := fun j hj => by simp [hj, hother j hj]
    have ht2 : ∀ j, j ≠ i₀ → Function.update x i₀ true j = x j := fun j hj => by simp [hj]
    simp only [hGate, Matrix.of_apply, Function.update_self]
    rw [if_pos hf1, if_pos hf2, if_pos ht1, if_pos ht2]
    have hsq : (Complex.ofReal ((Real.sqrt 2)⁻¹)) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    by_cases hbit : y i₀ = x i₀
    · have heq : y = x := funext fun j => by by_cases hj : j = i₀; { subst hj; exact hbit }; exact hother j hj
      rw [if_pos heq, hbit]
      cases x i₀ <;>
        (simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_div];
         ring_nf; rw [hsq]; norm_num)
    · have hne : y ≠ x := fun h => hbit (congrFun h i₀)
      rw [if_neg hne]
      cases hy : y i₀ <;> cases hx : x i₀ <;> simp_all
  · have hne : y ≠ x := fun h => hother (fun j _ => congrFun h j)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro z _
    simp only [hGate, Matrix.of_apply]
    by_cases hz : ∀ j, j ≠ i₀ → y j = z j
    · have hz' : ¬ ∀ j, j ≠ i₀ → z j = x j := fun hzx => hother (fun j hj => (hz j hj).trans (hzx j hj))
      rw [if_neg hz', mul_zero]
    · rw [if_neg hz, zero_mul]

private lemma hGate_isClifford {n : ℕ} (i₀ : Fin n) : IsCliffordUnitary (hGate i₀) := by
  refine ⟨hGate_unitary i₀, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, hGate_conjTranspose]
  let c' : Fin 4 := ⟨(c.val + (if a i₀ && b i₀ then 2 else 0)) % 4, Nat.mod_lt _ (by omega)⟩
  let a' : Bits n := Function.update a i₀ (b i₀)
  let b' : Bits n := Function.update b i₀ (a i₀)
  refine ⟨c', a', b', ?_⟩
  have hphase : Complex.I ^ c'.val = Complex.I ^ c.val * (if a i₀ && b i₀ then (-1 : ℂ) else 1) := by
    change Complex.I ^ ((c.val + (if a i₀ && b i₀ then 2 else 0)) % 4) = _
    rw [← I_pow_mod_four, pow_add]
    cases a i₀ <;> cases b i₀ <;> simp [Complex.I_sq]
  rw [hphase, mul_smul]
  congr 1
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hother : ∀ j, j ≠ i₀ → y j = xor (a j) (x j)
  · have hsum1 :
        ∑ z : Bits n, (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w z) * hGate i₀ z x =
        (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ false)) *
          hGate i₀ (Function.update x i₀ false) x +
        (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ true)) *
          hGate i₀ (Function.update x i₀ true) x := by
      exact sum_bits_update i₀ x _ (fun z hz => by
        simp only [hGate, Matrix.of_apply]
        rw [if_neg hz, mul_zero])
    rw [hsum1]
    have hinner : ∀ bx : Bool,
        ∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ bx) =
          hGate i₀ y (Function.update y i₀ false) * pauliMatrix a b (Function.update y i₀ false) (Function.update x i₀ bx) +
          hGate i₀ y (Function.update y i₀ true) * pauliMatrix a b (Function.update y i₀ true) (Function.update x i₀ bx) := by
      intro bx
      exact sum_bits_update i₀ y _ (fun w hw => by
        simp only [hGate, Matrix.of_apply]
        rw [if_neg (fun h => hw fun j hj => (h j hj).symm), zero_mul])
    rw [hinner false, hinner true]
    have hP_eval : ∀ by_ bx : Bool,
        pauliMatrix a b (Function.update y i₀ by_) (Function.update x i₀ bx) =
          (if by_ = xor (a i₀) bx then (if b i₀ && bx then (-1 : ℂ) else 1) else 0) *
          (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) := by
      intro by_ bx
      simp only [pauliMatrix, Matrix.of_apply]
      have hcond : (Function.update y i₀ by_ = fun i => xor (a i) (Function.update x i₀ bx i)) ↔
          by_ = xor (a i₀) bx := by
        constructor
        · intro h; simpa using congrFun h i₀
        · intro h; ext j; by_cases hj : j = i₀
          · subst hj; simpa using h
          · simp [hj, hother j hj]
      rw [← prod_ite_neg_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      by_cases hc : by_ = xor (a i₀) bx
      · rw [if_pos (hcond.mpr hc), if_pos hc, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul]
    rw [hP_eval false false, hP_eval true false, hP_eval false true, hP_eval true true]
    have hR : pauliMatrix a' b' y x =
        (if y i₀ = xor (b i₀) (x i₀) then (if a i₀ && x i₀ then (-1 : ℂ) else 1) else 0) *
        (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) := by
      simp only [pauliMatrix, Matrix.of_apply, a', b']
      have hcond : (y = fun i => xor (Function.update a i₀ (b i₀) i) (x i)) ↔ y i₀ = xor (b i₀) (x i₀) := by
        constructor
        · intro h; simpa using congrFun h i₀
        · intro h; ext j; by_cases hj : j = i₀
          · subst hj; simpa using h
          · simp [hj, hother j hj]
      rw [← prod_ite_neg_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      by_cases hc : y i₀ = xor (b i₀) (x i₀)
      · rw [if_pos (hcond.mpr hc), if_pos hc, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul]
    rw [hR]
    have hyf : ∀ j, j ≠ i₀ → y j = Function.update y i₀ false j := fun j hj => by simp [hj]
    have hyt : ∀ j, j ≠ i₀ → y j = Function.update y i₀ true j := fun j hj => by simp [hj]
    have hxf : ∀ j, j ≠ i₀ → Function.update x i₀ false j = x j := fun j hj => by simp [hj]
    have hxt : ∀ j, j ≠ i₀ → Function.update x i₀ true j = x j := fun j hj => by simp [hj]
    simp only [hGate, Matrix.of_apply, Function.update_self, one_div]
    rw [if_pos hyf, if_pos hyt, if_pos hxf, if_pos hxt]
    have hsq : (Complex.ofReal ((Real.sqrt 2)⁻¹)) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    cases ha : a i₀ <;> cases hb : b i₀ <;> cases hy : y i₀ <;> cases hx : x i₀ <;>
      (simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        mul_neg, neg_mul];
       ring_nf;
       try rw [hsq];
       try ring)
  · have hR0 : pauliMatrix a' b' y x = 0 := by
      simp only [pauliMatrix, Matrix.of_apply, a', b']
      rw [if_neg]
      intro h; apply hother; intro j hj
      simpa [hj] using congrFun h j
    rw [hR0, mul_zero]
    apply Finset.sum_eq_zero; intro z _
    by_cases hzx : ∀ j, j ≠ i₀ → z j = x j
    · rw [Finset.sum_eq_zero, zero_mul]; intro w _
      by_cases hyw : ∀ j, j ≠ i₀ → y j = w j
      · have hpw : pauliMatrix a b w z = 0 := by
          simp only [pauliMatrix, Matrix.of_apply]; rw [if_neg]
          intro h; apply hother; intro j hj
          rw [hyw j hj, congrFun h j, hzx j hj]
        rw [hpw, mul_zero]
      · simp only [hGate, Matrix.of_apply, if_neg hyw, zero_mul]
    · simp only [hGate, Matrix.of_apply, if_neg hzx, mul_zero]

private noncomputable def sGate {n : ℕ} (i₀ : Fin n) (d : Fin 4) : Op n :=
  Matrix.of fun y x => if y = x then (if x i₀ then Complex.I ^ d.val else 1) else 0

private lemma sGate_conjTranspose {n : ℕ} (i₀ : Fin n) (d : Fin 4) :
    (sGate i₀ d)ᴴ = Matrix.of fun y x => if y = x then (if x i₀ then conj (Complex.I ^ d.val) else 1) else 0 := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, sGate, Matrix.of_apply]
  by_cases h : x = y
  · subst h; cases x i₀ <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

private lemma I_pow_mul_conj (k : ℕ) : Complex.I ^ k * conj (Complex.I ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, Complex.conj_I]
    calc Complex.I ^ k * Complex.I * (conj (Complex.I ^ k) * -Complex.I)
        = (Complex.I ^ k * conj (Complex.I ^ k)) * -(Complex.I * Complex.I) := by ring
      _ = 1 * -(-1) := by rw [ih, Complex.I_mul_I]
      _ = 1 := by norm_num

private lemma sGate_unitary {n : ℕ} (i₀ : Fin n) (d : Fin 4) : sGate i₀ d ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, sGate_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, sGate, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x
    · subst h; cases hy0 : y i₀
      · simp
      · simp only [↓reduceIte]; exact I_pow_mul_conj d.val
    · rw [if_neg h, if_neg h, zero_mul]
  · intro z _ hzx; rw [if_neg hzx, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

private lemma sGate_isClifford {n : ℕ} (i₀ : Fin n) (d : Fin 4) : IsCliffordUnitary (sGate i₀ d) := by
  refine ⟨sGate_unitary i₀ d, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, sGate_conjTranspose]
  by_cases ha : a i₀ = true
  · let c' : Fin 4 := ⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩
    let b' : Bits n := if d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b
    refine ⟨c', a, b', ?_⟩
    have hphase : Complex.I ^ c'.val = Complex.I ^ c.val * Complex.I ^ d.val := by
      change Complex.I ^ ((c.val + d.val) % 4) = _; rw [← I_pow_mod_four, pow_add]
    rw [hphase, mul_smul]; congr 1
    ext y x
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sGate, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, pauliMatrix, Matrix.of_apply]
        by_cases hyx : y = fun i => xor (a i) (x i)
        · rw [if_pos hyx, if_pos hyx]
          have hyi : y i₀ = !x i₀ := by have := congrFun hyx i₀; simpa [ha] using this
          rw [hyi, ← prod_ite_neg_one, ← prod_ite_neg_one]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if b' j && x j then (-1 : ℂ) else 1) := by
            apply Finset.prod_congr rfl; intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            have hbj : b' j = b j := by dsimp only [b']; split_ifs; { exact Function.update_of_ne hne _ _ }; rfl
            rw [hbj]
          have hb'i : b' i₀ = if d.val % 2 = 1 then !b i₀ else b i₀ := by
            dsimp only [b']; split_ifs; { exact Function.update_self _ _ _ }; rfl
          rw [hrest, hb'i]
          rcases d with ⟨dv, hdv⟩
          have hc1 : conj (Complex.I ^ 1) = -Complex.I := by simp
          have hc2 : conj (Complex.I ^ 2) = -1 := by simp [Complex.I_sq]
          have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
          have hc3 : conj (Complex.I ^ 3) = Complex.I := by rw [h3, map_neg, Complex.conj_I, neg_neg]
          match dv, hdv with
          | 0, _ => cases hx0 : x i₀ <;> simp
          | 1, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [hc1] <;> ring
          | 2, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [Complex.I_sq] <;> ring
          | 3, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [h3, hc3] <;> ring
        · rw [if_neg hyx, if_neg hyx]; ring
      · intro w _ hwy; rw [if_neg (Ne.symm hwy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro z _ hzx; rw [if_neg hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  · have haf : a i₀ = false := by cases h : a i₀ <;> simp_all
    refine ⟨c, a, b, ?_⟩; congr 1
    ext y x
    simp only [Matrix.mul_apply, sGate, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, pauliMatrix, Matrix.of_apply]
        by_cases hyx : y = fun i => xor (a i) (x i)
        · rw [if_pos hyx]
          have hyi : y i₀ = x i₀ := by have := congrFun hyx i₀; simpa [haf] using this
          rw [hyi]
          cases hx0 : x i₀
          · simp
          · simp only [↓reduceIte]
            calc Complex.I ^ d.val * (-1) ^ (Finset.univ.filter fun i => b i && x i).card * conj (Complex.I ^ d.val)
                = (Complex.I ^ d.val * conj (Complex.I ^ d.val)) * (-1) ^ (Finset.univ.filter fun i => b i && x i).card := by ring
              _ = (-1) ^ (Finset.univ.filter fun i => b i && x i).card := by rw [I_pow_mul_conj, one_mul]
        · rw [if_neg hyx, mul_zero, zero_mul]
      · intro w _ hwy; rw [if_neg (Ne.symm hwy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro z _ hzx; rw [if_neg hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim

private def fanoutMap {n : ℕ} (i₀ : Fin n) (mask : Bits n) (x : Bits n) : Bits n :=
  fun j => if j = i₀ then x j else xor (x j) (x i₀ && mask j)

private lemma fanoutMap_invol {n : ℕ} (i₀ : Fin n) (mask x : Bits n) :
    fanoutMap i₀ mask (fanoutMap i₀ mask x) = x := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [fanoutMap]
  · simp only [fanoutMap, hj, ↓reduceIte]
    cases x i₀ <;> cases mask j <;> cases x j <;> rfl

private lemma fanoutMap_xor {n : ℕ} (i₀ : Fin n) (mask u v : Bits n) :
    fanoutMap i₀ mask (fun j => xor (u j) (v j)) =
      fun j => xor (fanoutMap i₀ mask u j) (fanoutMap i₀ mask v j) := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [fanoutMap]
  · simp only [fanoutMap, hj, ↓reduceIte]
    cases u i₀ <;> cases v i₀ <;> cases mask j <;> cases u j <;> cases v j <;> rfl

private noncomputable def fanoutCNOT {n : ℕ} (i₀ : Fin n) (mask : Bits n) : Op n :=
  Matrix.of fun y x => if y = fanoutMap i₀ mask x then 1 else 0

private lemma fanoutCNOT_conjTranspose {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    (fanoutCNOT i₀ mask)ᴴ = fanoutCNOT i₀ mask := by
  ext y x
  simp only [Matrix.conjTranspose_apply, fanoutCNOT, Matrix.of_apply]
  have hiff : x = fanoutMap i₀ mask y ↔ y = fanoutMap i₀ mask x := by
    constructor <;> (intro h; rw [h, fanoutMap_invol])
  by_cases h : x = fanoutMap i₀ mask y
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private lemma fanoutCNOT_unitary {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    fanoutCNOT i₀ mask ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fanoutCNOT_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, fanoutCNOT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fanoutMap i₀ mask x)]
  · rw [if_pos rfl, mul_one, fanoutMap_invol]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma fanoutCNOT_isClifford {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    IsCliffordUnitary (fanoutCNOT i₀ mask) := by
  refine ⟨fanoutCNOT_unitary i₀ mask, ?_⟩
  rintro P ⟨c, u, v, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, fanoutCNOT_conjTranspose]
  let par : Bool := decide ((Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card % 2 = 1)
  let v' : Bits n := Function.update v i₀ (xor (v i₀) par)
  refine ⟨c, fanoutMap i₀ mask u, v', ?_⟩
  congr 1
  ext y x
  simp only [Matrix.mul_apply, fanoutCNOT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fanoutMap i₀ mask x)]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fanoutMap i₀ mask y)]
    · rw [if_pos (fanoutMap_invol i₀ mask y).symm, one_mul]
      simp only [pauliMatrix, Matrix.of_apply]
      have hcond : (fanoutMap i₀ mask y = fun i => xor (u i) (fanoutMap i₀ mask x i)) ↔
          y = fun i => xor (fanoutMap i₀ mask u i) (x i) := by
        constructor
        · intro h
          have h1 := congrArg (fanoutMap i₀ mask) h
          rw [fanoutMap_invol, fanoutMap_xor, fanoutMap_invol] at h1
          exact h1
        · intro h
          rw [h, fanoutMap_xor, fanoutMap_invol]
      by_cases hc : y = fun i => xor (fanoutMap i₀ mask u i) (x i)
      · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one]
        cases hx0 : x i₀
        · apply Finset.prod_congr rfl; intro j _
          by_cases hj : j = i₀
          · subst hj; simp [fanoutMap, hx0, v']
          · simp [fanoutMap, hj, hx0, v']
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hsplit : (∏ j ∈ Finset.univ.erase i₀, if v j && fanoutMap i₀ mask x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if v j && x j then (-1 : ℂ) else 1) *
              (∏ j ∈ Finset.univ.erase i₀, if v j && mask j then (-1 : ℂ) else 1) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            simp only [fanoutMap, hne, ↓reduceIte, hx0, Bool.true_and]
            cases v j <;> cases x j <;> cases mask j <;> norm_num
          rw [hsplit]
          have hpar_eq : (∏ j ∈ Finset.univ.erase i₀, if v j && mask j then (-1 : ℂ) else 1) =
              if par then (-1 : ℂ) else 1 := by
            have hfilt : (Finset.univ.erase i₀).filter (fun j => v j && mask j) =
                Finset.univ.filter (fun j : Fin n => j ≠ i₀ ∧ v j && mask j) := by
              ext j; simp [and_comm]
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt]
            set m := (Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card
            change (-1 : ℂ) ^ m = if decide (m % 2 = 1) = true then -1 else 1
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · rw [if_neg (by simp [h0]), ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
            · rw [if_pos (by simp [h1]), ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
          have hrest : (∏ j ∈ Finset.univ.erase i₀, if v' j && x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if v j && x j then (-1 : ℂ) else 1) := by
            apply Finset.prod_congr rfl; intro j hj
            simp [v', (Finset.mem_erase.mp hj).1]
          rw [hpar_eq, hrest]
          simp only [fanoutMap, ↓reduceIte, hx0, v', Function.update_self, Bool.and_true]
          cases v i₀ <;> cases par <;> simp <;> ring
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    · intro w _ hw
      rw [if_neg (fun h => hw (by rw [h, fanoutMap_invol])), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Proof of Lemma 2.9 -/

/-- Lemma 2.9 (Pauli postselection; arXiv:2610.06819v1, p. 8). For a signed Hermitian Pauli `g`
and `Q = (I - g)/2`, if `s` is a normalized stabilizer state then `Q s` is zero or a scalar multiple
`λ t` of a normalized stabilizer state `t`, with `|λ| ≤ 1`. -/
theorem lemma_2_9 {n : ℕ} (g : Op n) (hg : IsSignedPauli g) (s : QState n)
    (hs : IsStabilizerState s) :
    pauliProj g *ᵥ s = 0 ∨
      ∃ (lam : ℂ) (t : QState n), IsStabilizerState t ∧ pauliProj g *ᵥ s = lam • t ∧
        ‖lam‖ ≤ 1 := by
  obtain ⟨U, hU, rfl⟩ := hs
  have hU_mem := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU_mem
  have hg' : IsSignedPauli (Uᴴ * g * U) := isSignedPauli_conj hU hg
  have hproj_conj : pauliProj g *ᵥ (U *ᵥ zeroState n) =
      U *ᵥ (pauliProj (Uᴴ * g * U) *ᵥ zeroState n) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [pauliProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, hU_mul]
  rw [hproj_conj]
  obtain ⟨⟨a, b⟩, hgab⟩ := hg'
  by_cases ha : a = 0
  · have hW0 : pauliW (a, b) *ᵥ zeroState n = zeroState n := by
      ext y
      simp only [Matrix.mulVec, dotProduct, zeroState]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, mul_one, pauliW, Matrix.of_apply, ha, Pi.zero_apply]
        simp_rw [sigma1_factor]
        simp only [zmod2_0_ne_1, decide_false, Bool.false_xor, Bool.and_false,
          ↓reduceIte, zmod2_val_0, zero_mul, pow_zero, one_mul]
        rw [prod_ite_eq_zero y (fun _ => false)]
        simp
      · intro x _ hx; rw [if_neg hx, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rcases hgab with hpos | hneg
    · left
      have h0 : pauliProj (Uᴴ * g * U) *ᵥ zeroState n = 0 := by
        rw [hpos, pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hW0, sub_self, smul_zero]
      rw [h0, Matrix.mulVec_zero]
    · right
      refine ⟨1, U *ᵥ zeroState n, ⟨U, hU, rfl⟩, ?_, by norm_num⟩
      have h1 : pauliProj (Uᴴ * g * U) *ᵥ zeroState n = zeroState n := by
        rw [hneg, pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.neg_mulVec, hW0, sub_neg_eq_add]
        ext y; simp; ring
      rw [h1, one_smul]
  · right
    have hi₀ : ∃ i₀ : Fin n, a i₀ = 1 := by
      by_contra hall; push Not at hall
      apply ha; ext i
      rcases zmod2_eq_0_or_1 (a i) with h0 | h1
      · exact h0
      · exact (hall i h1).elim
    rcases hi₀ with ⟨i₀, hi₀⟩
    let aB : Bits n := toBits a
    have haBi₀ : aB i₀ = true := by simp [aB, toBits, hi₀]
    have haB_ne0 : aB ≠ (fun _ => false) := by
      intro h; have := congrFun h i₀; rw [haBi₀] at this; exact Bool.noConfusion this
    let k : ℕ := ∑ i : Fin n, (a i).val * (b i).val
    have hW0 : pauliW (a, b) *ᵥ zeroState n =
        fun y => if y = aB then Complex.I ^ k else 0 := by
      ext y
      simp only [Matrix.mulVec, dotProduct, zeroState]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, mul_one, pauliW, Matrix.of_apply]
        simp_rw [sigma1_factor]
        simp only [Bool.and_false, Bool.xor_false]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hpe := prod_ite_eq_zero y aB (fun _ => (1 : ℂ))
        change (Complex.I ^ k * ∏ i : Fin n, if y i = aB i then (1 : ℂ) else 0) = _
        rw [hpe]; split_ifs with h <;> simp [k]
      · intro x _ hx; rw [if_neg hx, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let d : Fin 4 :=
      if Uᴴ * g * U = pauliW (a, b) then ⟨(k + 2) % 4, Nat.mod_lt _ (by omega)⟩
      else ⟨k % 4, Nat.mod_lt _ (by omega)⟩
    have hphase_eq : (if Uᴴ * g * U = pauliW (a, b) then -Complex.I ^ k else Complex.I ^ k) =
        Complex.I ^ d.val := by
      by_cases hpos : Uᴴ * g * U = pauliW (a, b)
      · rw [if_pos hpos]; simp only [d, if_pos hpos]
        rw [← I_pow_mod_four, pow_add, Complex.I_sq]; ring
      · rw [if_neg hpos]; simp only [d, if_neg hpos, ← I_pow_mod_four]
    let V : Op n := fanoutCNOT i₀ aB * (sGate i₀ d * hGate i₀)
    have hV_cliff : IsCliffordUnitary V :=
      isCliffordUnitary_mul (fanoutCNOT_isClifford i₀ aB)
        (isCliffordUnitary_mul (sGate_isClifford i₀ d) (hGate_isClifford i₀))
    let e0 : Bits n := Function.update (fun _ => false) i₀ true
    have hV_zero : V *ᵥ zeroState n = fun y =>
        if y = (fun _ => false) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else if y = aB then ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I ^ d.val
        else 0 := by
      have hH : hGate i₀ *ᵥ zeroState n = fun z =>
          if z = (fun _ => false) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else if z = e0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else 0 := by
        ext z
        simp only [Matrix.mulVec, dotProduct, zeroState]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp only [↓reduceIte, mul_one, hGate, Matrix.of_apply]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one]
          by_cases hz : ∀ j, j ≠ i₀ → z j = false
          · rw [if_pos hz]
            cases hz0 : z i₀
            · have hzf : z = (fun _ => false) := funext fun j => by
                by_cases hj : j = i₀; { subst hj; exact hz0 }; exact hz j hj
              rw [if_pos hzf]
            · have hze : z = e0 := funext fun j => by
                by_cases hj : j = i₀; { subst hj; simp [e0, hz0] }; simp [e0, hj, hz j hj]
              have hne : z ≠ (fun _ => false) := fun h => by
                have := congrFun h i₀; rw [hz0] at this; exact Bool.noConfusion this
              rw [if_neg hne, if_pos hze]
          · rw [if_neg hz]
            have h1 : z ≠ (fun _ => false) := fun h => hz fun j _ => congrFun h j
            have h2 : z ≠ e0 := fun h => hz fun j hj => by simpa [e0, hj] using congrFun h j
            rw [if_neg h1, if_neg h2]
        · intro x _ hx; rw [if_neg hx, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hSH : (sGate i₀ d * hGate i₀) *ᵥ zeroState n = fun z =>
          if z = (fun _ => false) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else if z = e0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I ^ d.val
          else 0 := by
        rw [← Matrix.mulVec_mulVec, hH]
        ext z
        simp only [Matrix.mulVec, dotProduct, sGate, Matrix.of_apply]
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte]
          by_cases h0 : z = (fun _ => false)
          · subst h0; simp
          · by_cases h1 : z = e0
            · subst h1; simp [e0, mul_comm]
            · rw [if_neg h0, if_neg h1, mul_zero, if_neg h0, if_neg h1]
        · intro w _ hw; rw [if_neg (Ne.symm hw), zero_mul]
        · intro h; exact (h (Finset.mem_univ z)).elim
      have hfan0 : fanoutMap i₀ aB (fun _ => false) = (fun _ => false) := by
        ext j; by_cases hj : j = i₀ <;> simp [fanoutMap, hj]
      have hfane : fanoutMap i₀ aB e0 = aB := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [fanoutMap, e0, haBi₀]
        · simp [fanoutMap, e0, hj]
      change (fanoutCNOT i₀ aB * (sGate i₀ d * hGate i₀)) *ᵥ zeroState n = _
      rw [← Matrix.mulVec_mulVec, hSH]
      ext y
      simp only [Matrix.mulVec, dotProduct, fanoutCNOT, Matrix.of_apply]
      rw [Finset.sum_eq_single (fanoutMap i₀ aB y)]
      · rw [if_pos (fanoutMap_invol i₀ aB y).symm, one_mul]
        have hiff0 : fanoutMap i₀ aB y = (fun _ => false) ↔ y = (fun _ => false) := by
          constructor
          · intro h; rw [← fanoutMap_invol i₀ aB y, h, hfan0]
          · intro h; rw [h, hfan0]
        have hiffa : fanoutMap i₀ aB y = e0 ↔ y = aB := by
          constructor
          · intro h; rw [← fanoutMap_invol i₀ aB y, h, hfane]
          · intro h
            calc fanoutMap i₀ aB y = fanoutMap i₀ aB aB := by rw [h]
              _ = fanoutMap i₀ aB (fanoutMap i₀ aB e0) := by rw [hfane]
              _ = e0 := fanoutMap_invol i₀ aB e0
        by_cases h0 : y = (fun _ => false)
        · rw [if_pos (hiff0.mpr h0), if_pos h0]
        · rw [if_neg (mt hiff0.mp h0), if_neg h0]
          by_cases ha' : y = aB
          · rw [if_pos (hiffa.mpr ha'), if_pos ha']
          · rw [if_neg (mt hiffa.mp ha'), if_neg ha']
      · intro w _ hw
        rw [if_neg (fun h => hw (by rw [h, fanoutMap_invol])), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine ⟨((1 / Real.sqrt 2 : ℝ) : ℂ), (U * V) *ᵥ zeroState n,
      ⟨U * V, isCliffordUnitary_mul hU hV_cliff, rfl⟩, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      congr 1
      rw [hV_zero]
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        push_cast
        have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          norm_cast; exact Real.mul_self_sqrt (by norm_num)
        field_simp; rw [sq]; exact h2.symm
      ext y
      simp only [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zeroState]
      have hg_eval : ((Uᴴ * g * U) *ᵥ zeroState n) y =
          if y = aB then (if Uᴴ * g * U = pauliW (a, b) then Complex.I ^ k else -Complex.I ^ k) else 0 := by
        rcases hgab with hpos | hneg
        · rw [if_pos hpos, hpos, hW0]
        · by_cases hpos : Uᴴ * g * U = pauliW (a, b)
          · exfalso
            have h2 : (2 : ℂ) • pauliW (a, b) = 0 := by
              have : pauliW (a, b) = -pauliW (a, b) := hpos.symm.trans hneg
              ext r c
              have hrc := congrArg (fun M : Op n => M r c) this
              simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hrc ⊢
              linear_combination hrc
            have h0 : pauliW (a, b) = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
            exact pauliW_ne_zero (a, b) h0
          · rw [if_neg hpos, hneg, Matrix.neg_mulVec, hW0]
            simp only [Pi.neg_apply]
            split_ifs <;> simp
      rw [hg_eval]
      by_cases hy0 : y = (fun _ => false)
      · have hya : y ≠ aB := by rw [hy0]; exact haB_ne0.symm
        rw [if_pos hy0, if_pos hy0, if_neg hya, sub_zero, hsq, mul_one]
      · by_cases hya : y = aB
        · rw [if_neg hy0, if_neg hy0, if_pos hya, if_pos hya, zero_sub, ← mul_assoc, hsq, ← hphase_eq]
          split_ifs <;> ring
        · rw [if_neg hy0, if_neg hy0, if_neg hya, if_neg hya, sub_self, mul_zero, mul_zero]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.le_sqrt_of_sq_le (by norm_num)

end StabExtentRank

theorem solution {n : ℕ} (g : StabExtentRank.Op n) (hg : StabExtentRank.IsSignedPauli g)
    (s : StabilizerRank.QState n) (hs : StabilizerRank.IsStabilizerState s) :
    StabExtentRank.pauliProj g *ᵥ s = 0 ∨
      ∃ (lam : ℂ) (t : StabilizerRank.QState n), StabilizerRank.IsStabilizerState t ∧
        StabExtentRank.pauliProj g *ᵥ s = lam • t ∧ ‖lam‖ ≤ 1 :=
  StabExtentRank.lemma_2_9 g hg s hs
