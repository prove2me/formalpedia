-- Prove2me | solution 1 for DiagLinesLDT.proposition_4_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:31:47.598618+00:00
-- url     : https://prove2.me/submissions/d229a606-1363-483a-8c04-a10b81ba245d

import Mathlib
import Definitions.hex_a9.hex_a7.Def_DiagLinesLDT_oddStrategy

set_option autoImplicit false
set_option linter.style.haveILetI false

open Matrix

namespace DiagLinesLDT

section chiLemmas
variable {F : Type*} [Field F] [Fintype F]

lemma fieldTrace_add (a b : F) : fieldTrace F (a + b) = fieldTrace F a + fieldTrace F b := by
  unfold fieldTrace; exact map_add _ _ _

lemma fieldTrace_neg (a : F) : fieldTrace F (-a) = - fieldTrace F a := by
  unfold fieldTrace; exact map_neg _ _

lemma fieldTrace_zero : fieldTrace F (0 : F) = 0 := by
  unfold fieldTrace; exact map_zero _

lemma chi_eq (t : F) :
    letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    chi F t = ((ZMod.toCircle (fieldTrace F t) : Circle) : ℂ) := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [ZMod.toCircle_apply]; unfold chi; ring_nf

lemma chi_add (a b : F) : chi F (a + b) = chi F a * chi F b := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, chi_eq, chi_eq, fieldTrace_add, AddChar.map_add_eq_mul]; push_cast; rfl

lemma chi_zero : chi F (0 : F) = 1 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, fieldTrace_zero, AddChar.map_zero_eq_one]; rfl

lemma chi_neg (a : F) : chi F (-a) = star (chi F a) := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, chi_eq, fieldTrace_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl

variable [DecidableEq F]

lemma chi_ne_one {a : F} (h : fieldTrace F a ≠ 0) : chi F a ≠ 1 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  intro h1
  apply h
  rw [chi_eq] at h1
  have h2 : ZMod.toCircle (fieldTrace F a) = ZMod.toCircle (0 : ZMod (ringChar F)) := by
    rw [AddChar.map_zero_eq_one]; ext; simpa using h1
  exact ZMod.injective_toCircle h2

lemma sum_chi_mul (c : F) : ∑ t : F, chi F (t * c) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, chi_zero]
  · letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
    have hb' : fieldTrace F (b * c) ≠ 0 := by
      unfold fieldTrace; rwa [mul_comm]
    have hshift : ∑ t : F, chi F (t * c) = chi F (b * c) * ∑ t : F, chi F (t * c) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun t => by
        simp [add_mul, chi_add])).symm
    have hne := chi_ne_one hb'
    have : (1 - chi F (b * c)) * ∑ t : F, chi F (t * c) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

end chiLemmas

section weyl
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma ZX_apply (p r : Fin 3 → F) (i j : Fin 3 → F) :
    (Zop p * Xop r) i j = if i = j + r then chi F (p ⬝ᵥ i) else 0 := by
  rw [Zop, Xop, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs <;> simp

lemma W_apply (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) (t : F) (i j : Fin 3 → F) :
    Wop (t • v) i j = if i = j + t • v.2 then chi F (t * (v.1 ⬝ᵥ i)) else 0 := by
  have h0 : (t • v).1 ⬝ᵥ (t • v).2 = 0 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, hv, smul_zero]
  rw [Wop, h0, mul_zero, neg_zero, chi_zero, one_smul, ZX_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]

lemma W_mul (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) (s t : F) :
    Wop (s • v) * Wop (t • v) = Wop ((s + t) • v) := by
  ext i j
  rw [Matrix.mul_apply, W_apply v hv, Finset.sum_congr rfl (fun k _ => by
    rw [W_apply v hv, W_apply v hv, ite_mul, zero_mul])]
  have hk : ∀ k : Fin 3 → F, (i = k + s • v.2) ↔ (k = i - s • v.2) := fun k => by
    constructor <;> intro h <;> subst h <;> abel
  simp_rw [hk]
  rw [Finset.sum_ite_eq' Finset.univ (i - s • v.2)]
  simp only [Finset.mem_univ, if_true]
  have hd : v.1 ⬝ᵥ (i - s • v.2) = v.1 ⬝ᵥ i := by
    rw [dotProduct_sub, dotProduct_smul, hv, smul_zero, sub_zero]
  have he : (i - s • v.2 = j + t • v.2) ↔ (i = j + (s + t) • v.2) := by
    rw [sub_eq_iff_eq_add, add_smul]; constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i = j + (s + t) • v.2
  · rw [if_pos (he.2 h), if_pos h, hd, mul_comm, ← chi_add, add_mul, add_comm]
  · rw [if_neg (fun h' => h (he.1 h')), if_neg h, mul_zero]

lemma W_zero (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) : Wop ((0 : F) • v) = 1 := by
  ext i j
  rw [W_apply v hv, Matrix.one_apply]
  simp [zero_mul, chi_zero]

lemma W_conj (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) (t : F) :
    (Wop (t • v))ᴴ = Wop ((-t) • v) := by
  ext i j
  rw [Matrix.conjTranspose_apply, W_apply v hv, W_apply v hv]
  have he : (j = i + t • v.2) ↔ (i = j + (-t) • v.2) := by
    rw [neg_smul]; constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i = j + (-t) • v.2
  · rw [if_pos (he.2 h), if_pos h, ← chi_neg]
    have hd : v.1 ⬝ᵥ j = v.1 ⬝ᵥ i := by
      rw [he.2 h, dotProduct_add, dotProduct_smul, hv, smul_zero, add_zero]
    rw [hd, neg_mul]
  · rw [if_neg (fun h' => h (he.1 h')), if_neg h, star_zero]

end weyl

lemma w_iso {F : Type*} [Field F] (u : Fin 2 → F) : (w u).1 ⬝ᵥ (w u).2 = 0 := by
  simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem proposition_4_6 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (u : Fin 2 → F) :
    (∀ a, (pointOdd F u a)ᴴ = pointOdd F u a) ∧
    (∀ a b, pointOdd F u a * pointOdd F u b = if a = b then pointOdd F u a else 0) ∧
    ∑ a, pointOdd F u a = 1 := by
  have hv := w_iso u
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
  · -- Hermitian
    rw [pointOdd, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, W_conj _ hv, star_inv₀, Complex.star_def,
      Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun t => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    rw [← Complex.star_def, ← chi_neg, neg_mul, neg_neg]
  · -- products
    have key : ∀ r : F, ∑ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))
        = (if a = b then (Fintype.card F : ℂ) else 0) * chi F (-(r * b)) := by
      intro r
      have h1 : ∀ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))
          = chi F (-(r * b)) * chi F (s * (b - a)) := by
        intro s; rw [← chi_add, ← chi_add]; congr 1; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, sum_chi_mul]
      by_cases h : a = b
      · subst h; simp [mul_comm]
      · rw [if_neg (sub_ne_zero.2 (fun h' => h h'.symm)), if_neg h]; ring
    have step : pointOdd F u a * pointOdd F u b
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹) •
          ∑ r : F, (∑ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))) • Wop (r • w u) := by
      rw [pointOdd, pointOdd, smul_mul_smul_comm, Finset.sum_mul_sum]
      congr 1
      simp_rw [smul_mul_smul_comm, W_mul _ hv]
      have h2 : ∀ s : F, ∑ t : F, (chi F (-(s * a)) * chi F (-(t * b))) • Wop ((s + t) • w u)
          = ∑ r : F, (chi F (-(s * a)) * chi F (-((r - s) * b))) • Wop (r • w u) :=
        fun s => Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => by simp)
      rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [step]
    simp_rw [key]
    by_cases h : a = b
    · subst h
      rw [pointOdd]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, if_pos trivial, if_pos trivial, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    · simp [h]
  · -- sum
    simp only [pointOdd, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hs : ∀ t : F, ∑ a : F, chi F (-(t * a)) = if t = 0 then (Fintype.card F : ℂ) else 0 := by
      intro t
      have := sum_chi_mul (-t)
      simp only [neg_eq_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun a _ => by congr 1; ring)
    simp_rw [← Finset.sum_smul, hs, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : F)]
    simp only [Finset.mem_univ, if_true, smul_smul, inv_mul_cancel₀ hq, one_smul]
    exact W_zero _ hv

end DiagLinesLDT

open DiagLinesLDT in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (u : Fin 2 → F) :
    (∀ a, (pointOdd F u a)ᴴ = pointOdd F u a) ∧
    (∀ a b, pointOdd F u a * pointOdd F u b = if a = b then pointOdd F u a else 0) ∧
    ∑ a, pointOdd F u a = 1 :=
  DiagLinesLDT.proposition_4_6 hF u

#print axioms solution
