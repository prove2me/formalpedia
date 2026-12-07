-- Prove2me | solution 1 for DiagLinesLDT.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:41:25.818301+00:00
-- url     : https://prove2.me/submissions/d16ef261-ce28-4007-888b-9553ad6b14fa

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

section weylGen
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma ZX_apply (p r : Fin 3 → F) (i j : Fin 3 → F) :
    (Zop p * Xop r) i j = if i = j + r then chi F (p ⬝ᵥ i) else 0 := by
  rw [Zop, Xop, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs <;> simp

lemma ZX_mul (p r p' r' : Fin 3 → F) :
    (Zop p * Xop r) * (Zop p' * Xop r') = chi F (-(p' ⬝ᵥ r)) • (Zop (p + p') * Xop (r + r')) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, ZX_apply, smul_eq_mul]
  simp_rw [ZX_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  have hk : ∀ k : Fin 3 → F, (i = k + r) ↔ (k = i - r) := fun k => by
    constructor <;> intro h <;> subst h <;> abel
  simp_rw [hk]
  rw [Finset.sum_ite_eq' Finset.univ (i - r)]
  simp only [Finset.mem_univ, if_true]
  by_cases h : i = j + (r + r')
  · have h' : i - r = j + r' := by rw [h]; abel
    rw [if_pos h', if_pos h, ← chi_add, ← chi_add]
    congr 1
    rw [dotProduct_sub, add_dotProduct, dotProduct_comm p' r]
    ring
  · have h' : ¬ (i - r = j + r') := fun h' => h (by rw [sub_eq_iff_eq_add] at h'; rw [h']; abel)
    rw [if_neg h', if_neg h]

lemma ZX_conj (p r : Fin 3 → F) :
    (Zop p * Xop r)ᴴ = chi F (-(p ⬝ᵥ r)) • (Zop (-p) * Xop (-r)) := by
  ext i j
  rw [conjTranspose_apply, ZX_apply, Matrix.smul_apply, ZX_apply, smul_eq_mul]
  have he : (j = i + r) ↔ (i = j + -r) := by
    constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i = j + -r
  · have hj := he.2 h
    rw [if_pos hj, if_pos h, ← chi_neg, ← chi_add, hj]
    congr 1
    rw [dotProduct_add, neg_dotProduct]
    ring
  · rw [if_neg (fun h' => h (he.1 h')), if_neg h, star_zero, mul_zero]

lemma sum_chi_dot (p : Fin 3 → F) :
    ∑ i : Fin 3 → F, chi F (p ⬝ᵥ i) = if p = 0 then (Fintype.card F : ℂ) ^ 3 else 0 := by
  have h1 : ∀ i : Fin 3 → F, chi F (p ⬝ᵥ i) = ∏ k : Fin 3, chi F (i k * p k) := by
    intro i
    rw [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, chi_add, chi_add,
      mul_comm (p 0), mul_comm (p 1), mul_comm (p 2)]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k x => chi F (x * p k))]
  simp_rw [sum_chi_mul]
  by_cases hp : p = 0
  · subst hp; simp
  · rw [if_neg hp]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma W_trace (u : PS F) : (Wop u).trace = if u = 0 then (Fintype.card F : ℂ) ^ 3 else 0 := by
  rw [Wop, trace_smul, Matrix.trace]
  simp only [Matrix.diag, ZX_apply]
  by_cases h2 : u.2 = 0
  · simp only [h2, add_zero, if_true, dotProduct_zero, mul_zero, neg_zero, chi_zero, one_smul]
    rw [sum_chi_dot]
    by_cases h1 : u.1 = 0
    · rw [if_pos h1, if_pos (Prod.ext h1 h2)]
    · rw [if_neg h1, if_neg (fun h => h1 (by rw [h]; rfl))]
  · have : ∀ i : Fin 3 → F, ¬ (i = i + u.2) := fun i h => h2 (by
      have := congrArg (fun x => x - i) h; simpa using this.symm)
    simp only [this, if_false, Finset.sum_const_zero, smul_zero]
    rw [if_neg (fun h => h2 (by rw [h]; rfl))]

end weylGen

section symplectic
variable {F : Type*} [Field F]

lemma symp_add_left (a b c : PS F) : symp (a + b) c = symp a c + symp b c := by
  simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
lemma symp_add_right (a b c : PS F) : symp a (b + c) = symp a b + symp a c := by
  simp only [symp, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
lemma symp_smul_left (t : F) (a c : PS F) : symp (t • a) c = t * symp a c := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring
lemma symp_smul_right (t : F) (a c : PS F) : symp a (t • c) = t * symp a c := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring
lemma symp_zero_left (c : PS F) : symp 0 c = 0 := by simp [symp]
lemma symp_zero_right (c : PS F) : symp c 0 = 0 := by simp [symp]

end symplectic

theorem eq_7_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (v v' : PS F) :
    Wop v * Wop v' = chi F ((2 : F)⁻¹ * symp v v') • Wop (v + v') ∧
      (Wop v).conjTranspose = Wop (-v) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hi : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  constructor
  · rw [Wop, Wop, Wop, smul_mul_smul_comm, ZX_mul, smul_smul, smul_smul]
    congr 1
    rw [← chi_add, ← chi_add, ← chi_add]
    congr 1
    simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm v.2 v'.1]
    first
      | linear_combination (v'.1 ⬝ᵥ v.2) * hi
      | linear_combination (-(v'.1 ⬝ᵥ v.2)) * hi
  · rw [Wop, Wop, conjTranspose_smul, ZX_conj, smul_smul]
    congr 1
    rw [← chi_neg, ← chi_add]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    first
      | linear_combination (v.1 ⬝ᵥ v.2) * hi
      | linear_combination (-(v.1 ⬝ᵥ v.2)) * hi

theorem eq_7_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (v v' : PS F) :
    ((Fintype.card F : ℂ) ^ 3)⁻¹ * ((Wop v').conjTranspose * Wop v).trace =
      if v = v' then 1 else 0 := by
  rw [(eq_7_2 hF v' v).2, (eq_7_2 hF (-v') v).1, trace_smul, W_trace, smul_eq_mul]
  have hq : (Fintype.card F : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  by_cases h : v = v'
  · subst h
    have hs : symp (-v) v = 0 := by
      simp only [symp, Prod.fst_neg, Prod.snd_neg, neg_dotProduct, dotProduct_comm v.2 v.1]; ring
    rw [if_pos (neg_add_cancel v), if_pos rfl, hs, mul_zero, chi_zero, one_mul, inv_mul_cancel₀ hq]
  · rw [if_neg (fun h' => h (neg_add_eq_zero.1 h').symm), if_neg h, mul_zero, mul_zero]

theorem eq_7_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2)
    (v v' : PS F) :
    Vop v * Vop v' = chi F (v'.1 ⬝ᵥ v.2) • Vop (v + v') ∧
      (Vop v).conjTranspose = chi F (v.1 ⬝ᵥ v.2) • Vop v := by
  haveI : CharP F 2 := ringChar.of_eq hF
  constructor
  · unfold Vop; rw [ZX_mul, CharTwo.neg_eq]; rfl
  · unfold Vop; rw [ZX_conj]
    simp only [CharTwo.neg_eq]

theorem lemma_4_8 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) :
    (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, symp v v' = 0) ∧
      (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Wop v * Wop v' = Wop (v + v')) := by
  have hS : ∀ x ∈ ℓ.1, ∀ y ∈ ℓ.1, symp (w x) (w y) = 0 := by
    obtain ⟨u, i, hℓ⟩ := ℓ.2
    intro x hx y hy
    rw [hℓ] at hx hy
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    fin_cases i <;>
      simp [symp, w, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;> ring
  have h1 : ∀ a ∈ w '' ℓ.1, ∀ v' ∈ lineSpan ℓ, symp a v' = 0 := by
    rintro a ⟨x, hx, rfl⟩ v' hv'
    induction hv' using Submodule.span_induction with
    | mem b hb => obtain ⟨y, hy, rfl⟩ := hb; exact hS x hx y hy
    | zero => exact symp_zero_right _
    | add b c _ _ hb hc => rw [symp_add_right, hb, hc, add_zero]
    | smul t b _ hb => rw [symp_smul_right, hb, mul_zero]
  have hsymp : ∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, symp v v' = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha => exact h1 a ha
    | zero => intro v' _; exact symp_zero_left _
    | add b c _ _ hb hc => intro v' hv'; rw [symp_add_left, hb v' hv', hc v' hv', add_zero]
    | smul t b _ hb => intro v' hv'; rw [symp_smul_left, hb v' hv', mul_zero]
  refine ⟨hsymp, fun v hv v' hv' => ?_⟩
  rw [(eq_7_2 hF v v').1, hsymp v hv v' hv', mul_zero, chi_zero, one_smul]


section projSec
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma sum_chi_hom {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ F) (g : G)
    (hg : fieldTrace F (φ g) ≠ 0) : ∑ x, chi F (φ x) = 0 := by
  have hne := chi_ne_one hg
  have hshift : ∑ x, chi F (φ x) = chi F (φ g) * ∑ x, chi F (φ x) := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun x => by simp [map_add, chi_add])).symm
  have : (1 - chi F (φ g)) * ∑ x, chi F (φ x) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

lemma exists_tr_ne {a : F} (ha : a ≠ 0) : ∃ b : F, fieldTrace F (b * a) ≠ 0 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F ha
  exact ⟨b, by unfold fieldTrace; rwa [mul_comm]⟩

lemma W_zero' : Wop (0 : PS F) = 1 := by
  ext i j
  simp [Wop, ZX_apply, Matrix.one_apply, chi_zero]

lemma legal_induced (ℓ : AxisLine F 2) (lam : Module.Dual F (lineSpan ℓ)) :
    IsLegalAnswer 2 ℓ (inducedAnswer ℓ lam) := by
  obtain ⟨u, i, hℓ⟩ := ℓ.2
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend lam
  have hval : ∀ x : ℓ.1, inducedAnswer ℓ lam x = Λ (w x.1) := by
    intro x; rw [inducedAnswer, ← hΛ]; rfl
  obtain ⟨A, B, C, hABC⟩ : ∃ A B C : PS F, ∀ t : F,
      w (u + t • Pi.single i (1 : F)) = A + t • B + (t ^ 2) • C := by
    fin_cases i
    · refine ⟨w u, (0, ![u 1 ^ 2, -2 * u 1, 1]), 0, fun t => ?_⟩
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;>
        simp [w, Pi.single_apply] <;> ring
    · refine ⟨w u, (![0, 1, 2 * u 1], ![2 * u 0 * u 1, -2 * u 0, 0]),
        (![0, 0, 1], ![u 0, 0, 0]), fun t => ?_⟩
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;>
        simp [w, Pi.single_apply] <;> ring
  refine ⟨u, i, hℓ, Polynomial.C (Λ C) * Polynomial.X ^ 2 + Polynomial.C (Λ B) * Polynomial.X +
    Polynomial.C (Λ A), Polynomial.natDegree_quadratic_le, ?_⟩
  intro t x hx
  rw [hval, hx, hABC]
  simp only [map_add, map_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end projSec

open scoped Classical in
theorem proposition_4_10 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) :
    (∀ lam, (projOdd F ℓ lam).conjTranspose = projOdd F ℓ lam) ∧
      (∀ lam mu, projOdd F ℓ lam * projOdd F ℓ mu = if lam = mu then projOdd F ℓ lam else 0) ∧
      (∑ lam, projOdd F ℓ lam = 1) ∧
      MIPRE.IsPVM (lineOdd F ℓ) := by
  have hmul : ∀ v v' : lineSpan ℓ, Wop (v : PS F) * Wop (v' : PS F) = Wop ((v + v' : lineSpan ℓ) : PS F) :=
    fun v v' => by rw [Submodule.coe_add]; exact (lemma_4_8 hF ℓ).2 v v.2 v' v'.2
  have hconj : ∀ v : lineSpan ℓ, (Wop (v : PS F))ᴴ = Wop ((-v : lineSpan ℓ) : PS F) :=
    fun v => by rw [Submodule.coe_neg]; exact (eq_7_2 hF v v).2
  have hL : (Fintype.card (lineSpan ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have orthA : ∀ μ : Module.Dual F (lineSpan ℓ),
      ∑ v : lineSpan ℓ, chi F (μ v) = if μ = 0 then (Fintype.card (lineSpan ℓ) : ℂ) else 0 := by
    intro μ
    split_ifs with h
    · simp [h, chi_zero]
    · obtain ⟨v0, hv0⟩ : ∃ v0, μ v0 ≠ 0 := by
        by_contra hc; push Not at hc; exact h (LinearMap.ext hc)
      obtain ⟨b, hb⟩ := exists_tr_ne hv0
      exact sum_chi_hom μ.toAddMonoidHom (b • v0) (by simpa [map_smul] using hb)
  have orthB : ∀ v : lineSpan ℓ, ∑ lam : Module.Dual F (lineSpan ℓ), chi F (-(lam v)) =
      if v = 0 then (Fintype.card (Module.Dual F (lineSpan ℓ)) : ℂ) else 0 := by
    intro v
    split_ifs with h
    · simp [h, chi_zero]
    · obtain ⟨l0, hl0⟩ : ∃ l0 : Module.Dual F (lineSpan ℓ), l0 v ≠ 0 := by
        by_contra hc; push Not at hc; exact h ((Module.forall_dual_apply_eq_zero_iff F v).1 hc)
      obtain ⟨b, hb⟩ := exists_tr_ne hl0
      let φ : Module.Dual F (lineSpan ℓ) →+ F :=
        { toFun := fun lam => -(lam v), map_zero' := by simp,
          map_add' := fun x y => by simp only [LinearMap.add_apply]; ring }
      exact sum_chi_hom φ (-(b • l0)) (by simpa [φ] using hb)
  have hcard : Fintype.card (Module.Dual F (lineSpan ℓ)) = Fintype.card (lineSpan ℓ) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.card_eq_pow_finrank (K := F) (V := lineSpan ℓ),
      Subspace.dual_finrank_eq]
  have herm : ∀ lam, (projOdd F ℓ lam)ᴴ = projOdd F ℓ lam := by
    intro lam
    rw [projOdd, conjTranspose_smul, conjTranspose_sum]
    simp only [conjTranspose_smul, hconj, star_inv₀, Complex.star_def, Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun v => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    rw [← Complex.star_def, ← chi_neg, map_neg]
  have prod : ∀ lam mu, projOdd F ℓ lam * projOdd F ℓ mu = if lam = mu then projOdd F ℓ lam else 0 := by
    intro lam mu
    have key : ∀ r : lineSpan ℓ, ∑ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))
        = (if lam = mu then (Fintype.card (lineSpan ℓ) : ℂ) else 0) * chi F (-(mu r)) := by
      intro r
      have h1 : ∀ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))
          = chi F (-(mu r)) * chi F ((mu - lam) s) := by
        intro s; rw [← chi_add, ← chi_add]; congr 1
        simp only [map_sub, LinearMap.sub_apply]; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, orthA]
      by_cases h : lam = mu
      · subst h; simp [mul_comm]
      · rw [if_neg (sub_ne_zero.2 (fun h' => h h'.symm)), if_neg h]; ring
    have step : projOdd F ℓ lam * projOdd F ℓ mu
        = ((Fintype.card (lineSpan ℓ) : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹) •
          ∑ r : lineSpan ℓ, (∑ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))) •
            Wop (r : PS F) := by
      rw [projOdd, projOdd, smul_mul_smul_comm, Finset.sum_mul_sum]
      congr 1
      simp_rw [smul_mul_smul_comm, hmul]
      have h2 : ∀ s : lineSpan ℓ, ∑ t : lineSpan ℓ,
          (chi F (-(lam s)) * chi F (-(mu t))) • Wop ((s + t : lineSpan ℓ) : PS F)
          = ∑ r : lineSpan ℓ, (chi F (-(lam s)) * chi F (-(mu (r - s)))) • Wop (r : PS F) :=
        fun s => Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => by simp)
      rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [step]
    simp_rw [key]
    by_cases h : lam = mu
    · subst h
      rw [projOdd]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, if_pos trivial, if_pos trivial, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hL, mul_one]
    · simp [h]
  have sum1 : ∑ lam, projOdd F ℓ lam = 1 := by
    simp only [projOdd, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, orthB, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : lineSpan ℓ)]
    simp only [Finset.mem_univ, if_true, smul_smul, hcard, inv_mul_cancel₀ hL, one_smul,
      Submodule.coe_zero]
    exact W_zero'
  refine ⟨herm, prod, sum1, ⟨fun g => ?_, fun g => ?_, ?_⟩⟩
  · rw [lineOdd, conjTranspose_sum]
    exact Finset.sum_congr rfl (fun lam _ => herm lam)
  · rw [lineOdd, Finset.sum_mul_sum]
    simp_rw [prod]
    refine Finset.sum_congr rfl (fun lam hlam => ?_)
    rw [Finset.sum_ite_eq _ lam (fun _ => projOdd F ℓ lam), if_pos hlam]
  · let f : Module.Dual F (lineSpan ℓ) → LegalAnswer 2 ℓ :=
      fun lam => ⟨inducedAnswer ℓ lam, legal_induced ℓ lam⟩
    rw [← sum1]
    have hfil : ∀ g : LegalAnswer 2 ℓ,
        (Finset.univ.filter fun lam : Module.Dual F (lineSpan ℓ) => inducedAnswer ℓ lam = g.1)
          = Finset.univ.filter fun lam => f lam = g := by
      intro g; ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [lineOdd]
    simp_rw [hfil]
    exact Finset.sum_fiberwise Finset.univ f (fun lam => projOdd F ℓ lam)


lemma orthB_lem {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ℓ : AxisLine F 2)
    (v : lineSpan ℓ) : ∑ lam : Module.Dual F (lineSpan ℓ), chi F (-(lam v)) =
      if v = 0 then (Fintype.card (lineSpan ℓ) : ℂ) else 0 := by
  have hcard : Fintype.card (Module.Dual F (lineSpan ℓ)) = Fintype.card (lineSpan ℓ) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.card_eq_pow_finrank (K := F) (V := lineSpan ℓ),
      Subspace.dual_finrank_eq]
  split_ifs with h
  · simp [h, chi_zero, hcard]
  · obtain ⟨l0, hl0⟩ : ∃ l0 : Module.Dual F (lineSpan ℓ), l0 v ≠ 0 := by
      by_contra hc; push Not at hc; exact h ((Module.forall_dual_apply_eq_zero_iff F v).1 hc)
    obtain ⟨b, hb⟩ := exists_tr_ne hl0
    let φ : Module.Dual F (lineSpan ℓ) →+ F :=
      { toFun := fun lam => -(lam v), map_zero' := by simp,
        map_add' := fun x y => by simp only [LinearMap.add_apply]; ring }
    exact sum_chi_hom φ (-(b • l0)) (by simpa [φ] using hb)

theorem lemma_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) (u : ℓ.1) (a : F) :
    pointOdd F u.1 a = ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineOdd F ℓ g := by
  classical
  set x : lineSpan ℓ := labelIn ℓ u with hxdef
  have hx : (x : PS F) = w u.1 := rfl
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hL : (Fintype.card (lineSpan ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let f : Module.Dual F (lineSpan ℓ) → LegalAnswer 2 ℓ :=
    fun lam => ⟨inducedAnswer ℓ lam, legal_induced ℓ lam⟩
  have hfu : ∀ lam, (f lam).1 u = lam x := fun lam => rfl
  -- step 1: regroup the line answers by functional
  have e1 : ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineOdd F ℓ g
      = ∑ lam ∈ Finset.univ.filter (fun lam : Module.Dual F (lineSpan ℓ) => lam x = a),
          projOdd F ℓ lam := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := Finset.univ.filter (fun g : LegalAnswer 2 ℓ => g.1 u = a))
      (fun lam hlam => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        rw [hfu]; exact hlam)]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [lineOdd]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hf : f lam = g := Subtype.ext h
      refine ⟨?_, hf⟩
      rw [← hfu, hf, hg]
    · intro h; exact congrArg Subtype.val h.2
  rw [e1, Finset.sum_filter]
  -- step 2: indicator via characters
  have ind : ∀ lam : Module.Dual F (lineSpan ℓ),
      (if lam x = a then projOdd F ℓ lam else 0)
        = ∑ t : F, ∑ v : lineSpan ℓ, ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
            (chi F (t * (lam x - a)) * chi F (-(lam v)))) • Wop (v : PS F) := by
    intro lam
    have hi : (if lam x = a then (1 : ℂ) else 0)
        = (Fintype.card F : ℂ)⁻¹ * ∑ t : F, chi F (t * (lam x - a)) := by
      rw [sum_chi_mul]
      by_cases h : lam x = a
      · rw [if_pos h, if_pos (sub_eq_zero.2 h), inv_mul_cancel₀ hq]
      · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.1 h')), mul_zero]
    have : (if lam x = a then projOdd F ℓ lam else 0)
        = (if lam x = a then (1 : ℂ) else 0) • projOdd F ℓ lam := by
      split_ifs <;> simp
    rw [this, hi, projOdd, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [ind]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun t _ => Finset.sum_comm)).symm
  -- now: pointOdd = Σ_t Σ_v Σ_lam c • W v
  have inner : ∀ (t : F) (v : lineSpan ℓ), ∑ lam : Module.Dual F (lineSpan ℓ),
      ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
        (chi F (t * (lam x - a)) * chi F (-(lam v)))) • Wop (v : PS F)
      = (if v = t • x then (Fintype.card F : ℂ)⁻¹ * chi F (-(t * a)) else 0) • Wop (v : PS F) := by
    intro t v
    rw [← Finset.sum_smul]
    congr 1
    have h1 : ∀ lam : Module.Dual F (lineSpan ℓ),
        (Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
          (chi F (t * (lam x - a)) * chi F (-(lam v)))
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ * chi F (-(t * a))) *
            chi F (-(lam (v - t • x))) := by
      intro lam
      have hc : chi F (t * (lam x - a)) * chi F (-(lam v))
          = chi F (-(t * a)) * chi F (-(lam (v - t • x))) := by
        rw [← chi_add, ← chi_add]
        congr 1
        simp only [map_sub, map_smul, smul_eq_mul]
        ring
      rw [hc]; ring
    rw [Finset.sum_congr rfl (fun lam _ => h1 lam), ← Finset.mul_sum, orthB_lem]
    by_cases h : v = t • x
    · rw [if_pos (sub_eq_zero.2 h), if_pos h]; field_simp
    · rw [if_neg (fun h' => h (sub_eq_zero.1 h')), if_neg h, mul_zero]
  simp_rw [inner, ite_smul, zero_smul]
  rw [pointOdd, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ (t • x), if_pos (Finset.mem_univ _), smul_smul,
    Submodule.coe_smul, hx]

end DiagLinesLDT

open DiagLinesLDT in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) (u : ℓ.1) (a : F) :
    pointOdd F u.1 a = ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineOdd F ℓ g :=
  DiagLinesLDT.lemma_5_2 hF ℓ u a

#print axioms solution
