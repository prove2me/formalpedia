-- Prove2me | solution 1 for DistMonogamy.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:13.146266+00:00
-- url     : https://prove2.me/submissions/542b176e-2a46-4d00-894b-625686b7bff7

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix MatrixMap
open scoped Kronecker ComplexOrder

namespace DistMonogamy
namespace L7

/-- slot `i` holds `c`, all other slots carry the erasure flag `|e⟩ = |d⟩` -/
def pat {I : Type*} [DecidableEq I] (d : ℕ) (i : I) (c : Fin d) : I → Fin (d + 1) :=
  fun j => if j = i then Fin.castSucc c else Fin.last d

/-- all slots erased -/
def econst {I : Type*} (d : ℕ) : I → Fin (d + 1) := fun _ => Fin.last d

lemma castSucc_ne_last {d : ℕ} (c : Fin d) : Fin.castSucc c ≠ Fin.last d :=
  (Fin.castSucc_lt_last c).ne

lemma pat_ne_econst {I : Type*} [DecidableEq I] (d : ℕ) (i : I) (c : Fin d) :
    pat d i c ≠ econst d := by
  intro h
  have h1 := congrFun h i
  simp only [pat, econst, if_true] at h1
  exact castSucc_ne_last c h1

lemma pat_eq_pat_iff {I : Type*} [DecidableEq I] (d : ℕ) (i i' : I) (c c' : Fin d) :
    pat d i c = pat d i' c' ↔ i = i' ∧ c = c' := by
  constructor
  · intro h
    have h1 := congrFun h i
    by_cases hii : i = i'
    · subst hii
      simp only [pat, if_true] at h1
      exact ⟨rfl, Fin.castSucc_injective _ h1⟩
    · simp only [pat, if_true, if_neg hii] at h1
      exact absurd h1 (castSucc_ne_last c)
  · rintro ⟨rfl, rfl⟩
    rfl

section Glue

variable {n : ℕ} (d : ℕ) (S : Finset (Fin n))

lemma glue_eq_pat_mem (i : Fin n) (hi : i ∈ S) (a : Fin d)
    (w : (j : {j // j ∈ S}) → Fin (d + 1)) (y : (j : {j // j ∉ S}) → Fin (d + 1)) :
    glue S w y = pat d i a ↔ w = pat d (⟨i, hi⟩ : {j // j ∈ S}) a ∧ y = econst d := by
  constructor
  · intro h
    constructor
    · funext j
      have h1 := congrFun h j.1
      simp only [glue, dif_pos j.2] at h1
      rw [h1]
      simp only [pat, Subtype.ext_iff]
    · funext j
      have h1 := congrFun h j.1
      simp only [glue, dif_neg j.2] at h1
      rw [h1]
      have hj : j.1 ≠ i := fun e => j.2 (e ▸ hi)
      simp only [pat, econst, if_neg hj]
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases hj : j ∈ S
    · simp only [glue, dif_pos hj, pat, Subtype.ext_iff]
    · have hj' : j ≠ i := fun e => hj (e ▸ hi)
      simp only [glue, dif_neg hj, pat, econst, if_neg hj']

lemma glue_eq_pat_nmem (i : Fin n) (hi : i ∉ S) (a : Fin d)
    (w : (j : {j // j ∈ S}) → Fin (d + 1)) (y : (j : {j // j ∉ S}) → Fin (d + 1)) :
    glue S w y = pat d i a ↔ w = econst d ∧ y = pat d (⟨i, hi⟩ : {j // j ∉ S}) a := by
  constructor
  · intro h
    constructor
    · funext j
      have h1 := congrFun h j.1
      simp only [glue, dif_pos j.2] at h1
      rw [h1]
      have hj : j.1 ≠ i := fun e => hi (e ▸ j.2)
      simp only [pat, econst, if_neg hj]
    · funext j
      have h1 := congrFun h j.1
      simp only [glue, dif_neg j.2] at h1
      rw [h1]
      simp only [pat, Subtype.ext_iff]
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases hj : j ∈ S
    · have hj' : j ≠ i := fun e => hi (e ▸ hj)
      simp only [glue, dif_pos hj, pat, econst, if_neg hj']
    · simp only [glue, dif_neg hj, pat, Subtype.ext_iff]

end Glue

section Channel

variable {n : ℕ} (d : ℕ) (S : Finset (Fin n))

/-- `u` is not a single-slot pattern -/
def NonPat (u : (j : {j // j ∈ S}) → Fin (d + 1)) : Prop := ∀ i c, u ≠ pat d i c

open Classical in
/-- Kraus operators of the recovery channel `R_S`: for each slot `i ∈ S` the coherent map
`|pat_i c⟩ ↦ |c⟩`, and for each non-pattern basis vector `u` the map `|u⟩ ↦ |e⟩`. -/
noncomputable def kr (k : {j // j ∈ S} ⊕ ((j : {j // j ∈ S}) → Fin (d + 1))) :
    Matrix (Fin d ⊕ Unit) ((j : {j // j ∈ S}) → Fin (d + 1)) ℂ :=
  fun o w => match k, o with
    | Sum.inl i, Sum.inl c => if w = pat d i c then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr u, Sum.inr _ => if w = u ∧ NonPat d S u then 1 else 0

open Classical in
lemma kr_complete :
    ∑ k, (kr d S k)ᴴ * kr d S k = 1 := by
  ext w w'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, kr]
  simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, apply_ite star,
    star_one, ite_mul, one_mul, mul_ite, mul_one, mul_zero]
  by_cases hw : NonPat d S w
  · -- `w` is not a pattern: only the term `u = w` survives
    have h1 : ∀ i c, ¬ (w = pat d i c) := fun i c => hw i c
    simp only [h1, if_false, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single w]
    · by_cases hww : w = w'
      · subst hww
        simp [hw, Matrix.one_apply]
      · have : ¬ (w' = w) := fun h => hww h.symm
        simp [hw, this, hww, Matrix.one_apply]
    · intro u _ hu
      have : ¬ (w = u) := fun h => hu h.symm
      simp [this]
    · simp
  · -- `w = pat i0 c0`
    unfold NonPat at hw
    push Not at hw
    obtain ⟨i0, c0, hw0⟩ := hw
    have hnp : ¬ NonPat d S w := fun h => h i0 c0 hw0
    have h2 : ∀ u, ¬ (w = u ∧ NonPat d S u) := by
      rintro u ⟨rfl, hu⟩
      exact hnp hu
    simp only [h2, if_false, ite_self, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single c0]
      · subst hw0
        by_cases hww : pat d i0 c0 = w'
        · subst hww
          simp [Matrix.one_apply]
        · have : ¬ (w' = pat d i0 c0) := fun h => hww h.symm
          simp [this, hww, Matrix.one_apply]
      · intro c _ hc
        have : ¬ (w = pat d i0 c) := by
          rw [hw0, pat_eq_pat_iff]
          exact fun h => hc h.2.symm
        simp [this]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro c _
      have : ¬ (w = pat d i c) := by
        rw [hw0, pat_eq_pat_iff]
        exact fun h => hi h.1.symm
      simp [this]
    · simp

end Channel

section KrausFacts

lemma of_kraus_tp {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {κ : Type*} [Fintype κ]
    (K : κ → Matrix B A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    (MatrixMap.of_kraus K K).IsTracePreserving := by
  intro X
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle (K _) X ((K _)ᴴ)]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

lemma of_kraus_single_apply {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {κ : Type*}
    [Fintype κ] (K : κ → Matrix B A ℂ) (w w' : A) (o o' : B) :
    MatrixMap.of_kraus K K (Matrix.single w w' 1) o o' = ∑ k, K k o w * star (K k o' w') := by
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single w']
  · rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · simp [Matrix.single_apply, conjTranspose_apply]
    · intro b _ hb
      simp [Matrix.single_apply, hb, Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply]
    simp [Matrix.single_apply, hb, Ne.symm hb]
  · simp

end KrausFacts

lemma rot4 {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ e, ∑ a, ∑ b, ∑ c, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ b, ∑ e, ∑ c, f a b c e :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
    _ = ∑ a, ∑ e, ∑ b, ∑ c, f a b c e := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ e, ∑ a, ∑ b, ∑ c, f a b c e := Finset.sum_comm

section Eval

variable {n : ℕ} (d : ℕ) (S : Finset (Fin n))

open Classical in
lemma G_mem (i : Fin n) (hi : i ∈ S) (a a' : Fin d) (c : ℂ)
    (F : ((j : {j // j ∈ S}) → Fin (d + 1)) → ((j : {j // j ∈ S}) → Fin (d + 1)) → ℂ) :
    ∑ w, ∑ w', ∑ y : (j : {j // j ∉ S}) → Fin (d + 1), F w w' *
      (c * (if glue S w y = pat d i a then 1 else 0) *
        (if glue S w' y = pat d i a' then 1 else 0)) =
      c * F (pat d (⟨i, hi⟩ : {j // j ∈ S}) a) (pat d (⟨i, hi⟩ : {j // j ∈ S}) a') := by
  simp only [glue_eq_pat_mem d S i hi]
  rw [Finset.sum_eq_single (pat d (⟨i, hi⟩ : {j // j ∈ S}) a)]
  · rw [Finset.sum_eq_single (pat d (⟨i, hi⟩ : {j // j ∈ S}) a')]
    · rw [Finset.sum_eq_single (econst d)]
      · simp [mul_comm]
      · intro y _ hy
        simp [hy]
      · simp
    · intro w' _ hw'
      apply Finset.sum_eq_zero
      intro y _
      simp [hw']
    · simp
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro w' _
    apply Finset.sum_eq_zero
    intro y _
    simp [hw]
  · simp

open Classical in
lemma G_nmem (i : Fin n) (hi : i ∉ S) (a a' : Fin d) (c : ℂ)
    (F : ((j : {j // j ∈ S}) → Fin (d + 1)) → ((j : {j // j ∈ S}) → Fin (d + 1)) → ℂ) :
    ∑ w, ∑ w', ∑ y : (j : {j // j ∉ S}) → Fin (d + 1), F w w' *
      (c * (if glue S w y = pat d i a then 1 else 0) *
        (if glue S w' y = pat d i a' then 1 else 0)) =
      if a = a' then c * F (econst d) (econst d) else 0 := by
  simp only [glue_eq_pat_nmem d S i hi]
  rw [Finset.sum_eq_single (econst d)]
  · rw [Finset.sum_eq_single (econst d)]
    · rw [Finset.sum_eq_single (pat d (⟨i, hi⟩ : {j // j ∉ S}) a)]
      · by_cases haa : a = a'
        · subst haa
          simp [mul_comm]
        · have : ¬ (pat d (⟨i, hi⟩ : {j // j ∉ S}) a = pat d (⟨i, hi⟩ : {j // j ∉ S}) a') := by
            rw [pat_eq_pat_iff]
            exact fun h => haa h.2
          simp [haa, this]
      · intro y _ hy
        simp [hy]
      · simp
    · intro w' _ hw'
      apply Finset.sum_eq_zero
      intro y _
      simp [hw']
    · simp
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro w' _
    apply Finset.sum_eq_zero
    intro y _
    simp [hw]
  · simp

end Eval

section Values

variable {n : ℕ} (d : ℕ) (S : Finset (Fin n))

/-- the output of `R_S` on `|pat_i a⟩⟨pat_i a'|` -/
def val1 (a a' : Fin d) : (Fin d ⊕ Unit) → (Fin d ⊕ Unit) → ℂ
  | Sum.inl c, Sum.inl c' => if a = c ∧ a' = c' then 1 else 0
  | _, _ => 0

/-- the output of `R_S` on `|e…e⟩⟨e…e|` -/
def val2 : (Fin d ⊕ Unit) → (Fin d ⊕ Unit) → ℂ
  | Sum.inr _, Sum.inr _ => 1
  | _, _ => 0

lemma nonpat_econst : NonPat d S (econst d) := fun i c h => pat_ne_econst d i c h.symm

lemma not_nonpat_pat (i : {j // j ∈ S}) (a : Fin d) : ¬ NonPat d S (pat d i a) :=
  fun h => h i a rfl

open Classical in
lemma E1 (i : {j // j ∈ S}) (a a' : Fin d) (o o' : Fin d ⊕ Unit) :
    MatrixMap.of_kraus (kr d S) (kr d S) (Matrix.single (pat d i a) (pat d i a') 1) o o' =
      val1 d a a' o o' := by
  rw [of_kraus_single_apply, Fintype.sum_sum_type]
  have hz : ∀ u, ¬ (pat d i a = u ∧ NonPat d S u) := by
    rintro u ⟨rfl, hu⟩
    exact not_nonpat_pat d S i a hu
  rcases o with c | ⟨⟩ <;> rcases o' with c' | ⟨⟩
  · simp only [kr, star_zero, mul_zero, Finset.sum_const_zero, add_zero, val1]
    rw [Finset.sum_eq_single i]
    · by_cases h1 : a = c <;> by_cases h2 : a' = c' <;> simp [pat_eq_pat_iff, h1, h2]
    · intro j _ hj
      have : ¬ (i = j) := fun h => hj h.symm
      simp [pat_eq_pat_iff, this]
    · simp
  · simp [kr, val1]
  · simp [kr, val1]
  · simp [kr, val1, hz]

open Classical in
lemma E2 (o o' : Fin d ⊕ Unit) :
    MatrixMap.of_kraus (kr d S) (kr d S) (Matrix.single (econst d) (econst d) 1) o o' =
      val2 d o o' := by
  rw [of_kraus_single_apply, Fintype.sum_sum_type]
  have he : ∀ (i : {j // j ∈ S}) (c : Fin d), ¬ (econst d = pat d i c) :=
    fun i c h => pat_ne_econst d i c h.symm
  rcases o with c | ⟨⟩ <;> rcases o' with c' | ⟨⟩
  · simp [kr, val2, he]
  · simp [kr, val2]
  · simp [kr, val2]
  · simp only [kr, star_zero, mul_zero, Finset.sum_const_zero, zero_add, val2]
    rw [Finset.sum_eq_single (econst d)]
    · simp [nonpat_econst d S]
    · intro u _ hu
      have : ¬ (econst d = u) := fun h => hu h.symm
      simp [this]
    · simp

end Values

section State

variable (n d : ℕ)

/-- `u_i = ∑_a |a⟩_A ⊗ |pat_i a⟩` -/
noncomputable def uvec (i : Fin n) : Fin d × (Fin n → Fin (d + 1)) → ℂ :=
  fun x => if x.2 = pat d i x.1 then 1 else 0

/-- the extension `c ∑_i |u_i⟩⟨u_i|` -/
noncomputable def sig (c : ℂ) :
    Matrix (Fin d × (Fin n → Fin (d + 1))) (Fin d × (Fin n → Fin (d + 1))) ℂ :=
  ∑ i, c • vecMulVec (uvec n d i) (star (uvec n d i))

lemma sig_apply (c : ℂ) (a a' : Fin d) (z z' : Fin n → Fin (d + 1)) :
    sig n d c (a, z) (a', z') =
      ∑ i, c * (if z = pat d i a then 1 else 0) * (if z' = pat d i a' then 1 else 0) := by
  simp only [sig, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, uvec, Pi.star_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

lemma sig_psd (c : ℂ) (hc : 0 ≤ c) : (sig n d c).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc

lemma sig_trace (c : ℂ) : (sig n d c).trace = c * n * d := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, sig_apply]
  have h1 : ∀ (a : Fin d) (z : Fin n → Fin (d + 1)) (i : Fin n),
      c * (if z = pat d i a then (1 : ℂ) else 0) * (if z = pat d i a then 1 else 0) =
        if z = pat d i a then c else 0 := by
    intro a z i
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end State

lemma kron_id_left_apply {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (a a' : A) (b b' : B) :
    (MatrixMap.id A ℂ ⊗ₖₘ Φ) X (a, b) (a', b') =
      ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b' * X (a, c) (a', c') := by
  rw [kron_def]
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

theorem main (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) (d : ℕ) (hd : 1 ≤ d) :
    PQExtendible p q (rhoLam d ((q : ℝ) / (p + q))) := by
  classical
  have hnR : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by
    have : 1 ≤ p + q := by omega
    exact_mod_cast this
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set c : ℂ := (((((p + q : ℕ) : ℝ) * d)⁻¹ : ℝ) : ℂ) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact Complex.zero_le_real.mpr (by positivity)
  refine ⟨fun _ => d + 1, sig (p + q) d c, ⟨sig_psd _ _ c hc0, ?_⟩, ?_⟩
  · rw [sig_trace, hc]
    push_cast
    field_simp
  · intro S hS
    refine ⟨MatrixMap.of_kraus (kr d S) (kr d S),
      ⟨MatrixMap.of_kraus_isCompletelyPositive _, of_kraus_tp _ (kr_complete d S)⟩, ?_⟩
    ext ⟨a, o⟩ ⟨a', o'⟩
    rw [kron_id_left_apply]
    simp only [marginal, sig_apply, Finset.mul_sum]
    rw [rot4, ← Finset.sum_add_sum_compl S]
    have hmem : ∀ i ∈ S, (∑ w, ∑ w', ∑ y : (j : {j // j ∉ S}) → Fin (d + 1),
        MatrixMap.of_kraus (kr d S) (kr d S) (Matrix.single w w' 1) o o' *
          (c * (if glue S w y = pat d i a then 1 else 0) *
            (if glue S w' y = pat d i a' then 1 else 0))) = c * val1 d a a' o o' := by
      intro i hi
      rw [G_mem d S i hi a a' c (fun w w' =>
        MatrixMap.of_kraus (kr d S) (kr d S) (Matrix.single w w' 1) o o'), E1]
    have hnmem : ∀ i ∈ Sᶜ, (∑ w, ∑ w', ∑ y : (j : {j // j ∉ S}) → Fin (d + 1),
        MatrixMap.of_kraus (kr d S) (kr d S) (Matrix.single w w' 1) o o' *
          (c * (if glue S w y = pat d i a then 1 else 0) *
            (if glue S w' y = pat d i a' then 1 else 0))) =
          if a = a' then c * val2 d o o' else 0 := by
      intro i hi
      rw [G_nmem d S i (Finset.mem_compl.mp hi) a a' c (fun w w' =>
        MatrixMap.of_kraus (kr d S) (kr d S) (Matrix.single w w' 1) o o'), E2]
    rw [Finset.sum_congr rfl hmem, Finset.sum_congr rfl hnmem]
    simp only [Finset.sum_const, nsmul_eq_mul, hS, Finset.card_compl, Fintype.card_fin,
      Nat.add_sub_cancel]
    rcases o with c1 | ⟨⟩ <;> rcases o' with c2 | ⟨⟩
    · simp only [val1, val2, mul_zero, ite_self, add_zero, rhoLam]
      by_cases h : a = c1 ∧ a' = c2
      · rw [if_pos h, if_pos h, hc]
        push_cast
        field_simp
      · rw [if_neg h, if_neg h]
        simp
    · simp [val1, val2, rhoLam]
    · simp [val1, val2, rhoLam]
    · simp only [val1, val2, mul_zero, zero_add, mul_one, rhoLam]
      by_cases h : a = a'
      · rw [if_pos h, if_pos h, hc]
        push_cast
        field_simp
        ring
      · rw [if_neg h, if_neg h]
        simp

end L7
end DistMonogamy

open DistMonogamy

theorem solution (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) (d : ℕ) (hd : 1 ≤ d) :
    PQExtendible p q (rhoLam d ((q : ℝ) / (p + q))) :=
  L7.main p q hq hqp d hd
