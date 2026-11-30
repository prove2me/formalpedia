-- Prove2me | solution 1 for CliffordCert.Optimal.pauli_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:20.890709+00:00
-- url     : https://prove2.me/submissions/50caaf1f-9670-4fe7-85c9-35ec9221a5d1

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace PAux
open CliffordCert.Optimal
def p1F (x z : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => Complex.I ^ (x.val * z.val) *
    if a = b + x then (-1 : ℂ) ^ (z.val * b.val) else 0
def castF (x : ZMod 2) : Fin 2 := x
lemma castF_add (x y : ZMod 2) : castF (x + y) = castF x + castF y := rfl
def p1 (x z : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ := p1F (castF x) (castF z)
@[simp] lemma f11 : (1 : Fin 2) + 1 = 0 := rfl
@[simp] lemma fx11 (x : Fin 2) : x + 1 + 1 = x := by fin_cases x <;> rfl
def tp {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ j, A j (a j) (b j)
lemma pauli_eq {n : ℕ} (v : Label n) : pauli v = tp (fun j => p1 (v.1 j) (v.2 j)) := by
  ext a b
  simp only [pauli, ShallowShadows.ShadowNorm.pauli, tp, p1, labelBits, Matrix.of_apply]
  rfl
lemma tp_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tp A * tp B = tp (fun j => A j * B j) := by
  ext a c
  simp only [tp, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
lemma tp_trace {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (tp A) = ∏ j, Matrix.trace (A j) := by
  simp only [Matrix.trace, tp, Matrix.diag_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
lemma tp_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tp A)ᴴ = tp (fun j => (A j)ᴴ) := by
  ext a b
  simp [tp, Matrix.conjTranspose_apply]
lemma tp_one {n : ℕ} : tp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext a b
  simp only [tp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
lemma tp_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tp (fun j => c j • A j) = (∏ j, c j) • tp A := by
  ext a b
  simp [tp, Finset.prod_mul_distrib]
lemma p1F_mul (x z x' z' : Fin 2) : ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
    p1F x z * p1F x' z' = c • p1F (x + x') (z + z') := by
  fin_cases x <;> fin_cases z <;> fin_cases x' <;> fin_cases z' <;>
  first
  | (refine ⟨1, by simp, ?_⟩; ext a b; fin_cases a <;> fin_cases b <;>
      simp [p1F, Matrix.mul_apply]; done)
  | (refine ⟨-1, by simp, ?_⟩; ext a b; fin_cases a <;> fin_cases b <;>
      simp [p1F, Matrix.mul_apply]; done)
  | (refine ⟨Complex.I, by simp, ?_⟩; ext a b; fin_cases a <;> fin_cases b <;>
      simp [p1F, Matrix.mul_apply]; done)
  | (refine ⟨-Complex.I, by simp, ?_⟩; ext a b; fin_cases a <;> fin_cases b <;>
      simp [p1F, Matrix.mul_apply]; done)
lemma p1F_herm (x z : Fin 2) : (p1F x z)ᴴ = p1F x z := by
  fin_cases x <;> fin_cases z <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [p1F, Matrix.conjTranspose_apply]
lemma p1F_sq (x z : Fin 2) : p1F x z * p1F x z = 1 := by
  fin_cases x <;> fin_cases z <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [p1F, Matrix.mul_apply, Matrix.one_apply]
lemma p1F_comm (x z x' z' : Fin 2) :
    p1F x z * p1F x' z' = ((-1 : ℂ) ^ ((x * z' + z * x').val)) • (p1F x' z' * p1F x z) := by
  fin_cases x <;> fin_cases z <;> fin_cases x' <;> fin_cases z' <;> ext a b <;>
    fin_cases a <;> fin_cases b <;> simp [p1F, Matrix.mul_apply]
lemma p1F_trace (x z x' z' : Fin 2) :
    Matrix.trace (p1F x z * p1F x' z') = if x = x' ∧ z = z' then 2 else 0 := by
  fin_cases x <;> fin_cases z <;> fin_cases x' <;> fin_cases z' <;>
    simp [p1F, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag] <;> norm_num
lemma p1F_00 : p1F 0 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [p1F]
lemma p1_mul (x z x' z' : ZMod 2) : ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
    p1 x z * p1 x' z' = c • p1 (x + x') (z + z') := by
  unfold p1; rw [castF_add, castF_add]; exact p1F_mul _ _ _ _
lemma p1_herm (x z : ZMod 2) : (p1 x z)ᴴ = p1 x z := p1F_herm _ _
lemma p1_sq (x z : ZMod 2) : p1 x z * p1 x z = 1 := p1F_sq _ _
lemma p1_comm (x z x' z' : ZMod 2) :
    p1 x z * p1 x' z' = ((-1 : ℂ) ^ ((x * z' + z * x').val)) • (p1 x' z' * p1 x z) :=
  p1F_comm _ _ _ _
lemma p1_trace (x z x' z' : ZMod 2) :
    Matrix.trace (p1 x z * p1 x' z') = if x = x' ∧ z = z' then 2 else 0 :=
  p1F_trace _ _ _ _
lemma p1_00 : p1 0 0 = 1 := p1F_00
def PS (c : ℂ) : Prop := c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I
lemma PS_mul {a b : ℂ} (ha : PS a) (hb : PS b) : PS (a * b) := by
  unfold PS at *
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp
lemma pauli_zero (n : ℕ) : pauli (0 : Label n) = 1 := by
  rw [pauli_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  rw [p1_00]; exact tp_one
theorem pauli_mul' {n : ℕ} (v w : Label n) :
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauli v * pauli w = c • pauli (v + w) := by
  choose c hc hm using p1_mul
  refine ⟨∏ j, c (v.1 j) (v.2 j) (w.1 j) (w.2 j), ?_, ?_⟩
  · exact Finset.prod_induction _ PS (fun a b => PS_mul) (Or.inl rfl) (fun j _ => hc _ _ _ _)
  · rw [pauli_eq, pauli_eq, pauli_eq, tp_mul]
    simp_rw [hm]
    rw [tp_smul]; rfl
lemma neg_one_pow_add (x y : ZMod 2) :
    (-1 : ℂ) ^ ((x + y).val) = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rw [ZMod.val_add]
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with h1 | h1 <;>
  rcases (show y.val = 0 ∨ y.val = 1 by omega) with h2 | h2 <;> rw [h1, h2] <;> norm_num
lemma neg_one_pow_sum {ι : Type} (s : Finset ι) (k : ι → ZMod 2) :
    ∏ i ∈ s, (-1 : ℂ) ^ (k i).val = (-1 : ℂ) ^ ((∑ i ∈ s, k i).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_one_pow_add, ih]
lemma pauli_herm {n : ℕ} (v : Label n) : (pauli v).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [pauli_eq, tp_conjTranspose]; simp_rw [p1_herm]
lemma pauli_sq {n : ℕ} (v : Label n) : pauli v * pauli v = 1 := by
  rw [pauli_eq, tp_mul]; simp_rw [p1_sq]; exact tp_one
lemma pauli_comm {n : ℕ} (v w : Label n) :
    pauli v * pauli w = ((-1 : ℂ) ^ (commutation v w).val) • (pauli w * pauli v) := by
  rw [pauli_eq, pauli_eq, tp_mul, tp_mul]
  have hfun : (fun j => p1 (v.1 j) (v.2 j) * p1 (w.1 j) (w.2 j)) = fun j =>
      ((-1 : ℂ) ^ ((v.1 j * w.2 j + v.2 j * w.1 j).val)) • (p1 (w.1 j) (w.2 j) * p1 (v.1 j) (v.2 j)) :=
    funext fun j => p1_comm _ _ _ _
  rw [hfun, tp_smul]
  congr 1
  rw [commutation, ← neg_one_pow_sum]
lemma trace_pp {n : ℕ} (v w : Label n) :
    Matrix.trace (pauli v * pauli w) = if v = w then (2 : ℂ) ^ n else 0 := by
  rw [pauli_eq, pauli_eq, tp_mul, tp_trace]
  simp_rw [p1_trace]
  by_cases h : v = w
  · subst h; simp
  · rw [if_neg h]
    have : ∃ j, ¬ (v.1 j = w.1 j ∧ v.2 j = w.2 j) := by
      by_contra hc
      push Not at hc
      exact h (Prod.ext (funext fun j => (hc j).1) (funext fun j => (hc j).2))
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj])
lemma pauli_linInd (n : ℕ) : LinearIndependent ℂ (fun v : Label n => pauli v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg w
  have h := congrArg (fun M => Matrix.trace (M * pauli w)) hg
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, trace_pp,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.zero_mul, Matrix.trace_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (by simp)
lemma pauli_span (n : ℕ) (T : Mat (Bits n)) : ∃ c : Label n → ℂ, ∑ v, c v • pauli v = T := by
  have hs := (pauli_linInd n).span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_matrix]; simp [Fintype.card_prod, Fintype.card_fun, ZMod.card])
  have : T ∈ Submodule.span ℂ (Set.range fun v : Label n => pauli v) := by rw [hs]; trivial
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
lemma sum_ne_zero_eq {n : ℕ} {M : Type} [AddCommMonoid M] (f : Label n → M) (h0 : f 0 = 0) :
    ∑ v : Label n with v ≠ 0, f v = ∑ v, f v := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with h
  · rfl
  · push Not at h; subst h; exact h0.symm
theorem coords (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Label n, (pauli v).IsHermitian ∧ pauli v * pauli v = 1) ∧
    (∀ v w : Label n,
      pauli v * pauli w = ((-1 : ℂ)^(commutation v w).val) • (pauli w * pauli v)) ∧
    (∀ v w : Label n, Matrix.trace (pauli v * pauli w) =
      if v = w then (2 : ℂ)^n else 0) ∧
    (∀ v w : Label n, born
      (((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℂ) • pauli v)
      (((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℂ) • pauli w) = if v = w then 1 else 0) ∧
    (∀ T : Mat (Bits n), T.IsHermitian → ∃! t : Label n → ℝ,
      T = ∑ v, ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) • pauli v) ∧
    (∀ T : Mat (Bits n), T.IsHermitian → Matrix.trace T = 0 →
      ∃! t : Label n → ℝ, t 0 = 0 ∧
        T = ∑ v : Label n with v ≠ 0,
          ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) • pauli v ∧
        hsSq T = ∑ v : Label n with v ≠ 0, (t v)^2) := by
  set sd := Real.sqrt ((2 : ℝ)^n) with hsd
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr (by positivity)
  have hsd_sq : sd * sd = (2 : ℝ)^n := Real.mul_self_sqrt (by positivity)
  have uniq : ∀ (a b : Label n → ℂ), ∑ v, a v • pauli v = ∑ v, b v • pauli v → a = b := by
    intro a b h
    have := Fintype.linearIndependent_iff.mp (pauli_linInd n) (fun v => a v - b v)
      (by simp [sub_smul, Finset.sum_sub_distrib, h])
    funext v; exact sub_eq_zero.mp (this v)
  have exist5 : ∀ T : Mat (Bits n), T.IsHermitian →
      ∃ t : Label n → ℝ, T = ∑ v, ((t v / sd : ℝ) : ℂ) • pauli v := by
    intro T hT
    obtain ⟨c, hc⟩ := pauli_span n T
    have hreal : ∀ v, star (c v) = c v := by
      have h2 : ∑ v, star (c v) • pauli v = T := by
        conv_rhs => rw [← hT.eq, ← hc]
        rw [Matrix.conjTranspose_sum]
        simp [Matrix.conjTranspose_smul, (pauli_herm _).eq]
      exact congrFun (uniq _ _ (h2.trans hc.symm))
    refine ⟨fun v => (c v).re * sd, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have h1 : ((c v).re * sd / sd : ℝ) = (c v).re := by field_simp
    rw [h1]
    congr 1
    exact (Complex.conj_eq_iff_re.mp (hreal v)).symm
  have uniq5 : ∀ t t' : Label n → ℝ, ∑ v, ((t v / sd : ℝ) : ℂ) • pauli v =
      ∑ v, ((t' v / sd : ℝ) : ℂ) • pauli v → t = t' := by
    intro t t' h
    have := uniq _ _ h
    funext v
    have h2 := congrFun this v
    simp only [Complex.ofReal_inj] at h2
    exact (div_left_inj' hsd_pos.ne').mp h2
  have htr : ∀ v : Label n, Matrix.trace (pauli v) = if v = 0 then (2 : ℂ)^n else 0 := by
    intro v; simpa [pauli_zero] using trace_pp v 0
  refine ⟨fun v => ⟨pauli_herm v, pauli_sq v⟩, pauli_comm, trace_pp, ?_, ?_, ?_⟩
  · intro v w
    simp only [born, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, trace_pp, smul_eq_mul]
    split_ifs
    · have : ((sd : ℂ))⁻¹ * ((sd : ℂ)⁻¹ * (2 : ℂ)^n) = ((sd⁻¹ * (sd⁻¹ * (2 : ℝ)^n) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re, ← hsd_sq]; field_simp
    · simp
  · intro T hT
    obtain ⟨t, ht⟩ := exist5 T hT
    exact ⟨t, ht, fun t' ht' => uniq5 _ _ (ht'.symm.trans ht)⟩
  · intro T hT htr0
    obtain ⟨t, ht⟩ := exist5 T hT
    have ht0 : t 0 = 0 := by
      have h := congrArg Matrix.trace ht
      rw [htr0] at h
      simp only [Matrix.trace_sum, Matrix.trace_smul, htr, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      have h2 : ((t 0 / sd : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.mp h.symm with h3 | h3
        · exact h3
        · exact absurd h3 (by simp)
      have h4 : t 0 / sd = 0 := by exact_mod_cast h2
      rcases div_eq_zero_iff.mp h4 with h5 | h5
      · exact h5
      · exact absurd h5 hsd_pos.ne'
    have hfull : ∀ t' : Label n → ℝ, t' 0 = 0 →
        ∑ v : Label n with v ≠ 0, ((t' v / sd : ℝ) : ℂ) • pauli v =
          ∑ v, ((t' v / sd : ℝ) : ℂ) • pauli v := by
      intro t' h0
      exact sum_ne_zero_eq _ (by simp [h0])
    refine ⟨t, ⟨ht0, ?_, ?_⟩, ?_⟩
    · rw [hfull t ht0]; exact ht
    · rw [sum_ne_zero_eq (fun v => (t v)^2) (by simp [ht0])]
      unfold hsSq
      rw [hT.eq]
      conv_lhs => rw [ht]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, trace_pp, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have : ((t v / sd : ℝ) : ℂ) * (((t v / sd : ℝ) : ℂ) * (2 : ℂ)^n) =
          (((t v / sd) * ((t v / sd) * (2 : ℝ)^n) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re, ← hsd_sq]
      field_simp
    · rintro t' ⟨h0, hexp, -⟩
      apply uniq5
      rw [← hfull t' h0, ← hexp, ← ht]
end PAux
open CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Label n, (pauli v).IsHermitian ∧ pauli v * pauli v = 1) ∧
    (∀ v w : Label n,
      pauli v * pauli w = ((-1 : ℂ)^(commutation v w).val) • (pauli w * pauli v)) ∧
    (∀ v w : Label n, Matrix.trace (pauli v * pauli w) =
      if v = w then (2 : ℂ)^n else 0) ∧
    (∀ v w : Label n, born
      (((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℂ) • pauli v)
      (((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℂ) • pauli w) = if v = w then 1 else 0) ∧
    (∀ T : Mat (Bits n), T.IsHermitian → ∃! t : Label n → ℝ,
      T = ∑ v, ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) • pauli v) ∧
    (∀ T : Mat (Bits n), T.IsHermitian → Matrix.trace T = 0 →
      ∃! t : Label n → ℝ, t 0 = 0 ∧
        T = ∑ v : Label n with v ≠ 0,
          ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) • pauli v ∧
        hsSq T = ∑ v : Label n with v ≠ 0, (t v)^2) := PAux.coords n hn
