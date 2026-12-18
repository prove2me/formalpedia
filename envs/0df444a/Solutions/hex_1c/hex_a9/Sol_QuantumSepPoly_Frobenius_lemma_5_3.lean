-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:29:30.375692+00:00
-- url     : https://prove2.me/submissions/04c96cce-16c5-4be0-8605-c41ba2e183ae

import Definitions.hex_2e.hex_7c.Def_QuantumSepPoly_Frobenius_CSPReduction

open QuantumSepPoly.Frobenius

namespace A53

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℂ ((Fin d × Fin d) × (Fin d × Fin d))

noncomputable def vec (A : Bip d) : E d := WithLp.toLp 2 (fun p => A p.1 p.2)

lemma vec_add (A B : Bip d) : vec (A + B) = vec A + vec B := by
  unfold vec; rw [← WithLp.toLp_add]; rfl

lemma vec_sub (A B : Bip d) : vec (A - B) = vec A - vec B := by
  unfold vec; rw [← WithLp.toLp_sub]; rfl

lemma vec_smul (c : ℂ) (A : Bip d) : vec (c • A) = c • vec A := by
  unfold vec; rw [← WithLp.toLp_smul]; rfl

lemma norm_vec (A : Bip d) : ‖vec A‖ = frob A := by
  rw [EuclideanSpace.norm_eq, frob, Fintype.sum_prod_type]
  rfl

lemma frob_nonneg' {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frob A ^ 2 = ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
  rw [frob, Real.sq_sqrt (by positivity)]

lemma frob_add_le (A B : Bip d) : frob (A + B) ≤ frob A + frob B := by
  rw [← norm_vec, ← norm_vec, ← norm_vec, vec_add]; exact norm_add_le _ _

lemma frob_sub_le (A B : Bip d) : frob (A - B) ≤ frob A + frob B := by
  rw [← norm_vec, ← norm_vec, ← norm_vec, vec_sub]; exact norm_sub_le _ _

lemma frob_smul (c : ℂ) (A : Bip d) : frob (c • A) = ‖c‖ * frob A := by
  rw [← norm_vec, ← norm_vec, vec_smul, norm_smul]

lemma frob_le_of_sq_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : (∑ a, ∑ b, ‖A a b‖ ^ 2) ≤ c ^ 2) : frob A ≤ c := by
  rw [frob]; exact Real.sqrt_le_iff.mpr ⟨hc, h⟩

lemma frob_tensorOp (A B : Op d) : frob (tensorOp A B) = frob A * frob B := by
  rw [frob, frob, frob, ← Real.sqrt_mul (by positivity)]
  congr 1
  have h : ∀ (i j : Fin d × Fin d), ‖tensorOp A B i j‖ ^ 2 = ‖A i.1 j.1‖ ^ 2 * ‖B i.2 j.2‖ ^ 2 := by
    intro i j; simp [tensorOp, norm_mul, mul_pow]
  simp only [h]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [Finset.sum_mul_sum]

lemma frob_one_op : frob (1 : Op d) = Real.sqrt d := by
  rw [frob]
  congr 1
  have h : ∀ a b : Fin d, ‖(1 : Op d) a b‖ ^ 2 = if a = b then 1 else 0 := by
    intro a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma frob_one_bip : frob (1 : Bip d) = d := by
  rw [frob]
  have h : ∀ a b : Fin d × Fin d, ‖(1 : Bip d) a b‖ ^ 2 = if a = b then 1 else 0 := by
    intro a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rw [Real.sqrt_mul_self (by positivity)]

lemma sum_norm_sq_le {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i, z i‖ ≤ ∑ i, ‖z i‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖z i‖)
  simp only [Finset.card_univ] at h2
  calc ‖∑ i, z i‖ ^ 2 ≤ (∑ i, ‖z i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma frob_trace1 (X : Bip d) : frob (trace1 X) ≤ Real.sqrt d * frob X := by
  apply frob_le_of_sq_le _ (mul_nonneg (Real.sqrt_nonneg _) (frob_nonneg' X))
  rw [mul_pow, Real.sq_sqrt (by positivity), frob_sq]
  calc (∑ a, ∑ b, ‖trace1 X a b‖ ^ 2) ≤ ∑ a : Fin d, ∑ b : Fin d, (d : ℝ) * ∑ c : Fin d, ‖X (a, c) (b, c)‖ ^ 2 := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
        have := sum_norm_sq_le (fun c : Fin d => X (a, c) (b, c))
        simpa [trace1] using this
    _ = (d : ℝ) * ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d, ‖X (a, c) (b, c)‖ ^ 2 := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact Finset.sum_comm
    _ ≤ (d : ℝ) * ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d, ‖X i j‖ ^ 2 := by
        gcongr
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ => ?_))
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum (fun b _ => ?_)
        exact Finset.single_le_sum (f := fun e => ‖X (a, c) (b, e)‖ ^ 2)
          (fun e _ => by positivity) (Finset.mem_univ c)

lemma frob_trace0 (X : Bip d) : frob (trace0 X) ≤ Real.sqrt d * frob X := by
  apply frob_le_of_sq_le _ (mul_nonneg (Real.sqrt_nonneg _) (frob_nonneg' X))
  rw [mul_pow, Real.sq_sqrt (by positivity), frob_sq]
  calc (∑ c, ∑ e, ‖trace0 X c e‖ ^ 2) ≤ ∑ c : Fin d, ∑ e : Fin d, (d : ℝ) * ∑ a : Fin d, ‖X (a, c) (a, e)‖ ^ 2 := by
        refine Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun e _ => ?_))
        have := sum_norm_sq_le (fun a : Fin d => X (a, c) (a, e))
        simpa [trace0] using this
    _ = (d : ℝ) * ∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, ‖X (a, c) (a, e)‖ ^ 2 := by
        simp only [Finset.mul_sum]
        calc (∑ c : Fin d, ∑ e : Fin d, ∑ a : Fin d, (d : ℝ) * ‖X (a, c) (a, e)‖ ^ 2)
            = ∑ c : Fin d, ∑ a : Fin d, ∑ e : Fin d, (d : ℝ) * ‖X (a, c) (a, e)‖ ^ 2 :=
              Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
          _ = ∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, (d : ℝ) * ‖X (a, c) (a, e)‖ ^ 2 :=
              Finset.sum_comm
    _ ≤ (d : ℝ) * ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d, ‖X i j‖ ^ 2 := by
        gcongr
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ => ?_))
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun b => ∑ e, ‖X (a, c) (b, e)‖ ^ 2)
          (fun b _ => by positivity) (Finset.mem_univ a)

lemma norm_trace_le (X : Bip d) : ‖X.trace‖ ≤ d * frob X := by
  have h := sum_norm_sq_le (fun i : Fin d × Fin d => X i i)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have h2 : (∑ i : Fin d × Fin d, ‖X i i‖ ^ 2) ≤ frob X ^ 2 := by
    rw [frob_sq]
    exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum (f := fun j => ‖X i j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  have h3 : ‖X.trace‖ ^ 2 ≤ ((d : ℝ) * frob X) ^ 2 := by
    rw [Matrix.trace]
    calc ‖∑ i, X.diag i‖ ^ 2 ≤ ((d * d : ℕ) : ℝ) * ∑ i : Fin d × Fin d, ‖X i i‖ ^ 2 := h
      _ ≤ ((d * d : ℕ) : ℝ) * frob X ^ 2 := by gcongr
      _ = ((d : ℝ) * frob X) ^ 2 := by push_cast; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) (frob_nonneg' X)) two_ne_zero).mp h3

lemma frob_project (hd : 0 < d) (X : Bip d) : frob (project X) ≤ 4 * frob X := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
  have t1 : frob ((1 / (d : ℂ)) • tensorOp (trace1 X) 1) ≤ frob X := by
    rw [frob_smul, frob_tensorOp, frob_one_op]
    have : ‖(1 / (d : ℂ))‖ = 1 / d := by simp
    rw [this]
    calc 1 / (d : ℝ) * (frob (trace1 X) * Real.sqrt d) ≤ 1 / d * (Real.sqrt d * frob X * Real.sqrt d) := by
          gcongr; exact frob_trace1 X
      _ = frob X := by field_simp; rw [Real.sq_sqrt hdpos.le]
  have t2 : frob ((1 / (d : ℂ)) • tensorOp 1 (trace0 X)) ≤ frob X := by
    rw [frob_smul, frob_tensorOp, frob_one_op]
    have : ‖(1 / (d : ℂ))‖ = 1 / d := by simp
    rw [this]
    calc 1 / (d : ℝ) * (Real.sqrt d * frob (trace0 X)) ≤ 1 / d * (Real.sqrt d * (Real.sqrt d * frob X)) := by
          gcongr; exact frob_trace0 X
      _ = frob X := by field_simp; rw [Real.sq_sqrt hdpos.le]
  have t3 : frob (alpha X • (1 : Bip d)) ≤ frob X := by
    rw [frob_smul, frob_one_bip, alpha, norm_div, norm_pow, Complex.norm_natCast]
    calc ‖X.trace‖ / (d : ℝ) ^ 2 * d ≤ (d * frob X) / (d : ℝ) ^ 2 * d := by
          gcongr; exact norm_trace_le X
      _ = frob X := by field_simp
  unfold project
  calc frob (X - (1 / (d : ℂ)) • tensorOp (trace1 X) 1 - (1 / (d : ℂ)) • tensorOp 1 (trace0 X) + alpha X • 1)
      ≤ frob (X - (1 / (d : ℂ)) • tensorOp (trace1 X) 1 - (1 / (d : ℂ)) • tensorOp 1 (trace0 X)) + frob (alpha X • (1 : Bip d)) := frob_add_le _ _
    _ ≤ (frob (X - (1 / (d : ℂ)) • tensorOp (trace1 X) 1) + frob ((1 / (d : ℂ)) • tensorOp 1 (trace0 X))) + frob (alpha X • (1 : Bip d)) := by
        gcongr; exact frob_sub_le _ _
    _ ≤ ((frob X + frob ((1 / (d : ℂ)) • tensorOp (trace1 X) 1)) + frob ((1 / (d : ℂ)) • tensorOp 1 (trace0 X))) + frob (alpha X • (1 : Bip d)) := by
        gcongr; exact frob_sub_le _ _
    _ ≤ 4 * frob X := by linarith


lemma entry_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ maxEntry M := by
  unfold maxEntry
  exact Finset.le_sup' (fun a : Option (ι × ι) => match a with | none => 0 | some (i, j) => ‖M i j‖)
    (Finset.mem_univ (some (i, j)))

lemma maxEntry_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ maxEntry M := by
  unfold maxEntry
  exact Finset.le_sup' (fun a : Option (ι × ι) => match a with | none => 0 | some (i, j) => ‖M i j‖)
    (Finset.mem_univ none)

lemma maxEntry_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖M i j‖ ≤ c) : maxEntry M ≤ c := by
  unfold maxEntry
  apply Finset.sup'_le
  rintro (_ | ⟨i, j⟩) _
  · exact hc
  · exact h i j

lemma entry_le_frob {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ frob M := by
  rw [frob]
  apply Real.le_sqrt_of_sq_le
  calc ‖M i j‖ ^ 2 ≤ ∑ b, ‖M i b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b => ‖M i b‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, ‖M a b‖ ^ 2 :=
        Finset.single_le_sum (f := fun a => ∑ b, ‖M a b‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ i)

lemma maxEntry_le_frob {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : maxEntry M ≤ frob M :=
  maxEntry_le M (frob_nonneg' M) (entry_le_frob M)

lemma norm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) : ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma project_entry (hd : 0 < d) (X : Bip d) (i j : Fin d × Fin d) :
    ‖project X i j‖ ≤ 4 * maxEntry X := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set m := maxEntry X with hm
  have hm0 : 0 ≤ m := maxEntry_nonneg X
  have h1 : ∀ a b, ‖trace1 X a b‖ ≤ d * m := by
    intro a b
    calc ‖trace1 X a b‖ = ‖∑ c, X (a, c) (b, c)‖ := rfl
      _ ≤ ∑ c, ‖X (a, c) (b, c)‖ := norm_sum_le _ _
      _ ≤ ∑ _c : Fin d, m := Finset.sum_le_sum (fun c _ => entry_le _ _ _)
      _ = d * m := by simp
  have h0 : ∀ c e, ‖trace0 X c e‖ ≤ d * m := by
    intro c e
    calc ‖trace0 X c e‖ = ‖∑ a, X (a, c) (a, e)‖ := rfl
      _ ≤ ∑ a, ‖X (a, c) (a, e)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin d, m := Finset.sum_le_sum (fun a _ => entry_le _ _ _)
      _ = d * m := by simp
  have ha : ‖alpha X‖ ≤ m := by
    rw [alpha, norm_div, norm_pow, Complex.norm_natCast]
    have : ‖X.trace‖ ≤ (d : ℝ) ^ 2 * m := by
      calc ‖X.trace‖ = ‖∑ i, X i i‖ := rfl
        _ ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d × Fin d, m := Finset.sum_le_sum (fun i _ => entry_le _ _ _)
        _ = (d : ℝ) ^ 2 * m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    rw [div_le_iff₀ (by positivity)]; linarith
  have hinv : ‖(1 / (d : ℂ))‖ = 1 / d := by simp
  have e1 : ‖((1 / (d : ℂ)) • tensorOp (trace1 X) 1) i j‖ ≤ m := by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hinv]
    simp only [tensorOp]
    rw [norm_mul]
    calc 1 / (d : ℝ) * (‖trace1 X i.1 j.1‖ * ‖(1 : Op d) i.2 j.2‖) ≤ 1 / d * ((d * m) * 1) := by
          gcongr; exact h1 _ _; exact norm_one_le _ _
      _ = m := by field_simp
  have e0 : ‖((1 / (d : ℂ)) • tensorOp 1 (trace0 X)) i j‖ ≤ m := by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hinv]
    simp only [tensorOp]
    rw [norm_mul]
    calc 1 / (d : ℝ) * (‖(1 : Op d) i.1 j.1‖ * ‖trace0 X i.2 j.2‖) ≤ 1 / d * (1 * (d * m)) := by
          gcongr; exact norm_one_le _ _; exact h0 _ _
      _ = m := by field_simp
  have eα : ‖(alpha X • (1 : Bip d)) i j‖ ≤ m := by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    calc ‖alpha X‖ * ‖(1 : Bip d) i j‖ ≤ m * 1 := by
          gcongr; exact norm_one_le _ _
      _ = m := mul_one _
  unfold project
  simp only [Matrix.add_apply, Matrix.sub_apply]
  have eX : ‖X i j‖ ≤ m := entry_le _ _ _
  calc ‖X i j - ((1 / (d : ℂ)) • tensorOp (trace1 X) 1) i j - ((1 / (d : ℂ)) • tensorOp 1 (trace0 X)) i j
        + (alpha X • (1 : Bip d)) i j‖
      ≤ ‖X i j - ((1 / (d : ℂ)) • tensorOp (trace1 X) 1) i j - ((1 / (d : ℂ)) • tensorOp 1 (trace0 X)) i j‖
        + ‖(alpha X • (1 : Bip d)) i j‖ := norm_add_le _ _
    _ ≤ (‖X i j - ((1 / (d : ℂ)) • tensorOp (trace1 X) 1) i j‖ + ‖((1 / (d : ℂ)) • tensorOp 1 (trace0 X)) i j‖)
        + ‖(alpha X • (1 : Bip d)) i j‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((‖X i j‖ + ‖((1 / (d : ℂ)) • tensorOp (trace1 X) 1) i j‖) + ‖((1 / (d : ℂ)) • tensorOp 1 (trace0 X)) i j‖)
        + ‖(alpha X • (1 : Bip d)) i j‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 4 * m := by linarith

lemma maxEntry_project (hd : 0 < d) (X : Bip d) : maxEntry (project X) ≤ 4 * maxEntry X :=
  maxEntry_le _ (by linarith [maxEntry_nonneg X]) (project_entry hd X)

lemma unitary_entry_le (U : Op d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ‖U i j‖ ≤ 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hU
  have hjj := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at hjj
  have hre : (∑ k, ‖U k j‖ ^ 2) = 1 := by
    have := congrArg Complex.re hjj
    simp only [Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun k => ‖U k j‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

lemma rotate_entry (M : Bip d) (U V : Op d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d × Fin d) :
    ‖locallyRotate M U V i j‖ ≤ (d : ℝ) ^ 4 * maxEntry M := by
  have hT : ∀ k l, ‖tensorOp U V k l‖ ≤ 1 := by
    intro k l
    simp only [tensorOp, norm_mul]
    calc ‖U k.1 l.1‖ * ‖V k.2 l.2‖ ≤ 1 * 1 :=
          mul_le_mul (unitary_entry_le U hU _ _) (unitary_entry_le V hV _ _) (norm_nonneg _)
            zero_le_one
      _ = 1 := by norm_num
  have hm0 := maxEntry_nonneg M
  have hcard : (∑ _k : Fin d × Fin d, maxEntry M) = (d : ℝ) ^ 2 * maxEntry M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hinner : ∀ l, ‖((tensorOp U V).conjTranspose * M) i l‖ ≤ (d : ℝ) ^ 2 * maxEntry M := by
    intro l
    rw [Matrix.mul_apply, ← hcard]
    calc ‖∑ k, (tensorOp U V).conjTranspose i k * M k l‖
        ≤ ∑ k, ‖(tensorOp U V).conjTranspose i k * M k l‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d × Fin d, maxEntry M := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
          calc ‖tensorOp U V k i‖ * ‖M k l‖ ≤ 1 * maxEntry M :=
                mul_le_mul (hT _ _) (entry_le _ _ _) (norm_nonneg _) zero_le_one
            _ = maxEntry M := one_mul _
  unfold locallyRotate
  rw [Matrix.mul_apply]
  calc ‖∑ l, ((tensorOp U V).conjTranspose * M) i l * tensorOp U V l j‖
      ≤ ∑ l, ‖((tensorOp U V).conjTranspose * M) i l * tensorOp U V l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin d × Fin d, ((d : ℝ) ^ 2 * maxEntry M) := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        rw [norm_mul]
        calc ‖((tensorOp U V).conjTranspose * M) i l‖ * ‖tensorOp U V l j‖
            ≤ ((d : ℝ) ^ 2 * maxEntry M) * 1 :=
              mul_le_mul (hinner l) (hT _ _) (norm_nonneg _) (by positivity)
          _ = (d : ℝ) ^ 2 * maxEntry M := mul_one _
    _ = (d : ℝ) ^ 4 * maxEntry M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring


/-- The numerical constant of `param_bound`. -/
noncomputable def Kc : ℝ := 800 * (16 * 10 ^ 6 + 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1)) + 5

lemma Kc_pos : 0 < Kc := by unfold Kc; norm_num

lemma param_bound (γ η Y : ℝ) (hγ0 : 0 ≤ γ) (hη : 0 < η) (hY1 : 1 ≤ Y) (hγY : γ ≤ Y)
    (hηY : 1 / η ≤ Y) :
    0 < discEpsilon γ η ∧
    8 * (discKappa γ η / discEpsilon γ η) + 5 ≤ Kc * Y ^ 20 := by
  have hY0 : 0 ≤ Y := by linarith
  have hiη : 0 < 1 / η := by positivity
  have hs1 : 1 ≤ sigmaParam γ (η / 4) := le_max_left _ _
  have hs : sigmaParam γ (η / 4) ≤ 49 * Y ^ 2 := by
    unfold sigmaParam
    apply max_le
    · nlinarith
    · have h1 : 12 * γ / (η / 4) = 48 * (γ * (1 / η)) := by field_simp; ring
      rw [h1]
      have : γ * (1 / η) ≤ Y * Y := mul_le_mul hγY hηY hiη.le hY0
      nlinarith
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsq2' : 1 ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  set κ := discKappa γ η with hκdef
  have hκe : κ = Real.sqrt 2 * (sigmaParam γ (η / 4) + 1) := rfl
  have hκ1 : 1 ≤ κ := by rw [hκe]; nlinarith
  have hκ : κ ≤ 100 * Y ^ 2 := by rw [hκe]; nlinarith
  have hκ0 : 0 ≤ κ := by linarith
  set lam := discLambda γ η with hlamdef
  have hlame : lam = 1 + (γ ^ 2 + γ ^ 2 * κ ^ 4) / η := rfl
  have hY2 : Y ^ 2 ≤ Y ^ 10 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY10 : Y ^ 10 ≤ Y ^ 11 := pow_le_pow_right₀ hY1 (by norm_num)
  have hκ4 : κ ^ 4 ≤ 10 ^ 8 * Y ^ 8 := by
    calc κ ^ 4 ≤ (100 * Y ^ 2) ^ 4 := pow_le_pow_left₀ hκ0 hκ 4
      _ = 10 ^ 8 * Y ^ 8 := by ring
  have hγ2 : γ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hγ0 hγY 2
  have hlam1 : 1 ≤ lam := by
    rw [hlame]; have : 0 ≤ (γ ^ 2 + γ ^ 2 * κ ^ 4) / η := by positivity
    linarith
  have hlam : lam ≤ (2 + 10 ^ 8) * Y ^ 11 := by
    rw [hlame]
    have h1 : γ ^ 2 + γ ^ 2 * κ ^ 4 ≤ (1 + 10 ^ 8) * Y ^ 10 := by
      have : γ ^ 2 * κ ^ 4 ≤ Y ^ 2 * (10 ^ 8 * Y ^ 8) :=
        mul_le_mul hγ2 hκ4 (by positivity) (by positivity)
      nlinarith
    have h2 : (γ ^ 2 + γ ^ 2 * κ ^ 4) / η ≤ (1 + 10 ^ 8) * Y ^ 10 * Y := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h1 hηY hiη.le (by positivity)
    have h3 : (1 + 10 ^ 8) * Y ^ 10 * Y = (1 + 10 ^ 8) * Y ^ 11 := by ring
    have h4 : (1 : ℝ) ≤ Y ^ 11 := one_le_pow₀ hY1
    nlinarith
  set den := 16 * γ * κ ^ 3 + 32 * lam * κ * (κ ^ 2 + 1) with hden
  have hden0 : 0 < den := by
    have : 0 < 32 * lam * κ * (κ ^ 2 + 1) := by positivity
    have : 0 ≤ 16 * γ * κ ^ 3 := by positivity
    linarith
  have hεe : discEpsilon γ η = η / den := rfl
  have hY17 : Y ^ 7 ≤ Y ^ 17 := pow_le_pow_right₀ hY1 (by norm_num)
  have hκ3 : κ ^ 3 ≤ 10 ^ 6 * Y ^ 6 := by
    calc κ ^ 3 ≤ (100 * Y ^ 2) ^ 3 := pow_le_pow_left₀ hκ0 hκ 3
      _ = 10 ^ 6 * Y ^ 6 := by ring
  have hκ2 : κ ^ 2 + 1 ≤ (10 ^ 4 + 1) * Y ^ 4 := by
    have : κ ^ 2 ≤ (100 * Y ^ 2) ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    have h1 : (1 : ℝ) ≤ Y ^ 4 := one_le_pow₀ hY1
    nlinarith
  have hdenb : den ≤ (16 * 10 ^ 6 + 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1)) * Y ^ 17 := by
    have t1 : 16 * γ * κ ^ 3 ≤ 16 * 10 ^ 6 * Y ^ 17 := by
      have : γ * κ ^ 3 ≤ Y * (10 ^ 6 * Y ^ 6) := mul_le_mul hγY hκ3 (by positivity) hY0
      have e : Y * (10 ^ 6 * Y ^ 6) = 10 ^ 6 * Y ^ 7 := by ring
      nlinarith
    have t2 : 32 * lam * κ * (κ ^ 2 + 1) ≤ 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1) * Y ^ 17 := by
      have a1 : lam * κ ≤ ((2 + 10 ^ 8) * Y ^ 11) * (100 * Y ^ 2) :=
        mul_le_mul hlam hκ hκ0 (by positivity)
      have a2 : lam * κ * (κ ^ 2 + 1) ≤ ((2 + 10 ^ 8) * Y ^ 11) * (100 * Y ^ 2) * ((10 ^ 4 + 1) * Y ^ 4) :=
        mul_le_mul a1 hκ2 (by positivity) (by positivity)
      have e : ((2 + 10 ^ 8) * Y ^ 11) * (100 * Y ^ 2) * ((10 ^ 4 + 1) * Y ^ 4) =
          (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1) * Y ^ 17 := by ring
      nlinarith
    rw [hden]; nlinarith
  refine ⟨by rw [hεe]; positivity, ?_⟩
  rw [hεe]
  have hq : κ / (η / den) = κ * den * (1 / η) := by field_simp
  rw [hq]
  have b1 : κ * den ≤ (100 * Y ^ 2) * ((16 * 10 ^ 6 + 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1)) * Y ^ 17) :=
    mul_le_mul hκ hdenb hden0.le (by positivity)
  have b2 : κ * den * (1 / η) ≤ (100 * Y ^ 2) * ((16 * 10 ^ 6 + 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1)) * Y ^ 17) * Y :=
    mul_le_mul b1 hηY hiη.le (by positivity)
  have e : (100 * Y ^ 2) * ((16 * 10 ^ 6 + 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1)) * Y ^ 17) * Y =
      100 * (16 * 10 ^ 6 + 32 * (2 + 10 ^ 8) * 100 * (10 ^ 4 + 1)) * Y ^ 20 := by ring
  have h20 : (1 : ℝ) ≤ Y ^ 20 := one_le_pow₀ hY1
  unfold Kc
  nlinarith

lemma card_alphabet (γ η : ℝ) (hε : 0 < discEpsilon γ η) (hκ : 0 ≤ discKappa γ η) :
    ((alphabet γ η).card : ℝ) ≤ (8 * (discKappa γ η / discEpsilon γ η) + 5) ^ 2 := by
  classical
  set κ := discKappa γ η
  set ε := discEpsilon γ η
  have hl : (alphabet γ η).card ≤ (diskGrid κ ε).length := by
    unfold alphabet diskNet
    exact List.toFinset_card_le _
  have hlen : (diskGrid κ ε).length = (2 * (Nat.ceil (4 * κ / ε) + 1) + 1) ^ 2 := by
    simp [diskGrid, List.length_flatMap, sq]
  have hN : ((Nat.ceil (4 * κ / ε) : ℕ) : ℝ) ≤ 4 * κ / ε + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * κ / ε by positivity)
    linarith
  calc ((alphabet γ η).card : ℝ) ≤ ((diskGrid κ ε).length : ℝ) := by exact_mod_cast hl
    _ = ((2 * ((Nat.ceil (4 * κ / ε) : ℕ) : ℝ) + 3)) ^ 2 := by
        rw [hlen]; push_cast; ring
    _ ≤ (8 * (κ / ε) + 5) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have : 8 * (κ / ε) + 5 = 2 * (4 * κ / ε + 1) + 3 := by ring
        rw [this]
        linarith


lemma gamma_bound (p : FlatParameters) (hc0 : 0 < p.c0) (hc1 : 0 < p.c1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/2) (hd : 0 < d) (M : Bip d) (U V : Op d)
    (hF : frob M ≤ 1) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ reductionGamma (reductionD p δ M U V) ∧
    reductionGamma (reductionD p δ M U V) ≤
      (16 * (((p.m : ℝ) + 1) / p.c0) ^ 6 + 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2) *
        (1 + Real.log (1 / δ)) ^ 6 := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set X0 := 1 + Real.log (1 / δ) with hX0def
  have hX0 : 1 ≤ X0 := by linarith
  have hm0 : (0:ℝ) ≤ p.m := Nat.cast_nonneg _
  set M' := centered M with hM'def
  have hM'f : frob M' ≤ 4 := le_trans (frob_project hd M) (by linarith)
  have hM'e : maxEntry M' ≤ 4 := (maxEntry_le_frob M').trans hM'f
  have hM'e0 : 0 ≤ maxEntry M' := maxEntry_nonneg M'
  show 0 ≤ (d:ℝ) ^ 2 * maxEntry (project (flatPart p δ M' U V)) ∧
    (d:ℝ) ^ 2 * maxEntry (project (flatPart p δ M' U V)) ≤ _
  refine ⟨mul_nonneg (by positivity) (maxEntry_nonneg _), ?_⟩
  have hproj := maxEntry_project hd (flatPart p δ M' U V)
  have hX6 : X0 ^ 2 ≤ X0 ^ 6 := pow_le_pow_right₀ hX0 (by norm_num)
  have hA1 : 0 ≤ 16 * (((p.m : ℝ) + 1) / p.c0) ^ 6 := by positivity
  have hA2 : 0 ≤ 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2 := by positivity
  have hX06 : 0 ≤ X0 ^ 6 := by positivity
  by_cases hs : flatSmall p δ d
  · have hfp : flatPart p δ M' U V = locallyRotate M' U V := by
      rw [flatPart]; exact if_pos hs
    rw [hfp] at hproj
    have hrot : maxEntry (locallyRotate M' U V) ≤ (d:ℝ) ^ 4 * maxEntry M' :=
      maxEntry_le _ (by positivity) (rotate_entry M' U V hU hV)
    have hdlt : (d:ℝ) ≤ ((p.m:ℝ) + 1) / p.c0 * X0 := by
      unfold flatSmall at hs
      have : ((p.m:ℝ) + 1) * (Real.log (1 / δ) + 1) / p.c0 = ((p.m:ℝ) + 1) / p.c0 * X0 := by
        rw [hX0def]; ring
      linarith
    have h6 : (d:ℝ) ^ 6 ≤ (((p.m:ℝ) + 1) / p.c0 * X0) ^ 6 := pow_le_pow_left₀ hdpos.le hdlt 6
    rw [hfp]
    calc (d:ℝ) ^ 2 * maxEntry (project (locallyRotate M' U V))
        ≤ (d:ℝ) ^ 2 * (4 * ((d:ℝ) ^ 4 * 4)) := by
          gcongr
          calc maxEntry (project (locallyRotate M' U V)) ≤ 4 * maxEntry (locallyRotate M' U V) := hproj
            _ ≤ 4 * ((d:ℝ) ^ 4 * maxEntry M') := by gcongr
            _ ≤ 4 * ((d:ℝ) ^ 4 * 4) := by gcongr
      _ = 16 * (d:ℝ) ^ 6 := by ring
      _ ≤ 16 * (((p.m:ℝ) + 1) / p.c0 * X0) ^ 6 := by gcongr
      _ = 16 * (((p.m : ℝ) + 1) / p.c0) ^ 6 * X0 ^ 6 := by ring
      _ ≤ (16 * (((p.m : ℝ) + 1) / p.c0) ^ 6 + 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2) * X0 ^ 6 := by
          nlinarith
  · set cutoff := 8 * p.c1 * (flatPower p δ : ℝ) ^ 2 * frob M' / (d : ℝ) ^ 2 with hcut
    have hcut0 : 0 ≤ cutoff := by rw [hcut]; have := frob_nonneg' M'; positivity
    have hfp' : flatPart p δ M' U V =
        fun i j => if ‖locallyRotate M' U V i j‖ > cutoff then 0 else locallyRotate M' U V i j := by
      rw [flatPart]; exact if_neg hs
    have hfe : ∀ i j, ‖flatPart p δ M' U V i j‖ ≤ cutoff := by
      intro i j
      rw [hfp']
      dsimp only
      split_ifs with h
      · simpa using hcut0
      · exact not_lt.mp h
    have hfm : maxEntry (flatPart p δ M' U V) ≤ cutoff := maxEntry_le _ hcut0 hfe
    have hf : (flatPower p δ : ℝ) ≤ ((p.m:ℝ) + 1) * X0 := by
      unfold flatPower
      have := Nat.ceil_lt_add_one (show 0 ≤ (p.m : ℝ) * (1 + Real.log (1 / δ)) by positivity)
      rw [← hX0def] at this
      nlinarith
    have hf2 : (flatPower p δ : ℝ) ^ 2 ≤ (((p.m:ℝ) + 1) * X0) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
    calc (d:ℝ) ^ 2 * maxEntry (project (flatPart p δ M' U V))
        ≤ (d:ℝ) ^ 2 * (4 * cutoff) := by gcongr; exact hproj.trans (by gcongr)
      _ = 32 * p.c1 * (flatPower p δ : ℝ) ^ 2 * frob M' := by
          rw [hcut]; field_simp; ring
      _ ≤ 32 * p.c1 * (((p.m:ℝ) + 1) * X0) ^ 2 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf2 (by positivity)) hM'f (frob_nonneg' _)
            (by positivity)
      _ = 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2 * X0 ^ 2 := by ring
      _ ≤ 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2 * X0 ^ 6 := by gcongr
      _ ≤ (16 * (((p.m : ℝ) + 1) / p.c0) ^ 6 + 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2) * X0 ^ 6 := by
          nlinarith


lemma card_symbol (γ η : ℝ) :
    (Fintype.card (ReductionSymbol γ η) : ℝ) = ((alphabet γ η).card : ℝ) ^ 2 := by
  classical
  let e : ReductionSymbol γ η ≃ (↥(alphabet γ η) × ↥(alphabet γ η)) :=
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
      invFun := fun z => ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  push_cast; ring

lemma kappa_nonneg (γ η : ℝ) : 0 ≤ discKappa γ η := by
  unfold discKappa kappaParam
  have : 1 ≤ sigmaParam γ (η / 4) := le_max_left _ _
  positivity

lemma final_bound (γ η Y : ℝ) (hγ0 : 0 ≤ γ) (hη : 0 < η) (hY1 : 1 ≤ Y) (hγY : γ ≤ Y)
    (hηY : 1 / η ≤ Y) :
    (Fintype.card (ReductionSymbol γ η) : ℝ) ≤ Kc ^ 4 * Y ^ 80 := by
  obtain ⟨hε, hbound⟩ := param_bound γ η Y hγ0 hη hY1 hγY hηY
  have hcard := card_alphabet γ η hε (kappa_nonneg γ η)
  rw [card_symbol]
  have hq0 : 0 ≤ 8 * (discKappa γ η / discEpsilon γ η) + 5 := by
    have h1 := kappa_nonneg γ η
    have h2 : 0 ≤ discKappa γ η / discEpsilon γ η := div_nonneg h1 hε.le
    linarith
  calc ((alphabet γ η).card : ℝ) ^ 2
      ≤ ((8 * (discKappa γ η / discEpsilon γ η) + 5) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    _ ≤ ((Kc * Y ^ 20) ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact pow_le_pow_left₀ hq0 hbound 2
    _ = Kc ^ 4 * Y ^ 80 := by
        rw [← pow_mul, mul_pow, ← pow_mul]


theorem main (p : FlatParameters) (hc0 : 0 < p.c0) (hc1 : 0 < p.c1) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ → δ < 1/2 →
      ∀ (d : ℕ), 0 < d → ∀ (M : Bip d) (U V : Op d),
        M.IsHermitian → frob M ≤ 1 → U ∈ Matrix.unitaryGroup (Fin d) ℂ →
        V ∈ Matrix.unitaryGroup (Fin d) ℂ → flattenSuccess p δ (centered M) U V →
        (Fintype.card (ReductionSymbol (reductionGamma (reductionD p δ M U V)) η) : ℝ) ≤
          C * (1 + 1/η + Real.log (1/δ)) ^ k := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = 16 * (((p.m : ℝ) + 1) / p.c0) ^ 6 + 128 * p.c1 * ((p.m : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨Kc ^ 4 * (A + 1) ^ 80, 480,
    mul_pos (pow_pos Kc_pos 4) (pow_pos (by linarith) 80), ?_⟩
  intro η δ hη _ hδ hδ1 d hd M U V _ hF hU hV _
  obtain ⟨hγ0, hγ⟩ := gamma_bound p hc0 hc1 δ hδ hδ1 hd M U V hF hU hV
  rw [← hA] at hγ
  generalize reductionGamma (reductionD p δ M U V) = γ at hγ0 hγ ⊢
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hiη : 0 < 1 / η := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 1 / η + Real.log (1 / δ) := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hX0' : 1 + Real.log (1 / δ) ≤ X := by rw [hX]; linarith
  have h1η : 1 / η ≤ X := by rw [hX]; linarith
  have hX6 : 1 ≤ X ^ 6 := one_le_pow₀ hX1
  have hXX6 : X ≤ X ^ 6 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
  have hstep : X ^ 6 ≤ (A + 1) * X ^ 6 := le_mul_of_one_le_left (by positivity) (by linarith)
  have hY1 : 1 ≤ (A + 1) * X ^ 6 := hX6.trans hstep
  have hγY : γ ≤ (A + 1) * X ^ 6 := by
    calc γ ≤ A * (1 + Real.log (1 / δ)) ^ 6 := hγ
      _ ≤ A * X ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ hA0
          exact pow_le_pow_left₀ (by linarith) hX0' 6
      _ ≤ (A + 1) * X ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hηY : 1 / η ≤ (A + 1) * X ^ 6 := (h1η.trans hXX6).trans hstep
  calc (Fintype.card (ReductionSymbol γ η) : ℝ) ≤ Kc ^ 4 * ((A + 1) * X ^ 6) ^ 80 :=
        final_bound γ η _ hγ0 hη hY1 hγY hηY
    _ = Kc ^ 4 * (A + 1) ^ 80 * X ^ 480 := by rw [mul_pow, ← pow_mul, mul_assoc]

end A53

theorem solution (p : FlatParameters) (hc0 : 0 < p.c0) (hc1 : 0 < p.c1) (hm : 2 ≤ p.m) :
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ → δ < 1/2 →
    ∀ (d : ℕ), 0 < d → ∀ (M : Bip d) (U V : Op d),
      M.IsHermitian → frob M ≤ 1 → U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      V ∈ Matrix.unitaryGroup (Fin d) ℂ → flattenSuccess p δ (centered M) U V →
      (Fintype.card (ReductionSymbol (reductionGamma (reductionD p δ M U V)) η) : ℝ) ≤
        C*(1+1/η+Real.log (1/δ))^k :=
  A53.main p hc0 hc1
