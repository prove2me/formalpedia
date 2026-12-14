-- Prove2me | solution 1 for SparseRatInterp.theorem_1_5
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T15:48:24.518574+00:00
-- url     : https://prove2.me/submissions/aa91e701-fcb7-43da-acdb-d6bb78b13e06

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

open SparseRatInterp

/-! ## The machine is deterministic and keeps its result under more fuel -/

lemma dis39_bexec_succ {K : Type} [Field K] {w : ℕ} (P : List BInstr) (fac : FactorOracle K)
    (e : ℕ → K) (bb : BlackBox K) :
    ∀ (t pc calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K)
      (r : BResult K w),
      bexec P fac e bb t pc calls md qs wm fm = some r →
      bexec P fac e bb (t + 1) pc calls md qs wm fm = some r := by
  intro t
  induction t with
  | zero =>
    intro pc calls md qs wm fm r h
    simp [bexec] at h
  | succ t ih =>
    intro pc calls md qs wm fm r h
    rw [bexec.eq_2] at h
    rw [bexec.eq_2]
    rcases hP : P.getD pc (.base .halt) with i | ⟨j, a, o, fl⟩
    · cases i <;> simp only [hP] at h ⊢ <;> first | exact h | exact ih _ _ _ _ _ _ _ h
    · simp only [hP] at h ⊢
      exact ih _ _ _ _ _ _ _ h

lemma dis39_bexec_add {K : Type} [Field K] {w : ℕ} (P : List BInstr) (fac : FactorOracle K)
    (e : ℕ → K) (bb : BlackBox K) (pc calls md : ℕ) (qs : List (ℕ × (ℕ → K)))
    (wm : ℤ → BitVec w) (fm : ℤ → K) (r : BResult K w) (t : ℕ)
    (h : bexec P fac e bb t pc calls md qs wm fm = some r) :
    ∀ k, bexec P fac e bb (t + k) pc calls md qs wm fm = some r := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => exact dis39_bexec_succ P fac e bb _ _ _ _ _ _ _ _ ih

lemma dis39_brun_det {K : Type} [Field K] {w : ℕ} (P : List BInstr) (fac : FactorOracle K)
    (e : ℕ → K) (bb₁ bb₂ : BlackBox K) (hbb : bb₁ = bb₂) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (t₁ t₂ : ℕ) (r₁ r₂ : BResult K w)
    (h₁ : brun P fac e bb₁ t₁ wm fm = some r₁) (h₂ : brun P fac e bb₂ t₂ wm fm = some r₂) :
    r₁ = r₂ := by
  subst hbb
  unfold brun at h₁ h₂
  have e₁ := dis39_bexec_add P fac e bb₁ _ _ _ _ _ _ r₁ t₁ h₁ t₂
  have e₂ := dis39_bexec_add P fac e bb₁ _ _ _ _ _ _ r₂ t₂ h₂ t₁
  rw [Nat.add_comm] at e₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-! ## A valid factorization oracle and an enumeration over `ℂ` -/

noncomputable def dis39_fac : FactorOracle ℂ := fun q =>
  (q.leadingCoeff, q.roots.toFinset.toList.map
    (fun a => (Polynomial.X - Polynomial.C a, q.roots.count a)))

lemma dis39_fac_valid : FactorOracle.Valid dis39_fac := by
  intro q hq
  refine ⟨?_, ?_, ?_⟩
  · simp only [dis39_fac, List.map_map]
    have hfun : ((fun pm : Polynomial ℂ × ℕ => pm.1 ^ pm.2) ∘
        fun a => (Polynomial.X - Polynomial.C a, q.roots.count a)) =
        fun a => (Polynomial.X - Polynomial.C a) ^ q.roots.count a := rfl
    rw [hfun, Finset.prod_map_toList, ← Finset.prod_multiset_map_count]
    exact Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  · intro pm hpm
    simp only [dis39_fac, List.mem_map, Finset.mem_toList, Multiset.mem_toFinset] at hpm
    obtain ⟨a, ha, rfl⟩ := hpm
    exact ⟨Polynomial.monic_X_sub_C a, Polynomial.irreducible_X_sub_C a, Multiset.count_pos.2 ha⟩
  · simp only [dis39_fac, List.map_map]
    apply (Finset.nodup_toList _).map
    intro a b hab
    have := congrArg (Polynomial.eval 0) hab
    simpa using this

noncomputable def dis39_e : ℕ → ℂ := fun k => (k : ℂ)

lemma dis39_e_ok : EnumOK dis39_e := by
  intro a b _ hab
  exact Nat.cast_injective hab

/-! ## The Gaussian rationals `ℚ(i)` as a subfield of `ℂ` -/

def dis39_Q : Subfield ℂ where
  carrier := {z | (∃ q : ℚ, z.re = q) ∧ (∃ q : ℚ, z.im = q)}
  mul_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨⟨a * c - b * d, ?_⟩, ⟨a * d + b * c, ?_⟩⟩
    · simp [Complex.mul_re, ha, hb, hc, hd]
    · simp [Complex.mul_im, ha, hb, hc, hd]
  one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a + c, by simp [ha, hc]⟩, ⟨b + d, by simp [hb, hd]⟩⟩
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩
  inv_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a / (a * a + b * b), ?_⟩, ⟨-b / (a * a + b * b), ?_⟩⟩
    · simp [Complex.inv_re, Complex.normSq_apply, ha, hb]
    · simp [Complex.inv_im, Complex.normSq_apply, ha, hb, neg_div]

lemma dis39_mem {z : ℂ} : z ∈ dis39_Q ↔ (∃ q : ℚ, z.re = q) ∧ (∃ q : ℚ, z.im = q) := Iff.rfl

lemma dis39_I_mem : Complex.I ∈ dis39_Q := dis39_mem.2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

noncomputable def dis39_i : dis39_Q := ⟨Complex.I, dis39_I_mem⟩

/-- `2` is not a square in `ℚ(i)`. -/
lemma dis39_no_sqrt2 (x : dis39_Q) : x ^ 2 ≠ 2 := by
  intro hx
  have hx' : ((x : ℂ)) ^ 2 = 2 := by
    have h2 := congrArg (algebraMap dis39_Q ℂ) hx
    rw [map_pow, map_ofNat] at h2
    exact h2
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := dis39_mem.1 x.2
  have hre := congrArg Complex.re hx'
  have him := congrArg Complex.im hx'
  simp only [pow_two, Complex.mul_re, Complex.mul_im, ha, hb] at hre him
  norm_num at hre him
  have hab : (a : ℝ) * b = 0 := by linarith
  rcases mul_eq_zero.1 hab with h0 | h0
  · rw [h0] at hre
    nlinarith [sq_nonneg (b : ℝ)]
  · rw [h0] at hre
    have hsq : (a : ℝ) ^ 2 = 2 := by nlinarith
    apply irrational_sqrt_two.ne_rat |a|
    rw [← hsq, Real.sqrt_sq_eq_abs]
    push_cast
    rfl

/-! ## The two instances -/

noncomputable def dis39_hA : Fin 3 → MvPolynomial (Fin 1) ℝ :=
  ![X 0 ^ 2 + 1, X 0 - C (Real.sqrt 2), X 0 + C (Real.sqrt 2)]

noncomputable def dis39_hB : Fin 3 → MvPolynomial (Fin 1) dis39_Q :=
  ![X 0 - C dis39_i, X 0 + C dis39_i, X 0 ^ 2 - 2]

lemma dis39_irr_of {R : Type} [Field R] (p : MvPolynomial (Fin 1) R)
    (h : Irreducible (MvPolynomial.uniqueAlgEquiv R (Fin 1) p)) : Irreducible p :=
  (MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv R (Fin 1))).1 h

lemma dis39_irr_quad {R : Type} [Field R] (c : R) (hc : ∀ x : R, x ^ 2 + c ≠ 0) :
    Irreducible (X 0 ^ 2 + C c : MvPolynomial (Fin 1) R) := by
  apply dis39_irr_of
  have hmap : MvPolynomial.uniqueAlgEquiv R (Fin 1) (X 0 ^ 2 + C c) =
      Polynomial.X ^ 2 + Polynomial.C c := by
    simp [MvPolynomial.uniqueAlgEquiv_apply]
  rw [hmap]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial R).natDegree = 2 := by
      compute_degree!
    simp [this]
  · intro x hx
    apply hc x
    simpa [Polynomial.IsRoot] using hx

lemma dis39_irr_lin {R : Type} [Field R] (c : R) :
    Irreducible (X 0 + C c : MvPolynomial (Fin 1) R) := by
  apply dis39_irr_of
  have hmap : MvPolynomial.uniqueAlgEquiv R (Fin 1) (X 0 + C c) =
      Polynomial.X + Polynomial.C c := by
    simp [MvPolynomial.uniqueAlgEquiv_apply]
  rw [hmap]
  exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C c)

lemma dis39_inP {R : Type} [Field R] (m1 m2 : Fin 1 →₀ ℕ) (a b : R) (h1 : m1 0 ≤ 2)
    (h2 : m2 0 ≤ 2) : InP 2 2 (monomial m1 a + monomial m2 b) := by
  classical
  have hsupp : (monomial m1 a + monomial m2 b).support ⊆ {m1, m2} := by
    intro m hm
    have := MvPolynomial.support_add hm
    rw [Finset.mem_union] at this
    rcases this with h | h
    · have := MvPolynomial.support_monomial_subset h
      simp only [Finset.mem_singleton] at this
      simp [this]
    · have := MvPolynomial.support_monomial_subset h
      simp only [Finset.mem_singleton] at this
      simp [this]
  refine ⟨?_, ?_⟩
  · unfold IsSparse sparsity
    calc _ ≤ ({m1, m2} : Finset _).card := Finset.card_le_card hsupp
      _ ≤ 2 := Finset.card_le_two
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have := hsupp hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption

lemma dis39_inP_quad {R : Type} [Field R] (c : R) : InP 2 2 (X 0 ^ 2 + C c : MvPolynomial (Fin 1) R) := by
  have : (X 0 ^ 2 + C c : MvPolynomial (Fin 1) R) =
      monomial (Finsupp.single 0 2) 1 + monomial 0 c := by
    rw [X_pow_eq_monomial, C_apply]
  rw [this]
  exact dis39_inP _ _ _ _ (by simp) (by simp)

lemma dis39_inP_lin {R : Type} [Field R] (c : R) : InP 2 2 (X 0 + C c : MvPolynomial (Fin 1) R) := by
  have : (X 0 + C c : MvPolynomial (Fin 1) R) =
      monomial (Finsupp.single 0 1) 1 + monomial 0 c := by
    rw [C_apply]
    rfl
  rw [this]
  exact dis39_inP _ _ _ _ (by simp) (by simp)

lemma dis39_hA_ok : ∀ r, Irreducible (dis39_hA r) ∧ InP 2 2 (dis39_hA r) := by
  intro r
  fin_cases r
  · have e : dis39_hA 0 = X 0 ^ 2 + C 1 := by simp [dis39_hA]
    simp only [Fin.zero_eta, Fin.isValue] at e ⊢
    rw [e]
    refine ⟨dis39_irr_quad 1 ?_, dis39_inP_quad 1⟩
    intro x hx
    nlinarith [sq_nonneg x]
  · have e : dis39_hA 1 = X 0 + C (-Real.sqrt 2) := by
      simp [dis39_hA, sub_eq_add_neg]
    simp only [Fin.mk_one, Fin.isValue] at e ⊢
    rw [e]
    exact ⟨dis39_irr_lin _, dis39_inP_lin _⟩
  · have e : dis39_hA 2 = X 0 + C (Real.sqrt 2) := by simp [dis39_hA]
    simp only [Fin.reduceFinMk, Fin.isValue] at e ⊢
    rw [e]
    exact ⟨dis39_irr_lin _, dis39_inP_lin _⟩

lemma dis39_hB_ok : ∀ r, Irreducible (dis39_hB r) ∧ InP 2 2 (dis39_hB r) := by
  intro r
  fin_cases r
  · have e : dis39_hB 0 = X 0 + C (-dis39_i) := by
      simp [dis39_hB, sub_eq_add_neg]
    simp only [Fin.zero_eta, Fin.isValue] at e ⊢
    rw [e]
    exact ⟨dis39_irr_lin _, dis39_inP_lin _⟩
  · have e : dis39_hB 1 = X 0 + C dis39_i := by simp [dis39_hB]
    simp only [Fin.mk_one, Fin.isValue] at e ⊢
    rw [e]
    exact ⟨dis39_irr_lin _, dis39_inP_lin _⟩
  · have e : dis39_hB 2 = X 0 ^ 2 + C (-2) := by
      simp [dis39_hB, sub_eq_add_neg]
      exact (map_ofNat C 2).symm
    simp only [Fin.reduceFinMk, Fin.isValue] at e ⊢
    rw [e]
    refine ⟨dis39_irr_quad _ ?_, dis39_inP_quad _⟩
    intro x hx
    apply dis39_no_sqrt2 x
    linear_combination hx

/-! ## Images in `ℂ[X]` -/

lemma dis39_mapA0 : MvPolynomial.map (algebraMap ℝ ℂ) (dis39_hA 0) = X 0 ^ 2 + 1 := by
  simp [dis39_hA]

lemma dis39_mapB0 : MvPolynomial.map (algebraMap dis39_Q ℂ) (dis39_hB 0) =
    X 0 - C Complex.I := by
  simp [dis39_hB, dis39_i]
  rfl

lemma dis39_mapB1 : MvPolynomial.map (algebraMap dis39_Q ℂ) (dis39_hB 1) =
    X 0 + C Complex.I := by
  simp [dis39_hB, dis39_i]
  rfl

lemma dis39_mapB2 : MvPolynomial.map (algebraMap dis39_Q ℂ) (dis39_hB 2) = X 0 ^ 2 - 2 := by
  simp [dis39_hB]

lemma dis39_prod : MvPolynomial.map (algebraMap ℝ ℂ) (∏ r, dis39_hA r) =
    MvPolynomial.map (algebraMap dis39_Q ℂ) (∏ r, dis39_hB r) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three, map_mul, map_mul, map_mul, map_mul,
    dis39_mapA0, dis39_mapB0, dis39_mapB1, dis39_mapB2]
  have hA1 : MvPolynomial.map (algebraMap ℝ ℂ) (dis39_hA 1) =
      X 0 - C ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [dis39_hA]
  have hA2 : MvPolynomial.map (algebraMap ℝ ℂ) (dis39_hA 2) =
      X 0 + C ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [dis39_hA]
  rw [hA1, hA2]
  have hs : (C ((Real.sqrt 2 : ℝ) : ℂ) : MvPolynomial (Fin 1) ℂ) * C ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← C_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
    exact map_ofNat C 2
  have hI : (C Complex.I : MvPolynomial (Fin 1) ℂ) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I]
    simp
  linear_combination (-(X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℂ)) * hs + (X 0 ^ 2 - 2) * hI

/-! ## Zero sets are invariant under association -/

lemma dis39_assoc_eval {p q : MvPolynomial (Fin 1) ℂ} (h : Associated p q) (x : Fin 1 → ℂ) :
    MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval x q = 0 :=
  (h.map (MvPolynomial.eval x)).eq_zero_iff

theorem solution : ¬ (∃ C : ℕ, ∃ P : List BInstr,
    ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + d + (s * ℓ) ^ d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + (s * ℓ) ^ d + 2) ≤ w →
      ∀ fac : FactorOracle K, fac.Valid → ∀ e : ℕ → K, EnumOK e →
      ∀ h : Fin ℓ → MvPolynomial (Fin n) F, (∀ r, Irreducible (h r) ∧ InP s d (h r)) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => map (algebraMap F K) (∏ r, h r)) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + d + (s * ℓ) ^ d + 2) ^ C ∧
        res.facMaxDeg ≤ C * (n + d + (s * ℓ) ^ d + 2) ^ C ∧
        ∃ G : List (MvPolynomial (Fin n) F),
          decodePolys n res.wm res.fm (outPtr res.wm) = G.map (map (algebraMap F K)) ∧
          (∀ g ∈ G, ∃ r, Associated g (h r)) ∧
          G.Pairwise (fun g g' => ¬ Associated g g') ∧
          (∀ r, ∃ g ∈ G, Associated g (h r)) ∧
          ∀ k : Fin G.length,
            (res.wm ((res.wm 1).toInt + (k : ℕ))).toNat =
              Nat.card {r : Fin ℓ // Associated (h r) (G.get k)}) := by
  rintro ⟨C, P, H⟩
  have hA := H ℝ ℂ 1 2 2 3 (Or.inl inferInstance) _ le_rfl dis39_fac dis39_fac_valid
    dis39_e dis39_e_ok dis39_hA dis39_hA_ok
  have hB := H dis39_Q ℂ 1 2 2 3 (Or.inl inferInstance) _ le_rfl dis39_fac dis39_fac_valid
    dis39_e dis39_e_ok dis39_hB dis39_hB_ok
  obtain ⟨TA, resA, hrunA, -, -, GA, hdecA, -, -, hcovA, -⟩ := hA
  obtain ⟨TB, resB, hrunB, -, -, GB, hdecB, hassB, -, -, -⟩ := hB
  have hres : resA = resB :=
    dis39_brun_det P dis39_fac dis39_e _ _ (congrArg polyBox (funext fun _ => dis39_prod))
      _ _ TA TB resA resB hrunA hrunB
  subst hres
  rw [hdecA] at hdecB
  obtain ⟨g, hgG, hg⟩ := hcovA 0
  have hmem : MvPolynomial.map (algebraMap ℝ ℂ) g ∈
      GB.map (MvPolynomial.map (algebraMap dis39_Q ℂ)) := by
    rw [← hdecB]
    exact List.mem_map_of_mem hgG
  obtain ⟨g', hg'G, hg'eq⟩ := List.mem_map.1 hmem
  obtain ⟨r, hr⟩ := hassB g' hg'G
  have h1 := hg.map (MvPolynomial.map (algebraMap ℝ ℂ))
  have h2 := hr.map (MvPolynomial.map (algebraMap dis39_Q ℂ))
  rw [hg'eq] at h2
  have h3 := h1.symm.trans h2
  rw [dis39_mapA0] at h3
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  · rw [dis39_mapB0] at h3
    have := (dis39_assoc_eval h3 (fun _ => -Complex.I)).1 (by simp)
    simp only [map_sub, eval_X, eval_C] at this
    exact Complex.I_ne_zero (by linear_combination (-1/2 : ℂ) * this)
  · rw [dis39_mapB1] at h3
    have := (dis39_assoc_eval h3 (fun _ => Complex.I)).1 (by simp)
    simp only [map_add, eval_X, eval_C] at this
    exact Complex.I_ne_zero (by linear_combination (1/2 : ℂ) * this)
  · rw [dis39_mapB2] at h3
    have := (dis39_assoc_eval h3 (fun _ => Complex.I)).1 (by simp)
    simp only [map_sub, map_pow, eval_X, map_ofNat, Complex.I_sq] at this
    norm_num at this
