-- Prove2me | solution 1 for GaussFlowTest.lemma_F_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:46:40.989357+00:00
-- url     : https://prove2.me/submissions/2f17d05d-13ac-453b-a6c6-9838506f96fb

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace W3F5

open GaussFlowTest GaussTesting

section TP
variable {ι : Type*}

theorem summable_norm_mul (f g : Ell2 ι) : Summable (fun i => ‖f i‖ * ‖g i‖) := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((hf.add hg).div_const 2)
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

theorem norm_inner_C (a b : ℂ) : ‖inner ℂ a b‖ = ‖a‖ * ‖b‖ := by
  rw [RCLike.inner_apply', norm_mul, RCLike.norm_conj]

theorem summable_inner_norm (f g : Ell2 ι) : Summable (fun i => ‖inner ℂ (f i) (g i)‖) := by
  refine (summable_norm_mul f g).congr (fun i => ?_)
  rw [norm_inner_C]

theorem prodVec_apply {k : ℕ} (us : Fin k → Ell2 ι) (x : Fin k → ι) :
    prodVec us x = ∏ j, us j (x j) := rfl

theorem inner_prodVec : ∀ (k : ℕ) (us vs : Fin k → Ell2 ι),
    inner ℂ (prodVec us) (prodVec vs) = ∏ c, inner ℂ (us c) (vs c)
  | 0, us, vs => by
    rw [lp.inner_eq_tsum]
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    simp [prodVec_apply]
  | k + 1, us, vs => by
    have ih := inner_prodVec k (fun c => us c.succ) (fun c => vs c.succ)
    rw [Fin.prod_univ_succ, ← ih]
    simp only [lp.inner_eq_tsum]
    rw [tsum_mul_tsum_of_summable_norm (summable_inner_norm _ _) (summable_inner_norm _ _),
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).tsum_eq]
    congr 1
    ext ⟨y, x'⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, prodVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp only [RCLike.inner_apply', map_mul, map_prod]
    ring

theorem tpow_eq_prodVec (k : ℕ) (ψ : Ell2 ι) : tpow k ψ = prodVec (fun _ => ψ) := rfl

theorem inner_tpow (k : ℕ) (ψ φ : Ell2 ι) : inner ℂ (tpow k ψ) (tpow k φ) = (inner ℂ ψ φ) ^ k := by
  rw [tpow_eq_prodVec, tpow_eq_prodVec, inner_prodVec]
  simp

theorem norm_tpow (k : ℕ) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) : ‖tpow k ψ‖ = 1 := by
  have h := inner_tpow k ψ ψ
  have e1 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [e1, one_pow] at h
  have h3 : ‖tpow k ψ‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]; simp
  have h4 : 0 ≤ ‖tpow k ψ‖ := norm_nonneg _
  nlinarith

end TP

theorem re_inner_self' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have := @inner_self_eq_norm_sq ℂ _ _ _ _ x
  simpa using this

theorem inner_self_proj {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    inner ℂ t (proj K t) = inner ℂ (proj K t) (proj K t) := by
  have h : inner ℂ (t - proj K t) (proj K t) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h

theorem rejProb_eq {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (ψ : Ell2 ι) :
    rejProb K ψ = 1 - ‖proj K (tpow q ψ)‖ ^ 2 := by
  rw [rejProb, inner_self_proj, re_inner_self']

theorem pyth {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    ‖t - proj K t‖ ^ 2 = ‖t‖ ^ 2 - ‖proj K t‖ ^ 2 := by
  rw [← re_inner_self', inner_sub_left, inner_sub_right, inner_sub_right, inner_self_proj]
  have h2 : inner ℂ (proj K t) t = inner ℂ (proj K t) (proj K t) := by
    rw [← inner_conj_symm, inner_self_proj, inner_conj_symm]
  rw [h2]
  simp only [Complex.sub_re, re_inner_self']
  ring

/-- a perfectly accepted unit vector is fixed by the projector -/
theorem fix_of_rej0 {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (g : Ell2 ι)
    (hg : ‖g‖ = 1) (h0 : rejProb K g = 0) : proj K (tpow q g) = tpow q g := by
  have h1 : ‖proj K (tpow q g)‖ ^ 2 = 1 := by rw [rejProb_eq] at h0; linarith
  have h2 := pyth K (tpow q g)
  rw [h1, norm_tpow q g hg] at h2
  have h3 : ‖tpow q g - proj K (tpow q g)‖ = 0 := by
    have : ‖tpow q g - proj K (tpow q g)‖ ^ 2 = 0 := by rw [h2]; norm_num
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [norm_eq_zero, sub_eq_zero] at h3
  exact h3.symm

/-- the universal upper bound from one perfectly accepted target -/
theorem rej_le {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (g ψ : Ell2 ι)
    (hg : ‖g‖ = 1) (hfix : proj K (tpow q g) = tpow q g) :
    rejProb K ψ ≤ 1 - ‖inner ℂ g ψ‖ ^ (2 * q) := by
  rw [rejProb_eq]
  have h1 : inner ℂ (tpow q g) (tpow q ψ) = inner ℂ (tpow q g) (proj K (tpow q ψ)) := by
    conv_lhs => rw [← hfix]
    unfold proj
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  have h2 : ‖inner ℂ (tpow q g) (proj K (tpow q ψ))‖ ≤ ‖proj K (tpow q ψ)‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (tpow q g) (proj K (tpow q ψ))
    rwa [norm_tpow q g hg, one_mul] at this
  rw [← h1, inner_tpow, norm_pow] at h2
  have h3 : (‖inner ℂ g ψ‖ ^ q) ^ 2 ≤ ‖proj K (tpow q ψ)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [← pow_mul, mul_comm] at h3
  linarith

theorem distTo_eq_max {α : Type*} (ψ : Ell2 α) (T : Set (Ell2 α)) (g : Ell2 α) (hg : g ∈ T)
    (hmax : ∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) : distTo ψ T = pdist ψ g := by
  unfold distTo
  apply le_antisymm
  · have hbdd : BddBelow (pdist ψ '' T) := ⟨0, by
      rintro _ ⟨g', _, rfl⟩
      exact Real.sqrt_nonneg _⟩
    exact csInf_le hbdd ⟨g, hg, rfl⟩
  · apply le_csInf (Set.Nonempty.image (pdist ψ) ⟨g, hg⟩)
    rintro _ ⟨g', hg', rfl⟩
    unfold pdist
    apply Real.sqrt_le_sqrt
    have := hmax g' hg'
    nlinarith [norm_nonneg (inner ℂ g' ψ)]

theorem pdist_sq {α : Type*} (ψ g : Ell2 α) (hg : ‖g‖ = 1) (hψ : ‖ψ‖ = 1) :
    pdist ψ g ^ 2 = 1 - ‖inner ℂ g ψ‖ ^ 2 := by
  unfold pdist
  have h := norm_inner_le_norm (𝕜 := ℂ) g ψ
  rw [hg, hψ, one_mul] at h
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (inner ℂ g ψ)])

theorem Uq_pdist {α : Type*} (q : ℕ) (ψ g : Ell2 α) (hg : ‖g‖ = 1) (hψ : ‖ψ‖ = 1) :
    Uq q (pdist ψ g ^ 2) = 1 - ‖inner ℂ g ψ‖ ^ (2 * q) := by
  rw [Uq, pdist_sq ψ g hg hψ, pow_mul]
  ring


theorem cvec_sq (a : ℂ) (k : ℕ) :
    ‖(Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k / (Real.sqrt k.factorial : ℂ)‖ ^ 2 =
      Real.exp (-‖a‖ ^ 2) * ((‖a‖ ^ 2) ^ k / k.factorial) := by
  have he : Real.exp (-‖a‖ ^ 2 / 2) ^ 2 = Real.exp (-‖a‖ ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hp : (‖a‖ ^ k) ^ 2 = (‖a‖ ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    mul_pow, Real.sq_sqrt (by positivity), he, hp]
  ring

theorem cvec_mem (a : ℂ) : Memℓp (fun k : ℕ => (Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k /
    (Real.sqrt k.factorial : ℂ)) 2 := by
  refine (memℓp_two_iff _).2 ?_
  simp only [cvec_sq]
  exact (Real.summable_pow_div_factorial _).mul_left _

noncomputable def cvec (a : ℂ) : Ell2 ℕ := ⟨_, cvec_mem a⟩

theorem cvec_apply (a : ℂ) (k : ℕ) :
    cvec a k = (Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k / (Real.sqrt k.factorial : ℂ) := rfl

theorem norm_sq_tsum {β : Type*} (f : Ell2 β) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (E := fun _ : β => ℂ) (p := 2)
    (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  have e : ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  exact h

theorem cvec_norm (a : ℂ) : ‖cvec a‖ = 1 := by
  have h2 : ‖cvec a‖ ^ 2 = 1 := by
    rw [norm_sq_tsum]
    simp only [cvec_apply, cvec_sq]
    rw [tsum_mul_left]
    have hs := NormedSpace.expSeries_div_hasSum_exp (‖a‖ ^ 2)
    rw [hs.tsum_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    simp
  have := norm_nonneg (cvec a)
  nlinarith [sq_nonneg (‖cvec a‖ - 1)]

theorem coh_eq (n : ℕ) (θ : ℝ) (α : Fin n → ℂ) (ψ : Ell2 (Fin n → ℕ))
    (h : ∀ x, ψ x = Complex.exp (θ * Complex.I) * cohCoeff α x) :
    ψ = Complex.exp (θ * Complex.I) • prodVec (fun j => cvec (α j)) := by
  ext x
  rw [h x, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, prodVec_apply]
  rfl

theorem coh_norm (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ψ ∈ Coh n) : ‖ψ‖ = 1 := by
  obtain ⟨θ, α, h⟩ := hψ
  rw [coh_eq n θ α ψ h, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖prodVec (fun j => cvec (α j))‖ ^ 2 = 1 := by
    rw [← re_inner_self', inner_prodVec]
    have : ∀ j, inner ℂ (cvec (α j)) (cvec (α j)) = 1 := by
      intro j
      rw [inner_self_eq_norm_sq_to_K, cvec_norm]; simp
    simp [this, cvec_norm]
  have := norm_nonneg (prodVec (fun j => cvec (α j)))
  nlinarith [sq_nonneg (‖prodVec (fun j => cvec (α j))‖ - 1)]


theorem tpow_apply' {ι : Type*} (k : ℕ) (ψ : Ell2 ι) (x : Fin k → ι) :
    tpow k ψ x = ∏ j, ψ (x j) := rfl

/-- the generating condition of `testCq n 2` -/
def condC (n : ℕ) (F : Ell2 (Fin 2 → Fin n → ℕ)) : Prop :=
  ∀ (i j : Fin 2) (mu : Fin n) x, onReg i (lower mu) (fun y => F y) x = onReg j (lower mu) (fun y => F y) x

theorem onReg_lower_apply {n : ℕ} (i : Fin 2) (mu : Fin n) (F : Ell2 (Fin 2 → Fin n → ℕ))
    (x : Fin 2 → Fin n → ℕ) :
    onReg i (lower mu) (fun y => F y) x =
      (Real.sqrt (x i mu + 1) : ℂ) * F (Function.update x i (Function.update (x i) mu (x i mu + 1))) :=
  rfl

noncomputable def condSub (n : ℕ) : Submodule ℂ (Ell2 (Fin 2 → Fin n → ℕ)) where
  carrier := {F | condC n F}
  add_mem' := by
    intro F G hF hG i j mu x
    have h1 := hF i j mu x
    have h2 := hG i j mu x
    rw [onReg_lower_apply, onReg_lower_apply] at h1 h2 ⊢
    simp only [lp.coeFn_add, Pi.add_apply]
    rw [mul_add, mul_add, h1, h2]
  zero_mem' := by
    intro i j mu x
    rw [onReg_lower_apply, onReg_lower_apply]
    simp
  smul_mem' := by
    intro c F hF i j mu x
    have h1 := hF i j mu x
    rw [onReg_lower_apply, onReg_lower_apply] at h1 ⊢
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, h1, mul_left_comm]

theorem condSub_closed (n : ℕ) : IsClosed ((condSub n : Submodule ℂ _) : Set (Ell2 (Fin 2 → Fin n → ℕ))) := by
  have hc : ∀ w : Fin 2 → Fin n → ℕ, Continuous (fun F : Ell2 (Fin 2 → Fin n → ℕ) => F w) := by
    intro w
    have : (fun F : Ell2 (Fin 2 → Fin n → ℕ) => F w) =
        fun F => (lp.evalCLM (𝕜 := ℂ) (E := fun _ : Fin 2 → Fin n → ℕ => ℂ) 2 w) F := rfl
    rw [this]
    exact (lp.evalCLM (𝕜 := ℂ) (E := fun _ : Fin 2 → Fin n → ℕ => ℂ) 2 w).continuous
  have e : ((condSub n : Submodule ℂ _) : Set (Ell2 (Fin 2 → Fin n → ℕ))) =
      ⋂ (i : Fin 2) (j : Fin 2) (mu : Fin n) (x : Fin 2 → Fin n → ℕ),
        {F | onReg i (lower mu) (fun y => F y) x = onReg j (lower mu) (fun y => F y) x} := by
    ext F
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [e]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun mu =>
    isClosed_iInter fun x => isClosed_eq ?_ ?_
  · simp only [onReg_lower_apply]
    exact continuous_const.mul (hc _)
  · simp only [onReg_lower_apply]
    exact continuous_const.mul (hc _)

theorem mem_testCq_iff (n : ℕ) (F : Ell2 (Fin 2 → Fin n → ℕ)) : F ∈ testCq n 2 ↔ condC n F := by
  constructor
  · intro hF
    have hF' : F ∈ (Submodule.span ℂ {F : Ell2 (Fin 2 → Fin n → ℕ) | condC n F}).topologicalClosure := hF
    have hle : (Submodule.span ℂ {F : Ell2 (Fin 2 → Fin n → ℕ) | condC n F}).topologicalClosure ≤ condSub n :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (fun G hG => hG)) (condSub_closed n)
    exact hle hF'
  · intro hF
    show F ∈ (Submodule.span ℂ {F : Ell2 (Fin 2 → Fin n → ℕ) | condC n F}).topologicalClosure
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hF)

theorem rej0_iff (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    rejProb (testCq n 2) ψ = 0 ↔ condC n (tpow 2 ψ) := by
  rw [← mem_testCq_iff]
  constructor
  · intro h0
    have := fix_of_rej0 (testCq n 2) ψ hψ h0
    rw [← this]
    exact Submodule.starProjection_apply_mem _ _
  · intro hmem
    have hfix : proj (testCq n 2) (tpow 2 ψ) = tpow 2 ψ :=
      Submodule.starProjection_eq_self_iff.2 hmem
    rw [rejProb_eq, hfix, norm_tpow 2 ψ hψ]
    norm_num


theorem coef_step (a : ℂ) (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) : ℂ) * ((Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ (k + 1) /
      (Real.sqrt (k + 1).factorial : ℂ)) =
      a * ((Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k / (Real.sqrt k.factorial : ℂ)) := by
  have h1 : Real.sqrt ((k + 1).factorial : ℝ) = Real.sqrt ((k : ℝ) + 1) * Real.sqrt (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    push_cast; ring_nf
  have h2 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [h1, Complex.ofReal_mul]
  have h2' : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast h2
  have h3' : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  field_simp
  ring

theorem prod_update_dep {n : ℕ} (g : Fin n → ℕ → ℂ) (z : Fin n → ℕ) (mu : Fin n) (v : ℕ) :
    ∏ j, g j (Function.update z mu v j) = g mu v * ∏ j ∈ Finset.univ.erase mu, g j (z j) := by
  have e : (fun j => g j (Function.update z mu v j)) =
      Function.update (fun j => g j (z j)) mu (g mu v) := by
    funext j
    by_cases hj : j = mu
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [show (∏ j, g j (Function.update z mu v j)) = ∏ j, (fun j => g j (Function.update z mu v j)) j from rfl, e,
    Finset.prod_update_of_mem (Finset.mem_univ mu)]
  congr 1
  rw [Finset.sdiff_singleton_eq_erase]

theorem coh_lower {n : ℕ} (θ : ℝ) (α : Fin n → ℂ) (ψ : Ell2 (Fin n → ℕ))
    (h : ∀ x, ψ x = Complex.exp (θ * Complex.I) * cohCoeff α x) (z : Fin n → ℕ) (mu : Fin n) :
    (Real.sqrt ((z mu : ℝ) + 1) : ℂ) * ψ (Function.update z mu (z mu + 1)) = α mu * ψ z := by
  rw [h, h]
  unfold cohCoeff
  rw [prod_update_dep (fun j k => (Real.exp (-‖α j‖ ^ 2 / 2) : ℂ) * α j ^ k / (Real.sqrt k.factorial : ℂ)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mu)]
  have := coef_step (α mu) (z mu)
  calc (Real.sqrt ((z mu : ℝ) + 1) : ℂ) * (Complex.exp (θ * Complex.I) *
        ((Real.exp (-‖α mu‖ ^ 2 / 2) : ℂ) * α mu ^ (z mu + 1) / (Real.sqrt (z mu + 1).factorial : ℂ) *
          ∏ j ∈ Finset.univ.erase mu, (Real.exp (-‖α j‖ ^ 2 / 2) : ℂ) * α j ^ z j /
            (Real.sqrt (z j).factorial : ℂ)))
      = Complex.exp (θ * Complex.I) * ((Real.sqrt ((z mu : ℝ) + 1) : ℂ) *
          ((Real.exp (-‖α mu‖ ^ 2 / 2) : ℂ) * α mu ^ (z mu + 1) / (Real.sqrt (z mu + 1).factorial : ℂ))) *
          ∏ j ∈ Finset.univ.erase mu, (Real.exp (-‖α j‖ ^ 2 / 2) : ℂ) * α j ^ z j /
            (Real.sqrt (z j).factorial : ℂ) := by ring
    _ = _ := by rw [this]; ring

theorem coh_condC {n : ℕ} (θ : ℝ) (α : Fin n → ℂ) (ψ : Ell2 (Fin n → ℕ))
    (h : ∀ x, ψ x = Complex.exp (θ * Complex.I) * cohCoeff α x) : condC n (tpow 2 ψ) := by
  have key : ∀ (i : Fin 2) (mu : Fin n) (x : Fin 2 → Fin n → ℕ),
      onReg i (lower mu) (fun y => tpow 2 ψ y) x = α mu * tpow 2 ψ x := by
    intro i mu x
    rw [onReg_lower_apply, tpow_apply', tpow_apply', Fin.prod_univ_two, Fin.prod_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self]
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ← mul_assoc, coh_lower θ α ψ h]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self]
      rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [mul_left_comm, coh_lower θ α ψ h]
      ring
  intro i j mu x
  rw [key, key]


noncomputable def Phi {n : ℕ} (α : Fin n → ℂ) (u : Fin n → ℕ) : ℂ :=
  ∏ j, α j ^ u j / (Real.sqrt (u j).factorial : ℂ)

theorem phi_step (a : ℂ) (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) : ℂ) * (a ^ (k + 1) / (Real.sqrt (k + 1).factorial : ℂ)) =
      a * (a ^ k / (Real.sqrt k.factorial : ℂ)) := by
  have h1 : Real.sqrt ((k + 1).factorial : ℝ) = Real.sqrt ((k : ℝ) + 1) * Real.sqrt (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    push_cast; ring_nf
  have h2 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [h1, Complex.ofReal_mul]
  have h2' : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast h2
  have h3' : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  field_simp
  ring

theorem Phi_step {n : ℕ} (α : Fin n → ℂ) (u : Fin n → ℕ) (mu : Fin n) :
    (Real.sqrt ((u mu : ℝ) + 1) : ℂ) * Phi α (Function.update u mu (u mu + 1)) = α mu * Phi α u := by
  unfold Phi
  rw [prod_update_dep (fun j k => α j ^ k / (Real.sqrt k.factorial : ℂ)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mu), ← mul_assoc, phi_step, mul_assoc]

theorem Phi_zero {n : ℕ} (α : Fin n → ℂ) : Phi α (fun _ => 0) = 1 := by
  unfold Phi; simp

theorem recursion_solution {n : ℕ} (α : Fin n → ℂ) (ψ : (Fin n → ℕ) → ℂ)
    (hrec : ∀ u mu, (Real.sqrt ((u mu : ℝ) + 1) : ℂ) * ψ (Function.update u mu (u mu + 1)) = α mu * ψ u) :
    ∀ u, ψ u = ψ (fun _ => 0) * Phi α u := by
  have main : ∀ N : ℕ, ∀ u : Fin n → ℕ, ∑ j, u j = N → ψ u = ψ (fun _ => 0) * Phi α u := by
    intro N
    induction N with
    | zero =>
      intro u hu
      have hu0 : u = fun _ => 0 := by
        funext j
        exact (Finset.sum_eq_zero_iff.1 hu) j (Finset.mem_univ j)
      rw [hu0, Phi_zero, mul_one]
    | succ N ih =>
      intro u hu
      obtain ⟨mu, hmu⟩ : ∃ mu, u mu ≠ 0 := by
        by_contra hall
        push_neg at hall
        have : ∑ j, u j = 0 := Finset.sum_eq_zero (fun j _ => hall j)
        omega
      set u' := Function.update u mu (u mu - 1) with hu'
      have hu'mu : u' mu = u mu - 1 := by rw [hu']; simp
      have hback : Function.update u' mu (u' mu + 1) = u := by
        funext j
        by_cases hj : j = mu
        · subst hj; rw [Function.update_self, hu'mu]; omega
        · rw [Function.update_of_ne hj, hu', Function.update_of_ne hj]
      have hsum : ∑ j, u' j = N := by
        have hrest : ∑ j ∈ Finset.univ.erase mu, u' j = ∑ j ∈ Finset.univ.erase mu, u j :=
          Finset.sum_congr rfl (fun j hj => by
            rw [hu', Function.update_of_ne (Finset.ne_of_mem_erase hj)])
        have s1 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ mu)
        have s2 := Finset.add_sum_erase Finset.univ u' (Finset.mem_univ mu)
        omega
      have hIH := ih u' hsum
      have hs : (Real.sqrt ((u' mu : ℝ) + 1) : ℂ) ≠ 0 := by
        have : Real.sqrt ((u' mu : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        exact_mod_cast this
      have e1 := hrec u' mu
      have e2 := Phi_step α u' mu
      rw [hback] at e1 e2
      apply mul_left_cancel₀ hs
      rw [e1, hIH]
      have e3 : (Real.sqrt ((u' mu : ℝ) + 1) : ℂ) * (ψ (fun _ => 0) * Phi α u) =
          ψ (fun _ => 0) * (α mu * Phi α u') := by
        rw [mul_left_comm, e2]
      rw [e3]; ring
  intro u
  exact main _ u rfl

theorem condC_coh {n : ℕ} (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) (hC : condC n (tpow 2 ψ)) :
    ψ ∈ Coh n := by
  -- the two-copy relation
  have hrel : ∀ (u y : Fin n → ℕ) (mu : Fin n),
      (Real.sqrt ((u mu : ℝ) + 1) : ℂ) * ψ (Function.update u mu (u mu + 1)) * ψ y =
        (Real.sqrt ((y mu : ℝ) + 1) : ℂ) * ψ u * ψ (Function.update y mu (y mu + 1)) := by
    intro u y mu
    have h := hC 0 1 mu ![u, y]
    rw [onReg_lower_apply, onReg_lower_apply, tpow_apply', tpow_apply', Fin.prod_univ_two,
      Fin.prod_univ_two] at h
    simp only [Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rw [← mul_assoc] at h
    rw [h]; ring
  obtain ⟨y0, hy0⟩ : ∃ y0, ψ y0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : ψ = 0 := by ext x; simp [hall x]
    rw [this, norm_zero] at hψ
    norm_num at hψ
  set α : Fin n → ℂ := fun mu =>
    (Real.sqrt ((y0 mu : ℝ) + 1) : ℂ) * ψ (Function.update y0 mu (y0 mu + 1)) / ψ y0 with hα
  have hrec : ∀ u mu, (Real.sqrt ((u mu : ℝ) + 1) : ℂ) * ψ (Function.update u mu (u mu + 1)) =
      α mu * ψ u := by
    intro u mu
    have h := hrel u y0 mu
    rw [hα]
    field_simp
    rw [h]; ring
  have hsol := recursion_solution α (fun x => ψ x) hrec
  -- compare with the coherent state
  set Ec : ℝ := ∏ j, Real.exp (-‖α j‖ ^ 2 / 2) with hEc
  have hEc0 : 0 < Ec := Finset.prod_pos (fun j _ => Real.exp_pos _)
  have hcoh : ∀ u, cohCoeff α u = (Ec : ℂ) * Phi α u := by
    intro u
    unfold cohCoeff Phi
    rw [hEc, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    ring
  set κ : ℂ := ψ (fun _ => 0) / (Ec : ℂ) with hκ
  have hEc' : (Ec : ℂ) ≠ 0 := by exact_mod_cast hEc0.ne'
  have hψeq : ∀ u, ψ u = κ * cohCoeff α u := by
    intro u
    rw [hsol u, hcoh u, hκ]
    field_simp
  have hvec : ψ = κ • prodVec (fun j => cvec (α j)) := by
    ext u
    rw [hψeq u, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, prodVec_apply]
    rfl
  have hnorm1 : ‖prodVec (fun j => cvec (α j))‖ = 1 :=
    coh_norm n _ ⟨0, α, fun x => by rw [prodVec_apply]; simp; rfl⟩
  have hκ1 : ‖κ‖ = 1 := by
    have := congrArg norm hvec
    rw [norm_smul, hnorm1, mul_one, hψ] at this
    exact this.symm
  refine ⟨Complex.arg κ, α, fun x => ?_⟩
  rw [hψeq x]
  congr 1
  have := Complex.norm_mul_exp_arg_mul_I κ
  rw [hκ1, Complex.ofReal_one, one_mul] at this
  exact this.symm

end W3F5

open GaussFlowTest
open GaussTesting Asymptotics

theorem solution (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    rejProb (testCq n 2) ψ = 0 ↔ ψ ∈ Coh n := by
  rw [W3F5.rej0_iff n ψ hψ]
  constructor
  · exact W3F5.condC_coh ψ hψ
  · rintro ⟨θ, α, h⟩
    exact W3F5.coh_condC θ α ψ h
