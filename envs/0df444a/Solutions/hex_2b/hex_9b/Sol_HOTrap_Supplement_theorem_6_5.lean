-- Prove2me | solution 1 for HOTrap.Supplement.theorem_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-14T23:51:41.15357+00:00
-- url     : https://prove2.me/submissions/c6039f56-ce3d-4799-b2b7-d559024d201e

import Mathlib
import Definitions.hex_eb.hex_65.Def_HOTrap_Supplement_RandomFOAlg
import Definitions.hex_5c.hex_d1.Def_HOTrap_Supplement_effectiveCurvature

/-!
# Theorem 6.5 (lower bounds without gradient Lipschitzness)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Theorem 6.5.

A direct proof.  The class `F_p(Δ, L_p)` carries no bound on the Hessian, so the quadratic scale
of a hard instance is free (the remark before Theorem 6.5 in the paper).  The proof uses this in
the simplest form: the hard functions are rescaled strongly convex quadratics

  `f_θ(x) = a · (½⟪c x, A_θ (c x)⟫ - ⟪b_θ, c x⟫ + 7200)`,   `a = Δ / 7200`,  `c = 7200 ε / Δ`,

where `A_θ = U D U⁻¹` with `U` Haar distributed on the orthogonal group of `ℝ^d` and `D` a fixed
diagonal matrix with eigenvalues `1, 4, 16 (i+1)²` (`i < T`), and `b_θ` is a normalised standard
Gaussian vector of length `120`.  Every `f_θ` is real analytic and coercive, nonnegative, has gap
`f_θ(0) - inf f_θ ≤ Δ`, and its derivatives of order at least three vanish, so it belongs to
`C^{p,1}(L_p)` for every `p ≥ 2` and every `L_p ≥ 0`.  A point with `‖∇f_θ(x)‖ ≤ ε` satisfies
`‖c x - A_θ⁻¹ b_θ‖ ≤ 1`.

Outline (all helper declarations are in the namespace `HOTrap.DIC`):

* adaptive invariance: a matrix-vector algorithm run on a rotation-invariant instance can be
  replaced by a rotated copy whose iterates stay in a Krylov space enlarged by a few coordinate
  directions (`lift_main`);
* exclusion: a point of such a space is far from `A⁻¹ b` with overwhelming probability, by a
  polynomial lower bound on the spectrum (`spectrum_lower_bound`) and Gaussian tail bounds
  (`single_phase`);
* the quadratic instance and its regularity (`quadFn_contDiff`, `sqFn_holder`, `sqFn_coercive`,
  `sqFn_cert`, `qinst_mem`);
* simulation: the exact first-order oracle of a quadratic is computed from one matrix-vector
  product, so a deterministic first-order algorithm on `f_θ` is a matrix-vector algorithm
  (`quadAlg_pt`, `qinst_prob`);
* block sizes and the tail estimate: `T` queries are needed as soon as
  `d ≥ 2 (T + 2) (3 T + 1)` and `d ≥ 512 T² log (24 (T + 2))` (`exists_blocks_ceil`, `tail65`);
* averaging over the seed (`not_canSolve`, `complexity_ge`) and the calibration `T = ⌈X^b⌉` with
  `X = Δ^{p/(p+1)} L_p^{1/(p+1)} / ε ≥ 1`, for which a dimension `10240 · X^(2b+1)` suffices
  (`dim65`, `branch65`); `2 b + 1` is at most the dimension exponent of either branch.
-/

/-!
# Orthogonal operators, reflections and stabilizer samplers

Shared with the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

open MeasureTheory

/-- The Euclidean space of one phase block. -/
abbrev Vec (M : ℕ) := EuclideanSpace ℝ (Fin M)

/-- The orthogonal group of `Vec M`, as the unitary elements of its operator algebra. -/
noncomputable abbrev Orth (M : ℕ) : Type := ↥(unitary (Vec M →L[ℝ] Vec M))

/-- Shortcut instance.  Without it, every search for the scalar action of `Orth M` first tries to
make `Orth M` a semiring, and that search fails slowly. -/
instance (priority := high) Orth.instSMul {M : ℕ} {Ω : Type*} [MulAction (Orth M) Ω] :
    SMul (Orth M) Ω := inferInstance

variable {M : ℕ}

/-- The action of an orthogonal operator on a vector. -/
noncomputable abbrev Orth.app (g : Orth M) (x : Vec M) : Vec M := (g : Vec M →L[ℝ] Vec M) x

theorem Orth.app_one (x : Vec M) : (1 : Orth M).app x = x := rfl

theorem Orth.app_mul (g h : Orth M) (x : Vec M) : (g * h).app x = g.app (h.app x) := rfl

theorem Orth.norm_app (g : Orth M) (x : Vec M) : ‖g.app x‖ = ‖x‖ := Unitary.norm_map g x

theorem Orth.inner_app (g : Orth M) (x y : Vec M) :
    inner ℝ (g.app x) (g.app y) = inner ℝ x y := Unitary.inner_map_map g x y

theorem Orth.inv_app_app (g : Orth M) (x : Vec M) : g⁻¹.app (g.app x) = x := by
  rw [← Orth.app_mul, inv_mul_cancel, Orth.app_one]

theorem Orth.app_inv_app (g : Orth M) (x : Vec M) : g.app (g⁻¹.app x) = x := by
  rw [← Orth.app_mul, mul_inv_cancel, Orth.app_one]

theorem Orth.app_eq_iff (g : Orth M) (x y : Vec M) : g.app x = y ↔ x = g⁻¹.app y := by
  constructor
  · rintro rfl; rw [Orth.inv_app_app]
  · rintro rfl; rw [Orth.app_inv_app]

theorem Orth.measurable_app : Measurable fun p : Orth M × Vec M => p.1.app p.2 := by
  have h : Continuous fun p : Orth M × Vec M => p.1.app p.2 := by
    have h1 : Continuous fun p : (Vec M →L[ℝ] Vec M) × Vec M => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    exact h1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact h.measurable

instance : ContinuousStar (Vec M →L[ℝ] Vec M) where
  continuous_star := by
    show Continuous fun A : Vec M →L[ℝ] Vec M => ContinuousLinearMap.adjoint A
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec M) (F := Vec M)).continuous

instance : MeasurableInv (Orth M) := ⟨continuous_inv.measurable⟩

instance : MeasurableMul₂ (Orth M) := ⟨continuous_mul.measurable⟩

/-- `g` fixes every vector of the family `d`. -/
def Fixes {k : ℕ} (g : Orth M) (d : Fin k → Vec M) : Prop := ∀ i, g.app (d i) = d i

theorem Fixes.one {k : ℕ} (d : Fin k → Vec M) : Fixes (1 : Orth M) d := fun _ => rfl

theorem Fixes.mul {k : ℕ} {g h : Orth M} {d : Fin k → Vec M} (hg : Fixes g d) (hh : Fixes h d) :
    Fixes (g * h) d := fun i => by rw [Orth.app_mul, hh i, hg i]

theorem Fixes.inv {k : ℕ} {g : Orth M} {d : Fin k → Vec M} (hg : Fixes g d) : Fixes g⁻¹ d :=
  fun i => by
    have := Orth.inv_app_app g (d i)
    rwa [hg i] at this

theorem Fixes.init {k : ℕ} {g : Orth M} {d : Fin (k + 1) → Vec M} (hg : Fixes g d) :
    Fixes g (Fin.init d) := fun i => hg i.castSucc

theorem fixes_snoc {k : ℕ} {g : Orth M} {d : Fin k → Vec M} {v : Vec M} :
    Fixes g (Fin.snoc d v : Fin (k + 1) → Vec M) ↔ Fixes g d ∧ g.app v = v := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc
      simpa using this
    · have := h (Fin.last k)
      simpa using this
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h2
    · simpa using h1 j

/-- The reflection that exchanges `a` and `b` (when they have the same norm); the identity when
`a = b`. -/
noncomputable def reflTo (a b : Vec M) : Orth M :=
  Unitary.linearIsometryEquiv.symm (Submodule.reflection (Submodule.span ℝ {a - b})ᗮ)

theorem reflTo_app (a b x : Vec M) :
    (reflTo a b).app x = Submodule.reflection (Submodule.span ℝ {a - b})ᗮ x := rfl

theorem reflTo_app_left {a b : Vec M} (h : ‖a‖ = ‖b‖) : (reflTo a b).app a = b := by
  rw [reflTo_app]; exact Submodule.reflection_sub h

theorem reflTo_app_of_inner {a b x : Vec M} (h : inner ℝ x a = inner ℝ x b) :
    (reflTo a b).app x = x := by
  rw [reflTo_app]
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, h, sub_self]

theorem reflTo_app_formula (a b x : Vec M) :
    (reflTo a b).app x = x - (2 * (inner ℝ (a - b) x / ‖a - b‖ ^ 2)) • (a - b) := by
  rw [reflTo_app, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

theorem measurable_reflTo : Measurable fun p : Vec M × Vec M => reflTo p.1 p.2 := by
  have key : Measurable fun p : Vec M × Vec M =>
      ((reflTo p.1 p.2 : Orth M) : Vec M →L[ℝ] Vec M) := by
    have h : (fun p : Vec M × Vec M => ((reflTo p.1 p.2 : Orth M) : Vec M →L[ℝ] Vec M)) =
        fun p => ContinuousLinearMap.id ℝ (Vec M) -
          (2 / ‖p.1 - p.2‖ ^ 2) • (innerSL ℝ (p.1 - p.2)).smulRight (p.1 - p.2) := by
      funext p
      ext1 x
      have := reflTo_app_formula p.1 p.2 x
      simp only [Orth.app] at this
      rw [this]
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_smul]
      congr 2
      ring
    rw [h]
    have hsub : Measurable fun p : Vec M × Vec M => p.1 - p.2 := measurable_fst.sub measurable_snd
    have h2 : Continuous fun u : Vec M => (innerSL ℝ u).smulRight u := by
      have hb : IsBoundedBilinearMap ℝ fun q : (Vec M →L[ℝ] ℝ) × Vec M => q.1.smulRight q.2 :=
        isBoundedBilinearMap_smulRight
      exact hb.continuous.comp (((innerSL ℝ).continuous).prodMk continuous_id)
    have h3 : Measurable fun p : Vec M × Vec M => (2 : ℝ) / ‖p.1 - p.2‖ ^ 2 :=
      measurable_const.div ((hsub.norm).pow_const 2)
    have h4 : Measurable fun p : Vec M × Vec M =>
        (innerSL ℝ (p.1 - p.2)).smulRight (p.1 - p.2) := h2.measurable.comp hsub
    exact measurable_const.sub (h3.smul h4)
  exact key.subtype_mk

/-- A sampler for the stabilizer of the vectors `d`: it lands in the stabilizer and commutes with
right multiplication by elements of the stabilizer. -/
noncomputable def stab : (k : ℕ) → (Fin k → Vec M) → Orth M → Orth M
  | 0, _, g => g
  | k + 1, d, g =>
      reflTo ((stab k (Fin.init d) g).app (d (Fin.last k))) (d (Fin.last k)) *
        stab k (Fin.init d) g

theorem stab_fixes : ∀ (k : ℕ) (d : Fin k → Vec M) (g : Orth M), Fixes (stab k d g) d
  | 0, _, _ => fun i => i.elim0
  | k + 1, d, g => by
      have ih := stab_fixes k (Fin.init d) g
      intro i
      rw [stab, Orth.app_mul]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact reflTo_app_left (Orth.norm_app _ _)
      · have hj : (stab k (Fin.init d) g).app (d j.castSucc) = d j.castSucc := ih j
        rw [hj]
        apply reflTo_app_of_inner
        conv_lhs => rw [← hj]
        rw [Orth.inner_app]

theorem stab_mul : ∀ (k : ℕ) (d : Fin k → Vec M) (g h : Orth M), Fixes h d →
    stab k d (g * h) = stab k d g * h
  | 0, _, _, _, _ => rfl
  | k + 1, d, g, h, hh => by
      have ih := stab_mul k (Fin.init d) g h hh.init
      rw [stab, ih, Orth.app_mul, hh (Fin.last k), stab, mul_assoc]

theorem measurable_stab : ∀ k : ℕ,
    Measurable fun p : (Fin k → Vec M) × Orth M => stab k p.1 p.2
  | 0 => measurable_snd
  | k + 1 => by
      have ih := measurable_stab k
      have h1 : Measurable fun p : (Fin (k + 1) → Vec M) × Orth M =>
          stab k (Fin.init p.1) p.2 :=
        ih.comp ((measurable_pi_lambda _ fun i =>
          (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd)
      have h2 : Measurable fun p : (Fin (k + 1) → Vec M) × Orth M => p.1 (Fin.last k) :=
        (measurable_pi_apply _).comp measurable_fst
      have h3 : Measurable fun p : (Fin (k + 1) → Vec M) × Orth M =>
          (stab k (Fin.init p.1) p.2).app (p.1 (Fin.last k)) :=
        Orth.measurable_app.comp (h1.prodMk h2)
      have h4 := measurable_reflTo.comp (h3.prodMk h2)
      exact h4.mul h1

attribute [irreducible] reflTo

end HOTrap.DIC

/-!
# Adaptive invariance under stabilizers

`SI P ν D` says that the law `P ⊗ ν` is invariant under orthogonal maps that are chosen as a
measurable function of the data `D` (and of the side randomness) and fix every vector of the data.
It is preserved when a vector that transforms equivariantly is appended to the data.
-/

namespace HOTrap.DIC

open MeasureTheory
open scoped ENNReal

variable {M : ℕ}

theorem measurable_snoc {k : ℕ} :
    Measurable fun p : (Fin k → Vec M) × Vec M => (Fin.snoc p.1 p.2 : Fin (k + 1) → Vec M) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

section prod

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem lintegral_prod_assoc' (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ]
    [SFinite ν] [SFinite τ] (G : α × (β × γ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ q, G q ∂(μ.prod (ν.prod τ)) = ∫⁻ c, ∫⁻ p, G (p.1, (p.2, c)) ∂(μ.prod ν) ∂τ := by
  have h1 := (measurePreserving_prodAssoc μ ν τ).lintegral_comp hG
  rw [← h1]
  exact lintegral_prod_symm' (fun a => G (MeasurableEquiv.prodAssoc a))
    (hG.comp MeasurableEquiv.prodAssoc.measurable)

theorem lintegral_prod_assoc'' (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ]
    [SFinite ν] [SFinite τ] (G : α × (β × γ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ q, G q ∂(μ.prod (ν.prod τ)) = ∫⁻ p, ∫⁻ c, G (p.1, (p.2, c)) ∂τ ∂(μ.prod ν) := by
  have h1 := (measurePreserving_prodAssoc μ ν τ).lintegral_comp hG
  rw [← h1]
  exact lintegral_prod (fun a => G (MeasurableEquiv.prodAssoc a))
    (hG.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable

end prod

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] [MeasurableSMul₂ (Orth M) Ω]

/-- Stabilizer invariance of the law `P ⊗ ν` relative to the data `D`. -/
structure SI {Z : Type*} [MeasurableSpace Z] (P : Measure Ω) (ν : Measure Z) {k : ℕ}
    (D : Ω × Z → Fin k → Vec M) : Prop where
  meas : Measurable D
  inv : ∀ (g : Orth M) (ω : Ω) (ζ : Z), Fixes g (D (ω, ζ)) → D (g • ω, ζ) = D (ω, ζ)
  law : ∀ (R : (Fin k → Vec M) × Z → Orth M), Measurable R → (∀ d ζ, Fixes (R (d, ζ)) d) →
    ∀ f : Ω × Z → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (R (D p, p.2) • p.1, p.2) ∂(P.prod ν) = ∫⁻ p, f p ∂(P.prod ν)

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Ω} {ν : Measure Z} {k : ℕ}

/-- The empty data: this is the invariance of `P` under each fixed orthogonal map. -/
theorem SI.base [SFinite P] [SFinite ν] (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P)
    (D : Ω × Z → Fin 0 → Vec M) : SI P ν D where
  meas := measurable_pi_lambda _ fun i => i.elim0
  inv g ω ζ _ := funext fun i => i.elim0
  law R hR _ f hf := by
    have hD : ∀ p, D p = fun i => i.elim0 := fun p => funext fun i => i.elim0
    simp only [hD]
    have hm : Measurable fun p : Ω × Z => f (R ((fun i => i.elim0), p.2) • p.1, p.2) := by
      refine hf.comp (Measurable.prodMk ?_ measurable_snd)
      exact (hR.comp (measurable_const.prodMk measurable_snd)).smul measurable_fst
    rw [lintegral_prod_symm' _ hm, lintegral_prod_symm' _ hf]
    refine lintegral_congr fun ζ => ?_
    have h2 : Measurable fun ω : Ω => f (ω, ζ) := hf.comp (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hP (R ((fun i => i.elim0), ζ))]
    rw [lintegral_map h2 (measurable_const_smul _)]

/-- Independent side randomness can be added. -/
theorem SI.dummy [SFinite P] [SFinite ν] {D : Ω × Z → Fin k → Vec M} (h : SI P ν D)
    {Z' : Type*} [MeasurableSpace Z'] (ν' : Measure Z') [SFinite ν'] :
    SI P (ν.prod ν') (fun p : Ω × (Z × Z') => D (p.1, p.2.1)) where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  inv g ω ζ hg := h.inv g ω ζ.1 hg
  law R hR hfix f hf := by
    have hm : Measurable fun q : Ω × (Z × Z') => f (R (D (q.1, q.2.1), q.2) • q.1, q.2) := by
      refine hf.comp (Measurable.prodMk ?_ measurable_snd)
      refine Measurable.smul (hR.comp (Measurable.prodMk ?_ measurable_snd)) measurable_fst
      exact h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    rw [lintegral_prod_assoc' P ν ν' _ hm, lintegral_prod_assoc' P ν ν' _ hf]
    refine lintegral_congr fun c => ?_
    exact h.law (fun q => R (q.1, (q.2, c)))
      (hR.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      (fun d ζ => hfix d (ζ, c)) (fun p => f (p.1, (p.2, c)))
      (hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

omit [MeasurableSMul₂ (Orth M) Ω] in
/-- A vector that is a function of the data can be appended. -/
theorem SI.append_fn {D : Ω × Z → Fin k → Vec M} (h : SI P ν D)
    (x : (Fin k → Vec M) × Z → Vec M) (hx : Measurable x) :
    SI P ν (fun p => (Fin.snoc (D p) (x (D p, p.2)) : Fin (k + 1) → Vec M)) where
  meas := measurable_snoc.comp (h.meas.prodMk (hx.comp (h.meas.prodMk measurable_snd)))
  inv g ω ζ hg := by
    have h1 := h.inv g ω ζ (fixes_snoc.1 hg).1
    simp only [h1]
  law R hR hfix f hf := by
    have := h.law (fun q => R (Fin.snoc q.1 (x q), q.2))
      (hR.comp ((measurable_snoc.comp (measurable_fst.prodMk hx)).prodMk measurable_snd))
      (fun d ζ => (fixes_snoc.1 (hfix _ ζ)).1) f hf
    exact this

/-- The integral identity behind the step lemma. -/
theorem lintegral_stab_twist (mO : Measure (Orth M)) [IsProbabilityMeasure mO]
    [mO.IsMulRightInvariant] (d : Fin k → Vec M) (w : Vec M)
    (φ : Orth M → ℝ≥0∞) (hφ : Measurable φ) (Ψ : Orth M → Orth M) (hΨm : Measurable Ψ)
    (hΨ : ∀ g, Fixes g d → ∃ r, Fixes r (Fin.snoc d w : Fin (k + 1) → Vec M) ∧ Ψ g = g * r)
    (hΨ' : ∀ g h, Fixes g d → Fixes h (Fin.snoc d w : Fin (k + 1) → Vec M) →
      Ψ (g * h) = Ψ g * h) :
    ∫⁻ g₀, φ (Ψ (stab k d g₀)) ∂mO = ∫⁻ g₀, φ (stab k d g₀) ∂mO := by
  set d' : Fin (k + 1) → Vec M := Fin.snoc d w with hd'
  set hinv : Orth M → Orth M := fun g₁ => (stab (k + 1) d' g₁)⁻¹ with hhinv
  have hstab : Measurable fun g₀ : Orth M => stab k d g₀ :=
    (measurable_stab k).comp (measurable_const.prodMk measurable_id)
  have hhm : Measurable hinv :=
    ((measurable_stab (k + 1)).comp (measurable_const.prodMk measurable_id)).inv
  have hfix' : ∀ g₁, Fixes (hinv g₁) d' := fun g₁ => (stab_fixes (k + 1) d' g₁).inv
  have hfix : ∀ g₁, Fixes (hinv g₁) d := fun g₁ => (fixes_snoc.1 (hfix' g₁)).1
  -- first identity: insert the second sampler
  have e1 : ∀ (χ : Orth M → Orth M), Measurable χ →
      (∀ g h, Fixes g d → Fixes h d' → χ (g * h) = χ g * h) →
      ∫⁻ g₀, φ (χ (stab k d g₀)) ∂mO = ∫⁻ g₀, ∫⁻ g₁, φ (χ (stab k d g₀) * hinv g₁) ∂mO ∂mO := by
    intro χ hχ hχ'
    have hm0 : Measurable fun g₀ : Orth M => φ (χ (stab k d g₀)) := hφ.comp (hχ.comp hstab)
    calc ∫⁻ g₀, φ (χ (stab k d g₀)) ∂mO
        = ∫⁻ _g₁ : Orth M, ∫⁻ g₀, φ (χ (stab k d g₀)) ∂mO ∂mO := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ g₁, ∫⁻ g₀, φ (χ (stab k d (g₀ * hinv g₁))) ∂mO ∂mO := by
          refine lintegral_congr fun g₁ => ?_
          exact (lintegral_mul_right_eq_self (fun g₀ => φ (χ (stab k d g₀))) (hinv g₁)).symm
      _ = ∫⁻ g₁, ∫⁻ g₀, φ (χ (stab k d g₀) * hinv g₁) ∂mO ∂mO := by
          refine lintegral_congr fun g₁ => lintegral_congr fun g₀ => ?_
          rw [stab_mul k d g₀ _ (hfix g₁), hχ' _ _ (stab_fixes k d g₀) (hfix' g₁)]
      _ = ∫⁻ g₀, ∫⁻ g₁, φ (χ (stab k d g₀) * hinv g₁) ∂mO ∂mO := by
          refine lintegral_lintegral_swap ?_
          refine Measurable.aemeasurable ?_
          exact hφ.comp (((hχ.comp hstab).comp measurable_snd).mul (hhm.comp measurable_fst))
  have e2 := e1 id measurable_id (fun g h _ _ => rfl)
  simp only [id] at e2
  rw [e1 Ψ hΨm hΨ', e2]
  refine lintegral_congr fun g₀ => ?_
  obtain ⟨r, hr, hΨr⟩ := hΨ (stab k d g₀) (stab_fixes k d g₀)
  have key : ∀ g₁, Ψ (stab k d g₀) * hinv g₁ = stab k d g₀ * hinv (g₁ * r⁻¹) := by
    intro g₁
    rw [hΨr, hhinv]
    simp only
    rw [stab_mul (k + 1) d' g₁ r⁻¹ hr.inv, mul_inv_rev, inv_inv, mul_assoc]
  simp only [key]
  exact lintegral_mul_right_eq_self (fun g₁ => φ (stab k d g₀ * hinv g₁)) r⁻¹

/-- **Step lemma.** A vector that transforms equivariantly under the stabilizer of the data can be
appended to the data. -/
theorem SI.step [SFinite P] [SFinite ν] (mO : Measure (Orth M)) [IsProbabilityMeasure mO]
    [mO.IsMulRightInvariant] {D : Ω × Z → Fin k → Vec M} (h : SI P ν D)
    (v : Ω × Z → Vec M) (hv : Measurable v)
    (hequiv : ∀ (g : Orth M) (ω : Ω) (ζ : Z), Fixes g (D (ω, ζ)) → v (g • ω, ζ) = g.app (v (ω, ζ))) :
    SI P ν (fun p => (Fin.snoc (D p) (v p) : Fin (k + 1) → Vec M)) where
  meas := measurable_snoc.comp (h.meas.prodMk hv)
  inv g ω ζ hg := by
    obtain ⟨h1, h2⟩ := fixes_snoc.1 hg
    simp only [h.inv g ω ζ h1, hequiv g ω ζ h1, h2]
  law R hR hfix f hf := by
    set D' : Ω × Z → Fin (k + 1) → Vec M := fun p => Fin.snoc (D p) (v p) with hD'
    have hD'm : Measurable D' := measurable_snoc.comp (h.meas.prodMk hv)
    set F : Ω × Z → ℝ≥0∞ := fun p => f (R (D' p, p.2) • p.1, p.2) with hF
    have hFm : Measurable F :=
      hf.comp (((hR.comp (hD'm.prodMk measurable_snd)).smul measurable_fst).prodMk measurable_snd)
    have hd := h.dummy mO
    have hRs : Measurable fun q : (Fin k → Vec M) × (Z × Orth M) => stab k q.1 q.2.2 :=
      (measurable_stab k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    -- averaging over the first sampler does not change the integral
    have avg : ∀ G : Ω × Z → ℝ≥0∞, Measurable G →
        ∫⁻ p, ∫⁻ g₀, G (stab k (D p) g₀ • p.1, p.2) ∂mO ∂(P.prod ν) = ∫⁻ p, G p ∂(P.prod ν) := by
      intro G hG
      have h1 := hd.law (fun q => stab k q.1 q.2.2) hRs (fun d ζ => stab_fixes k d _)
        (fun p => G (p.1, p.2.1)) (hG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have hm1 : Measurable fun q : Ω × (Z × Orth M) =>
          G (stab k (D (q.1, q.2.1)) q.2.2 • q.1, q.2.1) := by
        refine hG.comp (Measurable.prodMk ?_ (measurable_fst.comp measurable_snd))
        refine Measurable.smul (hRs.comp (Measurable.prodMk ?_ measurable_snd)) measurable_fst
        exact h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 := lintegral_prod_assoc'' P ν mO
        (fun q : Ω × (Z × Orth M) => G (stab k (D (q.1, q.2.1)) q.2.2 • q.1, q.2.1)) hm1
      have h3 := lintegral_prod_assoc'' P ν mO (fun q : Ω × (Z × Orth M) => G (q.1, q.2.1))
        (hG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      simp only at h2 h3
      rw [← h2, h1, h3]
      simp
    rw [← avg F hFm, ← avg f hf]
    refine lintegral_congr fun p => ?_
    obtain ⟨ω, ζ⟩ := p
    set d := D (ω, ζ) with hd0
    set w := v (ω, ζ) with hw0
    set φ : Orth M → ℝ≥0∞ := fun g => f (g • ω, ζ) with hφ
    set Ψ : Orth M → Orth M := fun g => R (Fin.snoc d (g.app w), ζ) * g with hΨ
    have hφm : Measurable φ := hf.comp ((measurable_id.smul measurable_const).prodMk measurable_const)
    have happ : Measurable fun g : Orth M => g.app w :=
      Orth.measurable_app.comp (measurable_id.prodMk measurable_const)
    have hΨm : Measurable Ψ := by
      refine Measurable.mul (hR.comp (Measurable.prodMk ?_ measurable_const)) measurable_id
      exact measurable_snoc.comp (measurable_const.prodMk happ)
    have hFφ : ∀ g, Fixes g d → F (g • ω, ζ) = φ (Ψ g) := by
      intro g hg
      simp only [hF, hD', hφ, hΨ, h.inv g ω ζ hg, hequiv g ω ζ hg, mul_smul]
      rfl
    have h1 : ∀ g, Fixes g d → ∃ r, Fixes r (Fin.snoc d w : Fin (k + 1) → Vec M) ∧ Ψ g = g * r := by
      intro g hg
      obtain ⟨hρ1, hρ2⟩ := fixes_snoc.1 (hfix (Fin.snoc d (g.app w)) ζ)
      refine ⟨g⁻¹ * R (Fin.snoc d (g.app w), ζ) * g, fixes_snoc.2 ⟨(hg.inv.mul hρ1).mul hg, ?_⟩, ?_⟩
      · rw [Orth.app_mul, Orth.app_mul, hρ2, Orth.inv_app_app]
      · simp only [hΨ]; group
    have h2 : ∀ g h', Fixes g d → Fixes h' (Fin.snoc d w : Fin (k + 1) → Vec M) →
        Ψ (g * h') = Ψ g * h' := by
      intro g h' _ hh'
      simp only [hΨ]
      rw [Orth.app_mul, (fixes_snoc.1 hh').2, mul_assoc]
    have := lintegral_stab_twist mO d w φ hφm Ψ hΨm h1 h2
    calc ∫⁻ g₀, F (stab k d g₀ • ω, ζ) ∂mO = ∫⁻ g₀, φ (Ψ (stab k d g₀)) ∂mO :=
          lintegral_congr fun g₀ => hFφ _ (stab_fixes k d g₀)
      _ = ∫⁻ g₀, φ (stab k d g₀) ∂mO := this

end HOTrap.DIC

/-!
# The Haar probability on the orthogonal group and the one-phase instance space
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory

variable {M : ℕ}

instance : CompactSpace (Orth M) := by
  have hcl : IsClosed (unitary (Vec M →L[ℝ] Vec M) : Set (Vec M →L[ℝ] Vec M)) := isClosed_unitary
  have hbd : Bornology.IsBounded (unitary (Vec M →L[ℝ] Vec M) : Set (Vec M →L[ℝ] Vec M)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun U hU => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (Unitary.norm_map (⟨U, hU⟩ : Orth M) x).le
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl hbd)

/-- The Haar probability measure on the orthogonal group (left invariant). -/
noncomputable def haarO (M : ℕ) : Measure (Orth M) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarO M) :=
  ⟨by simpa [haarO] using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Orth M))))⟩

instance : (haarO M).IsMulLeftInvariant := by
  unfold haarO; infer_instance

/-- A right invariant probability measure on the orthogonal group. -/
noncomputable def haarR (M : ℕ) : Measure (Orth M) := (haarO M).inv

instance : (haarR M).IsMulRightInvariant := by
  unfold haarR; infer_instance

instance : IsProbabilityMeasure (haarR M) := by
  unfold haarR Measure.inv
  exact Measure.isProbabilityMeasure_map measurable_inv.aemeasurable

/-- A one-phase instance: an orthogonal frame and a Gaussian direction. -/
def PInst (M : ℕ) : Type := Orth M × Vec M

instance : MeasurableSpace (PInst M) := inferInstanceAs (MeasurableSpace (Orth M × Vec M))

/-- The frame of an instance. -/
def PInst.frame (ω : PInst M) : Orth M := ω.1

/-- The direction vector of an instance. -/
def PInst.dir (ω : PInst M) : Vec M := ω.2

theorem PInst.measurable_frame : Measurable (PInst.frame : PInst M → Orth M) := measurable_fst

theorem PInst.measurable_dir : Measurable (PInst.dir : PInst M → Vec M) := measurable_snd

noncomputable instance : MulAction (Orth M) (PInst M) where
  smul g ω := (g * ω.1, g.app ω.2)
  one_smul ω := by
    show ((1 : Orth M) * ω.1, (1 : Orth M).app ω.2) = ω
    rw [one_mul, Orth.app_one]
    rfl
  mul_smul g h ω := by
    show ((g * h) * ω.1, (g * h).app ω.2) = (g * (h * ω.1), g.app (h.app ω.2))
    rw [mul_assoc, Orth.app_mul]

theorem PInst.smul_frame (g : Orth M) (ω : PInst M) : (g • ω).frame = g * ω.frame := rfl

theorem PInst.smul_dir (g : Orth M) (ω : PInst M) : (g • ω).dir = g.app ω.dir := rfl

instance : MeasurableSMul₂ (Orth M) (PInst M) where
  measurable_smul := by
    have h1 : Measurable fun p : Orth M × PInst M => p.1 * p.2.1 :=
      measurable_fst.mul (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun p : Orth M × PInst M => p.1.app p.2.2 :=
      Orth.measurable_app.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact h1.prodMk h2

/-- The law of a one-phase instance. -/
noncomputable def phaseLaw (M : ℕ) : Measure (PInst M) :=
  (haarO M).prod (stdGaussian (Vec M))

instance : IsProbabilityMeasure (phaseLaw M) :=
  (inferInstance : @IsProbabilityMeasure (Orth M × Vec M) _
    ((haarO M).prod (stdGaussian (Vec M))))

theorem stdGaussian_map_app (g : Orth M) :
    (stdGaussian (Vec M)).map (fun x => g.app x) = stdGaussian (Vec M) :=
  stdGaussian_map (Unitary.linearIsometryEquiv g)

theorem phaseLaw_map_smul (g : Orth M) :
    (phaseLaw M).map (fun ω => g • ω) = phaseLaw M := by
  have h1 : Measurable fun U : Orth M => g * U := measurable_const_mul g
  have h2 : Measurable fun x : Vec M => g.app x :=
    Orth.measurable_app.comp (measurable_const.prodMk measurable_id)
  have h := Measure.map_prod_map (haarO M) (stdGaussian (Vec M)) h1 h2
  rw [map_mul_left_eq_self, stdGaussian_map_app] at h
  exact h.symm

end HOTrap.DIC

/-!
# Measurable Gram–Schmidt residuals, fresh directions and the swap reflection
-/

namespace HOTrap.DIC

variable {M : ℕ}

theorem Fixes.app_of_mem_span {k : ℕ} {g : Orth M} {d : Fin k → Vec M} (hg : Fixes g d)
    {x : Vec M} (hx : x ∈ Submodule.span ℝ (Set.range d)) : g.app x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | zero => exact map_zero _
  | add y z _ _ hy hz =>
    show (g : Vec M →L[ℝ] Vec M) (y + z) = y + z
    rw [map_add]; exact congrArg₂ (· + ·) hy hz
  | smul a y _ hy =>
    show (g : Vec M →L[ℝ] Vec M) (a • y) = a • y
    rw [map_smul]; exact congrArg (a • ·) hy

theorem span_range_init_le {k : ℕ} (d : Fin (k + 1) → Vec M) :
    Submodule.span ℝ (Set.range (Fin.init d)) ≤ Submodule.span ℝ (Set.range d) := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, rfl⟩

/-- The residual of `v` after removing its components along the span of the family `d`. -/
noncomputable def resid : (k : ℕ) → (Fin k → Vec M) → Vec M → Vec M
  | 0, _, v => v
  | k + 1, d, v =>
      resid k (Fin.init d) v -
        (inner ℝ (resid k (Fin.init d) (d (Fin.last k))) (resid k (Fin.init d) v) /
          ‖resid k (Fin.init d) (d (Fin.last k))‖ ^ 2) • resid k (Fin.init d) (d (Fin.last k))

theorem sub_resid_mem : ∀ (k : ℕ) (d : Fin k → Vec M) (v : Vec M),
    v - resid k d v ∈ Submodule.span ℝ (Set.range d)
  | 0, _, v => by simp [resid]
  | k + 1, d, v => by
    have h1 := span_range_init_le d (sub_resid_mem k (Fin.init d) v)
    have h2 := span_range_init_le d (sub_resid_mem k (Fin.init d) (d (Fin.last k)))
    have h3 : d (Fin.last k) ∈ Submodule.span ℝ (Set.range d) :=
      Submodule.subset_span ⟨_, rfl⟩
    have h4 : resid k (Fin.init d) (d (Fin.last k)) ∈ Submodule.span ℝ (Set.range d) := by
      have := Submodule.sub_mem _ h3 h2
      simpa using this
    have h5 := Submodule.add_mem _ h1 (Submodule.smul_mem _
      (inner ℝ (resid k (Fin.init d) (d (Fin.last k))) (resid k (Fin.init d) v) /
          ‖resid k (Fin.init d) (d (Fin.last k))‖ ^ 2) h4)
    rw [resid]
    convert h5 using 1
    abel

theorem inner_resid_of_mem_span {k : ℕ} {d : Fin k → Vec M} {y : Vec M}
    (hy : ∀ j, inner ℝ y (d j) = 0) {x : Vec M} (hx : x ∈ Submodule.span ℝ (Set.range d)) :
    inner ℝ y x = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hy i
  | zero => exact inner_zero_right _
  | add z z' _ _ hz hz' => rw [inner_add_right, hz, hz', add_zero]
  | smul a z _ hz => rw [inner_smul_right, hz, mul_zero]

theorem inner_resid : ∀ (k : ℕ) (d : Fin k → Vec M) (v : Vec M) (j : Fin k),
    inner ℝ (resid k d v) (d j) = 0
  | 0, _, _, j => j.elim0
  | k + 1, d, v, j => by
    have ihv := inner_resid k (Fin.init d) v
    have ihu := inner_resid k (Fin.init d) (d (Fin.last k))
    rw [resid]
    set u := resid k (Fin.init d) (d (Fin.last k)) with hu
    set w := resid k (Fin.init d) v with hw
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- the last vector
      have hmem := sub_resid_mem k (Fin.init d) (d (Fin.last k))
      have hperp : ∀ i, inner ℝ (w - (inner ℝ u w / ‖u‖ ^ 2) • u) (Fin.init d i) = 0 := by
        intro i
        rw [inner_sub_left, inner_smul_left, ihv i, ihu i]
        simp
      have h1 := inner_resid_of_mem_span hperp hmem
      rw [← hu] at h1
      have h2 : inner ℝ (w - (inner ℝ u w / ‖u‖ ^ 2) • u) u = 0 := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        by_cases h0 : u = 0
        · simp [h0]
        · have : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
          simp only [conj_trivial]
          rw [div_mul_cancel₀ _ this, real_inner_comm u w, sub_self]
      have h3 : d (Fin.last k) = u + (d (Fin.last k) - u) := by abel
      rw [h3, inner_add_right, h2, h1, add_zero]
    · have : d j'.castSucc = Fin.init d j' := rfl
      rw [this, inner_sub_left, inner_smul_left, ihv j', ihu j']
      simp

theorem measurable_resid : ∀ k : ℕ,
    Measurable fun p : (Fin k → Vec M) × Vec M => resid k p.1 p.2
  | 0 => measurable_snd
  | k + 1 => by
    have ih := measurable_resid k
    have hinit : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M => Fin.init p.1 :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp measurable_fst
    have hlast : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M => p.1 (Fin.last k) :=
      (measurable_pi_apply _).comp measurable_fst
    have hu : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M =>
        resid k (Fin.init p.1) (p.1 (Fin.last k)) := ih.comp (hinit.prodMk hlast)
    have hw : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M =>
        resid k (Fin.init p.1) p.2 := ih.comp (hinit.prodMk measurable_snd)
    have hc : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M =>
        inner ℝ (resid k (Fin.init p.1) (p.1 (Fin.last k))) (resid k (Fin.init p.1) p.2) /
          ‖resid k (Fin.init p.1) (p.1 (Fin.last k))‖ ^ 2 :=
      (hu.inner hw).div (hu.norm.pow_const 2)
    exact hw.sub (hc.smul hu)

/-- The `j`-th coordinate vector (zero if `j` is out of range). -/
noncomputable def ecoord (j : ℕ) : Vec M :=
  if h : j < M then EuclideanSpace.single (⟨j, h⟩ : Fin M) (1 : ℝ) else 0

theorem linearIndependent_ecoord {K : ℕ} (hK : K ≤ M) :
    LinearIndependent ℝ (fun j : Fin K => (ecoord (j : ℕ) : Vec M)) := by
  have h1 : Orthonormal ℝ (fun j : Fin K => EuclideanSpace.basisFun (Fin M) ℝ (Fin.castLE hK j)) :=
    (EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.comp _ (Fin.castLE_injective hK)
  have h2 : (fun j : Fin K => (ecoord (j : ℕ) : Vec M)) =
      fun j : Fin K => EuclideanSpace.basisFun (Fin M) ℝ (Fin.castLE hK j) := by
    funext j
    have hj : (j : ℕ) < M := lt_of_lt_of_le j.2 hK
    simp only [ecoord, hj, dif_pos, EuclideanSpace.basisFun_apply]
    rfl
  rw [h2]
  exact h1.linearIndependent

/-- The span of the first `K` coordinate vectors together with the family `d`. -/
def spanWith (K : ℕ) {k : ℕ} (d : Fin k → Vec M) : Submodule ℝ (Vec M) :=
  Submodule.span ℝ (Set.range d) ⊔ Submodule.span ℝ (Set.range fun j : Fin K => (ecoord (j : ℕ) : Vec M))

/-- The first nonzero residual among those of the coordinate vectors `e_0, …, e_{K-1}`. -/
noncomputable def fresh : (K : ℕ) → {k : ℕ} → (Fin k → Vec M) → Vec M
  | 0, _, _ => 0
  | K + 1, k, d => if fresh K d = 0 then resid k d (ecoord K) else fresh K d

theorem inner_fresh : ∀ (K : ℕ) {k : ℕ} (d : Fin k → Vec M) (j : Fin k),
    inner ℝ (fresh K d) (d j) = 0
  | 0, _, _, _ => inner_zero_left _
  | K + 1, k, d, j => by
    rw [fresh]
    split_ifs
    · exact inner_resid k d _ j
    · exact inner_fresh K d j

theorem spanWith_mono {K K' : ℕ} (h : K ≤ K') {k : ℕ} (d : Fin k → Vec M) :
    spanWith K d ≤ spanWith K' d := by
  refine sup_le_sup le_rfl (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE h j, rfl⟩

theorem fresh_mem : ∀ (K : ℕ) {k : ℕ} (d : Fin k → Vec M), fresh K d ∈ spanWith K d
  | 0, _, _ => Submodule.zero_mem _
  | K + 1, k, d => by
    rw [fresh]
    split_ifs
    · have h1 : ecoord K - resid k d (ecoord K) ∈ spanWith (K + 1) d :=
        Submodule.mem_sup_left (sub_resid_mem k d _)
      have h2 : (ecoord K : Vec M) ∈ spanWith (K + 1) d :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨Fin.last K, rfl⟩)
      have := Submodule.sub_mem _ h2 h1
      simpa using this
    · exact spanWith_mono (Nat.le_succ K) d (fresh_mem K d)

theorem resid_eq_zero_of_fresh : ∀ (K : ℕ) {k : ℕ} (d : Fin k → Vec M), fresh K d = 0 →
    ∀ j, j < K → resid k d (ecoord j) = 0
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | K + 1, k, d, h, j, hj => by
    rw [fresh] at h
    by_cases h0 : fresh K d = 0
    · rw [if_pos h0] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact resid_eq_zero_of_fresh K d h0 j hlt
      · exact h
    · rw [if_neg h0] at h
      exact absurd h h0

theorem fresh_ne_zero {K k : ℕ} (hk : k < K) (hK : K ≤ M) (d : Fin k → Vec M) :
    fresh K d ≠ 0 := by
  intro h
  have hall := resid_eq_zero_of_fresh K d h
  have hmem : ∀ j : Fin K, (ecoord (j : ℕ) : Vec M) ∈ Submodule.span ℝ (Set.range d) := by
    intro j
    have := sub_resid_mem k d (ecoord (j : ℕ))
    rwa [hall j j.2, sub_zero] at this
  have hli := linearIndependent_ecoord (M := M) hK
  have hli' : LinearIndependent ℝ
      (fun j : Fin K => (⟨ecoord (j : ℕ), hmem j⟩ : Submodule.span ℝ (Set.range d))) := by
    apply LinearIndependent.of_comp (Submodule.span ℝ (Set.range d)).subtype
    exact hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range d)) ≤ Fintype.card (Fin k) :=
    finrank_range_le_card d
  simp only [Fintype.card_fin] at h1 h2
  omega

theorem measurable_fresh : ∀ (K k : ℕ), Measurable fun d : Fin k → Vec M => fresh K d
  | 0, _ => measurable_const
  | K + 1, k => by
    have ih := measurable_fresh K k
    have hr : Measurable fun d : Fin k → Vec M => resid k d (ecoord K) :=
      (measurable_resid k).comp (measurable_id.prodMk measurable_const)
    have hset : MeasurableSet {d : Fin k → Vec M | fresh K d = 0} :=
      ih (measurableSet_singleton 0)
    exact Measurable.ite hset hr ih

/-- The reflection that fixes the family `d` and moves the residual of `v` onto the fresh
direction. -/
noncomputable def swapR (K : ℕ) {k : ℕ} (d : Fin k → Vec M) (v : Vec M) : Orth M :=
  reflTo (resid k d v) ((‖resid k d v‖ / ‖fresh K d‖) • fresh K d)

theorem swapR_fixes (K : ℕ) {k : ℕ} (d : Fin k → Vec M) (v : Vec M) : Fixes (swapR K d v) d := by
  intro j
  apply reflTo_app_of_inner
  rw [real_inner_comm, inner_resid k d v j, real_inner_comm, inner_smul_left, inner_fresh K d j]
  simp

theorem swapR_app_mem {K k : ℕ} (hk : k < K) (hK : K ≤ M) (d : Fin k → Vec M) (v : Vec M) :
    (swapR K d v).app v ∈ spanWith K d := by
  have hφ := fresh_ne_zero hk hK d
  have hnorm : ‖resid k d v‖ = ‖(‖resid k d v‖ / ‖fresh K d‖) • fresh K d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hφ)]
  have h1 : (swapR K d v).app (resid k d v) = (‖resid k d v‖ / ‖fresh K d‖) • fresh K d :=
    reflTo_app_left hnorm
  have h2 : (swapR K d v).app (v - resid k d v) = v - resid k d v :=
    (swapR_fixes K d v).app_of_mem_span (sub_resid_mem k d v)
  have h3 : (swapR K d v).app v =
      (v - resid k d v) + (‖resid k d v‖ / ‖fresh K d‖) • fresh K d := by
    have hv : v = (v - resid k d v) + resid k d v := by abel
    have h4 : (swapR K d v).app v = (swapR K d v).app ((v - resid k d v) + resid k d v) :=
      congrArg (swapR K d v).app hv
    have h5 : (swapR K d v).app ((v - resid k d v) + resid k d v) =
        (swapR K d v).app (v - resid k d v) + (swapR K d v).app (resid k d v) :=
      map_add ((swapR K d v : Orth M) : Vec M →L[ℝ] Vec M) _ _
    rw [h4, h5, h2, h1]
  rw [h3]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (sub_resid_mem k d v))
    (Submodule.smul_mem _ _ (fresh_mem K d))

theorem measurable_swapR (K k : ℕ) :
    Measurable fun p : (Fin k → Vec M) × Vec M => swapR K p.1 p.2 := by
  have hr := measurable_resid (M := M) k
  have hf : Measurable fun p : (Fin k → Vec M) × Vec M => fresh K p.1 :=
    (measurable_fresh K k).comp measurable_fst
  have hc : Measurable fun p : (Fin k → Vec M) × Vec M => ‖resid k p.1 p.2‖ / ‖fresh K p.1‖ :=
    (hr.norm).div hf.norm
  have hb : Measurable fun p : (Fin k → Vec M) × Vec M =>
      (‖resid k p.1 p.2‖ / ‖fresh K p.1‖) • fresh K p.1 := hc.smul hf
  have hpair : Measurable fun p : (Fin k → Vec M) × Vec M =>
      (resid k p.1 p.2, (‖resid k p.1 p.2‖ / ‖fresh K p.1‖) • fresh K p.1) := hr.prodMk hb
  have := measurable_reflTo.comp hpair
  exact this

attribute [irreducible] swapR

end HOTrap.DIC

/-!
# Matrix-vector algorithms and the lifting construction

A matrix-vector algorithm interacting with an equivariant random instance can be coupled with a
"virtual" run in which every query is a combination of earlier answers, of the disclosed vector and
of a few fixed coordinate vectors.
-/

namespace HOTrap.DIC

open MeasureTheory
open scoped ENNReal

variable {M : ℕ}

theorem measurable_init {k : ℕ} :
    Measurable fun d : Fin (k + 1) → Vec M => (Fin.init d : Fin k → Vec M) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc

/-- The disclosed vector at step `n`: `b` from step `r` on, zero before. -/
def gateVec (r n : ℕ) (b : Vec M) : Vec M := if r ≤ n then b else 0

theorem gateVec_app (r n : ℕ) (g : Orth M) (b : Vec M) :
    gateVec r n (g.app b) = g.app (gateVec r n b) := by
  unfold gateVec
  split_ifs
  · rfl
  · exact (map_zero (g : Vec M →L[ℝ] Vec M)).symm

theorem measurable_gateVec (r n : ℕ) : Measurable (gateVec r n : Vec M → Vec M) := by
  by_cases h : r ≤ n
  · have : (gateVec r n : Vec M → Vec M) = id := by funext b; simp [gateVec, h]
    rw [this]; exact measurable_id
  · have : (gateVec r n : Vec M → Vec M) = fun _ => 0 := by funext b; simp [gateVec, h]
    rw [this]; exact measurable_const

/-- A deterministic adaptive matrix-vector algorithm: the `n`-th point is a measurable function of
the earlier answers and of the disclosed vector. -/
structure MVAlg (M : ℕ) where
  /-- The query rule. -/
  query : (n : ℕ) → (Fin n → Vec M) × Vec M → Vec M
  meas : ∀ n, Measurable (query n)

namespace MVAlg

variable (𝒜 : MVAlg M)

/-- The answers to the first `n` queries, with disclosure index `r`. -/
noncomputable def ans (r : ℕ) (A : Vec M → Vec M) (b : Vec M) : (n : ℕ) → Fin n → Vec M
  | 0 => fun i => i.elim0
  | n + 1 => Fin.snoc (ans r A b n) (A (𝒜.query n (ans r A b n, gateVec r n b)))

/-- The `n`-th point of the run. -/
noncomputable def pt (r : ℕ) (A : Vec M → Vec M) (b : Vec M) (n : ℕ) : Vec M :=
  𝒜.query n (𝒜.ans r A b n, gateVec r n b)

theorem ans_succ (r : ℕ) (A : Vec M → Vec M) (b : Vec M) (n : ℕ) :
    𝒜.ans r A b (n + 1) = Fin.snoc (𝒜.ans r A b n) (A (𝒜.pt r A b n)) := rfl

end MVAlg

/-- An equivariant family of matrix-vector instances. -/
structure EqInst (M : ℕ) (Ω : Type*) [MeasurableSpace Ω] [MulAction (Orth M) Ω] where
  /-- The operator. -/
  A : Ω → Vec M →L[ℝ] Vec M
  /-- The right-hand side. -/
  b : Ω → Vec M
  measA : Measurable fun p : Ω × Vec M => A p.1 p.2
  measb : Measurable b
  A_smul : ∀ (g : Orth M) (ω : Ω) (x : Vec M), A (g • ω) (g.app x) = g.app (A ω x)
  b_smul : ∀ (g : Orth M) (ω : Ω), b (g • ω) = g.app (b ω)

/-- The number of data vectors after `n` steps. -/
def ksz : ℕ → ℕ
  | 0 => 0
  | n + 1 => ksz n + 1 + 1 + 1

theorem ksz_eq (n : ℕ) : ksz n = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ksz, ih]; ring

section lift

variable (𝒜 : MVAlg M) (K : ℕ)

/-- The real query at step `n`, from the state (rotation, answers) and the disclosed vector. -/
noncomputable def lreal (n : ℕ) (st : Orth M × (Fin n → Vec M)) (β : Vec M) : Vec M :=
  𝒜.query n (st.2, st.1⁻¹.app β)

/-- The swap rotation of step `n`. -/
noncomputable def lrot (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ}
    (d1 : Fin (k + 1) → Vec M) : Orth M :=
  swapR K d1 (st.1.app (lreal 𝒜 n st (d1 (Fin.last k))))

/-- The virtual query of step `n`. -/
noncomputable def lvirt (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ}
    (d1 : Fin (k + 1) → Vec M) : Vec M :=
  (lrot 𝒜 K n st d1).app (st.1.app (lreal 𝒜 n st (d1 (Fin.last k))))

/-- The state after step `n`. -/
noncomputable def lstep (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ}
    (d1 : Fin (k + 1) → Vec M) (a : Vec M) : Orth M × (Fin (n + 1) → Vec M) :=
  (lrot 𝒜 K n st d1 * st.1, Fin.snoc st.2 ((lrot 𝒜 K n st d1 * st.1)⁻¹.app a))

/-- The state (accumulated rotation, real answers) as a function of the virtual data. -/
noncomputable def lstate : (n : ℕ) → (Fin (ksz n) → Vec M) → Orth M × (Fin n → Vec M)
  | 0, _ => (1, fun i => i.elim0)
  | n + 1, d =>
      lstep 𝒜 K n
        (lstate n (Fin.init (Fin.init (Fin.init (d : Fin (ksz n + 1 + 1 + 1) → Vec M)))))
        (Fin.init (Fin.init (d : Fin (ksz n + 1 + 1 + 1) → Vec M)))
        (d (Fin.last (ksz n + 1 + 1)))

/-- The swap rotation of step `n` as a function of the data extended by the disclosed vector. -/
noncomputable def rotF (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) : Orth M :=
  lrot 𝒜 K n (lstate 𝒜 K n (Fin.init d1)) d1

/-- The virtual query of step `n` as a function of the data extended by the disclosed vector. -/
noncomputable def xhF (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) : Vec M :=
  lvirt 𝒜 K n (lstate 𝒜 K n (Fin.init d1)) d1

/-- The data after step `n`. -/
noncomputable def dnext (n : ℕ) (d0 : Fin (ksz n) → Vec M) (β : Vec M) (A : Vec M → Vec M) :
    Fin (ksz n + 1 + 1 + 1) → Vec M :=
  Fin.snoc (Fin.snoc (Fin.snoc d0 β : Fin (ksz n + 1) → Vec M)
      (xhF 𝒜 K n (Fin.snoc d0 β)) : Fin (ksz n + 1 + 1) → Vec M)
    (A (xhF 𝒜 K n (Fin.snoc d0 β)))

theorem lstate_succ (n : ℕ) (d : Fin (ksz n + 1 + 1 + 1) → Vec M) :
    lstate 𝒜 K (n + 1) d =
      lstep 𝒜 K n (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))) (Fin.init (Fin.init d))
        (d (Fin.last (ksz n + 1 + 1))) := rfl

theorem lstate_dnext (n : ℕ) (d0 : Fin (ksz n) → Vec M) (β : Vec M) (A : Vec M → Vec M) :
    lstate 𝒜 K (n + 1) (dnext 𝒜 K n d0 β A) =
      lstep 𝒜 K n (lstate 𝒜 K n d0) (Fin.snoc d0 β : Fin (ksz n + 1) → Vec M)
        (A (xhF 𝒜 K n (Fin.snoc d0 β))) := by
  rw [lstate_succ]
  simp only [dnext, Fin.init_snoc, Fin.snoc_last]

theorem rotF_def (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) :
    rotF 𝒜 K n d1 = swapR K d1 ((lstate 𝒜 K n (Fin.init d1)).1.app
      (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) := rfl

theorem xhF_def (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) :
    xhF 𝒜 K n d1 = (rotF 𝒜 K n d1).app ((lstate 𝒜 K n (Fin.init d1)).1.app
      (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) := rfl

theorem measurable_lstate_aux (n : ℕ) (h : Measurable (lstate 𝒜 K n)) :
    Measurable (rotF 𝒜 K n) ∧ Measurable (xhF 𝒜 K n) := by
  have hst : Measurable fun d1 : Fin (ksz n + 1) → Vec M => lstate 𝒜 K n (Fin.init d1) :=
    h.comp measurable_init
  have hst1 : Measurable fun d1 : Fin (ksz n + 1) → Vec M => (lstate 𝒜 K n (Fin.init d1)).1 :=
    measurable_fst.comp hst
  have hst2 : Measurable fun d1 : Fin (ksz n + 1) → Vec M => (lstate 𝒜 K n (Fin.init d1)).2 :=
    measurable_snd.comp hst
  have hβ : Measurable fun d1 : Fin (ksz n + 1) → Vec M => d1 (Fin.last (ksz n)) :=
    measurable_pi_apply _
  have hib : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
      (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n))) :=
    Orth.measurable_app.comp (hst1.inv.prodMk hβ)
  have hx : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
      𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))) :=
    (𝒜.meas n).comp (hst2.prodMk hib)
  have hv : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
      (lstate 𝒜 K n (Fin.init d1)).1.app
        (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
          (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n))))) :=
    Orth.measurable_app.comp (hst1.prodMk hx)
  have hR : Measurable (rotF 𝒜 K n) := by
    have e : rotF 𝒜 K n = fun d1 => swapR K d1 ((lstate 𝒜 K n (Fin.init d1)).1.app
        (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
          (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) :=
      funext (rotF_def 𝒜 K n)
    rw [e]
    have hpair : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
        (d1, (lstate 𝒜 K n (Fin.init d1)).1.app
          (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
            (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) :=
      measurable_id.prodMk hv
    have := (measurable_swapR K (ksz n + 1)).comp hpair
    exact this
  refine ⟨hR, ?_⟩
  have e : xhF 𝒜 K n = fun d1 => (rotF 𝒜 K n d1).app ((lstate 𝒜 K n (Fin.init d1)).1.app
      (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) :=
    funext (xhF_def 𝒜 K n)
  rw [e]
  have := Orth.measurable_app.comp (hR.prodMk hv)
  exact this

theorem lstep_def (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ} (d1 : Fin (k + 1) → Vec M)
    (a : Vec M) :
    lstep 𝒜 K n st d1 a =
      (lrot 𝒜 K n st d1 * st.1, Fin.snoc st.2 ((lrot 𝒜 K n st d1 * st.1)⁻¹.app a)) := rfl

theorem lstate_succ' (n : ℕ) (d : Fin (ksz n + 1 + 1 + 1) → Vec M) :
    lstate 𝒜 K (n + 1) d =
      (rotF 𝒜 K n (Fin.init (Fin.init d)) * (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1,
        Fin.snoc (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).2
          ((rotF 𝒜 K n (Fin.init (Fin.init d)) *
            (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
              (d (Fin.last (ksz n + 1 + 1))))) := rfl

theorem measurable_lstate : ∀ n : ℕ, Measurable (lstate 𝒜 K n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_lstate n
    obtain ⟨hR, -⟩ := measurable_lstate_aux 𝒜 K n ih
    have hi2 : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (Fin.init (Fin.init d) : Fin (ksz n + 1) → Vec M) := measurable_init.comp measurable_init
    have hi3 : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (Fin.init (Fin.init (Fin.init d)) : Fin (ksz n) → Vec M) := measurable_init.comp hi2
    have hst : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d))) := ih.comp hi3
    have hW : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        rotF 𝒜 K n (Fin.init (Fin.init d)) * (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1 :=
      (hR.comp hi2).mul (measurable_fst.comp hst)
    have hlast : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        d (Fin.last (ksz n + 1 + 1)) := measurable_pi_apply _
    have ha : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (rotF 𝒜 K n (Fin.init (Fin.init d)) *
          (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
            (d (Fin.last (ksz n + 1 + 1))) :=
      Orth.measurable_app.comp (hW.inv.prodMk hlast)
    have hs : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (Fin.snoc (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).2
          ((rotF 𝒜 K n (Fin.init (Fin.init d)) *
            (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
              (d (Fin.last (ksz n + 1 + 1)))) : Fin (n + 1) → Vec M) :=
      measurable_snoc.comp ((measurable_snd.comp hst).prodMk ha)
    have e : lstate 𝒜 K (n + 1) = fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (rotF 𝒜 K n (Fin.init (Fin.init d)) * (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1,
          (Fin.snoc (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).2
            ((rotF 𝒜 K n (Fin.init (Fin.init d)) *
              (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
                (d (Fin.last (ksz n + 1 + 1)))) : Fin (n + 1) → Vec M)) :=
      funext (lstate_succ' 𝒜 K n)
    rw [e]
    exact hW.prodMk hs

theorem measurable_rotF (n : ℕ) : Measurable (rotF 𝒜 K n) :=
  (measurable_lstate_aux 𝒜 K n (measurable_lstate 𝒜 K n)).1

theorem measurable_xhF (n : ℕ) : Measurable (xhF 𝒜 K n) :=
  (measurable_lstate_aux 𝒜 K n (measurable_lstate 𝒜 K n)).2

theorem rotF_fixes (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) : Fixes (rotF 𝒜 K n d1) d1 :=
  swapR_fixes K d1 _

end lift


theorem SI.law_unit {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω]
    [MeasurableSMul₂ (Orth M) Ω] {P : Measure Ω} [SFinite P] {k : ℕ}
    {D : Ω × Unit → Fin k → Vec M} (h : SI P (Measure.dirac ()) D)
    (R : (Fin k → Vec M) → Orth M) (hR : Measurable R) (hfix : ∀ d, Fixes (R d) d)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (R (D (ω, ())) • ω) ∂P = ∫⁻ ω, f ω ∂P := by
  have key := h.law (fun q => R q.1) (hR.comp measurable_fst) (fun d _ => hfix d)
    (fun p => f p.1) (hf.comp measurable_fst)
  have hm : Measurable fun p : Ω × Unit => f (R (D p) • p.1) :=
    hf.comp ((hR.comp h.meas).smul measurable_fst)
  have e1 : ∫⁻ p, f (R (D p) • p.1) ∂(P.prod (Measure.dirac ())) =
      ∫⁻ ω, f (R (D (ω, ())) • ω) ∂P := by
    rw [lintegral_prod (fun p : Ω × Unit => f (R (D p) • p.1)) hm.aemeasurable]
    simp
  have e2 : ∫⁻ p : Ω × Unit, f p.1 ∂(P.prod (Measure.dirac ())) = ∫⁻ ω, f ω ∂P := by
    rw [lintegral_prod (fun p : Ω × Unit => f p.1) (hf.comp measurable_fst).aemeasurable]
    simp
  rw [← e1, ← e2]
  exact key

section omega

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] [MeasurableSMul₂ (Orth M) Ω]
variable (𝒜 : MVAlg M) (K : ℕ) (I : EqInst M Ω) (r : ℕ)

/-- The virtual data after `n` steps. -/
noncomputable def ldata : (n : ℕ) → Ω → Fin (ksz n) → Vec M
  | 0, _ => fun i => i.elim0
  | n + 1, ω => dnext 𝒜 K n (ldata n ω) (gateVec r n (I.b ω)) (I.A ω)

/-- The virtual data extended by the disclosed vector. -/
noncomputable def ldata1 (n : ℕ) (ω : Ω) : Fin (ksz n + 1) → Vec M :=
  Fin.snoc (ldata 𝒜 K I r n ω) (gateVec r n (I.b ω))

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ldata_succ (n : ℕ) (ω : Ω) :
    ldata 𝒜 K I r (n + 1) ω =
      Fin.snoc (Fin.snoc (ldata1 𝒜 K I r n ω) (xhF 𝒜 K n (ldata1 𝒜 K I r n ω)) :
          Fin (ksz n + 1 + 1) → Vec M)
        (I.A ω (xhF 𝒜 K n (ldata1 𝒜 K I r n ω))) := rfl

theorem lift_SI {P : Measure Ω} [SFinite P] (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) :
    ∀ n, SI P (Measure.dirac ()) (fun p : Ω × Unit => ldata 𝒜 K I r n p.1)
  | 0 => SI.base hP _
  | n + 1 => by
    have h0 := lift_SI hP n
    have h1 : SI P (Measure.dirac ()) (fun p : Ω × Unit => ldata1 𝒜 K I r n p.1) :=
      h0.step (haarR M) (fun p => gateVec r n (I.b p.1))
        ((measurable_gateVec r n).comp (I.measb.comp measurable_fst))
        (fun g ω _ _ => by simp only [I.b_smul, gateVec_app])
    have h2 : SI P (Measure.dirac ()) (fun p : Ω × Unit =>
        (Fin.snoc (ldata1 𝒜 K I r n p.1) (xhF 𝒜 K n (ldata1 𝒜 K I r n p.1)) :
          Fin (ksz n + 1 + 1) → Vec M)) :=
      h1.append_fn (fun q => xhF 𝒜 K n q.1) ((measurable_xhF 𝒜 K n).comp measurable_fst)
    have hv : Measurable fun p : Ω × Unit => I.A p.1 (xhF 𝒜 K n (ldata1 𝒜 K I r n p.1)) :=
      I.measA.comp (measurable_fst.prodMk ((measurable_xhF 𝒜 K n).comp h1.meas))
    have h3 := h2.step (haarR M)
      (fun p => I.A p.1 (xhF 𝒜 K n (ldata1 𝒜 K I r n p.1))) hv (by
        intro g ω ζ hg
        obtain ⟨hg1, hg2⟩ := fixes_snoc.1 hg
        have e : ldata1 𝒜 K I r n (g • ω) = ldata1 𝒜 K I r n ω := h1.inv g ω ζ hg1
        show I.A (g • ω) (xhF 𝒜 K n (ldata1 𝒜 K I r n (g • ω))) = _
        rw [e]
        conv_lhs => rw [← hg2]
        exact I.A_smul g ω _)
    exact h3

theorem measurable_ldata {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) :
    Measurable (ldata 𝒜 K I r n) :=
  (lift_SI 𝒜 K I r hP n).meas.comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => ()))

omit [MeasurableSMul₂ (Orth M) Ω] in
/-- The answers of the real run are measurable in the instance. -/
theorem measurable_run_ans : ∀ n : ℕ, Measurable fun ω : Ω => 𝒜.ans r (I.A ω) (I.b ω) n
  | 0 => measurable_pi_lambda _ fun i => i.elim0
  | n + 1 => by
    have ih := measurable_run_ans n
    have hpt : Measurable fun ω : Ω =>
        𝒜.query n (𝒜.ans r (I.A ω) (I.b ω) n, gateVec r n (I.b ω)) :=
      (𝒜.meas n).comp (ih.prodMk ((measurable_gateVec r n).comp I.measb))
    have hA : Measurable fun ω : Ω =>
        I.A ω (𝒜.query n (𝒜.ans r (I.A ω) (I.b ω) n, gateVec r n (I.b ω))) :=
      I.measA.comp (measurable_id.prodMk hpt)
    have := measurable_snoc.comp (ih.prodMk hA)
    exact this

omit [MeasurableSMul₂ (Orth M) Ω] in
/-- The points of the real run are measurable in the instance. -/
theorem measurable_run_pt (n : ℕ) : Measurable fun ω : Ω => 𝒜.pt r (I.A ω) (I.b ω) n :=
  (𝒜.meas n).comp ((measurable_run_ans 𝒜 I r n).prodMk ((measurable_gateVec r n).comp I.measb))

/-- The accumulated rotation after `n` steps. -/
noncomputable def lW (n : ℕ) (ω : Ω) : Orth M := (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).1

/-- The real instance coupled with the virtual instance `ω`. -/
noncomputable def lLam (n : ℕ) (ω : Ω) : Ω := (lW 𝒜 K I r n ω)⁻¹ • ω

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem lW_succ (n : ℕ) (ω : Ω) :
    lW 𝒜 K I r (n + 1) ω = rotF 𝒜 K n (ldata1 𝒜 K I r n ω) * lW 𝒜 K I r n ω := by
  unfold lW
  rw [show ldata 𝒜 K I r (n + 1) ω =
    dnext 𝒜 K n (ldata 𝒜 K I r n ω) (gateVec r n (I.b ω)) (I.A ω) from rfl, lstate_dnext, lstep_def]
  simp only [rotF, ldata1, Fin.init_snoc]

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem lans_succ (n : ℕ) (ω : Ω) :
    (lstate 𝒜 K (n + 1) (ldata 𝒜 K I r (n + 1) ω)).2 =
      Fin.snoc (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).2
        ((lW 𝒜 K I r (n + 1) ω)⁻¹.app (I.A ω (xhF 𝒜 K n (ldata1 𝒜 K I r n ω)))) := by
  rw [lW_succ]
  unfold lW
  rw [show ldata 𝒜 K I r (n + 1) ω =
    dnext 𝒜 K n (ldata 𝒜 K I r n ω) (gateVec r n (I.b ω)) (I.A ω) from rfl, lstate_dnext, lstep_def]
  simp only [rotF, ldata1, Fin.init_snoc]

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem xhF_ldata1 (n : ℕ) (ω : Ω) :
    xhF 𝒜 K n (ldata1 𝒜 K I r n ω) =
      (lW 𝒜 K I r (n + 1) ω).app
        (lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω))) := by
  rw [lW_succ, Orth.app_mul]
  simp only [xhF, lvirt, rotF, lW, ldata1, Fin.init_snoc, Fin.snoc_last]

theorem measurable_lW {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) :
    Measurable (lW 𝒜 K I r n) :=
  measurable_fst.comp ((measurable_lstate 𝒜 K n).comp (measurable_ldata 𝒜 K I r hP n))

theorem measurable_lLam {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) :
    Measurable (lLam 𝒜 K I r n) :=
  (measurable_lW 𝒜 K I r hP n).inv.smul measurable_id

theorem lLam_succ {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) (ω : Ω) :
    ldata 𝒜 K I r n ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω) = ldata 𝒜 K I r n ω ∧
      lLam 𝒜 K I r (n + 1) ω = lLam 𝒜 K I r n ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω) := by
  have hfix : Fixes (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ (ldata1 𝒜 K I r n ω) :=
    (rotF_fixes 𝒜 K n _).inv
  have hfix0 : Fixes (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ (ldata 𝒜 K I r n ω) :=
    (fixes_snoc.1 hfix).1
  have e : ldata 𝒜 K I r n ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω) = ldata 𝒜 K I r n ω :=
    (lift_SI 𝒜 K I r hP n).inv _ ω () hfix0
  refine ⟨e, ?_⟩
  unfold lLam
  rw [lW_succ, mul_inv_rev, mul_smul]
  congr 2
  unfold lW
  rw [e]

theorem lift_law {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) :
    ∀ (n : ℕ) (f : Ω → ℝ≥0∞), Measurable f →
      ∫⁻ ω, f (lLam 𝒜 K I r n ω) ∂P = ∫⁻ ω, f ω ∂P
  | 0, f, _ => by
    have : ∀ ω, lLam 𝒜 K I r 0 ω = ω := by
      intro ω
      show ((1 : Orth M))⁻¹ • ω = ω
      rw [inv_one, one_smul]
    simp only [this]
  | n + 1, f, hf => by
    have ih := lift_law hP n f hf
    have hfl : Measurable fun ω => f (lLam 𝒜 K I r n ω) :=
      hf.comp (measurable_lLam 𝒜 K I r hP n)
    have h0 := lift_SI 𝒜 K I r hP n
    have h1 : SI P (Measure.dirac ()) (fun p : Ω × Unit => ldata1 𝒜 K I r n p.1) :=
      h0.step (haarR M) (fun p => gateVec r n (I.b p.1))
        ((measurable_gateVec r n).comp (I.measb.comp measurable_fst))
        (fun g ω _ _ => by simp only [I.b_smul, gateVec_app])
    have key := h1.law_unit (fun d1 => (rotF 𝒜 K n d1)⁻¹) (measurable_rotF 𝒜 K n).inv
      (fun d1 => (rotF_fixes 𝒜 K n d1).inv) (fun ω => f (lLam 𝒜 K I r n ω)) hfl
    rw [← ih, ← key]
    refine lintegral_congr fun ω => ?_
    rw [(lLam_succ 𝒜 K I r hP n ω).2]

theorem lift_ans {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) :
    ∀ (n : ℕ) (ω : Ω),
      𝒜.ans r (I.A (lLam 𝒜 K I r n ω)) (I.b (lLam 𝒜 K I r n ω)) n =
        (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).2 ∧
      𝒜.pt r (I.A (lLam 𝒜 K I r (n + 1) ω)) (I.b (lLam 𝒜 K I r (n + 1) ω)) n =
        lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω)) := by
  have step : ∀ (n : ℕ), (∀ ω, 𝒜.ans r (I.A (lLam 𝒜 K I r n ω)) (I.b (lLam 𝒜 K I r n ω)) n =
        (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).2) →
      ∀ ω, 𝒜.pt r (I.A (lLam 𝒜 K I r (n + 1) ω)) (I.b (lLam 𝒜 K I r (n + 1) ω)) n =
        lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω)) := by
    intro n ih ω
    obtain ⟨e, eΛ⟩ := lLam_succ 𝒜 K I r hP n ω
    have h1 := ih ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω)
    rw [← eΛ, e] at h1
    have hb : gateVec r n (I.b (lLam 𝒜 K I r (n + 1) ω)) =
        (lW 𝒜 K I r n ω)⁻¹.app (gateVec r n (I.b ω)) := by
      have hfix : Fixes (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ (ldata1 𝒜 K I r n ω) :=
        (rotF_fixes 𝒜 K n _).inv
      have hlast : (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹.app (gateVec r n (I.b ω)) =
          gateVec r n (I.b ω) := (fixes_snoc.1 hfix).2
      unfold lLam
      rw [I.b_smul, gateVec_app, lW_succ, mul_inv_rev, Orth.app_mul, hlast]
    unfold MVAlg.pt
    rw [h1, hb]
    rfl
  intro n
  induction n with
  | zero =>
    intro ω
    refine ⟨?_, step 0 (fun ω => ?_) ω⟩
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  | succ n ih =>
    have ihs : ∀ ω, 𝒜.ans r (I.A (lLam 𝒜 K I r (n + 1) ω)) (I.b (lLam 𝒜 K I r (n + 1) ω)) (n + 1) =
        (lstate 𝒜 K (n + 1) (ldata 𝒜 K I r (n + 1) ω)).2 := by
      intro ω
      obtain ⟨e, eΛ⟩ := lLam_succ 𝒜 K I r hP n ω
      have h1 := (ih ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω)).1
      rw [← eΛ, e] at h1
      have h2 := (ih ω).2
      rw [MVAlg.ans_succ, h1, h2, lans_succ]
      congr 1
      -- the matrix-vector answer
      have hx := xhF_ldata1 𝒜 K I r n ω
      rw [hx]
      unfold lLam
      have := I.A_smul (lW 𝒜 K I r (n + 1) ω)⁻¹ ω
        ((lW 𝒜 K I r (n + 1) ω).app
          (lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω))))
      rw [Orth.inv_app_app] at this
      exact this
    intro ω
    exact ⟨ihs ω, step (n + 1) ihs ω⟩

end omega


section span

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] [MeasurableSMul₂ (Orth M) Ω]
variable (𝒜 : MVAlg M) (K : ℕ) (I : EqInst M Ω) (r : ℕ)

/-- The space that contains the virtual data after `n` steps: the Krylov space of the first `K`
coordinate vectors plus the powers `A^a b` with `a + r ≤ n`. -/
def Ksp (n : ℕ) (ω : Ω) : Submodule ℝ (Vec M) :=
  Submodule.span ℝ ({x | ∃ a j : ℕ, j < K ∧ x = ((I.A ω) ^ a) (ecoord j)} ∪
    {x | ∃ a : ℕ, a + r ≤ n ∧ x = ((I.A ω) ^ a) (I.b ω)})

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem Ksp_mono {n n' : ℕ} (h : n ≤ n') (ω : Ω) : Ksp K I r n ω ≤ Ksp K I r n' ω := by
  apply Submodule.span_mono
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨a, le_trans ha h, rfl⟩

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ecoord_mem_Ksp (n : ℕ) (ω : Ω) {j : ℕ} (hj : j < K) :
    (ecoord j : Vec M) ∈ Ksp K I r n ω :=
  Submodule.subset_span (Or.inl ⟨0, j, hj, by simp⟩)

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem gateVec_mem_Ksp (n : ℕ) (ω : Ω) : gateVec r n (I.b ω) ∈ Ksp K I r n ω := by
  unfold gateVec
  split_ifs with h
  · exact Submodule.subset_span (Or.inr ⟨0, by simpa using h, by simp⟩)
  · exact Submodule.zero_mem _

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem A_mem_Ksp (n : ℕ) (ω : Ω) {x : Vec M} (hx : x ∈ Ksp K I r n ω) :
    I.A ω x ∈ Ksp K I r (n + 1) ω := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, j, hj, rfl⟩ | ⟨a, ha, rfl⟩
    · refine Submodule.subset_span (Or.inl ⟨a + 1, j, hj, ?_⟩)
      rw [pow_succ']; rfl
    · refine Submodule.subset_span (Or.inr ⟨a + 1, by omega, ?_⟩)
      rw [pow_succ']; rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem spanWith_le_Ksp (n : ℕ) (ω : Ω) {k : ℕ} (d : Fin k → Vec M)
    (hd : ∀ j, d j ∈ Ksp K I r n ω) : spanWith K d ≤ Ksp K I r n ω := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; exact hd j
  · rintro _ ⟨j, rfl⟩; exact ecoord_mem_Ksp K I r n ω j.2

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ldata1_mem (n : ℕ) (ω : Ω)
    (ih : ∀ j, ldata 𝒜 K I r n ω j ∈ Ksp K I r n ω) (j : Fin (ksz n + 1)) :
    ldata1 𝒜 K I r n ω j ∈ Ksp K I r n ω := by
  unfold ldata1
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [Fin.snoc_last]; exact gateVec_mem_Ksp K I r n ω
  · rw [Fin.snoc_castSucc]; exact ih j'

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem xhF_mem_of (hK : K ≤ M) (n : ℕ) (hn : ksz n + 1 < K) (ω : Ω)
    (ih : ∀ j, ldata 𝒜 K I r n ω j ∈ Ksp K I r n ω) :
    xhF 𝒜 K n (ldata1 𝒜 K I r n ω) ∈ Ksp K I r n ω := by
  have h1 : xhF 𝒜 K n (ldata1 𝒜 K I r n ω) ∈ spanWith K (ldata1 𝒜 K I r n ω) :=
    swapR_app_mem hn hK _ _
  exact spanWith_le_Ksp K I r n ω _ (ldata1_mem 𝒜 K I r n ω ih) h1

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ldata_mem (hK : K ≤ M) : ∀ (n : ℕ), ksz n ≤ K → ∀ (ω : Ω) (j : Fin (ksz n)),
    ldata 𝒜 K I r n ω j ∈ Ksp K I r n ω
  | 0, _, _, j => j.elim0
  | n + 1, hn, ω, j => by
    have hn' : ksz n + 1 + 1 + 1 ≤ K := hn
    have ih := ldata_mem hK n (by omega) ω
    have hx := xhF_mem_of 𝒜 K I r hK n (by omega) ω ih
    have hmono := Ksp_mono K I r (Nat.le_succ n) ω
    rw [ldata_succ]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]; exact A_mem_Ksp K I r n ω hx
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun j'' => ?_) j'
      · rw [Fin.snoc_last]; exact hmono hx
      · rw [Fin.snoc_castSucc]; exact hmono (ldata1_mem 𝒜 K I r n ω ih j'')

/-- **The lifting theorem.** The real run on the rotated instance `Λ ω` is the image under
`(W ω)⁻¹` of a virtual run whose `n`-th point lies in the Krylov-type space `Ksp`. -/
theorem lift_main {P : Measure Ω} [SFinite P] (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P)
    (hK : K ≤ M) (n : ℕ) (hn : ksz n + 1 < K) :
    ∃ (Λ : Ω → Ω) (W : Ω → Orth M) (yh : Ω → Vec M), Measurable Λ ∧
      (∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ ω, f (Λ ω) ∂P = ∫⁻ ω, f ω ∂P) ∧
      (∀ ω, Λ ω = (W ω)⁻¹ • ω) ∧
      (∀ ω, 𝒜.pt r (I.A (Λ ω)) (I.b (Λ ω)) n = (W ω)⁻¹.app (yh ω)) ∧
      (∀ ω, yh ω ∈ Ksp K I r n ω) := by
  refine ⟨lLam 𝒜 K I r (n + 1), lW 𝒜 K I r (n + 1), fun ω => xhF 𝒜 K n (ldata1 𝒜 K I r n ω),
    measurable_lLam 𝒜 K I r hP (n + 1), lift_law 𝒜 K I r hP (n + 1), fun ω => rfl, fun ω => ?_,
    fun ω => ?_⟩
  · show 𝒜.pt r _ _ n = (lW 𝒜 K I r (n + 1) ω)⁻¹.app (xhF 𝒜 K n (ldata1 𝒜 K I r n ω))
    rw [(lift_ans 𝒜 K I r hP n ω).2, xhF_ldata1, Orth.inv_app_app]
  · exact xhF_mem_of 𝒜 K I r hK n hn ω (ldata_mem 𝒜 K I r hK n (by omega) ω)

end span

end HOTrap.DIC

/-!
# The hard spectrum: an elementary lower bound for polynomial approximation of `1/λ`

Shared with the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

/-- The spectral nodes `1, 4, 16 (i+1)^2` (`i < t`). -/
noncomputable def node (t : ℕ) : Fin 2 ⊕ Fin t → ℝ
  | Sum.inl a => if a = 0 then 1 else 4
  | Sum.inr i => 16 * ((i : ℝ) + 1) ^ 2

theorem one_le_node (t : ℕ) (x : Fin 2 ⊕ Fin t) : 1 ≤ node t x := by
  rcases x with a | i
  · simp only [node]; split_ifs <;> norm_num
  · have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    simp only [node]; nlinarith

theorem node_le (t : ℕ) (x : Fin 2 ⊕ Fin t) : node t x ≤ max 4 (16 * (t : ℝ) ^ 2) := by
  rcases x with a | i
  · refine le_max_of_le_left ?_
    simp only [node]; split_ifs <;> norm_num
  · refine le_max_of_le_right ?_
    have h1 : ((i:ℕ):ℝ) + 1 ≤ t := by exact_mod_cast i.2
    have h0 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    simp only [node]; nlinarith

theorem node_injective (t : ℕ) : Function.Injective (node t) := by
  have hl : ∀ a : Fin 2, node t (Sum.inl a) ≤ 4 := fun a => by
    simp only [node]; split_ifs <;> norm_num
  have hr : ∀ i : Fin t, 16 ≤ node t (Sum.inr i) := fun i => by
    have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    simp only [node]; nlinarith
  rintro (a | i) (b | j) h
  · have hab : a = b := by
      fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [node] at h)
    rw [hab]
  · linarith [hl a, hr j]
  · linarith [hl b, hr i]
  · simp only [node] at h
    have hi : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    have hj : (0:ℝ) ≤ (j:ℕ) := Nat.cast_nonneg _
    have h2 : (((i:ℕ):ℝ) - (j:ℕ)) * ((i:ℕ) + (j:ℕ) + 2) = 0 := by linear_combination h / 16
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 : ((i:ℕ):ℝ) = (j:ℕ) := by linarith
      exact congrArg _ (Fin.ext (by exact_mod_cast h4))
    · linarith

/-! ### Auxiliary lemmas for `spectrum_lower_bound`

Write `ℓ_x` for the Lagrange basis polynomials of the `t + 2` nodes and `L x = ℓ_x(0)`.
A polynomial `p` of degree `≤ t + 1` satisfies `p(0) = ∑ x, p(λ_x) L x` (`spec_eval_zero`);
applied to `p = 1 - X q` and combined with Cauchy–Schwarz this reduces the lower bound to
`∑ x, (λ_x L x)^2 / w x ≤ 400` (`spec_S_le`), which follows from the explicit bounds
`|λ_x L x| ≤ 8/3` at the two small nodes (`spec_M_inl`) and `|λ_x L x| ≤ 1/(i+1)^2` at the node
`16 (i+1)^2` (`spec_M_inr`). -/

section spec

open Finset

/-- The value at `0` of the Lagrange basis polynomial of the node `x`. -/
noncomputable def spec_L (t : ℕ) (x : Fin 2 ⊕ Fin t) : ℝ :=
  ∏ y, if y = x then 1 else node t y / (node t y - node t x)

/-- Lagrange interpolation on the nodes, evaluated at `0`. -/
theorem spec_eval_zero (t : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ t + 1) :
    p.eval 0 = ∑ x, p.eval (node t x) * spec_L t x := by
  have hinj : Set.InjOn (node t) (univ : Finset (Fin 2 ⊕ Fin t)) := (node_injective t).injOn
  have hdeg : p.degree < (univ : Finset (Fin 2 ⊕ Fin t)).card := by
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : p.natDegree < 2 + t))
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, spec_L,
    ← prod_erase univ (a := x) (by simp)]
  congr 1
  refine prod_congr rfl fun y hy => ?_
  have hyx : y ≠ x := (mem_erase.1 hy).1
  have hne : node t y - node t x ≠ 0 := sub_ne_zero.2 fun h => hyx (node_injective t h)
  have hne' : node t x - node t y ≠ 0 := sub_ne_zero.2 fun h => hyx (node_injective t h).symm
  rw [if_neg hyx, Lagrange.basisDivisor]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  field_simp
  ring

/-- `∑_{j<t} 1/(j+1)^2 ≤ 2`, by telescoping. -/
theorem spec_sum_inv_sq (t : ℕ) :
    ∑ j ∈ range t, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / (2 * (t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 / ((n:ℝ) + 1) ^ 2 ≤ 2 / (2 * (n:ℝ) + 1) - 2 / (2 * ((n:ℝ) + 1) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- A telescoping bound for the Wallis-type products attached to the two small nodes. -/
theorem spec_prod_small (a : ℝ) (ha : a ≤ 4) (t : ℕ) :
    0 ≤ ∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - a) ∧
      ∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - a) ≤
        (4 * (t : ℝ) + 1) / (2 * (t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    push_cast
    obtain ⟨h0, h1⟩ := ih
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hden : 0 < 16 * ((n:ℝ) + 1) ^ 2 - a := by nlinarith
    have hf : 0 ≤ 16 * ((n:ℝ) + 1) ^ 2 / (16 * ((n:ℝ) + 1) ^ 2 - a) :=
      div_nonneg (by positivity) hden.le
    refine ⟨mul_nonneg h0 hf, (mul_le_mul_of_nonneg_right h1 hf).trans ?_⟩
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * ((n:ℝ) + 1) + 1)
      (by positivity : (0:ℝ) ≤ 2 * (n:ℝ) + 1)) (sub_nonneg.2 ha)]

/-- `((m+d)!)^2 ≤ d! (2m+d)!`. -/
theorem spec_fact_le (d m : ℕ) :
    (m + d).factorial ^ 2 ≤ d.factorial * (2 * m + d).factorial := by
  induction m with
  | zero => simp [sq]
  | succ m ih =>
    rw [show m + 1 + d = (m + d) + 1 by omega, show 2 * (m + 1) + d = (2 * m + d + 1) + 1 by omega]
    simp only [Nat.factorial_succ]
    calc ((m + d + 1) * (m + d).factorial) ^ 2
        = (m + d + 1) ^ 2 * (m + d).factorial ^ 2 := by ring
      _ ≤ ((2 * m + d + 1 + 1) * (2 * m + d + 1)) * (d.factorial * (2 * m + d).factorial) :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

/-- The part of the Lagrange weight of the node `16 (i+1)^2` coming from the nodes
`16 (j+1)^2`, `j < t`, `j ≠ i`. -/
noncomputable def spec_G (i t : ℕ) : ℝ :=
  ∏ j ∈ range t, if j = i then 1
    else 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - 16 * ((i : ℝ) + 1) ^ 2)

/-- Closed form of `spec_G i t` for `t ≤ i` (here `i = t + d`). -/
theorem spec_G_lt (t d : ℕ) :
    spec_G (t + d) t * ((2 * t + d + 1).factorial : ℝ) =
      (-1) ^ t * (t.factorial : ℝ) ^ 2 * d.factorial * ((t : ℝ) + d + 1) := by
  induction t generalizing d with
  | zero =>
    simp [spec_G, Nat.factorial_succ]
    ring
  | succ t ih =>
    have ih' := ih (d + 1)
    rw [show t + 1 + d = t + (d + 1) by omega, spec_G, prod_range_succ, ← spec_G,
      if_neg (by omega), show 2 * (t + 1) + d + 1 = (2 * t + (d + 1) + 1) + 1 by omega,
      Nat.factorial_succ (2 * t + (d + 1) + 1), Nat.factorial_succ t]
    rw [Nat.factorial_succ d] at ih'
    push_cast at ih' ⊢
    have hden : (16 * ((t:ℝ) + 1) ^ 2 - 16 * ((t:ℝ) + ((d:ℝ) + 1) + 1) ^ 2) =
        -(16 * ((d:ℝ) + 1) * (2 * (t:ℝ) + ((d:ℝ) + 1) + 1 + 1)) := by ring
    have h1 : ((d:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (t:ℝ) + ((d:ℝ) + 1) + 1 + 1) ≠ 0 := by positivity
    rw [hden]
    field_simp
    linear_combination (-1 : ℝ) * ih'

/-- Closed form of `spec_G i t` for `i < t` (here `t = i + 1 + d`):
`spec_G i t = (-1)^i · 2 (t!)^2 / ((t-i-1)! (t+i+1)!)`. -/
theorem spec_G_gt (i d : ℕ) :
    spec_G i (i + 1 + d) * ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ)) =
      (-1) ^ i * 2 * ((i + 1 + d).factorial : ℝ) ^ 2 := by
  induction d with
  | zero =>
    have h := spec_G_lt i 0
    rw [Nat.add_zero] at h ⊢
    rw [spec_G, prod_range_succ, ← spec_G, if_pos rfl,
      show 2 * i + 2 + 0 = (2 * i + 0 + 1) + 1 by omega, Nat.factorial_succ (2 * i + 0 + 1),
      Nat.factorial_succ i]
    push_cast at h ⊢
    simp only [Nat.factorial_zero, Nat.cast_one] at h ⊢
    linear_combination (2 * (i:ℝ) + 2) * h
  | succ d ih =>
    rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega, spec_G, prod_range_succ, ← spec_G,
      if_neg (by omega), show 2 * i + 2 + (d + 1) = (2 * i + 2 + d) + 1 by omega,
      Nat.factorial_succ (2 * i + 2 + d), Nat.factorial_succ d, Nat.factorial_succ (i + 1 + d)]
    push_cast at ih ⊢
    have hden : (16 * ((i:ℝ) + 1 + d + 1) ^ 2 - 16 * ((i:ℝ) + 1) ^ 2) =
        16 * ((d:ℝ) + 1) * (2 * (i:ℝ) + 2 + d + 1) := by ring
    have h1 : ((d:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (i:ℝ) + 2 + d + 1) ≠ 0 := by positivity
    rw [hden]
    field_simp
    linear_combination ih

/-- `|spec_G i t| ≤ 2` for `i < t`. -/
theorem spec_G_sq_le {i t : ℕ} (hit : i < t) : spec_G i t ^ 2 ≤ 4 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - (i + 1), by omega⟩
  have h := spec_G_gt i d
  have hf : (((i + 1 + d).factorial : ℕ) : ℝ) ^ 2 ≤
      (d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ) := by
    exact_mod_cast spec_fact_le d (i + 1)
  have hE : (0:ℝ) ≤ (((i + 1 + d).factorial : ℕ) : ℝ) ^ 2 := by positivity
  have h3 : (spec_G i (i + 1 + d) * ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ))) ^ 2 =
      4 * ((((i + 1 + d).factorial : ℕ) : ℝ) ^ 2) ^ 2 := by
    rw [h, mul_pow, mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow]; ring
  have h4 : spec_G i (i + 1 + d) ^ 2 *
      ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ)) ^ 2 ≤
      4 * ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ)) ^ 2 := by
    rw [← mul_pow, h3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hf 2) (by norm_num)
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- `|λ_x L x| ≤ 8/3` at the two small nodes. -/
theorem spec_M_inl (t : ℕ) (a : Fin 2) :
    (node t (Sum.inl a) * spec_L t (Sum.inl a)) ^ 2 ≤ 64 / 9 := by
  obtain ⟨h0, h1⟩ := spec_prod_small (node t (Sum.inl a))
    (by simp only [node]; split_ifs <;> norm_num) t
  have h2 : (4 * (t:ℝ) + 1) / (2 * (t:ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hL : spec_L t (Sum.inl a) = (∏ b : Fin 2, if b = a then 1
      else node t (Sum.inl b) / (node t (Sum.inl b) - node t (Sum.inl a))) *
      ∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - node t (Sum.inl a)) := by
    rw [spec_L, Fintype.prod_sum_type, ← Fin.prod_univ_eq_prod_range]
    simp [node]
  rw [hL]
  generalize (∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 /
    (16 * ((j : ℝ) + 1) ^ 2 - node t (Sum.inl a))) = P at h0 h1 ⊢
  have hP : P ^ 2 ≤ 4 := by nlinarith
  fin_cases a
  · simp [node, Fin.prod_univ_two]
    nlinarith
  · simp [node, Fin.prod_univ_two]
    nlinarith

/-- `|λ_x L x| ≤ 1/(i+1)^2` at the node `16 (i+1)^2`. -/
theorem spec_M_inr (t : ℕ) (i : Fin t) :
    (node t (Sum.inr i) * spec_L t (Sum.inr i)) ^ 2 ≤ 1 / (((i : ℝ) + 1) ^ 2) ^ 2 := by
  have hL : spec_L t (Sum.inr i) = (∏ b : Fin 2,
      node t (Sum.inl b) / (node t (Sum.inl b) - node t (Sum.inr i))) * spec_G i t := by
    rw [spec_L, Fintype.prod_sum_type, spec_G, ← Fin.prod_univ_eq_prod_range]
    refine congrArg₂ _ (by simp) (prod_congr rfl fun j _ => ?_)
    by_cases h : j = i
    · simp [h]
    · have : (j:ℕ) ≠ i := fun h' => h (Fin.ext h')
      simp [h, this, node]
  have hG := spec_G_sq_le i.2
  have hu : (1:ℝ) ≤ ((i:ℝ) + 1) ^ 2 := by
    have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    nlinarith
  have e0 : node t (Sum.inl 0) = 1 := by simp [node]
  have e1 : node t (Sum.inl 1) = 4 := by simp [node]
  have e2 : node t (Sum.inr i) = 16 * ((i:ℝ) + 1) ^ 2 := rfl
  rw [hL, Fin.prod_univ_two, e0, e1, e2]
  generalize ((i:ℝ) + 1) ^ 2 = u at hu ⊢
  generalize spec_G i t = G at hG ⊢
  have h1 : 0 < 16 * u - 1 := by linarith
  have h4 : 0 < 16 * u - 4 := by linarith
  have e : 16 * u * (1 / (1 - 16 * u) * (4 / (4 - 16 * u)) * G) =
      64 * u / ((16 * u - 1) * (16 * u - 4)) * G := by
    have : (1 - 16 * u) ≠ 0 := by linarith
    have : (4 - 16 * u) ≠ 0 := by linarith
    field_simp
    ring
  have hc0 : 0 ≤ 64 * u / ((16 * u - 1) * (16 * u - 4)) :=
    div_nonneg (by linarith) (mul_pos h1 h4).le
  have hc : 64 * u / ((16 * u - 1) * (16 * u - 4)) ≤ 1 / (2 * u) := by
    rw [div_le_div_iff₀ (mul_pos h1 h4) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u) (sub_nonneg.2 hu)]
  rw [e, mul_pow]
  calc _ ≤ (1 / (2 * u)) ^ 2 * 4 :=
        mul_le_mul (pow_le_pow_left₀ hc0 hc 2) hG (sq_nonneg _) (by positivity)
    _ = 1 / u ^ 2 := by field_simp; ring

/-- The dual quantity in the Cauchy–Schwarz step is bounded. -/
theorem spec_S_le (t : ℕ) (w : Fin 2 ⊕ Fin t → ℝ)
    (hw0 : ∀ a : Fin 2, 1 / 16 ≤ w (Sum.inl a))
    (hw1 : ∀ i : Fin t, 1 / (32 * ((i : ℝ) + 1) ^ 2) ≤ w (Sum.inr i)) :
    ∑ x, (node t x * spec_L t x) ^ 2 / w x ≤ 400 := by
  have hA : ∀ a : Fin 2, (node t (Sum.inl a) * spec_L t (Sum.inl a)) ^ 2 / w (Sum.inl a) ≤
      1024 / 9 := fun a => by
    have hw : (0:ℝ) < w (Sum.inl a) := lt_of_lt_of_le (by norm_num) (hw0 a)
    rw [div_le_iff₀ hw]
    nlinarith [spec_M_inl t a, hw0 a]
  have hB : ∑ i : Fin t, (node t (Sum.inr i) * spec_L t (Sum.inr i)) ^ 2 / w (Sum.inr i) ≤
      ∑ i : Fin t, 32 * (1 / ((i : ℝ) + 1) ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    have hk : (0:ℝ) < ((i:ℝ) + 1) ^ 2 := by positivity
    have hw : (0:ℝ) < w (Sum.inr i) := lt_of_lt_of_le (by positivity) (hw1 i)
    rw [div_le_iff₀ hw]
    calc _ ≤ 1 / (((i : ℝ) + 1) ^ 2) ^ 2 := spec_M_inr t i
      _ = 32 * (1 / ((i : ℝ) + 1) ^ 2) * (1 / (32 * ((i : ℝ) + 1) ^ 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw1 i) (by positivity)
  have hC : ∑ i : Fin t, 32 * (1 / ((i : ℝ) + 1) ^ 2) ≤ 64 := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => 1 / ((j : ℝ) + 1) ^ 2) t]
    have h1 := spec_sum_inv_sq t
    have h2 : (0:ℝ) ≤ 2 / (2 * (t:ℝ) + 1) := by positivity
    linarith
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  linarith [hA 0, hA 1]

end spec

/-- No polynomial of degree at most `t` approximates `1/λ` on the nodes in the weighted
`ℓ²` sense, when the weights are at least `1/16` on the two small nodes and at least
`1/(32 (i+1)^2)` on the node `16 (i+1)^2`. -/
theorem spectrum_lower_bound (t : ℕ) (w : Fin 2 ⊕ Fin t → ℝ)
    (hw0 : ∀ a : Fin 2, 1 / 16 ≤ w (Sum.inl a))
    (hw1 : ∀ i : Fin t, 1 / (32 * ((i : ℝ) + 1) ^ 2) ≤ w (Sum.inr i))
    (c : ℕ → ℝ) :
    1 / 400 ≤ ∑ x, w x *
      (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) ^ 2 := by
  -- the residual polynomial `p = 1 - X q` has degree `≤ t + 1` and `p(0) = 1`
  set p : Polynomial ℝ :=
    1 - Polynomial.X * ∑ a ∈ Finset.range (t + 1), Polynomial.C (c a) * Polynomial.X ^ a with hp
  have hdeg : p.natDegree ≤ t + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X, add_comm]
    exact Nat.succ_le_succ (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
      (Polynomial.natDegree_C_mul_X_pow_le (c a) a).trans
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)))
  have hev : ∀ y : ℝ, p.eval y = 1 - y * ∑ a ∈ Finset.range (t + 1), c a * y ^ a := fun y => by
    simp [hp, Polynomial.eval_finsetSum]
  have h1 := spec_eval_zero t p hdeg
  simp only [hev, zero_mul, sub_zero] at h1
  have hw : ∀ x, 0 < w x := by
    rintro (a | i)
    · exact lt_of_lt_of_le (by norm_num) (hw0 a)
    · exact lt_of_lt_of_le (by positivity) (hw1 i)
  have h2 : (1:ℝ) = ∑ x, (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) *
      (-(node t x * spec_L t x)) := by
    refine h1.trans (Finset.sum_congr rfl fun x _ => ?_)
    have : node t x ≠ 0 := (lt_of_lt_of_le one_pos (one_le_node t x)).ne'
    field_simp
    ring
  -- Cauchy–Schwarz
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) *
      (-(node t x * spec_L t x)))
    (f := fun x => w x * (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) ^ 2)
    (g := fun x => (node t x * spec_L t x) ^ 2 / w x)
    (fun x _ => mul_nonneg (hw x).le (sq_nonneg _))
    (fun x _ => div_nonneg (sq_nonneg _) (hw x).le)
    (fun x _ => le_of_eq (by have := (hw x).ne'; field_simp))
  rw [← h2] at hCS
  have hS := spec_S_le t w hw0 hw1
  have hA : 0 ≤ ∑ x, w x *
      (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (sq_nonneg _)
  nlinarith [mul_nonneg hA (sub_nonneg.2 hS)]

end HOTrap.DIC

/-!
# Chi-square tail bounds for the standard Gaussian measure

Shared with the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory

/-- One-dimensional Gaussian integral: `E[exp (t X²)] = (1 - 2t)^(-1/2)` for `t < 1/2`. -/
lemma gauss_integral_exp_mul_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)
      = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  have h1 : (1 / 2 - t) ≠ 0 := by linarith
  have h2 : (1 - 2 * t) ≠ 0 := by linarith
  field_simp

/-- Chernoff bound for the sum of squares of a set `S` of coordinates (in an orthonormal basis) of a
standard Gaussian vector: for `t < 1/2`,
`P (a ≤ t * ∑ i ∈ S, ⟪b i, x⟫²) ≤ exp (-a) * (1 - 2t)^(-|S|/2)`. -/
lemma gauss_chernoff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (S : Finset ι) {t : ℝ} (ht : t < 1 / 2) (a : ℝ) :
    (stdGaussian E).real {x | a ≤ t * ∑ i ∈ S, (inner ℝ (b i) x) ^ 2}
      ≤ Real.exp (-a) * (√(1 - 2 * t))⁻¹ ^ S.card := by
  classical
  have hpos : 0 < √(1 - 2 * t) := Real.sqrt_pos.2 (by linarith)
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1 with hμ
  -- the exponential moment, written as a product over all coordinates
  set F : (ι → ℝ) → ℝ := fun c ↦ ∏ i, (if i ∈ S then Real.exp (t * c i ^ 2) else 1) with hF
  have hFint : ∫ c, F c ∂μ = (√(1 - 2 * t))⁻¹ ^ S.card := by
    rw [hF, hμ,
      integral_fintype_prod_eq_prod (fun i x ↦ if i ∈ S then Real.exp (t * x ^ 2) else 1)]
    have : ∀ i, ∫ x, (if i ∈ S then Real.exp (t * x ^ 2) else 1) ∂(gaussianReal 0 1)
        = if i ∈ S then (√(1 - 2 * t))⁻¹ else 1 := by
      intro i
      split_ifs
      · exact gauss_integral_exp_mul_sq ht
      · simp
    simp_rw [this]
    simp [Finset.prod_ite_mem]
  have hFS : ∀ c, F c = Real.exp (t * ∑ i ∈ S, c i ^ 2) := by
    intro c
    rw [Finset.mul_sum, Real.exp_sum, hF]
    simp [Finset.prod_ite_mem]
  -- transfer the event to the product measure through the basis `b`
  have hmeas : Measurable (fun c : ι → ℝ ↦ ∑ i, c i • b i) := by fun_prop
  have hset : MeasurableSet {x : E | a ≤ t * ∑ i ∈ S, (inner ℝ (b i) x) ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre : (fun c : ι → ℝ ↦ ∑ i, c i • b i) ⁻¹'
      {x : E | a ≤ t * ∑ i ∈ S, (inner ℝ (b i) x) ^ 2} = {c | Real.exp a ≤ F c} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hFS, Real.exp_le_exp,
      b.orthonormal.inner_right_fintype]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, map_measureReal_apply hmeas hset, hpre]
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := F)
    (ae_of_all _ fun c ↦ by rw [hFS]; positivity)
    (.of_integral_ne_zero (by rw [hFint]; exact (pow_pos (inv_pos.2 hpos) _).ne')) (Real.exp a)
  rw [hFint] at hmarkov
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos a)]
  exact hmarkov

/-- Lower tail of the squared norm of the projection of a standard Gaussian vector onto the span of
an orthonormal family of `k` vectors. -/
theorem stdGaussian_orthonormal_lower_tail {M k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin M))
    (hu : Orthonormal ℝ u) :
    stdGaussian (EuclideanSpace ℝ (Fin M)) {x | ∑ l, (inner ℝ (u l) x) ^ 2 ≤ (k : ℝ) / 2}
      ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) / 16)) := by
  have hkM : k ≤ M := by simpa using hu.linearIndependent.fintype_card_le_finrank
  -- extend `u` to an orthonormal basis indexed by `Fin M`
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)),
      ∀ l : Fin k, b (Fin.castLE hkM l) = u l := by
    let v : Fin M → EuclideanSpace ℝ (Fin M) := fun i ↦ if h : (i : ℕ) < k then u ⟨i, h⟩ else 0
    have hv : Orthonormal ℝ (({i : Fin M | (i : ℕ) < k}).domRestrict v) := by
      have : ({i : Fin M | (i : ℕ) < k}).domRestrict v
          = u ∘ fun i : {i : Fin M | (i : ℕ) < k} ↦ ⟨(i : ℕ), i.2⟩ := by
        funext i
        exact dif_pos i.2
      rw [this]
      exact hu.comp _ fun i j hij ↦ by
        simpa [Subtype.ext_iff, Fin.ext_iff] using hij
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = Fintype.card (Fin M))
    refine ⟨b, fun l ↦ ?_⟩
    rw [hb _ (by simp : (Fin.castLE hkM l) ∈ {i : Fin M | (i : ℕ) < k})]
    simp [v]
  -- Chernoff bound with `t = -1/2` on the first `k` coordinates
  have h := gauss_chernoff b (Finset.univ.map (Fin.castLEEmb hkM)) (t := -1 / 2) (by norm_num)
    (-(k : ℝ) / 4)
  simp only [Finset.sum_map, Fin.castLEEmb_apply, hb, Finset.card_map, Finset.card_univ,
    Fintype.card_fin] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hset : {x : EuclideanSpace ℝ (Fin M) | ∑ l, (inner ℝ (u l) x) ^ 2 ≤ (k : ℝ) / 2}
      = {x | -(k : ℝ) / 4 ≤ -1 / 2 * ∑ l, (inner ℝ (u l) x) ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  rw [hset]
  refine h.trans ?_
  -- numerics: `exp (1/4) / √2 ≤ exp (-1/16)` since `5/8 ≤ log 2`
  have hr : (√(1 - 2 * (-1 / 2 : ℝ)))⁻¹ ≤ Real.exp (-5 / 16) := by
    rw [show (-5 / 16 : ℝ) = -(5 / 16) by ring, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (Real.le_sqrt_of_sq_le ?_)
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by norm_num)]
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  calc Real.exp (-(-(k : ℝ) / 4)) * (√(1 - 2 * (-1 / 2 : ℝ)))⁻¹ ^ k
      ≤ Real.exp (-(-(k : ℝ) / 4)) * Real.exp (-5 / 16) ^ k := by gcongr
    _ = Real.exp (-(k : ℝ) / 16) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- Upper tail of the squared norm of a standard Gaussian vector. -/
theorem stdGaussian_norm_upper_tail (M : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin M)) {x | 2 * (M : ℝ) < ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) := by
  -- Chernoff bound with `t = 1/4` on all coordinates of the standard basis
  have h := gauss_chernoff (EuclideanSpace.basisFun (Fin M) ℝ) Finset.univ (t := 1 / 4)
    (by norm_num) ((M : ℝ) / 2)
  simp only [OrthonormalBasis.sum_sq_inner_right, Finset.card_univ, Fintype.card_fin] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono (fun x hx ↦ ?_)).trans (h.trans ?_)
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  -- numerics: `exp (-1/2) * √2 ≤ exp (-1/8)` since `log 2 ≤ 3/4`
  have hr : (√(1 - 2 * (1 / 4 : ℝ)))⁻¹ ≤ Real.exp (3 / 8) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by norm_num)]
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  calc Real.exp (-((M : ℝ) / 2)) * (√(1 - 2 * (1 / 4 : ℝ)))⁻¹ ^ M
      ≤ Real.exp (-((M : ℝ) / 2)) * Real.exp (3 / 8) ^ M := by gcongr
    _ = Real.exp (-(M : ℝ) / 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

end HOTrap.DIC

/-!
# The one-phase instance and the exclusion argument

The instance is `A = U D U⁻¹` with a diagonal `D` whose entries are the spectral nodes, and
`b = B γ / ‖γ‖`.  Any vector of the Krylov-type space `Ksp` is far from `A⁻¹ b` with high
probability over the Gaussian direction `γ`.
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {M : ℕ}

/-- The diagonal operator with entries `lam`. -/
noncomputable def diagOp (lam : Fin M → ℝ) : Vec M →L[ℝ] Vec M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => lam i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

theorem diagOp_apply (lam : Fin M → ℝ) (x : Vec M) (i : Fin M) :
    diagOp lam x i = lam i * x i := rfl

theorem vec_inner_eq (x y : Vec M) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem vec_norm_sq_eq (x : Vec M) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec_inner_eq]
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

theorem inner_diagOp (lam : Fin M → ℝ) (x y : Vec M) :
    inner ℝ (diagOp lam x) y = inner ℝ x (diagOp lam y) := by
  rw [vec_inner_eq, vec_inner_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagOp_apply, diagOp_apply]; ring

theorem diagOp_inv_cancel {lam : Fin M → ℝ} (h : ∀ i, lam i ≠ 0) (x : Vec M) :
    diagOp lam (diagOp (fun i => (lam i)⁻¹) x) = x := by
  ext i
  rw [diagOp_apply, diagOp_apply, mul_inv_cancel_left₀ (h i)]

theorem norm_sq_le_inner_diagOp {lam : Fin M → ℝ} (h : ∀ i, 1 ≤ lam i) (z : Vec M) :
    ‖z‖ ^ 2 ≤ inner ℝ z (diagOp lam z) := by
  rw [vec_norm_sq_eq, vec_inner_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagOp_apply]
  nlinarith [h i, sq_nonneg (z i)]

theorem norm_diagOp_le {lam : Fin M → ℝ} {κ : ℝ} (h0 : ∀ i, 0 ≤ lam i) (hκ : ∀ i, lam i ≤ κ)
    (hκ0 : 0 ≤ κ) (z : Vec M) : ‖diagOp lam z‖ ≤ κ * ‖z‖ := by
  have hsq : ‖diagOp lam z‖ ^ 2 ≤ (κ * ‖z‖) ^ 2 := by
    rw [mul_pow, vec_norm_sq_eq, vec_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [diagOp_apply, mul_pow]
    have : lam i ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (h0 i) (hκ i) 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hκ0 (norm_nonneg _))).1 hsq

/-- The standard coordinate vectors. -/
noncomputable def ecF (i : Fin M) : Vec M := EuclideanSpace.single i (1 : ℝ)

theorem ecF_apply (i j : Fin M) : (ecF i : Vec M) j = if j = i then 1 else 0 := by
  simp [ecF]

theorem diagOp_ecF (lam : Fin M → ℝ) (i : Fin M) : diagOp lam (ecF i) = lam i • ecF i := by
  ext j
  rw [diagOp_apply, PiLp.smul_apply, ecF_apply, smul_eq_mul]
  by_cases h : j = i
  · rw [if_pos h, h]
  · rw [if_neg h, mul_zero, mul_zero]

theorem inner_ecF (i j : Fin M) : inner ℝ (ecF i : Vec M) (ecF j) = if i = j then 1 else 0 := by
  rw [vec_inner_eq]
  simp only [ecF_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · rw [if_pos hk, if_neg (by rw [hk]; exact h), mul_zero]
    · rw [if_neg hk, zero_mul]

theorem ecoord_eq_ecF (j : Fin M) : (ecoord (j : ℕ) : Vec M) = ecF j := by
  simp [ecoord, ecF]

/-- The operator with frame `U`: `U D U⁻¹`. -/
noncomputable def opU (lam : Fin M → ℝ) (U : Orth M) : Vec M →L[ℝ] Vec M :=
  (U : Vec M →L[ℝ] Vec M) * diagOp lam * ((U⁻¹ : Orth M) : Vec M →L[ℝ] Vec M)

theorem opU_apply (lam : Fin M → ℝ) (U : Orth M) (x : Vec M) :
    opU lam U x = U.app (diagOp lam (U⁻¹.app x)) := rfl

theorem opU_symm (lam : Fin M → ℝ) (U : Orth M) (x y : Vec M) :
    inner ℝ (opU lam U x) y = inner ℝ x (opU lam U y) := by
  rw [opU_apply, opU_apply]
  calc inner ℝ (U.app (diagOp lam (U⁻¹.app x))) y
      = inner ℝ (U.app (diagOp lam (U⁻¹.app x))) (U.app (U⁻¹.app y)) := by
        rw [Orth.app_inv_app]
    _ = inner ℝ (diagOp lam (U⁻¹.app x)) (U⁻¹.app y) := Orth.inner_app _ _ _
    _ = inner ℝ (U⁻¹.app x) (diagOp lam (U⁻¹.app y)) := inner_diagOp _ _ _
    _ = inner ℝ (U.app (U⁻¹.app x)) (U.app (diagOp lam (U⁻¹.app y))) :=
        (Orth.inner_app _ _ _).symm
    _ = inner ℝ x (U.app (diagOp lam (U⁻¹.app y))) := by rw [Orth.app_inv_app]

theorem opU_eig (lam : Fin M → ℝ) (U : Orth M) (i : Fin M) :
    opU lam U (U.app (ecF i)) = lam i • U.app (ecF i) := by
  rw [opU_apply, Orth.inv_app_app, diagOp_ecF]
  exact map_smul (U : Vec M →L[ℝ] Vec M) (lam i) (ecF i)

theorem norm_sq_le_inner_opU {lam : Fin M → ℝ} (h : ∀ i, 1 ≤ lam i) (U : Orth M) (z : Vec M) :
    ‖z‖ ^ 2 ≤ inner ℝ z (opU lam U z) := by
  have h1 := norm_sq_le_inner_diagOp h (U⁻¹.app z)
  rw [Orth.norm_app] at h1
  calc ‖z‖ ^ 2 ≤ inner ℝ (U⁻¹.app z) (diagOp lam (U⁻¹.app z)) := h1
    _ = inner ℝ (U.app (U⁻¹.app z)) (U.app (diagOp lam (U⁻¹.app z))) :=
        (Orth.inner_app _ _ _).symm
    _ = inner ℝ z (opU lam U z) := by rw [Orth.app_inv_app]; rfl

theorem norm_opU_le {lam : Fin M → ℝ} {κ : ℝ} (h0 : ∀ i, 0 ≤ lam i) (hκ : ∀ i, lam i ≤ κ)
    (hκ0 : 0 ≤ κ) (U : Orth M) (z : Vec M) : ‖opU lam U z‖ ≤ κ * ‖z‖ := by
  rw [opU_apply, Orth.norm_app]
  have := norm_diagOp_le h0 hκ hκ0 (U⁻¹.app z)
  rwa [Orth.norm_app] at this

/-- Build an instance from a frame and a direction. -/
def PInst.mk (U : Orth M) (γ : Vec M) : PInst M := (U, γ)

@[simp] theorem PInst.mk_frame (U : Orth M) (γ : Vec M) : (PInst.mk U γ).frame = U := rfl

@[simp] theorem PInst.mk_dir (U : Orth M) (γ : Vec M) : (PInst.mk U γ).dir = γ := rfl

/-- The operator of an instance. -/
noncomputable def instA (lam : Fin M → ℝ) (ω : PInst M) : Vec M →L[ℝ] Vec M := opU lam ω.frame

/-- The right-hand side of an instance: the direction normalised to length `B`. -/
noncomputable def instb (B : ℝ) (ω : PInst M) : Vec M := (B / ‖ω.dir‖) • ω.dir

/-- The solution `A⁻¹ b` of an instance. -/
noncomputable def instx (lam : Fin M → ℝ) (B : ℝ) (ω : PInst M) : Vec M :=
  ω.frame.app (diagOp (fun i => (lam i)⁻¹) (ω.frame⁻¹.app (instb B ω)))

theorem instA_instx {lam : Fin M → ℝ} (h : ∀ i, lam i ≠ 0) (B : ℝ) (ω : PInst M) :
    instA lam ω (instx lam B ω) = instb B ω := by
  unfold instA instx
  rw [opU_apply, Orth.inv_app_app, diagOp_inv_cancel h, Orth.app_inv_app]

theorem instA_smul (lam : Fin M → ℝ) (g : Orth M) (ω : PInst M) (x : Vec M) :
    instA lam (g • ω) (g.app x) = g.app (instA lam ω x) := by
  unfold instA
  rw [opU_apply, opU_apply, PInst.smul_frame, mul_inv_rev, Orth.app_mul, Orth.app_mul,
    Orth.inv_app_app]

theorem instb_smul (B : ℝ) (g : Orth M) (ω : PInst M) :
    instb B (g • ω) = g.app (instb B ω) := by
  unfold instb
  rw [PInst.smul_dir, Orth.norm_app]
  exact (map_smul (g : Vec M →L[ℝ] Vec M) _ _).symm

theorem instx_smul (lam : Fin M → ℝ) (B : ℝ) (g : Orth M) (ω : PInst M) :
    instx lam B (g • ω) = g.app (instx lam B ω) := by
  unfold instx
  rw [instb_smul, PInst.smul_frame, mul_inv_rev, Orth.app_mul, Orth.app_mul, Orth.inv_app_app]

theorem norm_instb_le {B : ℝ} (hB : 0 ≤ B) (ω : PInst M) : ‖instb B ω‖ ≤ B := by
  unfold instb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB (norm_nonneg _))]
  by_cases h : ‖ω.dir‖ = 0
  · rw [h, mul_zero]; exact hB
  · rw [div_mul_cancel₀ _ h]

theorem measurable_instA (lam : Fin M → ℝ) :
    Measurable fun p : PInst M × Vec M => instA lam p.1 p.2 := by
  have hU : Measurable fun p : PInst M × Vec M => p.1.frame :=
    PInst.measurable_frame.comp measurable_fst
  have h1 : Measurable fun p : PInst M × Vec M => (p.1.frame)⁻¹.app p.2 :=
    Orth.measurable_app.comp (hU.inv.prodMk measurable_snd)
  have h2 : Measurable fun p : PInst M × Vec M => diagOp lam ((p.1.frame)⁻¹.app p.2) :=
    (diagOp lam).continuous.measurable.comp h1
  have := Orth.measurable_app.comp (hU.prodMk h2)
  exact this

theorem measurable_instb (B : ℝ) : Measurable (instb B : PInst M → Vec M) := by
  have hc : Measurable fun ω : PInst M => B / ‖ω.dir‖ :=
    measurable_const.div (measurable_norm.comp PInst.measurable_dir)
  have hv : Measurable fun ω : PInst M => ω.dir := PInst.measurable_dir
  exact hc.smul hv

theorem measurable_instx (lam : Fin M → ℝ) (B : ℝ) :
    Measurable (instx lam B : PInst M → Vec M) := by
  have hU : Measurable fun ω : PInst M => ω.frame := PInst.measurable_frame
  have h1 : Measurable fun ω : PInst M => (ω.frame)⁻¹.app (instb B ω) :=
    Orth.measurable_app.comp (hU.inv.prodMk (measurable_instb B))
  have h2 : Measurable fun ω : PInst M =>
      diagOp (fun i => (lam i)⁻¹) ((ω.frame)⁻¹.app (instb B ω)) :=
    (diagOp _).continuous.measurable.comp h1
  have := Orth.measurable_app.comp (hU.prodMk h2)
  exact this

/-- The operator as a measurable map into the space of operators. -/
theorem measurable_instA_op (lam : Fin M → ℝ) :
    Measurable fun ω : PInst M => instA lam ω := by
  have hc : Continuous fun U : Orth M => opU lam U := by
    unfold opU
    exact (continuous_subtype_val.mul continuous_const).mul
      (continuous_subtype_val.comp continuous_inv)
  exact hc.measurable.comp PInst.measurable_frame

/-- The one-phase instance as an equivariant family. -/
noncomputable def phaseInst (lam : Fin M → ℝ) (B : ℝ) : EqInst M (PInst M) where
  A := instA lam
  b := instb B
  measA := measurable_instA lam
  measb := measurable_instb B
  A_smul := instA_smul lam
  b_smul := instb_smul B


/-! ### Exclusion -/

theorem inner_pow_eig {A : Vec M →L[ℝ] Vec M}
    (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) {u : Vec M} {μ : ℝ} (hu : A u = μ • u)
    (a : ℕ) (v : Vec M) : inner ℝ u ((A ^ a) v) = μ ^ a * inner ℝ u v := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    rw [pow_succ']
    show inner ℝ u (A ((A ^ a) v)) = _
    rw [← hA, hu, real_inner_smul_left, ih, pow_succ]
    ring

/-- Inner products of eigenvectors orthogonal to the coordinate vectors with a member of the
Krylov-type space are a polynomial in the eigenvalue times the inner product with `b`. -/
theorem Ksp_inner {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] (K : ℕ)
    (I : EqInst M Ω) (r n t : ℕ) (hn : n ≤ r + t) (ω : Ω)
    (hA : ∀ x y, inner ℝ (I.A ω x) y = inner ℝ x (I.A ω y)) {y : Vec M}
    (hy : y ∈ Ksp K I r n ω) :
    ∃ c : ℕ → ℝ, ∀ (μ : ℝ) (u : Vec M), I.A ω u = μ • u →
      (∀ j, j < K → inner ℝ u (ecoord j : Vec M) = 0) →
      inner ℝ u y = (∑ a ∈ Finset.range (t + 1), c a * μ ^ a) * inner ℝ u (I.b ω) := by
  unfold Ksp at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, j, hj, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨fun _ => 0, fun μ u hu hperp => ?_⟩
      rw [inner_pow_eig hA hu, hperp j hj]
      simp
    · refine ⟨fun a' => if a' = a then 1 else 0, fun μ u hu hperp => ?_⟩
      rw [inner_pow_eig hA hu]
      congr 1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
      rw [if_pos (by omega)]
  | zero => exact ⟨fun _ => 0, fun μ u _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, h1⟩ := hx
    obtain ⟨c2, h2⟩ := hy
    refine ⟨fun a => c1 a + c2 a, fun μ u hu hperp => ?_⟩
    rw [inner_add_right, h1 μ u hu hperp, h2 μ u hu hperp, ← add_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  | smul k x _ hx =>
    obtain ⟨c1, h1⟩ := hx
    refine ⟨fun a => k * c1 a, fun μ u hu hperp => ?_⟩
    rw [real_inner_smul_right, h1 μ u hu hperp, ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring

/-- The deterministic exclusion estimate. -/
theorem exclusion_abstract {t : ℕ} (dd : Fin 2 ⊕ Fin t → ℕ) (hM : 0 < M)
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    {A : Vec M →L[ℝ] Vec M} (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    {γ xs y : Vec M} {cb : ℝ} (hsol : A xs = cb • γ)
    {w : (Σ x : Fin 2 ⊕ Fin t, Fin (dd x)) → Vec M} (hw : Orthonormal ℝ w)
    (heig : ∀ p, A (w p) = node t p.1 • w p) (c : ℕ → ℝ)
    (hy : ∀ p, inner ℝ (w p) y =
      (∑ a ∈ Finset.range (t + 1), c a * node t p.1 ^ a) * inner ℝ (w p) (cb • γ))
    (hS : ∀ x, (dd x : ℝ) / 2 ≤ ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2)
    (hcb : 14400 ≤ cb ^ 2 * (2 * M)) :
    9 ≤ ‖y - xs‖ ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hnode : ∀ x, 0 < node t x := fun x => lt_of_lt_of_le one_pos (one_le_node t x)
  set q : Fin 2 ⊕ Fin t → ℝ := fun x =>
    (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a) - 1 / node t x with hq
  have h1 : ∀ p, inner ℝ (w p) (y - xs) = q p.1 * (cb * inner ℝ (w p) γ) := by
    intro p
    have hx : node t p.1 * inner ℝ (w p) xs = cb * inner ℝ (w p) γ := by
      rw [← real_inner_smul_left, ← heig p, hA, hsol, real_inner_smul_right]
    have hx' : inner ℝ (w p) xs = 1 / node t p.1 * (cb * inner ℝ (w p) γ) := by
      rw [← hx]
      field_simp [(hnode p.1).ne']
    rw [inner_sub_right, hy p, real_inner_smul_right, hx', hq]
    ring
  have hB : ∑ p, ‖inner ℝ (w p) (y - xs)‖ ^ 2 ≤ ‖y - xs‖ ^ 2 :=
    Orthonormal.sum_inner_products_le (y - xs) hw (s := Finset.univ)
  have h2 : ∑ p, ‖inner ℝ (w p) (y - xs)‖ ^ 2 =
      ∑ x, (q x ^ 2 * cb ^ 2) * ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2 := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs, sq_abs, h1]
    ring
  have h3 : ∑ x, (q x ^ 2 * cb ^ 2) * ((dd x : ℝ) / 2) ≤ ‖y - xs‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hS x) (by positivity)) ?_
    rw [← h2]
    exact hB
  have h4 := spectrum_lower_bound t (fun x => (dd x : ℝ) / M)
    (fun a => by rw [le_div_iff₀ hMr]; linarith [hw0 a])
    (fun i => by
      rw [le_div_iff₀ hMr]
      have := hw1 i
      have hpos : (0 : ℝ) < 32 * ((i : ℝ) + 1) ^ 2 := by positivity
      rw [div_le_iff₀ hpos] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      linarith) c
  have h5 : ∑ x, (q x ^ 2 * cb ^ 2) * ((dd x : ℝ) / 2) =
      cb ^ 2 * M / 2 * ∑ x, (dd x : ℝ) / M * q x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  have h6 : (0 : ℝ) ≤ cb ^ 2 * M / 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  rw [h5] at h3
  nlinarith


/-! ### Eigenvector families orthogonal to the coordinate vectors -/

theorem orthonormal_frame (U : Orth M) : Orthonormal ℝ fun i : Fin M => U.app (ecF i) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Orth.inner_app, inner_ecF]

/-- The eigenspace of the node `x`. -/
def Efib {t : ℕ} (U : Orth M) (blk : Fin M → Fin 2 ⊕ Fin t) (x : Fin 2 ⊕ Fin t) :
    Submodule ℝ (Vec M) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin M // blk i = x} => U.app (ecF (i : Fin M)))

/-- The span of the first `K` coordinate vectors. -/
def Sk (M K : ℕ) : Submodule ℝ (Vec M) :=
  Submodule.span ℝ (Set.range fun j : Fin K => (ecoord (j : ℕ) : Vec M))

theorem finrank_Efib {t : ℕ} (U : Orth M) (blk : Fin M → Fin 2 ⊕ Fin t) (x : Fin 2 ⊕ Fin t) :
    Module.finrank ℝ (Efib U blk x) = Fintype.card {i : Fin M // blk i = x} := by
  unfold Efib
  exact finrank_span_eq_card
    ((orthonormal_frame U).comp (fun i : {i : Fin M // blk i = x} => (i : Fin M))
      Subtype.val_injective).linearIndependent

theorem finrank_Sk_le (M K : ℕ) : Module.finrank ℝ (Sk M K) ≤ K := by
  have h : Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun j : Fin K => (ecoord (j : ℕ) : Vec M))) ≤
      Fintype.card (Fin K) := finrank_range_le_card _
  exact h.trans_eq (Fintype.card_fin K)

theorem finrank_inf_orth (E S : Submodule ℝ (Vec M)) :
    Module.finrank ℝ E ≤ Module.finrank ℝ ↥(E ⊓ Sᗮ) + Module.finrank ℝ S := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq E Sᗮ
  have h2 := Submodule.finrank_add_finrank_orthogonal S
  have h3 := Submodule.finrank_le (E ⊔ Sᗮ)
  omega

theorem opU_eig_of_mem {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (U : Orth M) (x : Fin 2 ⊕ Fin t)
    {u : Vec M} (hu : u ∈ Efib U blk x) :
    opU (fun i => node t (blk i)) U u = node t x • u := by
  unfold Efib at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [opU_eig]
    show node t (blk (i : Fin M)) • _ = _
    rw [i.2]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

/-- An orthonormal family of eigenvectors, `dd x` of them for the node `x`, all orthogonal to the
first `K` coordinate vectors. -/
theorem exists_eigen_family {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ)
    (K : ℕ) (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x}) (U : Orth M) :
    ∃ w : (Σ x : Fin 2 ⊕ Fin t, Fin (dd x)) → Vec M, Orthonormal ℝ w ∧
      (∀ p, opU (fun i => node t (blk i)) U (w p) = node t p.1 • w p) ∧
      (∀ p (j : ℕ), j < K → inner ℝ (w p) (ecoord j : Vec M) = 0) := by
  classical
  let V : Fin 2 ⊕ Fin t → Submodule ℝ (Vec M) := fun x => Efib U blk x ⊓ (Sk M K)ᗮ
  have hfr : ∀ x, dd x ≤ Module.finrank ℝ (V x) := by
    intro x
    have h1 := finrank_inf_orth (Efib U blk x) (Sk M K)
    have h2 := finrank_Efib U blk x
    have h3 := finrank_Sk_le M K
    have h4 := hdd x
    show dd x ≤ Module.finrank ℝ ↥(Efib U blk x ⊓ (Sk M K)ᗮ)
    omega
  let bs : ∀ x, OrthonormalBasis (Fin (Module.finrank ℝ (V x))) ℝ (V x) :=
    fun x => stdOrthonormalBasis ℝ (V x)
  let w : (Σ x : Fin 2 ⊕ Fin t, Fin (dd x)) → Vec M :=
    fun p => ((bs p.1 (Fin.castLE (hfr p.1) p.2) : V p.1) : Vec M)
  have hmem : ∀ p, w p ∈ V p.1 := fun p => (bs p.1 (Fin.castLE (hfr p.1) p.2)).2
  have heig : ∀ p, opU (fun i => node t (blk i)) U (w p) = node t p.1 • w p := by
    intro p
    have hm : w p ∈ Efib U blk p.1 ⊓ (Sk M K)ᗮ := hmem p
    exact opU_eig_of_mem blk U p.1 (Submodule.mem_inf.1 hm).1
  refine ⟨w, ⟨fun p => ?_, fun p q hpq => ?_⟩, heig, fun p j hj => ?_⟩
  · exact (bs p.1).orthonormal.1 (Fin.castLE (hfr p.1) p.2)
  · obtain ⟨x, l⟩ := p
    obtain ⟨x', l'⟩ := q
    by_cases hx : x = x'
    · subst hx
      have hl : l ≠ l' := fun h => hpq (by rw [h])
      have hne : Fin.castLE (hfr x) l ≠ Fin.castLE (hfr x) l' :=
        fun h => hl (Fin.castLE_injective _ h)
      exact (bs x).orthonormal.2 hne
    · have h1 := heig ⟨x, l⟩
      have h2 := heig ⟨x', l'⟩
      have hsym := opU_symm (fun i => node t (blk i)) U (w ⟨x, l⟩) (w ⟨x', l'⟩)
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right] at hsym
      have hne : node t x ≠ node t x' := fun h => hx (node_injective t h)
      have h0 : (node t x - node t x') * inner ℝ (w ⟨x, l⟩) (w ⟨x', l'⟩) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h
  · have hm : w p ∈ Efib U blk p.1 ⊓ (Sk M K)ᗮ := hmem p
    have h2 := (Submodule.mem_inf.1 hm).2
    rw [Submodule.mem_orthogonal'] at h2
    exact h2 _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)

/-! ### The probability of approaching the solution -/

/-- For a fixed frame, the Gaussian direction rarely allows a member of the Krylov-type space to
be within distance `3` of the solution. -/
theorem gauss_bad {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ}
    (hM : 0 < M) (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    {r n : ℕ} (hn : n ≤ r + t) (U : Orth M) (yh : PInst M → Vec M)
    (hyh : ∀ ω, yh ω ∈ Ksp K (phaseInst (fun i => node t (blk i)) 120) r n ω) :
    stdGaussian (Vec M)
        {γ | ‖yh (PInst.mk U γ) - instx (fun i => node t (blk i)) 120 (PInst.mk U γ)‖ < 3} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
        ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16)) := by
  obtain ⟨w, hw, heig, hperp⟩ := exists_eigen_family blk dd K hdd U
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : {γ | ‖yh (PInst.mk U γ) -
        instx (fun i => node t (blk i)) 120 (PInst.mk U γ)‖ < 3} ⊆
      {γ : Vec M | 2 * (M : ℝ) < ‖γ‖ ^ 2} ∪
        ⋃ x, {γ : Vec M | ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2 ≤ (dd x : ℝ) / 2} := by
    intro γ hγ
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨h0, hx⟩ := hnot
    have h0' : ‖γ‖ ^ 2 ≤ 2 * (M : ℝ) := not_lt.1 h0
    have hx' : ∀ x, (dd x : ℝ) / 2 < ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2 := by
      intro x
      by_contra hc
      exact hx (Set.mem_iUnion.2 ⟨x, not_lt.1 hc⟩)
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      have h1 := hx' (Sum.inl 0)
      have h2 := hw0 0
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at h1
      linarith [div_pos hMr (by norm_num : (0 : ℝ) < 16)]
    have hsymm := opU_symm (fun i => node t (blk i)) U
    obtain ⟨c, hc⟩ := Ksp_inner K (phaseInst (fun i => node t (blk i)) 120) r n t hn
      (PInst.mk U γ) hsymm (hyh (PInst.mk U γ))
    have hnz : ∀ i : Fin M, node t (blk i) ≠ 0 :=
      fun i => (lt_of_lt_of_le one_pos (one_le_node t (blk i))).ne'
    have hcb : (14400 : ℝ) ≤ (120 / ‖γ‖) ^ 2 * (2 * M) := by
      have hpos : 0 < ‖γ‖ ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
      nlinarith
    have key := exclusion_abstract dd hM hw0 hw1 hsymm
      (γ := γ) (xs := instx (fun i => node t (blk i)) 120 (PInst.mk U γ))
      (y := yh (PInst.mk U γ)) (cb := 120 / ‖γ‖)
      (instA_instx hnz 120 (PInst.mk U γ)) hw heig c
      (fun p => hc _ _ (heig p) (hperp p)) (fun x => (hx' x).le) hcb
    have h3 : ‖yh (PInst.mk U γ) - instx (fun i => node t (blk i)) 120 (PInst.mk U γ)‖ < 3 := hγ
    nlinarith [norm_nonneg (yh (PInst.mk U γ) - instx (fun i => node t (blk i)) 120 (PInst.mk U γ))]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (stdGaussian_norm_upper_tail M)
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))))
  exact stdGaussian_orthonormal_lower_tail (fun l => w ⟨x, l⟩)
    (hw.comp (Sigma.mk x) sigma_mk_injective)

/-- **The single-phase bound.** A matrix-vector algorithm that learns `b` at step `r` is, at step
`n ≤ r + t`, within distance `3` of the solution only with small probability. -/
theorem single_phase {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ}
    (hM : 0 < M) (hKM : K ≤ M)
    (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    (𝒜 : MVAlg M) (r n : ℕ) (hn : n ≤ r + t) (hK : 3 * n + 2 ≤ K) :
    phaseLaw M {ω | ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
        ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16)) := by
  obtain ⟨Λ, W, yh, hΛ, hlaw, hΛW, hpt, hyh⟩ :=
    lift_main 𝒜 K (phaseInst (fun i => node t (blk i)) 120) r phaseLaw_map_smul hKM n
      (by rw [ksz_eq]; omega)
  have hSm : MeasurableSet {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} :=
    measurableSet_lt (measurable_norm.comp
      ((measurable_run_pt 𝒜 (phaseInst (fun i => node t (blk i)) 120) r n).sub
        (measurable_instx _ 120))) measurable_const
  have h1 : phaseLaw M {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} =
      phaseLaw M (Λ ⁻¹' {ω : PInst M |
        ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
          instx (fun i => node t (blk i)) 120 ω‖ < 3}) := by
    have := hlaw (Set.indicator {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} 1) (measurable_one.indicator hSm)
    rw [lintegral_indicator_one hSm] at this
    rw [← this, ← lintegral_indicator_one (hΛ hSm)]
    rfl
  have h2 : Λ ⁻¹' {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} =
      {ω | ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3} := by
    ext ω
    have e1 : 𝒜.pt r (instA (fun i => node t (blk i)) (Λ ω)) (instb 120 (Λ ω)) n =
        (W ω)⁻¹.app (yh ω) := hpt ω
    have e2 : instx (fun i => node t (blk i)) 120 (Λ ω) =
        (W ω)⁻¹.app (instx (fun i => node t (blk i)) 120 ω) := by
      rw [hΛW ω, instx_smul]
    have e3 : (W ω)⁻¹.app (yh ω) - (W ω)⁻¹.app (instx (fun i => node t (blk i)) 120 ω) =
        (W ω)⁻¹.app (yh ω - instx (fun i => node t (blk i)) 120 ω) :=
      (map_sub (((W ω)⁻¹ : Orth M) : Vec M →L[ℝ] Vec M) _ _).symm
    show ‖𝒜.pt r (instA (fun i => node t (blk i)) (Λ ω)) (instb 120 (Λ ω)) n -
        instx (fun i => node t (blk i)) 120 (Λ ω)‖ < 3 ↔ _
    rw [e1, e2, e3, Orth.norm_app]
    rfl
  have hS'm : MeasurableSet {ω : PInst M |
      ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3} := h2 ▸ hΛ hSm
  rw [h1, h2]
  have h3 : phaseLaw M {ω : PInst M | ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3} =
      ∫⁻ U, stdGaussian (Vec M) (Prod.mk U ⁻¹' {ω : PInst M |
        ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3}) ∂haarO M :=
    Measure.prod_apply hS'm
  rw [h3]
  calc ∫⁻ U, stdGaussian (Vec M) (Prod.mk U ⁻¹' {ω : PInst M |
        ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3}) ∂haarO M
      ≤ ∫⁻ _U, (ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
          ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16))) ∂haarO M :=
        lintegral_mono fun U => gauss_bad blk dd hM hdd hw0 hw1 hn U yh hyh
    _ = ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
          ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16)) := by
        rw [lintegral_const, measure_univ, mul_one]

end HOTrap.DIC

/-!
# Generic lemmas on iterated derivatives: Lipschitz bounds and scaling

Shared with the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bound on the `(p+1)`-st derivative gives a Lipschitz bound on the `p`-th derivative. -/
theorem lipschitz_iteratedFDeriv_of_bound {f : X → ℝ} {p : ℕ} {L : ℝ}
    (hf : ContDiff ℝ (p + 1) f) (hb : ∀ x, ‖iteratedFDeriv ℝ (p + 1) f x‖ ≤ L) (x y : X) :
    ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤ L * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ p f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self p)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hb z) (Set.mem_univ y) (Set.mem_univ x)

/-- Iterated derivatives of `x ↦ a * g (c • x)`. -/
theorem iteratedFDeriv_scale {g : X → ℝ} (a c : ℝ) {n : ℕ} (hg : ContDiff ℝ n g) (x : X) :
    iteratedFDeriv ℝ n (fun x => a * g (c • x)) x = (a * c ^ n) • iteratedFDeriv ℝ n g (c • x) := by
  have h1 : ContDiff ℝ n (fun x => g (c • x)) := hg.comp (contDiff_const_smul c)
  have h2 := iteratedFDeriv_const_smul_apply' (a := a) (h1.contDiffAt (x := x))
  simp only [smul_eq_mul] at h2
  rw [h2, iteratedFDeriv_comp_const_smul c hg, smul_smul]

end

/-- The Hölder class with exponent one from a bound on the next derivative. -/
theorem holderClass_of_bound {d p : ℕ} {L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ (p + 1) g) (hb : ∀ x, ‖iteratedFDeriv ℝ (p + 1) g x‖ ≤ L) :
    HOTrap.HolderClass p 1 L g := by
  refine ⟨hg.of_le (by exact_mod_cast Nat.le_succ p), fun x y => ?_⟩
  rw [Real.rpow_one]
  exact lipschitz_iteratedFDeriv_of_bound hg hb x y

/-- Gradient of `x ↦ a * g (c • x)`. -/
theorem gradient_scale {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (a c : ℝ)
    (hg : Differentiable ℝ g) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x => a * g (c • x)) x = (a * c) • gradient g (c • x) := by
  have h1 : HasFDerivAt (fun x => a * g (c • x))
      (a • (fderiv ℝ g (c • x)).comp (c • ContinuousLinearMap.id ℝ _)) x :=
    (((hg (c • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul c)).const_mul a
  have h2 : fderiv ℝ (fun x => a * g (c • x)) x = (a * c) • fderiv ℝ g (c • x) := by
    rw [h1.fderiv]
    ext v
    simp [mul_assoc]
  rw [gradient, h2, map_smul, gradient]

end HOTrap.DIC

/-!
# Rescaling a first-order algorithm

An algorithm run on `x ↦ a * g (c • x)` is the same as a rescaled algorithm run on `g`.
-/

namespace HOTrap.DIC

open HOTrap.Supplement

/-- Rescaling of a transcript of value-and-gradient responses: the values are multiplied by `a`
and the gradients by `a * c`.  This turns the responses of the oracle of `g` at the points `c • x`
into the responses of the oracle of `x ↦ a * g (c • x)` at the points `x`. -/
noncomputable def z0_T {d : ℕ} (a c : ℝ) {j : ℕ} (h : Fin j → ℝ × EuclideanSpace ℝ (Fin d)) :
    Fin j → ℝ × EuclideanSpace ℝ (Fin d) :=
  fun i => (a * (h i).1, (a * c) • (h i).2)

theorem z0_T_measurable {d : ℕ} (a c : ℝ) (j : ℕ) :
    Measurable (z0_T (d := d) a c (j := j)) :=
  measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).fst.const_mul a).prodMk
      ((measurable_pi_apply i).snd.const_smul (a * c))

/-- The rescaled algorithm: it rescales the transcript it has received, asks `A` for its next
point, and queries (or outputs) `c` times that point. -/
noncomputable def z0_alg {d : ℕ} (a c : ℝ) (A : RandomFOAlg d Unit) : RandomFOAlg d Unit where
  budget := A.budget
  query j p := c • A.query j (p.1, z0_T a c p.2)
  output p := c • A.output (p.1, z0_T a c p.2)
  query_measurable j :=
    ((A.query_measurable j).comp
      (measurable_fst.prodMk ((z0_T_measurable a c j).comp measurable_snd))).const_smul c
  output_measurable :=
    (A.output_measurable.comp
      (measurable_fst.prodMk ((z0_T_measurable a c A.budget).comp measurable_snd))).const_smul c

/-- One step of the transcript recursion. -/
theorem z0_answers_succ {d : ℕ} (A : RandomFOAlg d Unit) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) :
    A.answers f () (n + 1) =
      Fin.lastCases (f (A.query n ((), A.answers f () n)),
        gradient f (A.query n ((), A.answers f () n))) (A.answers f () n) :=
  rfl

/-- The rescaled transcript of the rescaled algorithm on `g` is the transcript of `A` on
`x ↦ a * g (c • x)`. -/
theorem z0_answers {d : ℕ} (a c : ℝ) (A : RandomFOAlg d Unit)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g) (n : ℕ) :
    z0_T a c ((z0_alg a c A).answers g () n) = A.answers (fun x => a * g (c • x)) () n := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have hq : (z0_alg a c A).query n ((), (z0_alg a c A).answers g () n)
        = c • A.query n ((), A.answers (fun x => a * g (c • x)) () n) := by
      rw [← ih]
      rfl
    rw [z0_answers_succ, z0_answers_succ, hq]
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [z0_T, Fin.lastCases_last]
      rw [gradient_scale a c hg]
    · simp only [z0_T, Fin.lastCases_castSucc]
      exact congrFun ih i'

/-- For every deterministic first-order algorithm `A` there is an algorithm `A'` with the same
budget whose run on `g` is `c` times the run of `A` on the rescaled function
`x ↦ a * g (c • x)`. -/
theorem exists_scaled_alg {d : ℕ} (a c : ℝ) (A : RandomFOAlg d Unit) :
    ∃ A' : RandomFOAlg d Unit, A'.budget = A.budget ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ g →
        A'.run g () = c • A.run (fun x => a * g (c • x)) () := by
  refine ⟨z0_alg a c A, rfl, fun g hg => ?_⟩
  change c • A.output ((), z0_T a c ((z0_alg a c A).answers g () A.budget)) = _
  rw [z0_answers a c A hg]
  rfl

end HOTrap.DIC

/-!
# Block sizes

Pure combinatorics used to distribute the coordinates over the spectral nodes.
-/

namespace HOTrap.DIC

/-- Distributing `M` coordinates over a finite index type: if the target sizes `nn x` sum to at
most `M`, there is an assignment `blk : Fin M → ι` whose fibres have at least the target sizes. -/
theorem dn_exists_blk {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : ℕ} (nn : ι → ℕ)
    (h : ∑ x, nn x ≤ M) :
    ∃ blk : Fin M → ι, ∀ x, nn x ≤ Fintype.card {i : Fin M // blk i = x} := by
  have hcard : Fintype.card (Σ x, Fin (nn x)) ≤ Fintype.card (Fin M) := by
    rw [Fintype.card_sigma]
    simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨d⟩ := ‹Nonempty ι›
  have hblk : ∀ p : (Σ x, Fin (nn x)),
      Function.extend e Sigma.fst (fun _ => d) (e p) = p.1 :=
    fun p => e.injective.extend_apply _ _ p
  refine ⟨Function.extend e Sigma.fst (fun _ => d), fun x => ?_⟩
  have hle : Fintype.card (Fin (nn x)) ≤
      Fintype.card {i : Fin M // Function.extend e Sigma.fst (fun _ => d) i = x} :=
    Fintype.card_le_of_injective (fun l => ⟨e ⟨x, l⟩, hblk ⟨x, l⟩⟩) (by
      intro l l' hll
      have h1 : e ⟨x, l⟩ = e ⟨x, l'⟩ := congrArg Subtype.val hll
      have h2 := e.injective h1
      simpa using h2)
  simpa using hle

/-- Telescoping bound for the partial sums of `∑ 1 / (i + 1)²`. -/
theorem dn_sum_inv_sq (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((t : ℝ) + 1) := by
  induction t with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The partial sums of `∑ 1 / (i + 1)²` are at most `2`. -/
theorem dn_sum_inv_sq_le_two (t : ℕ) :
    ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases t with _ | n
  · simp
  · have h := dn_sum_inv_sq n
    have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

end HOTrap.DIC

/-!
# The stiff quadratic instance

The hard functions of Theorem 6.5 are rescaled strongly convex quadratics
`x ↦ a (½⟨cx, A(cx)⟩ − ⟨b, cx⟩ + C)`.  They are analytic and coercive, and every derivative of order
at least three vanishes, so they belong to every class `C^{p,1}(L)` with `p ≥ 2`.
-/

namespace HOTrap.DIC

open HOTrap.Supplement

variable {M : ℕ}

/-- The quadratic `z ↦ ½⟨z, A z⟩ − ⟨b, z⟩ + C`. -/
noncomputable def quadFn (A : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) (z : Vec M) : ℝ :=
  1 / 2 * inner ℝ z (A z) - inner ℝ b z + C

theorem quadFn_contDiff (A : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) :
    ContDiff ℝ ⊤ (quadFn A b C) :=
  ((contDiff_const.mul (contDiff_id.inner ℝ A.contDiff)).sub
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

theorem quadFn_differentiable (A : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) :
    Differentiable ℝ (quadFn A b C) :=
  (quadFn_contDiff A b C).differentiable (by simp)

section sym

variable (A : Vec M →L[ℝ] Vec M) (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (b : Vec M)
  (C : ℝ)

include hA

theorem quadFn_hasFDerivAt (z : Vec M) :
    HasFDerivAt (quadFn A b C) (innerSL ℝ (A z - b)) z := by
  have h1 : HasFDerivAt (fun y : Vec M => 1 / 2 * inner ℝ y (A y))
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (z, A z)).comp
        ((ContinuousLinearMap.id ℝ (Vec M)).prod A)) z :=
    ((hasFDerivAt_id z).inner ℝ A.hasFDerivAt).const_mul (1 / 2)
  have h2 : HasFDerivAt (fun y : Vec M => inner ℝ b y) (innerSL ℝ b) z :=
    (innerSL ℝ b).hasFDerivAt
  have h3 := (h1.fun_sub h2).add_const C
  refine h3.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, inner_sub_left]
  rw [← hA z v, real_inner_comm (A z) v]
  ring

theorem gradient_quadFn (z : Vec M) : gradient (quadFn A b C) z = A z - b := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, (quadFn_hasFDerivAt A hA b C z).fderiv, innerSL_apply_apply]

theorem quadFn_fderiv :
    fderiv ℝ (quadFn A b C) =
      fun z => ((innerSL ℝ : Vec M →L[ℝ] Vec M →L[ℝ] ℝ).comp A) z - innerSL ℝ b := by
  funext z
  rw [(quadFn_hasFDerivAt A hA b C z).fderiv]
  ext v
  simp

/-- Every derivative of order at least three of the quadratic vanishes. -/
theorem quadFn_iteratedFDeriv_eq_zero {n : ℕ} (hn : 3 ≤ n) (z : Vec M) :
    iteratedFDeriv ℝ n (quadFn A b C) z = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have hT : fderiv ℝ (fun z : Vec M =>
      ((innerSL ℝ : Vec M →L[ℝ] Vec M →L[ℝ] ℝ).comp A) z - innerSL ℝ b) =
      fun _ => (innerSL ℝ : Vec M →L[ℝ] Vec M →L[ℝ] ℝ).comp A :=
    funext fun y =>
      (((innerSL ℝ : Vec M →L[ℝ] Vec M →L[ℝ] ℝ).comp A).hasFDerivAt.sub_const
        (innerSL ℝ b)).fderiv
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, quadFn_fderiv A hA b C,
    ← norm_iteratedFDeriv_fderiv, hT, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  simp

end sym

/-- The rescaled quadratic `x ↦ a · quadFn A b C (c • x)`. -/
noncomputable def sqFn (a c : ℝ) (A : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) (x : Vec M) : ℝ :=
  a * quadFn A b C (c • x)

theorem sqFn_eq (a c : ℝ) (A : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) :
    sqFn a c A b C = fun x => a * quadFn A b C (c • x) := rfl

theorem sqFn_contDiff (a c : ℝ) (A : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) :
    ContDiff ℝ ⊤ (sqFn a c A b C) := by
  have h2 : ContDiff ℝ ⊤ (fun x : Vec M => c • x) := contDiff_id.const_smul c
  have h3 : ContDiff ℝ ⊤ (fun x : Vec M => a * quadFn A b C (c • x)) :=
    contDiff_const.mul ((quadFn_contDiff A b C).comp h2)
  exact h3

theorem gradient_sqFn (a c : ℝ) (A : Vec M →L[ℝ] Vec M)
    (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (b : Vec M) (C : ℝ) (x : Vec M) :
    gradient (sqFn a c A b C) x = (a * c) • (A (c • x) - b) := by
  rw [sqFn_eq, gradient_scale a c (quadFn_differentiable A b C) x, gradient_quadFn A hA b C]

/-- The rescaled quadratic belongs to every Hölder class of order at least two. -/
theorem sqFn_holder (a c : ℝ) (A : Vec M →L[ℝ] Vec M)
    (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (b : Vec M) (C : ℝ) {p : ℕ} (hp : 2 ≤ p)
    {L : ℝ} (hL : 0 ≤ L) : HOTrap.HolderClass p 1 L (sqFn a c A b C) := by
  refine holderClass_of_bound ((sqFn_contDiff a c A b C).of_le le_top) fun x => ?_
  have hq : ContDiff ℝ ((p + 1 : ℕ) : WithTop ℕ∞) (quadFn A b C) :=
    (quadFn_contDiff A b C).of_le le_top
  rw [sqFn_eq, iteratedFDeriv_scale a c hq x,
    quadFn_iteratedFDeriv_eq_zero A hA b C (by omega) (c • x), smul_zero, norm_zero]
  exact hL

section lower

variable {A : Vec M →L[ℝ] Vec M} (hA1 : ∀ z, ‖z‖ ^ 2 ≤ inner ℝ z (A z)) {b : Vec M} {B : ℝ}
  (hb : ‖b‖ ≤ B)

include hA1 hb

/-- The quadratic with constant `B² / 2` dominates `½ (‖z‖ − B)²`. -/
theorem quadFn_lower (z : Vec M) : 1 / 2 * (‖z‖ - B) ^ 2 ≤ quadFn A b (B ^ 2 / 2) z := by
  have h1 := hA1 z
  have h2 : inner ℝ b z ≤ B * ‖z‖ :=
    (real_inner_le_norm b z).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg z))
  unfold quadFn
  nlinarith

theorem sqFn_nonneg {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (x : Vec M) :
    0 ≤ sqFn a c A b (B ^ 2 / 2) x :=
  mul_nonneg ha (le_trans (by positivity) (quadFn_lower hA1 hb (c • x)))

theorem sqFn_gap {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (y : Vec M) :
    sqFn a c A b (B ^ 2 / 2) 0 - sqFn a c A b (B ^ 2 / 2) y ≤ a * (B ^ 2 / 2) := by
  have h0 : sqFn a c A b (B ^ 2 / 2) 0 = a * (B ^ 2 / 2) := by
    unfold sqFn quadFn
    simp
  have h1 := sqFn_nonneg hA1 hb ha c y
  rw [h0]
  linarith

theorem sqFn_coercive {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B) :
    IsCoercive (sqFn a c A b (B ^ 2 / 2)) := by
  intro K
  refine ⟨(B + 1 + 2 * |K| / a) / c, by positivity, fun x hx => ?_⟩
  have hx1 : B + 1 + 2 * |K| / a ≤ c * ‖x‖ := by
    rw [div_le_iff₀ hc] at hx
    linarith
  have hnorm : ‖c • x‖ = c * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hK : 0 ≤ 2 * |K| / a := by positivity
  have hs : 1 + 2 * |K| / a ≤ ‖c • x‖ - B := by rw [hnorm]; linarith
  have hs2 : 1 + 2 * |K| / a ≤ (‖c • x‖ - B) ^ 2 := by nlinarith
  have hlow := quadFn_lower hA1 hb (c • x)
  have h3 : |K| ≤ a * (1 / 2 * (‖c • x‖ - B) ^ 2) := by
    have h4 : a * (2 * |K| / a) = 2 * |K| := by field_simp
    nlinarith
  calc K ≤ |K| := le_abs_self K
    _ ≤ a * (1 / 2 * (‖c • x‖ - B) ^ 2) := h3
    _ ≤ sqFn a c A b (B ^ 2 / 2) x := mul_le_mul_of_nonneg_left hlow ha.le

omit hb in
/-- A point with gradient of norm at most `a c` is within distance one of the minimiser. -/
theorem sqFn_cert (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) {a c : ℝ} (hac : 0 < a * c)
    {xs : Vec M} (hxs : A xs = b) (C : ℝ) (x : Vec M)
    (hg : ‖gradient (sqFn a c A b C) x‖ ≤ a * c) : ‖c • x - xs‖ ≤ 1 := by
  rw [gradient_sqFn a c A hA b C x, norm_smul, Real.norm_eq_abs, abs_of_pos hac] at hg
  have h1 : ‖A (c • x) - b‖ ≤ 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2 : A (c • x) - b = A (c • x - xs) := by rw [map_sub, hxs]
  rw [h2] at h1
  set w := c • x - xs with hw
  have h3 := hA1 w
  have h4 : inner ℝ w (A w) ≤ ‖w‖ * ‖A w‖ := real_inner_le_norm w (A w)
  have h5 : ‖w‖ ^ 2 ≤ ‖w‖ * 1 :=
    h3.trans (h4.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg w)))
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg w]

end lower

end HOTrap.DIC

/-!
# Simulation of a first-order algorithm on a quadratic by a matrix-vector algorithm

The exact first-order oracle of `z ↦ ½⟨z, A z⟩ − ⟨b, z⟩ + C` at `z` is computed from the single
product `A z` and from `b`.  Hence a deterministic first-order algorithm run on the quadratic is a
matrix-vector algorithm, and the one-phase bound applies to its output.
-/

namespace HOTrap.DIC

open HOTrap.Supplement MeasureTheory
open scoped ENNReal

variable {M d : ℕ}

theorem lastCases_eq_snoc {α : Type*} {n : ℕ} (v : α) (g : Fin n → α) :
    (Fin.lastCases v g : Fin (n + 1) → α) = Fin.snoc g v := by
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp
  · simp

theorem MVAlg.ans_apply (𝒜 : MVAlg M) (r : ℕ) (A : Vec M → Vec M) (b : Vec M) :
    ∀ (n j : ℕ) (hj : j < n), 𝒜.ans r A b n ⟨j, hj⟩ = A (𝒜.pt r A b j)
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
    rw [MVAlg.ans_succ]
    by_cases hjn : j = n
    · subst hjn
      have e : (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j := rfl
      rw [e, Fin.snoc_last]
    · have hlt : j < n := by omega
      have e : (⟨j, hj⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hlt⟩ := rfl
      rw [e, Fin.snoc_castSucc]
      exact MVAlg.ans_apply 𝒜 r A b n j hlt

/-! ### Transcripts built from time-dependent responses -/

/-- A transcript built from time-dependent responses. -/
noncomputable def gtr (A : RandomFOAlg d Unit)
    (ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) :
    (j : ℕ) → Fin j → ℝ × EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | j + 1 => Fin.snoc (gtr A ρ j) (ρ j (A.query j ((), gtr A ρ j)))

theorem gtr_succ (A : RandomFOAlg d Unit)
    (ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    gtr A ρ (j + 1) = Fin.snoc (gtr A ρ j) (ρ j (A.query j ((), gtr A ρ j))) := rfl

theorem answers_eq_gtr (A : RandomFOAlg d Unit) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ j, A.answers f () j = gtr A (fun _ x => (f x, gradient f x)) j
  | 0 => rfl
  | j + 1 => by
    have ih := answers_eq_gtr A f j
    have e : A.answers f () (j + 1) =
        Fin.lastCases (f (A.query j ((), A.answers f () j)),
          gradient f (A.query j ((), A.answers f () j))) (A.answers f () j) := rfl
    rw [e, lastCases_eq_snoc, gtr_succ, ← ih]

theorem gtr_congr (A : RandomFOAlg d Unit)
    (ρ ρ' : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hρ : ∀ j, j < n → ρ j (A.query j ((), gtr A ρ j)) = ρ' j (A.query j ((), gtr A ρ j))) :
    ∀ j, j ≤ n → gtr A ρ j = gtr A ρ' j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := gtr_congr A ρ ρ' n hρ j (by omega)
    rw [gtr_succ, gtr_succ, ← ih, hρ j (by omega)]

/-- The `n`-th candidate point of a family of transcripts: the `n`-th query, or the output once
the budget is exhausted. -/
noncomputable def gcand (A : RandomFOAlg d Unit)
    (tr : (j : ℕ) → Fin j → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if n < A.budget then A.query n ((), tr n) else A.output ((), tr A.budget)

theorem gcand_congr (A : RandomFOAlg d Unit)
    {tr tr' : (j : ℕ) → Fin j → ℝ × EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hh : ∀ j, j ≤ n → j ≤ A.budget → tr j = tr' j) : gcand A tr n = gcand A tr' n := by
  unfold gcand
  split_ifs with hn
  · rw [hh n le_rfl hn.le]
  · rw [hh A.budget (by omega) le_rfl]

theorem run_eq_gcand (A : RandomFOAlg d Unit) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    A.run f () = gcand A (gtr A (fun _ x => (f x, gradient f x))) A.budget := by
  unfold gcand RandomFOAlg.run
  rw [if_neg (lt_irrefl _), answers_eq_gtr]

theorem measurable_gtr {P : Type*} [MeasurableSpace P] (A : RandomFOAlg d Unit)
    (ρ : P → ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d))
    (hρ : ∀ j, Measurable fun q : P × EuclideanSpace ℝ (Fin d) => ρ q.1 j q.2) :
    ∀ j, Measurable fun p : P => gtr A (ρ p) j
  | 0 => measurable_pi_lambda _ fun i => i.elim0
  | j + 1 => by
    have ih := measurable_gtr A ρ hρ j
    have hx : Measurable fun p : P => A.query j ((), gtr A (ρ p) j) :=
      (A.query_measurable j).comp (measurable_const.prodMk ih)
    have hr : Measurable fun p : P => ρ p j (A.query j ((), gtr A (ρ p) j)) :=
      (hρ j).comp (measurable_id.prodMk hx)
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [gtr_succ, Fin.snoc_last]
      exact hr
    · simp only [gtr_succ, Fin.snoc_castSucc]
      exact (measurable_pi_apply i').comp ih

theorem measurable_gcand {P : Type*} [MeasurableSpace P] (A : RandomFOAlg d Unit)
    (ρ : P → ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d))
    (hρ : ∀ j, Measurable fun q : P × EuclideanSpace ℝ (Fin d) => ρ q.1 j q.2) (n : ℕ) :
    Measurable fun p : P => gcand A (gtr A (ρ p)) n := by
  unfold gcand
  split_ifs
  · exact (A.query_measurable n).comp (measurable_const.prodMk (measurable_gtr A ρ hρ n))
  · exact A.output_measurable.comp (measurable_const.prodMk (measurable_gtr A ρ hρ A.budget))

/-- Extend a finite list of vectors by zero. -/
def extv {n : ℕ} (a : Fin n → Vec M) (i : ℕ) : Vec M := if hi : i < n then a ⟨i, hi⟩ else 0

theorem measurable_extv {n : ℕ} (i : ℕ) : Measurable fun a : Fin n → Vec M => extv a i := by
  unfold extv
  by_cases hi : i < n
  · simp only [dif_pos hi]
    exact measurable_pi_apply _
  · simp only [dif_neg hi]
    exact measurable_const

/-! ### The simulation on a quadratic -/

/-- The response rule of the true oracle of the quadratic. -/
noncomputable def qtrue (Aop : Vec M →L[ℝ] Vec M) (b : Vec M) (C : ℝ) (_j : ℕ) (x : Vec M) :
    ℝ × Vec M :=
  (quadFn Aop b C x, gradient (quadFn Aop b C) x)

/-- The simulated response, computed from the matrix-vector answer `aseq j` and the vector `β`. -/
noncomputable def qρ (C : ℝ) (aseq : ℕ → Vec M) (β : Vec M) (j : ℕ) (x : Vec M) : ℝ × Vec M :=
  (1 / 2 * inner ℝ x (aseq j) - inner ℝ β x + C, aseq j - β)

/-- The query rule of the simulating matrix-vector algorithm. -/
noncomputable def quadQuery (A : RandomFOAlg M Unit) (C : ℝ) (n : ℕ)
    (p : (Fin n → Vec M) × Vec M) : Vec M :=
  gcand A (gtr A (qρ C (extv p.1) p.2)) n

theorem measurable_quadQuery (A : RandomFOAlg M Unit) (C : ℝ) (n : ℕ) :
    Measurable (quadQuery A C n) := by
  have hρ : ∀ j, Measurable fun q : ((Fin n → Vec M) × Vec M) × Vec M =>
      qρ C (extv q.1.1) q.1.2 j q.2 := by
    intro j
    have ha : Measurable fun q : ((Fin n → Vec M) × Vec M) × Vec M => extv q.1.1 j :=
      (measurable_extv j).comp (measurable_fst.comp measurable_fst)
    have hβ : Measurable fun q : ((Fin n → Vec M) × Vec M) × Vec M => q.1.2 :=
      measurable_snd.comp measurable_fst
    have hx : Measurable fun q : ((Fin n → Vec M) × Vec M) × Vec M => q.2 := measurable_snd
    exact ((((hx.inner ha).const_mul (1 / 2)).sub (hβ.inner hx)).add_const C).prodMk (ha.sub hβ)
  exact measurable_gcand A (fun p : (Fin n → Vec M) × Vec M => qρ C (extv p.1) p.2) hρ n

/-- The matrix-vector algorithm that simulates `A` on a quadratic with constant term `C`. -/
noncomputable def quadAlg (A : RandomFOAlg M Unit) (C : ℝ) : MVAlg M where
  query := quadQuery A C
  meas := measurable_quadQuery A C

/-- The simulating algorithm, run on the operator `Aop` with the vector `b` disclosed from the
start, produces the candidates of `A` on the quadratic. -/
theorem quadAlg_pt (A : RandomFOAlg M Unit) (C : ℝ) (Aop : Vec M →L[ℝ] Vec M)
    (hA : ∀ x y, inner ℝ (Aop x) y = inner ℝ x (Aop y)) (b : Vec M) (n : ℕ) :
    (quadAlg A C).pt 0 Aop b n = gcand A (gtr A (qtrue Aop b C)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    show gcand A (gtr A (qρ C (extv ((quadAlg A C).ans 0 Aop b n)) (gateVec 0 n b))) n = _
    refine gcand_congr A fun j hj hjb => ?_
    refine (gtr_congr A (qtrue Aop b C)
      (qρ C (extv ((quadAlg A C).ans 0 Aop b n)) (gateVec 0 n b)) (min n A.budget) ?_ j
      (le_min hj hjb)).symm
    intro j' hj'
    have hj'n : j' < n := lt_of_lt_of_le hj' (min_le_left _ _)
    have hj'b : j' < A.budget := lt_of_lt_of_le hj' (min_le_right _ _)
    have h1 : extv ((quadAlg A C).ans 0 Aop b n) j' =
        Aop (A.query j' ((), gtr A (qtrue Aop b C) j')) := by
      unfold extv
      rw [dif_pos hj'n, MVAlg.ans_apply, ih j' hj'n]
      unfold gcand
      rw [if_pos hj'b]
    have h2 : gateVec 0 n b = b := by
      unfold gateVec
      rw [if_pos (Nat.zero_le n)]
    show qtrue Aop b C j' _ =
      qρ C (extv ((quadAlg A C).ans 0 Aop b n)) (gateVec 0 n b) j' _
    unfold qtrue qρ
    rw [h1, h2, gradient_quadFn Aop hA b C]
    rfl

/-- The run of `A` on the quadratic is a point of the simulating matrix-vector algorithm. -/
theorem run_quadFn (A : RandomFOAlg M Unit) (C : ℝ) (Aop : Vec M →L[ℝ] Vec M)
    (hA : ∀ x y, inner ℝ (Aop x) y = inner ℝ x (Aop y)) (b : Vec M) :
    A.run (quadFn Aop b C) () = (quadAlg A C).pt 0 Aop b A.budget := by
  rw [quadAlg_pt A C Aop hA b A.budget, run_eq_gcand]
  rfl

/-! ### The hard family -/

/-- The hard instance of dimension `M` attached to a one-phase instance. -/
noncomputable def qinst {t : ℕ} (a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t) (θ : PInst M) :
    Vec M → ℝ :=
  sqFn a c (instA (fun i => node t (blk i)) θ) (instb 120 θ) (120 ^ 2 / 2)

section family

variable {t : ℕ} (a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t)

theorem qinst_symm (θ : PInst M) (x y : Vec M) :
    inner ℝ (instA (fun i => node t (blk i)) θ x) y =
      inner ℝ x (instA (fun i => node t (blk i)) θ y) := opU_symm _ _ x y

theorem qinst_coer (θ : PInst M) (z : Vec M) :
    ‖z‖ ^ 2 ≤ inner ℝ z (instA (fun i => node t (blk i)) θ z) :=
  norm_sq_le_inner_opU (fun _ => one_le_node t _) _ z

theorem gradient_qinst (θ : PInst M) (x : Vec M) :
    gradient (qinst a c blk θ) x =
      (a * c) • (instA (fun i => node t (blk i)) θ (c • x) - instb 120 θ) :=
  gradient_sqFn a c _ (qinst_symm blk θ) _ _ x

theorem measurable_qinst :
    Measurable fun q : PInst M × Vec M => qinst a c blk q.1 q.2 := by
  have hx : Measurable fun q : PInst M × Vec M => c • q.2 := measurable_snd.const_smul c
  have hA : Measurable fun q : PInst M × Vec M =>
      instA (fun i => node t (blk i)) q.1 (c • q.2) :=
    (measurable_instA _).comp (measurable_fst.prodMk hx)
  have hb : Measurable fun q : PInst M × Vec M => instb 120 q.1 :=
    (measurable_instb 120).comp measurable_fst
  exact ((((hx.inner hA).const_mul (1 / 2)).sub (hb.inner hx)).add_const _).const_mul a

theorem measurable_gradient_qinst :
    Measurable fun q : PInst M × Vec M => gradient (qinst a c blk q.1) q.2 := by
  have hx : Measurable fun q : PInst M × Vec M => c • q.2 := measurable_snd.const_smul c
  have hA : Measurable fun q : PInst M × Vec M =>
      instA (fun i => node t (blk i)) q.1 (c • q.2) :=
    (measurable_instA _).comp (measurable_fst.prodMk hx)
  have hb : Measurable fun q : PInst M × Vec M => instb 120 q.1 :=
    (measurable_instb 120).comp measurable_fst
  have e : (fun q : PInst M × Vec M => gradient (qinst a c blk q.1) q.2) =
      fun q => (a * c) • (instA (fun i => node t (blk i)) q.1 (c • q.2) - instb 120 q.1) := by
    funext q
    exact gradient_qinst a c blk q.1 q.2
  rw [e]
  exact (hA.sub hb).const_smul (a * c)

/-- Every member of the family is an analytic coercive member of the class `F_p(Δ, L_p)`. -/
theorem qinst_mem {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {p : ℕ} (hp : 2 ≤ p) {Δ Lp : ℝ}
    (hLp : 0 ≤ Lp) (hΔ : a * (120 ^ 2 / 2) ≤ Δ) (θ : PInst M) :
    qinst a c blk θ ∈ SmoothCoercivePart (HardClassP M p Δ Lp) := by
  have hb : ‖instb 120 θ‖ ≤ 120 := norm_instb_le (by norm_num) θ
  refine ⟨⟨sqFn_holder a c _ (qinst_symm blk θ) _ _ hp hLp,
    fun x => sqFn_nonneg (qinst_coer blk θ) hb ha.le c x,
    fun y => (sqFn_gap (qinst_coer blk θ) hb ha.le c y).trans hΔ⟩,
    sqFn_contDiff a c _ _ _, sqFn_coercive (qinst_coer blk θ) hb ha hc (by norm_num)⟩

/-- **The failure probability on the hard family.** -/
theorem qinst_prob (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ} (hM : 0 < M) (hKM : K ≤ M)
    (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    (htail : Real.exp (-(M : ℝ) / 8) + ∑ x, Real.exp (-(dd x : ℝ) / 16) ≤ 1 / 12)
    {a c ε : ℝ} (hac : a * c = ε) (hε : 0 < ε)
    (A : RandomFOAlg M Unit) (hbud : A.budget ≤ t) (hK : 3 * A.budget + 2 ≤ K) :
    (phaseLaw M).real
      {θ | ‖gradient (qinst a c blk θ) (A.run (qinst a c blk θ) ())‖ ≤ ε} ≤ 1 / 12 := by
  obtain ⟨A', hA'b, hA'⟩ := exists_scaled_alg a c A
  have hsub : {θ : PInst M | ‖gradient (qinst a c blk θ) (A.run (qinst a c blk θ) ())‖ ≤ ε} ⊆
      {θ | ‖(quadAlg A' (120 ^ 2 / 2)).pt 0 (instA (fun i => node t (blk i)) θ) (instb 120 θ)
        A'.budget - instx (fun i => node t (blk i)) 120 θ‖ < 3} := by
    intro θ hθ
    have hθ' : ‖gradient (qinst a c blk θ) (A.run (qinst a c blk θ) ())‖ ≤ a * c := by
      rw [hac]; exact hθ
    have hxs : instA (fun i => node t (blk i)) θ (instx (fun i => node t (blk i)) 120 θ) =
        instb 120 θ :=
      instA_instx (fun i => ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_node t _))) 120 θ
    have h1 := sqFn_cert (qinst_coer blk θ) (qinst_symm blk θ) (by rw [hac]; exact hε) hxs
      (120 ^ 2 / 2) (A.run (qinst a c blk θ) ()) hθ'
    have h2 : c • A.run (qinst a c blk θ) () =
        (quadAlg A' (120 ^ 2 / 2)).pt 0 (instA (fun i => node t (blk i)) θ) (instb 120 θ)
          A'.budget := by
      rw [← run_quadFn A' (120 ^ 2 / 2) _ (qinst_symm blk θ) (instb 120 θ),
        hA' _ (quadFn_differentiable _ _ _)]
      rfl
    show ‖(quadAlg A' (120 ^ 2 / 2)).pt 0 (instA (fun i => node t (blk i)) θ) (instb 120 θ)
        A'.budget - instx (fun i => node t (blk i)) 120 θ‖ < 3
    rw [← h2]
    linarith
  have hsp := single_phase blk dd hM hKM hdd hw0 hw1 (quadAlg A' (120 ^ 2 / 2)) 0 A'.budget
    (by rw [hA'b]; omega) (by rw [hA'b]; exact hK)
  have hfinal : (phaseLaw M)
      {θ | ‖gradient (qinst a c blk θ) (A.run (qinst a c blk θ) ())‖ ≤ ε} ≤
      ENNReal.ofReal (1 / 12) := by
    refine (measure_mono hsub).trans (hsp.trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (Real.exp_pos _).le
        (Finset.sum_nonneg fun x _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal htail
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hfinal

end family

end HOTrap.DIC

/-!
# Averaging over the seed

A probability distribution on a function class that defeats every deterministic first-order
algorithm with fewer than `T` queries gives the lower bound `T` on the randomized complexity.
-/

namespace HOTrap.DIC

open MeasureTheory HOTrap.Supplement

section yao

variable {d : ℕ}

/-- The deterministic algorithm obtained from a randomized one by fixing its seed. -/
def fixSeed {Ω : Type*} [MeasurableSpace Ω] (A : RandomFOAlg d Ω) (ω : Ω) :
    RandomFOAlg d Unit where
  budget := A.budget
  query j := fun q => A.query j (ω, q.2)
  output := fun q => A.output (ω, q.2)
  query_measurable j :=
    (A.query_measurable j).comp (measurable_const.prodMk measurable_snd)
  output_measurable := A.output_measurable.comp (measurable_const.prodMk measurable_snd)

theorem fixSeed_answers {Ω : Type*} [MeasurableSpace Ω] (A : RandomFOAlg d Ω) (ω : Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    (fixSeed A ω).answers f () n = A.answers f ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RandomFOAlg.answers, RandomFOAlg.answers, ih]
    rfl

theorem fixSeed_run {Ω : Type*} [MeasurableSpace Ω] (A : RandomFOAlg d Ω) (ω : Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fixSeed A ω).run f () = A.run f ω := by
  show A.output (ω, (fixSeed A ω).answers f () A.budget) = A.output (ω, A.answers f ω A.budget)
  rw [fixSeed_answers]

/-- The transcript is jointly measurable in the seed and the instance. -/
theorem measurable_answers {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (A : RandomFOAlg d Ω) (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hval : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2)
    (hgrad : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) (n : ℕ) :
    Measurable fun q : Ω × Θ => A.answers (f q.2) q.1 n := by
  induction n with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ n ih =>
    have hx : Measurable fun q : Ω × Θ => A.query n (q.1, A.answers (f q.2) q.1 n) :=
      (A.query_measurable n).comp (measurable_fst.prodMk ih)
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : (fun q : Ω × Θ => A.answers (f q.2) q.1 (n + 1) (Fin.last n)) =
          fun q => (f q.2 (A.query n (q.1, A.answers (f q.2) q.1 n)),
            gradient (f q.2) (A.query n (q.1, A.answers (f q.2) q.1 n))) := by
        funext q
        simp only [RandomFOAlg.answers, Fin.lastCases_last]
      rw [h]
      exact (hval.comp (measurable_snd.prodMk hx)).prodMk
        (hgrad.comp (measurable_snd.prodMk hx))
    · have h : (fun q : Ω × Θ => A.answers (f q.2) q.1 (n + 1) j.castSucc) =
          fun q => A.answers (f q.2) q.1 n j := by
        funext q
        simp only [RandomFOAlg.answers, Fin.lastCases_castSucc]
      rw [h]
      exact (measurable_pi_apply j).comp ih

/-- The output is jointly measurable in the seed and the instance. -/
theorem measurable_run {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (A : RandomFOAlg d Ω) (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hval : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2)
    (hgrad : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) :
    Measurable fun q : Ω × Θ => A.run (f q.2) q.1 :=
  A.output_measurable.comp (measurable_fst.prodMk (measurable_answers A f hval hgrad A.budget))

/-- **Averaging over the seed.** If a probability distribution on a function class defeats every
deterministic algorithm with at most `T` queries, with success probability at most `1/12`, then
no randomized algorithm with budget `T` succeeds with probability `2/3` on every member. -/
theorem not_canSolve {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ε : ℝ} {T : ℕ}
    {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (hF : ∀ θ, f θ ∈ F)
    (hval : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2)
    (hgrad : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2)
    (hhard : ∀ A : RandomFOAlg d Unit, A.budget ≤ T →
      ν.real {θ | ‖gradient (f θ) (A.run (f θ) ())‖ ≤ ε} ≤ 1 / 12) :
    ¬ RandFOCanSolve d F ε T := by
  rintro ⟨Ω, mΩ, P, hP, A, hA, hsolve⟩
  have hrun := measurable_run A f hval hgrad
  have hG : MeasurableSet {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} := by
    have h1 : Measurable fun q : Ω × Θ => gradient (f q.2) (A.run (f q.2) q.1) :=
      hgrad.comp (measurable_snd.prodMk hrun)
    exact measurableSet_le h1.norm measurable_const
  have hupper : (P.prod ν) {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} ≤
      ENNReal.ofReal (1 / 12) := by
    rw [Measure.prod_apply hG]
    calc ∫⁻ ω, ν (Prod.mk ω ⁻¹' {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε}) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (1 / 12) ∂P := by
          refine lintegral_mono fun ω => ?_
          have h := hhard (fixSeed A ω) hA
          have hset : Prod.mk ω ⁻¹' {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} =
              {θ | ‖gradient (f θ) ((fixSeed A ω).run (f θ) ())‖ ≤ ε} := by
            ext θ
            show ‖gradient (f θ) (A.run (f θ) ω)‖ ≤ ε ↔
              ‖gradient (f θ) ((fixSeed A ω).run (f θ) ())‖ ≤ ε
            rw [fixSeed_run]
          rw [hset, ← ofReal_measureReal (measure_ne_top ν _)]
          exact ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal (1 / 12) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hlower : ENNReal.ofReal (2 / 3) ≤
      (P.prod ν) {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} := by
    rw [Measure.prod_apply_symm hG]
    calc ENNReal.ofReal (2 / 3) = ∫⁻ _θ, ENNReal.ofReal (2 / 3) ∂ν := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ θ, P ((fun ω => (ω, θ)) ⁻¹'
            {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε}) ∂ν := by
          refine lintegral_mono fun θ => ?_
          obtain ⟨S, -, hPS, hsub⟩ := hsolve (f θ) (hF θ)
          calc ENNReal.ofReal (2 / 3) ≤ ENNReal.ofReal (P.real S) :=
                ENNReal.ofReal_le_ofReal hPS
            _ = P S := ofReal_measureReal (measure_ne_top P S)
            _ ≤ P ((fun ω => (ω, θ)) ⁻¹'
                {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε}) :=
                measure_mono fun ω hω => hsub ω hω
  have h := hlower.trans hupper
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  norm_num at h

/-- A lower bound on the randomized complexity from the impossibility at every smaller budget. -/
theorem le_randFOComplexity {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ε : ℝ} {m : ℕ}
    (h : ∀ n : ℕ, RandFOCanSolve d F ε n → m ≤ n) :
    ((m : ℕ) : WithTop ℕ) ≤ randFOComplexity d F ε := by
  unfold randFOComplexity
  refine le_sInf ?_
  rintro T ⟨n, hn, rfl⟩
  exact_mod_cast h n hn

end yao

/-- A hard distribution for deterministic algorithms with fewer than `T` queries gives the lower
bound `⌈x⌉ ≤ T^rand` for every real `x ≤ T`. -/
theorem complexity_ge {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ε x : ℝ} {T : ℕ}
    (hxT : x ≤ (T : ℝ))
    (hpack : ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ) (_ : IsProbabilityMeasure ν)
      (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2) ∧
      Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) ∧
      (∀ θ, f θ ∈ F) ∧
      ∀ A : RandomFOAlg d Unit, A.budget + 1 ≤ T →
        ν.real {θ | ‖gradient (f θ) (A.run (f θ) ())‖ ≤ ε} ≤ 1 / 12) :
    ((⌈x⌉₊ : ℕ) : WithTop ℕ) ≤ randFOComplexity d F ε := by
  obtain ⟨Θ, mΘ, ν, hν, f, hval, hgrad, hF, hhard⟩ := hpack
  refine le_randFOComplexity fun n hn => ?_
  by_contra hlt
  push Not at hlt
  have h1 : (n : ℝ) < x := Nat.lt_ceil.mp hlt
  have h2 : (n : ℝ) < (T : ℝ) := lt_of_lt_of_le h1 hxT
  have h3 : n < T := by exact_mod_cast h2
  exact not_canSolve ν f hF hval hgrad (fun A hA => hhard A (by omega)) hn

end HOTrap.DIC

/-!
# Block sizes, the tail estimate and the calibration for Theorem 6.5
-/

namespace HOTrap.DIC

open HOTrap.Supplement MeasureTheory

/-- **Block assignment with rounded-up sizes.** If `M ≥ 2 (t + 2) (K + 1)`, the `M` coordinates can
be distributed over the `t + 2` nodes so that node `inl a` gets at least `⌈M / 16⌉ + K` coordinates
and node `inr i` at least `⌈M / (32 (i+1)²)⌉ + K` coordinates. -/
theorem exists_blocks_ceil {t M K : ℕ} (hM : 2 * ((t + 2) * (K + 1)) ≤ M) :
    ∃ (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ),
      (∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x}) ∧
      (∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a)) ∧
      (∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i)) := by
  have hne : Nonempty (Fin 2 ⊕ Fin t) := ⟨Sum.inl 0⟩
  obtain ⟨dd, hdl, hdr⟩ : ∃ dd : Fin 2 ⊕ Fin t → ℕ, (∀ a, dd (Sum.inl a) = ⌈(M : ℝ) / 16⌉₊) ∧
      ∀ i : Fin t, dd (Sum.inr i) = ⌈(M : ℝ) / (32 * (((i : ℕ) : ℝ) + 1) ^ 2)⌉₊ :=
    ⟨Sum.elim (fun _ => ⌈(M : ℝ) / 16⌉₊)
      (fun i => ⌈(M : ℝ) / (32 * (((i : ℕ) : ℝ) + 1) ^ 2)⌉₊), fun _ => rfl, fun _ => rfl⟩
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hl : ∀ a : Fin 2, ((dd (Sum.inl a) + K : ℕ) : ℝ) ≤ (M : ℝ) / 16 + ((K : ℝ) + 1) := by
    intro a
    rw [hdl]
    push_cast
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (M : ℝ) / 16 by positivity)
    linarith
  have hr : ∀ i : Fin t, ((dd (Sum.inr i) + K : ℕ) : ℝ) ≤
      (M : ℝ) / 32 * (1 / (((i : ℕ) : ℝ) + 1) ^ 2) + ((K : ℝ) + 1) := by
    intro i
    rw [hdr]
    push_cast
    have h0 : (0 : ℝ) ≤ (M : ℝ) / (32 * (((i : ℕ) : ℝ) + 1) ^ 2) := by positivity
    have h := Nat.ceil_lt_add_one h0
    have e : (M : ℝ) / (32 * (((i : ℕ) : ℝ) + 1) ^ 2) =
        (M : ℝ) / 32 * (1 / (((i : ℕ) : ℝ) + 1) ^ 2) := by
      field_simp
    linarith
  have hsum : ∑ x, (dd x + K) ≤ M := by
    have hreal : ((∑ x, (dd x + K) : ℕ) : ℝ) ≤ (M : ℝ) := by
      rw [Fintype.sum_sum_type, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have h1 : ∑ a : Fin 2, ((dd (Sum.inl a) + K : ℕ) : ℝ) ≤
          ∑ _a : Fin 2, ((M : ℝ) / 16 + ((K : ℝ) + 1)) := Finset.sum_le_sum fun a _ => hl a
      have h2 : ∑ i : Fin t, ((dd (Sum.inr i) + K : ℕ) : ℝ) ≤
          ∑ i : Fin t, ((M : ℝ) / 32 * (1 / (((i : ℕ) : ℝ) + 1) ^ 2) + ((K : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ => hr i
      have h3 : ∑ i : Fin t, ((M : ℝ) / 32 * (1 / (((i : ℕ) : ℝ) + 1) ^ 2) + ((K : ℝ) + 1)) =
          (M : ℝ) / 32 * ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2 + t * ((K : ℝ) + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1) ^ 2) t]
        simp
        ring
      have h4 := dn_sum_inv_sq_le_two t
      have h5 : (M : ℝ) / 32 * ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2 ≤ (M : ℝ) / 32 * 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : ∑ _a : Fin 2, ((M : ℝ) / 16 + ((K : ℝ) + 1)) =
          2 * ((M : ℝ) / 16 + ((K : ℝ) + 1)) := by
        simp
        ring
      have h7 : ((2 * ((t + 2) * (K + 1)) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      push_cast at h7
      rw [h3] at h2
      rw [h6] at h1
      nlinarith
    exact_mod_cast hreal
  obtain ⟨blk, hblk⟩ := dn_exists_blk (fun x => dd x + K) hsum
  refine ⟨blk, dd, hblk, fun a => ?_, fun i => ?_⟩
  · rw [hdl]
    exact Nat.le_ceil _
  · rw [hdr]
    exact Nat.le_ceil _

/-- The Gaussian failure probability of the single phase is at most `1 / 12` once
`M ≥ 512 t² log (24 (t + 2))`. -/
theorem tail65 {t M : ℕ} (ht : 1 ≤ t)
    (hM : 512 * (t : ℝ) ^ 2 * Real.log (24 * ((t : ℝ) + 2)) ≤ (M : ℝ))
    (dd : Fin 2 ⊕ Fin t → ℕ) (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i)) :
    Real.exp (-(M : ℝ) / 8) + ∑ x, Real.exp (-(dd x : ℝ) / 16) ≤ 1 / 12 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hQpos : (0 : ℝ) < 24 * ((t : ℝ) + 2) := by positivity
  have hE : Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) ≤ 1 / (24 * ((t : ℝ) + 2)) := by
    have h2 : Real.log (24 * ((t : ℝ) + 2)) ≤ (M : ℝ) / (512 * (t : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2)))
        ≤ Real.exp (-Real.log (24 * ((t : ℝ) + 2))) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (24 * ((t : ℝ) + 2)) := by
          rw [Real.exp_neg, Real.exp_log hQpos, one_div]
  -- every exponential is at most `E = exp (-M / (512 t²))`
  have hE0 : Real.exp (-(M : ℝ) / 8) ≤ Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
    apply Real.exp_le_exp.mpr
    have h : (M : ℝ) / (512 * (t : ℝ) ^ 2) ≤ (M : ℝ) / 8 :=
      div_le_div_of_nonneg_left hM0 (by norm_num) (by linarith)
    linarith
  have hEx : ∀ x, Real.exp (-(dd x : ℝ) / 16) ≤ Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
    intro x
    apply Real.exp_le_exp.mpr
    rcases x with a | i
    · have h : (M : ℝ) / (512 * (t : ℝ) ^ 2) ≤ (M : ℝ) / 256 :=
        div_le_div_of_nonneg_left hM0 (by norm_num) (by linarith)
      have := hw0 a
      linarith
    · have hi : ((i : ℕ) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq : (((i : ℕ) : ℝ) + 1) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
      have h : (M : ℝ) / (32 * (t : ℝ) ^ 2) ≤ (M : ℝ) / (32 * (((i : ℕ) : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left hM0 (by positivity) (by linarith)
      have h' : (M : ℝ) / (512 * (t : ℝ) ^ 2) = (M : ℝ) / (32 * (t : ℝ) ^ 2) / 16 := by
        field_simp
        ring
      have := hw1 i
      linarith
  have hsum : ∑ x, Real.exp (-(dd x : ℝ) / 16) ≤
      ((2 : ℝ) + t) * Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
    calc ∑ x, Real.exp (-(dd x : ℝ) / 16)
        ≤ ∑ _x : Fin 2 ⊕ Fin t, Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun x _ => hEx x
      _ = ((2 : ℝ) + t) * Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
          simp
  generalize Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) = E at *
  have h1 : ((t : ℝ) + 3) * E ≤ ((t : ℝ) + 3) * (1 / (24 * ((t : ℝ) + 2))) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h2 : ((t : ℝ) + 3) * (1 / (24 * ((t : ℝ) + 2))) ≤ 1 / 12 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem log_96_le : Real.log 96 ≤ 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  rw [h1]
  calc (96 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5

/-- The numerical dimension conditions in terms of the scale `X ≥ 1`: with `T = ⌈X^b⌉` and
`b ≤ 2`, a dimension of order `X^(2b+1)` suffices. -/
theorem dim65 {X b : ℝ} (hX : 1 ≤ X) (hb0 : 0 ≤ b) (hb2 : b ≤ 2) {T d : ℕ}
    (hT : T = ⌈X ^ b⌉₊) (hd : 10240 * X ^ (2 * b + 1) ≤ (d : ℝ)) :
    1 ≤ T ∧ 2 * ((T + 2) * (3 * T + 1)) ≤ d ∧
      512 * (T : ℝ) ^ 2 * Real.log (24 * ((T : ℝ) + 2)) ≤ (d : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hy1 : 1 ≤ X ^ b := Real.one_le_rpow hX hb0
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact Nat.one_le_ceil_iff.mpr (by linarith)
  have hTle : (T : ℝ) ≤ 2 * X ^ b := by
    rw [hT]
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X ^ b by linarith)
    linarith
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have e2b : X ^ (2 * b) = (X ^ b) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  have hsq : (T : ℝ) ^ 2 ≤ 4 * X ^ (2 * b) := by
    rw [e2b]
    nlinarith
  have hpow1 : X ^ (2 * b + 1) = X ^ (2 * b) * X := by
    rw [Real.rpow_add hX0, Real.rpow_one]
  have hX2b : 1 ≤ X ^ (2 * b) := Real.one_le_rpow hX (by linarith)
  have hlog0 : 0 ≤ Real.log (24 * ((T : ℝ) + 2)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (24 * ((T : ℝ) + 2)) ≤ 5 * X := by
    have h1 : 24 * ((T : ℝ) + 2) ≤ 96 * X ^ b := by linarith
    have h2 : Real.log (24 * ((T : ℝ) + 2)) ≤ Real.log (96 * X ^ b) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (96 * X ^ b) = Real.log 96 + b * Real.log X := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX0]
    have h4 := log_96_le
    have h5 : Real.log X ≤ X - 1 := Real.log_le_sub_one_of_pos hX0
    have h6 : 0 ≤ Real.log X := Real.log_nonneg hX
    have h7 : b * Real.log X ≤ 2 * (X - 1) := by nlinarith
    linarith
  refine ⟨hT1, ?_, ?_⟩
  · have h1 : ((2 * ((T + 2) * (3 * T + 1)) : ℕ) : ℝ) ≤ (d : ℝ) := by
      push_cast
      have h2 : 2 * (((T : ℝ) + 2) * (3 * (T : ℝ) + 1)) ≤ 24 * (T : ℝ) ^ 2 := by nlinarith
      have h3 : X ^ (2 * b) ≤ X ^ (2 * b) * X := by nlinarith
      rw [hpow1] at hd
      nlinarith
    exact_mod_cast h1
  · have h1 : (T : ℝ) ^ 2 * Real.log (24 * ((T : ℝ) + 2)) ≤ 4 * X ^ (2 * b) * (5 * X) :=
      mul_le_mul hsq hlog hlog0 (by positivity)
    rw [hpow1] at hd
    nlinarith

/-- **The hard family gives the lower bound.** -/
theorem hard65 {d p : ℕ} (hp : 2 ≤ p) {Δ Lp ε x : ℝ} (hΔ : 0 < Δ) (hLp : 0 < Lp) (hε : 0 < ε)
    {T : ℕ} (hT1 : 1 ≤ T) (hxT : x ≤ (T : ℝ)) (hd1 : 2 * ((T + 2) * (3 * T + 1)) ≤ d)
    (hd2 : 512 * (T : ℝ) ^ 2 * Real.log (24 * ((T : ℝ) + 2)) ≤ (d : ℝ)) :
    ((⌈x⌉₊ : ℕ) : WithTop ℕ) ≤ randFOComplexity d (HardClassP d p Δ Lp) ε ∧
      ((⌈x⌉₊ : ℕ) : WithTop ℕ) ≤
        randFOComplexity d (SmoothCoercivePart (HardClassP d p Δ Lp)) ε := by
  obtain ⟨blk, dd, hdd, hw0, hw1⟩ := exists_blocks_ceil (t := T) (M := d) (K := 3 * T) hd1
  have htail := tail65 hT1 hd2 dd hw0 hw1
  have ha : 0 < Δ / 7200 := by positivity
  have hc : 0 < 7200 * ε / Δ := by positivity
  have hac : Δ / 7200 * (7200 * ε / Δ) = ε := by
    field_simp
  have hgap : Δ / 7200 * (120 ^ 2 / 2) ≤ Δ := by
    have e : Δ / 7200 * (120 ^ 2 / 2) = Δ := by ring
    exact e.le
  have hmul : 3 * T + 1 ≤ (T + 2) * (3 * T + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hd0 : 0 < d := by omega
  have hK : 3 * T ≤ d := by omega
  have hmem : ∀ θ, qinst (Δ / 7200) (7200 * ε / Δ) blk θ ∈
      SmoothCoercivePart (HardClassP d p Δ Lp) :=
    fun θ => qinst_mem blk ha hc hp hLp.le hgap θ
  have hhard : ∀ A : RandomFOAlg d Unit, A.budget + 1 ≤ T →
      (phaseLaw d).real {θ | ‖gradient (qinst (Δ / 7200) (7200 * ε / Δ) blk θ)
        (A.run (qinst (Δ / 7200) (7200 * ε / Δ) blk θ) ())‖ ≤ ε} ≤ 1 / 12 :=
    fun A hA => qinst_prob blk dd hd0 hK hdd hw0 hw1 htail hac hε A (by omega) (by omega)
  exact ⟨complexity_ge hxT ⟨PInst d, inferInstance, phaseLaw d, inferInstance,
      qinst (Δ / 7200) (7200 * ε / Δ) blk, measurable_qinst _ _ blk,
      measurable_gradient_qinst _ _ blk, fun θ => (hmem θ).1, hhard⟩,
    complexity_ge hxT ⟨PInst d, inferInstance, phaseLaw d, inferInstance,
      qinst (Δ / 7200) (7200 * ε / Δ) blk, measurable_qinst _ _ blk,
      measurable_gradient_qinst _ _ blk, hmem, hhard⟩⟩

/-- One branch of Theorem 6.5: with the scale `X = D / ε ≥ 1`, rate exponent `b ≤ 2` and
dimension exponent `a ≥ 2 b + 1`. -/
theorem branch65 {d p : ℕ} (hp : 2 ≤ p) {Δ Lp ε D b a : ℝ} (hΔ : 0 < Δ) (hLp : 0 < Lp)
    (hε : 0 < ε) (hacc : ε ≤ D) (hb0 : 0 ≤ b) (hb2 : b ≤ 2) (hab : 2 * b + 1 ≤ a)
    (hd : 10240 * Real.rpow (D / ε) a ≤ (d : ℝ)) :
    ((⌈1 * Real.rpow (D / ε) b⌉₊ : ℕ) : WithTop ℕ) ≤
        randFOComplexity d (HardClassP d p Δ Lp) ε ∧
      ((⌈1 * Real.rpow (D / ε) b⌉₊ : ℕ) : WithTop ℕ) ≤
        randFOComplexity d (SmoothCoercivePart (HardClassP d p Δ Lp)) ε := by
  have hX : 1 ≤ D / ε := (one_le_div hε).mpr hacc
  have hpow : (D / ε) ^ (2 * b + 1) ≤ (D / ε) ^ a := Real.rpow_le_rpow_of_exponent_le hX hab
  have hd' : 10240 * (D / ε) ^ (2 * b + 1) ≤ (d : ℝ) := by
    have h : 10240 * (D / ε) ^ a ≤ (d : ℝ) := hd
    linarith
  obtain ⟨hT1, hd1, hd2⟩ := dim65 hX hb0 hb2 (T := ⌈(D / ε) ^ b⌉₊) rfl hd'
  have hxT : 1 * Real.rpow (D / ε) b ≤ ((⌈(D / ε) ^ b⌉₊ : ℕ) : ℝ) := by
    rw [one_mul]
    exact Nat.le_ceil _
  exact hard65 hp hΔ hLp hε hT1 hxT hd1 hd2

end HOTrap.DIC

open HOTrap HOTrap.Supplement HOTrap.DIC

theorem solution (p : ℕ) (hp : 2 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Δ Lp ε : ℝ, 0 < Δ → 0 < Lp → 0 < ε →
        ε ≤ c * Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) *
          Real.rpow Lp (1 / ((p : ℝ) + 1)) →
        (p = 2 → ∀ d : ℕ,
          C * Real.rpow
              ((Real.rpow Δ (2 / 3 : ℝ) * Real.rpow Lp (1 / 3 : ℝ)) / ε) 5 ≤ (d : ℝ) →
          ((⌈c * Real.rpow
              ((Real.rpow Δ (2 / 3 : ℝ) * Real.rpow Lp (1 / 3 : ℝ)) / ε)
                (7 / 4 : ℝ)⌉₊ : ℕ) : WithTop ℕ) ≤
              randFOComplexity d (HardClassP d 2 Δ Lp) ε ∧
          ((⌈c * Real.rpow
              ((Real.rpow Δ (2 / 3 : ℝ) * Real.rpow Lp (1 / 3 : ℝ)) / ε)
                (7 / 4 : ℝ)⌉₊ : ℕ) : WithTop ℕ) ≤
              randFOComplexity d (SmoothCoercivePart (HardClassP d 2 Δ Lp)) ε) ∧
        (3 ≤ p → ∀ d : ℕ,
          C * Real.rpow
              ((Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) *
                Real.rpow Lp (1 / ((p : ℝ) + 1))) / ε)
              (13 / 3 + 1 / (p : ℝ)) ≤ (d : ℝ) →
          ((⌈c * Real.rpow
              ((Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) *
                Real.rpow Lp (1 / ((p : ℝ) + 1))) / ε) (5 / 3 : ℝ)⌉₊ : ℕ) :
                WithTop ℕ) ≤ randFOComplexity d (HardClassP d p Δ Lp) ε ∧
          ((⌈c * Real.rpow
              ((Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) *
                Real.rpow Lp (1 / ((p : ℝ) + 1))) / ε) (5 / 3 : ℝ)⌉₊ : ℕ) :
                WithTop ℕ) ≤
            randFOComplexity d (SmoothCoercivePart (HardClassP d p Δ Lp)) ε) := by
  refine ⟨1, 10240, one_pos, by norm_num, fun Δ Lp ε hΔ hLp hε hacc =>
    ⟨fun h2 d hd => ?_, fun _ d hd => ?_⟩⟩
  · subst h2
    have e1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
    have e2 : 1 / (((2 : ℕ) : ℝ) + 1) = 1 / 3 := by norm_num
    rw [e1, e2, one_mul] at hacc
    exact branch65 le_rfl hΔ hLp hε hacc (by norm_num) (by norm_num) (by norm_num) hd
  · rw [one_mul] at hacc
    have hp0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    exact branch65 hp hΔ hLp hε hacc (by norm_num) (by norm_num) (by linarith) hd
