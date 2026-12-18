-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarJet_bounds_of_chart_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T10:20:48.329147+00:00
-- url     : https://prove2.me/submissions/3e56d386-c385-4278-a588-055e10ec1e1b

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_0e.hex_a8.Thm_FiniteEnergyPlane_exists_contDiffAt_graphDbarJet_eq_comp_twoJet
import Theorems.hex_7f.hex_c1.Thm_DbarRegularity_exists_bound_iteratedFDeriv_comp_of_isCompact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace UJM

abbrev L1 := ℂ [×1]→L[ℝ] ℂ
abbrev L2 := ℂ [×2]→L[ℝ] ℂ
abbrev AA := ℂ × ℂ →L[ℝ] V 1
abbrev BB := ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1
instance instAAn : NormedAddCommGroup AA := inferInstance
instance instAAs : NormedSpace ℝ AA := inferInstance
instance instBBn : NormedAddCommGroup BB := inferInstance
instance instBBs : NormedSpace ℝ BB := inferInstance
abbrev TT := V 1 × AA × BB
abbrev EE := (ℂ × L1) × L2

lemma bijective_of_bound {A : AA} {C : ℝ} (h : ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖A v‖) :
    Function.Bijective A := by
  have hinj : Function.Injective A := by
    intro v w hvw
    have h1 := h (v - w)
    rw [map_sub, hvw, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  refine ⟨hinj, ?_⟩
  have hfr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex, V]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr (f := (A : ℂ × ℂ →ₗ[ℝ] V 1))).1
    hinj

/-- The jet `(Φ, DΦ, D²Φ)` of a chart. -/
def jet3 (Φ : ℂ × ℂ → V 1) (q : ℂ × ℂ) : TT :=
  (Φ q, fderiv ℝ Φ q, fderiv ℝ (fderiv ℝ Φ) q)

lemma norm_iteratedFDeriv_jet3_le (Φ : ℂ × ℂ → V 1) (q : ℂ × ℂ) (hΦ : ContDiffAt ℝ 5 Φ q)
    (C : ℝ) (hC : ∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φ q‖ ≤ C) (i : ℕ) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (jet3 Φ) q‖ ≤ C := by
  have h1 : ContDiffAt ℝ 4 (fderiv ℝ Φ) q := hΦ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 3 (fderiv ℝ (fderiv ℝ Φ)) q := h1.fderiv_right (by norm_num)
  have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  have e1 : iteratedFDeriv ℝ i (jet3 Φ) q = (iteratedFDeriv ℝ i Φ q).prod
      (iteratedFDeriv ℝ i (fun q => (fderiv ℝ Φ q, fderiv ℝ (fderiv ℝ Φ) q)) q) :=
    iteratedFDeriv_prodMk (hΦ.of_le (by norm_num)) ((h1.of_le (by norm_num)).prodMk h2) hi'
  have e2 : iteratedFDeriv ℝ i (fun q => (fderiv ℝ Φ q, fderiv ℝ (fderiv ℝ Φ) q)) q =
      (iteratedFDeriv ℝ i (fderiv ℝ Φ) q).prod (iteratedFDeriv ℝ i (fderiv ℝ (fderiv ℝ Φ)) q) :=
    iteratedFDeriv_prodMk (h1.of_le (by norm_num)) h2 hi'
  rw [e1, e2, ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
  refine max_le (hC i (by omega)) (max_le ?_ ?_)
  · rw [norm_iteratedFDeriv_fderiv]; exact hC _ (by omega)
  · rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]; exact hC _ (by omega)

lemma infty_ge (k : ℕ) : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

def Gp (𝔊 : Λ × V 1 × AA × BB × L1 × L2 → ℂ × L1) (x : Λ × TT × EE) : ℂ × L1 :=
  𝔊 (x.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2, x.2.2.1.2, x.2.2.2)

def Kset (C : ℝ) : Set TT := {t | C⁻¹ ≤ ‖t.1‖ ∧ ‖t.1‖ ≤ C ∧ ‖t.2.1‖ ≤ C ∧
    (∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖t.2.1 v‖) ∧ ‖t.2.2‖ ≤ C}

lemma isCompact_Kset (C : ℝ) : IsCompact (Kset C) := by
  have hcl : IsClosed (Kset C) := by
    have e : Kset C = {t : TT | C⁻¹ ≤ ‖t.1‖} ∩ ({t : TT | ‖t.1‖ ≤ C} ∩ ({t : TT | ‖t.2.1‖ ≤ C} ∩
        ((⋂ v : ℂ × ℂ, {t : TT | ‖v‖ ≤ C * ‖t.2.1 v‖}) ∩ {t : TT | ‖t.2.2‖ ≤ C}))) := by
      ext t; simp [Kset]
    rw [e]
    have c1 : Continuous fun t : TT => ‖t.1‖ := continuous_norm.comp continuous_fst
    have c2 : Continuous fun t : TT => ‖t.2.1‖ := continuous_norm.comp continuous_snd.fst
    have c3 : Continuous fun t : TT => ‖t.2.2‖ := continuous_norm.comp continuous_snd.snd
    refine (isClosed_le continuous_const c1).inter
      ((isClosed_le c1 continuous_const).inter
      ((isClosed_le c2 continuous_const).inter
      ((isClosed_iInter fun v => isClosed_le continuous_const ?_).inter
      (isClosed_le c3 continuous_const))))
    exact continuous_const.mul
      (continuous_norm.comp (continuous_snd.fst.clm_apply continuous_const))
  refine isCompact_of_isClosed_isBounded hcl
    ((isBounded_closedBall (x := (0 : TT)) (r := C)).subset fun t ht => ?_)
  rw [mem_closedBall_zero_iff]
  obtain ⟨-, h1, h2, -, h3⟩ := ht
  exact norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, h3⟩⟩

def πb (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] : Λ × EE →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
    ((ContinuousLinearMap.fst ℝ ℂ L1).comp ((ContinuousLinearMap.fst ℝ (ℂ × L1) L2).comp
      (ContinuousLinearMap.snd ℝ Λ EE)))

lemma πb_apply (w : Λ × EE) : πb Λ w = (0, w.2.1.1) := rfl

lemma norm_πb_le : ‖πb Λ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [πb_apply, one_mul]
  refine norm_prod_le_iff.2 ⟨by simp, ?_⟩
  exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))

theorem main (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0}))
    (p₀ : Λ) (r C : ℝ) (hr : 0 < r) :
    ∃ δ > 0, ∃ M : ℝ, ∀ Φ : ℂ × ℂ → V 1,
      (∀ b ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ Φ (0, b) ∧
        (∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φ (0, b)‖ ≤ C) ∧ C⁻¹ ≤ ‖Φ (0, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Φ (0, b) v‖) →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jt w.1) ∅ 0 w.2.1.1 w.2.1.2 w.2.2) x‖ ≤ M := by
  -- degenerate constants: no chart satisfies the hypotheses
  rcases le_or_gt C 0 with hC | hC
  · refine ⟨1, one_pos, 0, fun Φ hΦ => ?_⟩
    exfalso
    obtain ⟨-, -, -, hinj⟩ := hΦ 0 (mem_ball_self hr)
    have h1 := hinj ((1 : ℂ), (0 : ℂ))
    have h2 : C * ‖fderiv ℝ Φ (0, 0) ((1 : ℂ), (0 : ℂ))‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg _)
    have h3 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    linarith
  obtain ⟨𝔊, h𝔊s, h𝔊eq⟩ := exists_contDiffAt_graphDbarJet_eq_comp_twoJet Jt hJt
  have hGK : ∀ t ∈ Kset C, ContDiffAt ℝ (3 : ℕ) (Gp 𝔊) (p₀, t, ((0 : ℂ × L1), (0 : L2))) := by
    intro t ht
    obtain ⟨h0, -, -, hinj, -⟩ := ht
    have hy : t.1 ≠ 0 := by
      intro h; rw [h, norm_zero] at h0; exact (inv_pos.2 hC).not_ge h0
    have h1 : ContDiffAt ℝ ∞ 𝔊 (p₀, t.1, t.2.1, t.2.2, ((0 : ℂ × L1), (0 : L2)).1.2,
        ((0 : ℂ × L1), (0 : L2)).2) :=
      h𝔊s _ hy (bijective_of_bound hinj)
    have hlin : ContDiffAt ℝ ∞ (fun x : Λ × TT × EE =>
        (x.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2, x.2.2.1.2, x.2.2.2))
        (p₀, t, ((0 : ℂ × L1), (0 : L2))) := by fun_prop
    have h2 := ContDiffAt.comp (g := 𝔊) (p₀, t, ((0 : ℂ × L1), (0 : L2))) h1 hlin
    exact h2.of_le (infty_ge 3)
  obtain ⟨δ₁, hδ₁, M, hM⟩ :=
    DbarRegularity.exists_bound_iteratedFDeriv_comp_of_isCompact (Gp 𝔊) 3 (Kset C)
      (isCompact_Kset C) p₀ ((0 : ℂ × L1), (0 : L2)) hGK C
  refine ⟨min δ₁ r, lt_min hδ₁ hr, M, ?_⟩
  intro Φ hΦ x hx m hm
  have hx' : dist x (p₀, ((0 : ℂ × L1), (0 : L2))) < min δ₁ r := hx
  have hbx : x.2.1.1 ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right]
    have : ‖x.2.1.1‖ ≤ dist x (p₀, ((0 : ℂ × L1), (0 : L2))) := by
      rw [dist_eq_norm]
      have e : x.2.1.1 = (x - (p₀, ((0 : ℂ × L1), (0 : L2)))).2.1.1 := by simp
      rw [e]
      exact (norm_fst_le _).trans ((norm_fst_le _).trans (norm_snd_le _))
    exact lt_of_le_of_lt this (lt_of_lt_of_le hx' (min_le_right _ _))
  set j : Λ × EE → TT := fun w => jet3 Φ (πb Λ w) with hj
  -- the jet is `G'` composed with the chart jet near `x`
  have hev : (fun w : Λ × (ℂ × L1) × L2 =>
      graphDbarJet Φ (Jt w.1) ∅ 0 w.2.1.1 w.2.1.2 w.2.2) =ᶠ[𝓝 x]
      fun w : Λ × EE => Gp 𝔊 (w.1, j w, w.2) := by
    have hopen : IsOpen {w : Λ × EE | w.2.1.1 ∈ ball (0 : ℂ) r} :=
      isOpen_ball.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hbx] with w hw
    obtain ⟨hs, hb, hlow, hinj⟩ := hΦ _ hw
    have hne : Φ (0, w.2.1.1) ≠ 0 := by
      intro h; rw [h, norm_zero] at hlow; exact (inv_pos.2 hC).not_ge hlow
    exact h𝔊eq Φ w.1 0 w.2.1.1 w.2.1.2 w.2.2 (hs.of_le (infty_ge 2)) hne
      (bijective_of_bound hinj)
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  -- properties of the inner map `j` at `x`
  obtain ⟨hs, hb, hlow, hinj⟩ := hΦ _ hbx
  have hq : πb Λ x = (0, x.2.1.1) := πb_apply x
  have hs5 : ContDiffAt ℝ 5 Φ (πb Λ x) := by rw [hq]; exact hs.of_le (infty_ge 5)
  have hjet : ContDiffAt ℝ 3 (jet3 Φ) (πb Λ x) := by
    have h1 : ContDiffAt ℝ 4 (fderiv ℝ Φ) (πb Λ x) := hs5.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 3 (fderiv ℝ (fderiv ℝ Φ)) (πb Λ x) := h1.fderiv_right (by norm_num)
    exact (hs5.of_le (by norm_num)).prodMk ((h1.of_le (by norm_num)).prodMk h2)
  have hjc : ContDiffAt ℝ (3 : ℕ) j x := hjet.comp x (πb Λ).contDiff.contDiffAt
  have hjK : j x ∈ Kset C := by
    show jet3 Φ (πb Λ x) ∈ Kset C
    rw [hq]
    refine ⟨hlow, ?_, ?_, hinj, ?_⟩
    · have := hb 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
    · have := hb 1 (by norm_num); rwa [norm_iteratedFDeriv_one] at this
    · have := hb 2 (by norm_num)
      rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_zero] at this
  have hjD : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i j x‖ ≤ C := by
    intro i _ hi
    -- an open set on which the chart is `C⁵`
    set O5 : Set (ℂ × ℂ) := {q | ContDiffAt ℝ 5 Φ q} with hO5
    have hO5o : IsOpen O5 := isOpen_iff_mem_nhds.2 fun q hq =>
      (show ContDiffAt ℝ 5 Φ q from hq).eventually (by simp)
    have hjetO : ContDiffOn ℝ 3 (jet3 Φ) O5 := fun q hq => by
      have hq5 : ContDiffAt ℝ 5 Φ q := hq
      have h1 : ContDiffAt ℝ 4 (fderiv ℝ Φ) q := hq5.fderiv_right (by norm_num)
      have h2 : ContDiffAt ℝ 3 (fderiv ℝ (fderiv ℝ Φ)) q := h1.fderiv_right (by norm_num)
      exact ((hq5.of_le (by norm_num)).prodMk ((h1.of_le (by norm_num)).prodMk h2)).contDiffWithinAt
    have hxO : πb Λ x ∈ O5 := hs5
    have hpre : IsOpen (πb Λ ⁻¹' O5) := hO5o.preimage (πb Λ).continuous
    have e := (πb Λ).iteratedFDerivWithin_comp_right hjetO hO5o.uniqueDiffOn hpre.uniqueDiffOn hxO
      (i := i) (by exact_mod_cast hi)
    rw [iteratedFDerivWithin_of_isOpen i hpre hxO, iteratedFDerivWithin_of_isOpen i hO5o hxO] at e
    have e' : iteratedFDeriv ℝ i j x =
        (iteratedFDeriv ℝ i (jet3 Φ) (πb Λ x)).compContinuousLinearMap fun _ => πb Λ := e
    rw [e']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _k : Fin i, ‖πb Λ‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => (πb Λ).opNorm_nonneg) (fun _ _ => norm_πb_le)
    have hb' : ∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φ (πb Λ x)‖ ≤ C := by rw [hq]; exact hb
    have hJ := norm_iteratedFDeriv_jet3_le Φ (πb Λ x) hs5 C hb' i hi
    calc ‖iteratedFDeriv ℝ i (jet3 Φ) (πb Λ x)‖ * ∏ _k : Fin i, ‖πb Λ‖
        ≤ ‖iteratedFDeriv ℝ i (jet3 Φ) (πb Λ x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hJ
  have hxb : x ∈ ball (p₀, ((0 : ℂ × L1), (0 : L2))) δ₁ := lt_of_lt_of_le hx' (min_le_left _ _)
  exact hM j x hxb hjc hjK hjD m hm

end UJM

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0}))
    (p₀ : Λ) (r C : ℝ) (hr : 0 < r) :
    ∃ δ > 0, ∃ M : ℝ, ∀ Φ : ℂ × ℂ → V 1,
      (∀ b ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ Φ (0, b) ∧
        (∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φ (0, b)‖ ≤ C) ∧ C⁻¹ ≤ ‖Φ (0, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Φ (0, b) v‖) →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jt w.1) ∅ 0 w.2.1.1 w.2.1.2 w.2.2) x‖ ≤ M :=
  UJM.main Jt hJt p₀ r C hr
