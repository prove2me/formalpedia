-- Prove2me | solution 2 for PositivityTheory.RgHe3.casimir_bound_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T22:43:44.609664+00:00
-- url     : https://prove2.me/submissions/cbedb9b8-c277-406f-a47b-d432c94506db

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open CasimirBoundOperators
set_option maxHeartbeats 1000000
theorem cas_central_aux {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : Fin m → Fin m → Module.End ℂ M) (hE : IsGlRep E) (c d : Fin m) :
    casimir E * E c d = E c d * casimir E := by
  rw [← sub_eq_zero]
  unfold casimir
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ a, (∑ b, E a b * E b a) * E c d - E c d * ∑ b, E a b * E b a =
      ∑ b, (E a b * (E b a * E c d - E c d * E b a) + (E a b * E c d - E c d * E a b) * E b a) := by
    intro a
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    noncomm_ring
  have hE' : ∀ a b c d : Fin m, E a b * E c d - E c d * E a b =
      (if b = c then E a d else 0) - (if d = a then E c b else 0) := hE
  simp only [h1, hE']
  simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e1 : (∑ x, ∑ x_1, if x = c then E x x_1 * E x_1 d else 0) = ∑ x_1, E c x_1 * E x_1 d := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have e2 : (∑ x, ∑ x_1, if d = x then E c x_1 * E x_1 x else 0) = ∑ x_1, E c x_1 * E x_1 d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [e1, e2]
  abel

theorem jm_sq_aux {m : ℕ} (ε : Fin m → Bool) : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
  ext i j
  simp only [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem ujset_aux {m : ℕ} (ε : Fin m → Bool) (g : Matrix (Fin m) (Fin m) ℂ) (hg : g ∈ UJset ε) :
    IsUnit g.det ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ UJset ε := by
  have h : gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε := hg
  have hJ := jm_sq_aux ε
  have hdJ : (Formalism.REAL.Jm ε).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hJ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdg : g.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero] at this
    exact hdJ this.symm
  have hu : IsUnit g.det := isUnit_iff_ne_zero.2 hdg
  refine ⟨hu, Matrix.mul_nonsing_inv g hu, Matrix.nonsing_inv_mul g hu, ?_⟩
  show (g⁻¹)ᴴ * Formalism.REAL.Jm ε * g⁻¹ = Formalism.REAL.Jm ε
  conv_lhs => rw [← h]
  rw [show (g⁻¹)ᴴ * (gᴴ * Formalism.REAL.Jm ε * g) * g⁻¹ =
      ((g * g⁻¹)ᴴ) * Formalism.REAL.Jm ε * (g * g⁻¹) by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_nonsing_inv g hu, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem adj_rep_aux {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)} (hρ : IsURepOn (UJset ε) ρ)
    (g : Matrix (Fin m) (Fin m) ℂ) (hg : g ∈ UJset ε) :
    ContinuousLinearMap.adjoint (ρ g) = ρ g⁻¹ := by
  obtain ⟨_, h1, h2, hi⟩ := ujset_aux ε g hg
  have hcomp : ∀ x, ρ g (ρ g⁻¹ x) = x := by
    intro x
    have := hρ.1.2 g hg g⁻¹ hi
    rw [h1, hρ.1.1] at this
    exact (congrArg (fun T : H →L[ℂ] H => T x) this).symm
  let L : H →ₗᵢ[ℂ] H := { toLinearMap := (ρ g).toLinearMap, norm_map' := hρ.2.1 g hg }
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have := L.inner_map_map (ρ g⁻¹ x) y
  simp only [L, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe] at this
  rw [hcomp] at this
  exact this.symm

theorem comm_cas_aux {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (ε : Fin m → Bool)
    (E : Fin m → Fin m → Module.End ℂ M) (A : Module.End ℂ M) (hA : ∀ a b x, A (E a b x) = E a b (A x)) (x : M) :
    A (casimir E x) = casimir E (A x) ∧ A (casimirK ε E x) = casimirK ε E (A x) := by
  constructor
  · simp only [casimir, LinearMap.sum_apply, map_sum, Module.End.mul_apply, hA]
  · simp only [casimirK, LinearMap.sum_apply, map_sum, Module.End.mul_apply, hA]

theorem actM_single_aux2 {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : Fin m → Fin m → Module.End ℂ M) (i j : Fin m) :
    actM E (Matrix.single i j 1) = E i j := by
  unfold actM
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
  · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [Matrix.single_apply, Ne.symm ha]
  · simp
theorem solution : SqId → Markov → PosNeg → Inv → Commutant → AdEq → CasAd → Cut := by
  intro hSq hMk hPN hInv hCom hAd hCas
  intro n ε H _ _ _ ρ hρ hDense ν κ S y hS hGood hy
  have hDer : IsDerivedOn ε ρ (smD ε ρ) (smE ε ρ) :=
    ((exists_smoothDerived ε ρ).choose_spec.choose_spec.2 hρ).2
  have hGl := hDer.glRep
  have hIU := ReciprocityTheory.ChartRestriction.DS.isInfUnitary_of_isDerivedOn hρ hDer
  have hSqE := hSq n ε (smD ε ρ) (smE ε ρ) hGl hIU
  set R : ℝ := 2 * S with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  set Ω := casimir (smE ε ρ) with hΩ
  set u := uOp Ω κ with hu
  set B := bOp Ω κ R with hB
  have hux : ∀ x, u x = (κ : ℂ) • x - Ω x := fun x => rfl
  have hBx : ∀ x, B x = x + (((R ^ 2)⁻¹ : ℝ) : ℂ) • u (u x) := fun x => rfl
  have hΩs : ∀ x z, ⟪Ω x, z⟫_ℂ = ⟪x, Ω z⟫_ℂ := fun x z => (hSqE x).2.2 z
  have hus : ∀ x z, ⟪u x, z⟫_ℂ = ⟪x, u z⟫_ℂ := by
    intro x z
    rw [hux, hux, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩs, Complex.conj_ofReal]
  have hBs : ∀ x z, ⟪B x, z⟫_ℂ = ⟪x, B z⟫_ℂ := by
    intro x z
    rw [hBx, hBx, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hus, hus,
      Complex.conj_ofReal]
  have hBre : ∀ x, (⟪B x, x⟫_ℂ).re = ‖x‖ ^ 2 + (R ^ 2)⁻¹ * ‖u x‖ ^ 2 := by
    intro x
    rw [hBx, inner_add_left, inner_smul_left, hus, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
    have e1 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq x
    have e2 : (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2 := by rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq (u x)
    rw [e1, e2]
  have hBn : ∀ x, ‖x‖ ≤ ‖B x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have h1 := hBre x
    have h2 : (⟪B x, x⟫_ℂ).re ≤ ‖B x‖ * ‖x‖ := by
      rw [← RCLike.re_to_complex]; exact re_inner_le_norm _ _
    have h3 : 0 ≤ (R ^ 2)⁻¹ * ‖u x‖ ^ 2 := by positivity
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
    nlinarith
  -- operators commuting with all E commute with Ω, u, B
  have hcomm : ∀ A : Module.End ℂ (smD ε ρ), (∀ x, A (Ω x) = Ω (A x)) →
      (∀ x, A (u x) = u (A x)) ∧ ∀ x, A (B x) = B (A x) := by
    intro A hA
    have h1 : ∀ x, A (u x) = u (A x) := by
      intro x; rw [hux, hux, map_sub, map_smul, hA]
    refine ⟨h1, fun x => ?_⟩
    rw [hBx, hBx, map_add, map_smul, h1, h1]
  have hlift : ∀ A : H →L[ℂ] H, (∀ g ∈ UJset ε, Commute A (ρ g)) →
      ∃ A' : Module.End ℂ (smD ε ρ), (∀ x, (A' x : H) = A x) ∧ (∀ a b x, A' (smE ε ρ a b x) = smE ε ρ a b (A' x)) ∧
        (∀ x, A' (Ω x) = Ω (A' x)) ∧ (∀ x, A' (B x) = B (A' x)) ∧
        (∀ x, A' (casimirK ε (smE ε ρ) x) = casimirK ε (smE ε ρ) (A' x)) := by
    intro A hA
    obtain ⟨A', h1, h2⟩ := hCom n ε H ρ hρ A hA
    have h3 := fun x => (comm_cas_aux ε (smE ε ρ) A' h2 x)
    exact ⟨A', h1, h2, fun x => (h3 x).1, (hcomm A' (fun x => (h3 x).1)).2, fun x => (h3 x).2⟩
  obtain ⟨T, hTsa, hTc, hTB⟩ := hInv H (smD ε ρ) B (UJset ε) (fun g => ρ g.1) hDense hBs hBn
    (fun g => ⟨⟨g.1⁻¹, (ujset_aux ε g.1 g.2).2.2.2⟩, adj_rep_aux hρ g.1 g.2⟩)
    (by
      intro g x
      obtain ⟨T', h1, h2⟩ := hAd n ε H ρ hρ g.1 g.2
      have hdet := (ujset_aux ε g.1 g.2).1
      have hΩc : ∀ z, T' (Ω z) = Ω (T' z) := by
        intro z
        show T' (casimir (smE ε ρ) z) = casimir (smE ε ρ) (T' z)
        conv_rhs => rw [← hCas n (smD ε ρ) (smE ε ρ) g.1 hdet]
        unfold casimir
        simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have e1 := h2 (Matrix.single a b 1) ((smE ε ρ) b a z)
        have e2 := h2 (Matrix.single b a 1) z
        rw [actM_single_aux2] at e1 e2
        rw [e1, e2]
      refine ⟨T' x, h1 x, ?_⟩
      rw [← (hcomm T' hΩc).2 x, h1])
    (by
      intro A hA x
      obtain ⟨A', h1, -, -, hB', -⟩ := hlift A (fun g hg => hA ⟨g, hg⟩)
      exact ⟨A' x, h1 x, by rw [← hB', h1]⟩)
  have hcρ : ∀ g ∈ UJset ε, Commute T (ρ g) := fun g hg => hTc ⟨g, hg⟩
  obtain ⟨T', hT'1, hT'E, hT'Ω, hT'B, hT'K⟩ := hlift T hcρ
  have hsa : IsSelfAdjoint (T + T - 1) := (hTsa.add hTsa).sub (IsSelfAdjoint.one _)
  obtain ⟨p, m, ha, hmp, hp0, hm0, hcm⟩ := hPN H (T + T - 1) hsa
  have hca : ∀ g ∈ UJset ε, Commute (T + T - 1) (ρ g) := fun g hg =>
    (((hcρ g hg).add_left (hcρ g hg)).sub_left (Commute.one_left _))
  obtain ⟨p', hp'1, hp'E, -, -, hp'K⟩ := hlift p (fun g hg => (hcm (ρ g) (hca g hg)).1)
  obtain ⟨m', hm'1, hm'E, hm'Ω, hm'B, -⟩ := hlift m (fun g hg => (hcm (ρ g) (hca g hg)).2)
  have hTBy : ∀ x : smD ε ρ, T ((B x : smD ε ρ) : H) = x := hTB
  have hre : ∀ v w : smD ε ρ, ⟪(v : H), (w : H)⟫_ℂ = ⟪v, w⟫_ℂ := fun v w => rfl
  have hnm : ∀ v : smD ε ρ, ‖(v : H)‖ = ‖v‖ := fun v => rfl
  have hnsq : ∀ v : smD ε ρ, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq v
  have hrele : ∀ v w : smD ε ρ, (⟪v, w⟫_ℂ).re ≤ ‖v‖ * ‖w‖ := fun v w => by
    rw [← RCLike.re_to_complex]; exact re_inner_le_norm v w
  have huΩ : ∀ v : smD ε ρ, (⟪u v, v⟫_ℂ).re = κ * ‖v‖ ^ 2 - (⟪Ω v, v⟫_ℂ).re := by
    intro v
    rw [hux, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hnsq]
  refine ⟨LinearMap.ker m', ?_, ?_, p' y, ?_, ?_⟩
  · intro a b v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hm'E, hv, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    set z := B x with hz
    have hmz : m (z : H) = 0 := by
      rw [← hm'1, hz, hm'B, hx, map_zero]; rfl
    have haz : (T + T - 1) (z : H) = p (z : H) := by rw [ha]; simp [hmz]
    have hpz := hp0 (z : H)
    rw [← haz] at hpz
    have e1 : (T + T - 1) (z : H) = ((x + x - z : smD ε ρ) : H) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
      rw [hz, hTBy]; push_cast; rfl
    rw [e1, hre] at hpz
    have e2 : (⟪x + x - z, z⟫_ℂ).re = 2 * (⟪x, z⟫_ℂ).re - ‖z‖ ^ 2 := by
      rw [inner_sub_left, inner_add_left, Complex.sub_re, Complex.add_re, hnsq]; ring
    rw [e2] at hpz
    have h3 := hrele x z
    have hzx : ‖z‖ ≤ 2 * ‖x‖ := by
      by_cases hz0 : ‖z‖ = 0
      · rw [hz0]; positivity
      · have hzp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
        nlinarith [norm_nonneg x]
    have h4 := hBre x
    have h5 : (⟪B x, x⟫_ℂ).re ≤ 2 * ‖x‖ ^ 2 := by
      have := hrele (B x) x
      rw [← hz] at this ⊢
      nlinarith [norm_nonneg x, norm_nonneg z]
    have hux2 : ‖u x‖ ^ 2 ≤ R ^ 2 * ‖x‖ ^ 2 := by
      have hR2 : 0 < R ^ 2 := by positivity
      have : (R ^ 2)⁻¹ * ‖u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
      calc ‖u x‖ ^ 2 = R ^ 2 * ((R ^ 2)⁻¹ * ‖u x‖ ^ 2) := by field_simp
        _ ≤ R ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left this hR2.le
    have hux1 : ‖u x‖ ≤ R * ‖x‖ := by
      have h' : ‖u x‖ ^ 2 ≤ (R * ‖x‖) ^ 2 := by rw [mul_pow]; exact hux2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'
    have h6 := hrele (u x) x
    rw [huΩ] at h6
    rw [hR] at hux1
    nlinarith [norm_nonneg x]
  · rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [hm'1, hp'1]
    show m (p (y : H)) = 0
    rw [← ContinuousLinearMap.mul_apply, hmp]; rfl
  · have hΩK : ∀ v, Ω (casimirK ε (smE ε ρ) v) = casimirK ε (smE ε ρ) (Ω v) := fun v =>
      (comm_cas_aux ε (smE ε ρ) Ω (fun a b x => by
        have := cas_central_aux (smE ε ρ) hGl a b
        exact congrArg (fun A : Module.End ℂ (smD ε ρ) => A x) this) v).2
    have huK : ∀ v, u (casimirK ε (smE ε ρ) v) = casimirK ε (smE ε ρ) (u v) := by
      intro v; rw [hux, hux, map_sub, map_smul, hΩK]
    set Z : Submodule ℂ (smD ε ρ) := LinearMap.ker (casimirK ε (smE ε ρ) - (κ : ℂ) • 1) with hZ
    have hmemZ : ∀ v, v ∈ Z ↔ casimirK ε (smE ε ρ) v = (κ : ℂ) • v := by
      intro v; rw [hZ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero]
    have hZu : ∀ z ∈ Z, u z ∈ Z := by
      intro z hz; rw [hmemZ] at hz ⊢; rw [← huK, hz, map_smul]
    have hZp : ∀ z ∈ Z, 0 ≤ (⟪u z, z⟫_ℂ).re := by
      intro z hz; rw [hmemZ] at hz
      have h := (hSqE z).2.1
      rw [hz, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hnsq] at h
      have h0 : 0 ≤ ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), ‖smE ε ρ a b z‖ ^ 2 := by positivity
      rw [huΩ]; linarith
    have hyZ : T' y ∈ Z := by rw [hmemZ, ← hT'K, hGood.cas, map_smul]
    have hBT : B (T' y) = y := by
      apply Subtype.ext; rw [← hT'B, hT'1]; exact hTBy y
    have hMk' := hMk (smD ε ρ) u Z R hus hR0 hZu hZp (T' y) hyZ
    have hsm : (T' y) + ((R ^ 2)⁻¹ : ℝ) • u (u (T' y)) = y := by
      refine Eq.trans ?_ hBT
      rw [hBx, Complex.coe_smul]
    rw [hsm] at hMk'
    have hyu : (⟪u y, y⟫_ℂ).re ≤ S * ‖y‖ ^ 2 := by rw [huΩ]; linarith [hy]
    have hTy : (3 / 4) * ‖y‖ ^ 2 ≤ (⟪T' y, y⟫_ℂ).re := by
      rw [inner_sub_left, Complex.sub_re, hnsq] at hMk'
      have h1 : (⟪u y, y⟫_ℂ).re / (2 * R) ≤ ‖y‖ ^ 2 / 4 := by
        rw [div_le_iff₀ (by positivity), hR]; nlinarith [sq_nonneg ‖y‖]
      linarith
    have hpy : (1 / 2) * ‖y‖ ^ 2 ≤ (⟪p (y : H), (y : H)⟫_ℂ).re := by
      have e : (T + T - 1) (y : H) = p (y : H) - m (y : H) := by rw [ha]; rfl
      have e2 : (T + T - 1) (y : H) = ((T' y + T' y - y : smD ε ρ) : H) := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ← hT'1]
        push_cast; rfl
      have h1 : (⟪(T + T - 1) (y : H), (y : H)⟫_ℂ).re = 2 * (⟪T' y, y⟫_ℂ).re - ‖y‖ ^ 2 := by
        rw [e2, hre, inner_sub_left, inner_add_left, Complex.sub_re, Complex.add_re, hnsq]; ring
      have h2 : (⟪(T + T - 1) (y : H), (y : H)⟫_ℂ).re =
          (⟪p (y : H), (y : H)⟫_ℂ).re - (⟪m (y : H), (y : H)⟫_ℂ).re := by
        rw [e, inner_sub_left, Complex.sub_re]
      have h3 := hm0 (y : H)
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have hp0' : p (y : H) = 0 := by rw [← hp'1, h0]; rfl
      rw [hp0', inner_zero_left, Complex.zero_re] at hpy
      have hy0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
      exact hGood.ne (norm_eq_zero.1 hy0)
    · obtain ⟨F, hF, hFst, hyF⟩ := hGood.fin
      haveI := hF
      refine ⟨F.map p', inferInstance, fun a b hab v hv => ?_, Submodule.mem_map_of_mem hyF⟩
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨smE ε ρ a b w, hFst a b hab w hw, hp'E a b w⟩
    · intro a; rw [← hp'E, hGood.wt a, map_smul]
    · rw [← hp'K, hGood.cas, map_smul]

