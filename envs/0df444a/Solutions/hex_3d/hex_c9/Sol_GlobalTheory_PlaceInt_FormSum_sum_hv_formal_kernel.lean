-- Prove2me | solution 1 for GlobalTheory.PlaceInt.FormSum.sum_hv_formal_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:09:05.734301+00:00
-- url     : https://prove2.me/submissions/e7f38ce6-a122-42ee-8829-9b0fad057e25

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Definitions.hex_87.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentialsStatement
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGaugeStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatioStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConnectionValueLevelKappaMulPullbackStatement
import Definitions.hex_38.hex_25.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleEq
import Definitions.hex_d1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_JacobianNonzeroSplittingOfProductStatement
import Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScaleStatement
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpecStatement
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Definitions.hex_a0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModelStatement
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsionStatement
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPointStatement
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitude
import Theorems.hex_77.hex_55.Thm_GlobalTheory_JacVal_jacM_eq_prod
import Theorems.hex_00.hex_7c.Thm_GlobalTheory_PlaceInt_FormSum_box_shift
import Theorems.hex_1a.hex_a4.Thm_GlobalTheory_PlaceInt_FormSum_box_smul
import Theorems.hex_69.hex_e0.Thm_GlobalTheory_PlaceInt_FormSum_kerM_subset
import Theorems.hex_d9.hex_65.Thm_GlobalTheory_PlaceInt_FormSum_map_pushL
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_PlaceInt_FormSum_sim_two_sided
import Theorems.hex_72.hex_df.Thm_GlobalTheory_PlaceInt_FormSum_sum_twisted
import Theorems.hex_83.hex_3b.Thm_GlobalTheory_PowGerm_NabJet_constantCoeff_DpolyN_eq
import Theorems.hex_7f.hex_69.Thm_GlobalTheory_PowGerm_NabJet_isLinearMap_DmonN
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_d5.hex_12.Thm_GlobalTheory_T_connectionValueLevel_kappa_mul_pullback
import Theorems.hex_42.hex_0d.Thm_GlobalTheory_T_exists_integral_exponential_similitude_gauge
import Theorems.hex_2f.hex_99.Thm_GlobalTheory_T_exists_translateUnit_symmetric_formalGroup_point
import Theorems.hex_60.hex_21.Thm_GlobalTheory_T_finiteHeight_formalGroup_uniformisedModel
import Theorems.hex_30.hex_fe.Thm_GlobalTheory_T_formal_group_points_of_integral_chart_spec
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_T_gauge_thirdDifference_symmetry_integral_exponentials
import Theorems.hex_26.hex_82.Thm_GlobalTheory_T_harmonicValue_integralPoint_eq_value_on_biextensionCopies
import Theorems.hex_15.hex_99.Thm_GlobalTheory_T_integralChart_formalBiextension_gauge_bound
import Theorems.hex_51.hex_c3.Thm_GlobalTheory_T_jacobian_nonzero_splitting_of_product
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_T_kills_formalPoints_iff_mem_coordinateKernel
import Theorems.hex_51.hex_f6.Thm_GlobalTheory_T_prod_symmetricTranslationUnits_eq_kappa_ratio
import Theorems.hex_a4.hex_bf.Thm_GlobalTheory_T_regular_section_integral_germ_unique_scale
import Theorems.hex_a3.hex_9e.Thm_GlobalTheory_T_splitKernel_formalGroup_of_rational_torsion
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
private theorem isLinearMap_nabValN {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
    (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (h : PS k 2 d) (w0 : O) (m : ℕ) {n : ℕ} {Ix : Type} [Fintype Ix]
    (cp : Ix → Fin n) (u : Ix → Fin d → k) (P : MvPolynomial Ix k) :
    IsLinearMap k (fun f : PS k n d => nabValN B k h w0 m f cp u P) := by
  have hD := fun mo => GlobalTheory.PowGerm.NabJet.isLinearMap_DmonN (B.FK k) cp u mo
  refine ⟨fun f g => ?_, fun a f => ?_⟩
  · show nabValN B k h w0 m (f + g) cp u P = nabValN B k h w0 m f cp u P + nabValN B k h w0 m g cp u P
    unfold nabValN
    rw [GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl,
      GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl,
      GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun mo _ => ?_)
    rw [add_mul, (hD mo).map_add, _root_.map_add, mul_add]
  · show nabValN B k h w0 m (a • f) cp u P = a • nabValN B k h w0 m f cp u P
    unfold nabValN
    rw [GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl,
      GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun mo _ => ?_)
    rw [smul_mul_assoc, (hD mo).map_smul, MvPowerSeries.smul_eq_C_mul, _root_.map_mul, MvPowerSeries.constantCoeff_C]
    ring
end GlobalTheory.PlaceInt.FormSum
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
private theorem nabValN_C_mul {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
    (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (h : PS k 2 d) (w0 : O) (m : ℕ) {n : ℕ} {Ix : Type} [Fintype Ix]
    (f : PS k n d) (cp : Ix → Fin n) (u : Ix → Fin d → k) (a : k) (P : MvPolynomial Ix k) :
    nabValN B k h w0 m f cp u (MvPolynomial.C a * P) = a * nabValN B k h w0 m f cp u P := by
  have hS : (MvPolynomial.C a * P).support ⊆ P.support := by
    rw [MvPolynomial.C_mul']
    exact MvPolynomial.support_smul
  unfold nabValN
  rw [GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u (MvPolynomial.C a * P) _ P.support hS,
    GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun mo _ => ?_)
  rw [MvPolynomial.coeff_C_mul]
  ring
end GlobalTheory.PlaceInt.FormSum
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (N k M : ℕ) (p q : Matrix (Fin n) (Fin n) (𝓞 E)), Odd N → IsSim H (p * q) (N ^ 2) → N ^ 2 = k * M → Nat.Coprime k ℓ → AllRat Xo (xOf y) M → ∀ (J : Type) [Fintype J] (a : J → Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)), Function.Injective a → (∀ u : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∃ i, a i = u) ↔ (Kills Xo (p * q) u ∧ ∀ b, ∃ α, FormPt C (u b) α)) → ∀ (F : Fin n → SecN Xo (xOf y) (N ^ 2)) (G : J → Fin n → SecN Xo (xOf y) (N ^ 2)), (∀ b, Regular C (N ^ 2) (F b)) → (∀ i b, Moves Xo (a i b) (F b) (G i b)) → (∀ i, Kills Xo q (a i) → ∃ r : Fin n → T.V, ∏ b, r b = 1 ∧ ∀ b j, (G i b).f j = liftFun Xo.univ.t.G _ (T := ptO Xo (xOf y)) (toΓ T.Fr (algebraMap T.V T.Fr (r b))) * (F b).f j) → ∀ (P : MvPolynomial (LtN Dw n) c.F) (s : c.F), P ∈ HH c w n → MvPolynomial.map io (MvPolynomial.C s * pushL c ((p * q).map (algebraMap (𝓞 E) E)) P) ∈ FFV (Dw := Dw) T w n → letI := io.toAlgebra; ∃ z : T.Fr, ((-ρ : ℝ) : EReal) ≤ nval T.V e z ∧ io s * ∑ i, hv Xo c nab y.1 (N ^ 2) (G i) P = (Nat.card {i : J // Kills Xo q (a i)} : T.Fr) * io (∏ τ : E →+* ℂ, embK c τ p.det ^ Dw.mult τ) * z := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hG nab hnab e ρ w n he hCh ℓ hℓ hℓu N k M p q hN hsim hNk hkℓ hrat J _ a ha
    hiff F G hF hmove hkill P s hP hFF
  let _ := io.toAlgebra
  obtain ⟨B, hB, hBall⟩ := GlobalTheory.T.integralChart_formalBiextension_gauge_bound E H Dw l Xo c hstar T io y C
  obtain ⟨hcan, hg0, heig, hbd⟩ := hBall B hB
  obtain ⟨⟨Θ, hΘ⟩, jo, hjo⟩ := GlobalTheory.T.gauge_thirdDifference_symmetry_integral_exponentials T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hcan
  have hNpos : N ^ 2 ≠ 0 := pow_ne_zero 2 (Odd.pos hN).ne'
  have hN2 : ((N ^ 2 : ℕ) : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hNpos

  let sM : Matrix (Fin n) (Fin n) (𝓞 E) := Matrix.of fun j i => star ((p * q) i j)
  have hsimS : ∀ j1 k1, ∑ i, star ((p * q) i j1) * (p * q) i k1 = if j1 = k1 then ((N ^ 2 : ℕ) : 𝓞 E) else 0 := by
    intro j1 k1
    simp only [hstar]
    exact hsim j1 k1
  have hsM : sM * (p * q) = ((N ^ 2 : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) := by
    ext j1 k1
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [sM, Matrix.of_apply]
    rw [hsimS j1 k1]
    split_ifs <;> simp
  obtain ⟨hdet, hsM'⟩ := sim_two_sided sM (p * q) _ hN2 hsM

  have h51 := fun (kk : ℕ) (Fk : SecN Xo (xOf y) kk) => GlobalTheory.T.regular_section_integral_germ_unique_scale E H Dw l Xo c hstar T io y C hG.1 kk Fk
  choose f hf using fun b => (h51 (N ^ 2) (F b)).1 (hF b)
  have hkpq : ∀ i, Kills Xo (p * q) (a i) := fun i => ((hiff (a i)).mp ⟨i, rfl⟩).1
  choose α hα using fun i b => ((hiff (a i)).mp ⟨i, rfl⟩).2 b
  have h66 := GlobalTheory.T.formal_group_points_of_integral_chart_spec E H Dw l Xo c hstar T io y C B hB
  have h67 := fun (mu : Matrix (Fin n) (Fin n) (𝓞 E)) => GlobalTheory.T.kills_formalPoints_iff_mem_coordinateKernel E H Dw l Xo c hstar T io y C B hB n mu
  have hker : ∀ i, α i ∈ kerM B (p * q) := fun i => (h67 (p * q) (a i) (α i) (hα i)).mp (hkpq i)
  have hsm : ∀ i b, Small (α i b) := fun i => by
    obtain ⟨h1, -⟩ := hker i
    exact h1
  have hinj : Function.Injective α := by
    intro i j hij
    apply ha
    funext b
    exact (h66.2.1 (a i b) (a j b) (α i b) (α j b) (hα i b) (hα j b)).mpr (congrFun hij b)
  have hrange : Set.range α = kerM B (p * q) := by
    ext β
    constructor
    · rintro ⟨i, rfl⟩
      exact hker i
    · intro hβ
      have hβs : ∀ b, Small (β b) := by
        obtain ⟨h1, -⟩ := hβ
        exact h1
      choose a' ha' using fun b => h66.2.2.2.2 (β b) (hβs b)
      obtain ⟨i, hi⟩ := (hiff a').mpr ⟨(h67 (p * q) a' β ha').mpr hβ, fun b => ⟨β b, ha' b⟩⟩
      refine ⟨i, funext fun b => ?_⟩
      exact (h66.2.1 (a i b) (a' b) (α i b) (β b) (hα i b) (ha' b)).mp (congrFun hi b)

  have htor : ∀ i b, a i b ^ (N ^ 2) = 1 := fun i b =>
    GlobalTheory.PtTie.IsSymAct.pow_eq_one Xo.univ.t.G Xo.univ.t.PP (hmove i b)
  have h70 := GlobalTheory.T.exists_translateUnit_symmetric_formalGroup_point E H Dw l Xo c hstar T io y C hG.1 B hB Θ jo hΘ hjo (N ^ 2) hN.pow
  choose u hu hgerm using fun i b => h70 (a i b) (α i b) (hα i b) (htor i b)
  obtain ⟨κ, hκ, hκ1⟩ := GlobalTheory.T.exists_integral_exponential_similitude_gauge T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hcan n (p * q) (N ^ 2) hsimS
  have hU : ∀ i, (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) * shift B.G.F (α i) κ = κ := fun i =>
    GlobalTheory.T.prod_symmetricTranslationUnits_eq_kappa_ratio T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hcan Θ jo hΘ hjo n (p * q) (N ^ 2) hN.pow hsimS κ hκ
      (α i) (hker i) (u i) (fun b => hu i b)
  have hq : ∀ i, α i ∈ kerM B q → (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) *
      shift B.G.F (α i) (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b)) =
      ∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b) := by
    intro i hiq
    obtain ⟨r, hr1, hr⟩ := hkill i ((h67 q (a i) (α i) (hα i)).mpr hiq)
    rw [← box_shift B (hsm i) (u i) f]
    conv_rhs => rw [← box_smul r hr1 f]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    congr 1
    exact (h51 (N ^ 2) (G i b)).2.1 _ _ (hgerm i b (F b) (G i b) (f b) (hF b) (hf b) (hmove i b))
      ((h51 (N ^ 2) (F b)).2.2 (G i b) (r b) (f b) (hr b) (hf b))

  have hFinHt := GlobalTheory.T.finiteHeight_formalGroup_uniformisedModel E H Dw l Xo c hstar T io y C hG B hB
  have hN1 : 1 ≤ N ^ 2 := Nat.one_le_iff_ne_zero.mpr hNpos
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, MulZeroClass.mul_zero] at hNk
      exact absurd hNk hNpos
    · exact h0
  have hsplit : SplitKer B (p * q) := by
    have e0 : sM * (p * q) = ((k * M : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) := by
      rw [← hNk]
      exact hsM
    exact (GlobalTheory.T.splitKernel_formalGroup_of_rational_torsion E H Dw l Xo c hstar T io y C hG B hB ℓ hℓ hℓu n (p * q) sM k M hkℓ hM0 e0 hrat).1
  have hjac : ∀ x : Matrix (Fin n) (Fin n) (𝓞 E), algebraMap T.V T.Fr (jacM B x) =
      ∏ τ : E →+* ℂ, (io.comp (embK c τ)) x.det ^ Dw.mult τ := fun x =>
    GlobalTheory.JacVal.jacM_eq_prod T.V (chD C.ch) (𝓞 E) B T.Fr n x (E →+* ℂ) Dw.mult (fun τ => io.comp (embK c τ))
      C.ch.uvec heig C.ch.chart.basis
  have hdetpq : ∀ τ : E →+* ℂ, io (embK c τ (p * q).det) ≠ 0 := by
    intro τ
    refine (map_ne_zero io).mpr ?_
    intro h0
    have e0 := congrArg Matrix.det hsM
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, MulOneClass.mul_one] at e0
    have e5 := congrArg (embK c τ) e0
    rw [_root_.map_mul, h0, MulZeroClass.mul_zero, _root_.map_pow, _root_.map_natCast] at e5
    exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hNpos)) e5.symm
  have hjpq : jacM B (p * q) ≠ 0 := by
    intro h0
    have e0 := hjac (p * q)
    rw [h0, _root_.map_zero] at e0
    exact (Finset.prod_ne_zero_iff.mpr fun τ _ => pow_ne_zero _ (hdetpq τ)) e0.symm
  obtain ⟨g, hg⟩ := sum_twisted B p q (((kerM B q).ncard : T.V) * jacM B p)
    (fun f0 hf0 => GlobalTheory.T.jacobian_nonzero_splitting_of_product T.V (chD C.ch) (𝓞 E) B hFinHt n p q sM (N ^ 2) hN1 hsM hsM' inferInstance hN2 hjpq
      hsplit f0 hf0)
    κ hκ1 α hinj hrange (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b))
    (fun i => ∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) hU hq

  have hhv : ∀ i, hv Xo c nab y.1 (N ^ 2) (G i) P = nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2)
      (FB.toK T.Fr ((∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) *
        shift B.G.F (α i) (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b))))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) := by
    intro i
    rw [← box_shift B (hsm i) (u i) f]
    exact GlobalTheory.T.harmonicValue_integralPoint_eq_value_on_biextensionCopies E H Dw l Xo c hstar T io y C nab hnab B hB (N ^ 2) n (G i) _
      (fun b => hgerm i b (F b) (G i b) (f b) (hF b) (hf b) (hmove i b)) w P hP
  have hlin := isLinearMap_nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (fun ℓ : LtN Dw n => ℓ.2.2)
    (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P)
  have e1 : ∀ X : J → PS T.V n (chD C.ch), ∑ i, nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr (X i))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) =
      nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr (∑ i, X i))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) := by
    intro X
    have e0 := _root_.map_sum (IsLinearMap.mk' _ hlin) (fun i => FB.toK T.Fr (X i)) Finset.univ
    simp only [IsLinearMap.mk'_apply] at e0
    rw [← e0]
    simp only [FB.toK, _root_.map_sum]
  have e2 : ∀ (t : T.V) (Y : PS T.V n (chD C.ch)), nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr (t • Y))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) =
      algebraMap T.V T.Fr t * nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr Y)
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) := by
    intro t Y
    have e0 := hlin.map_smul (algebraMap T.V T.Fr t) (FB.toK T.Fr Y)
    simp only [smul_eq_mul] at e0
    rw [← e0]
    congr 1
    simp only [FB.toK, MvPowerSeries.smul_eq_C_mul, _root_.map_mul, MvPowerSeries.map_C]
  have e3 := GlobalTheory.T.connectionValueLevel_kappa_mul_pullback T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hg0 n (p * q) (N ^ 2) κ hκ (E →+* ℂ) Dw.mult
    (fun τ => io.comp (embK c τ)) C.ch.uvec heig (MvPolynomial.map io P) g
  have mpush := map_pushL c io (p * q) P
  have hcard : (kerM B q).ncard = Nat.card {i : J // Kills Xo q (a i)} := by
    have hset : kerM B q = α '' {i | Kills Xo q (a i)} := by
      ext β
      constructor
      · intro hβ
        obtain ⟨i, rfl⟩ : β ∈ Set.range α := by
          rw [hrange]
          exact kerM_subset B p q hβ
        exact ⟨i, (h67 q (a i) (α i) (hα i)).mpr hβ, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact (h67 q (a i) (α i) (hα i)).mp hi
    rw [hset, Set.ncard_image_of_injective _ hinj]
    exact (Nat.card_coe_set_eq _).symm
  refine ⟨nabValN B T.Fr (gaugeOf C) H.w0 1 (FB.toK T.Fr g) (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩)
      (MvPolynomial.map io (MvPolynomial.C s * pushL c ((p * q).map (algebraMap (𝓞 E) E)) P)),
    hbd e ρ w n hCh 1 _ hFF g, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ => hhv i), e1, hg, e2, e3, ← mpush,
    _root_.map_mul (MvPolynomial.map io), MvPolynomial.map_C, nabValN_C_mul,
    _root_.map_mul (algebraMap T.V T.Fr), _root_.map_natCast (algebraMap T.V T.Fr), hjac p, hcard, _root_.map_prod]
  simp only [_root_.map_pow, RingHom.coe_comp, Function.comp_apply]
  ring
