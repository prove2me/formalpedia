-- Prove2me | solution 1 for SymBoolFunc.short_agreement_impossible
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:08:19.360986+00:00
-- url     : https://prove2.me/submissions/88b5d7b4-7912-42bf-8222-d8974d69268a

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Theorems.hex_69.hex_4a.Thm_SymBoolFunc_defect_angle_range
import Theorems.hex_c4.hex_7e.Thm_SymBoolFunc_endpoint_comparison
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_99.hex_50.Thm_SymBoolFunc_far_sector
import Theorems.hex_6e.hex_65.Thm_SymBoolFunc_roots_near_minus_one
import Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
import Theorems.hex_a8.hex_a2.Thm_SymBoolFunc_standing_bounds

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem WorkingBlock.ranges_of_scale {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C)
    (hM : 2 ≤ scaleM Λs n) (hR : 0 < scaleR Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n)
    (h2 : (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n)
    (hr : (deficitScale Λs n : ℝ) = scaleM Λs n * scaleR Λs n) :
    1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  set M := (scaleM Λs n : ℝ) with hMdef
  set R := scaleR Λs n
  have hMR : (2 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hu0 : 0 < uZero Λs n := by unfold uZero; positivity
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) < M ^ 3 * R := by positivity
    linarith
  have hlong := W.long
  have hw : (W.u : ℝ) = W.w * uZero Λs n := by
    rw [WorkingBlock.w]; field_simp
  have hw1 : 1 ≤ W.w := by
    rw [WorkingBlock.w, le_div_iff₀ hu0]
    have : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hwpos : 0 < W.w := by linarith
  have hu0e : uZero Λs n = cOne * M ^ 2 * R := rfl
  refine ⟨hw1, ?_, ?_, ?_, ?_⟩
  · rw [WorkingBlock.bigS, hw, hu0e, hr, le_div_iff₀ hn]
    have : 0 ≤ cOne ^ 2 * W.w ^ 2 * M ^ 4 * R ^ 2 / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R / 4)]
  · rw [WorkingBlock.bigS, hw, hu0e, hr, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ cOne * W.w)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ hn (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne * W.w)]

/-- Equation `eq:agreement-parameter-ranges`, with `w ≥ 1`. -/
theorem agreement_parameter_ranges :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C),
      1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λs hΛ
  filter_upwards [eventually_scale_comparison hΛ] with n hsc
  obtain ⟨hM2, h1, h2, hΛlo, _, hreq⟩ := hsc
  intro S C W
  have hℓ1 := ellOf_gt_one n
  have hRe : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hR : 0 < scaleR Λs n := by rw [hRe]; nlinarith
  apply W.ranges_of_scale hM2 hR h1 h2
  rw [hreq, hRe]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

/-- For large `Λ`, the central block has length at least `3d - 1`, so a short annihilator
exists (Section 5.1). -/
theorem exists_shortAnnihilator :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      Nonempty (ShortAnnihilator C) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  -- the block is long enough
  have h3d : 3 * C.P.natDegree ≤ C.len := by
    have hdeg := C.degree_le
    have hlen := C.len_ge
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by
            linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  have hcent := C.centered
  obtain ⟨A, h1, h2, h3, h4⟩ := short_annihilator C.minimal C.degree_pos C.start (by
    intro i hi
    have hag := C.agree (C.start + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := ((C.start + i : ℕ) : ℤ)) (by positivity) (by omega)
    simp only [Standing.Z] at hag
    push_cast at hag hs
    rcases hs with h | h
    · left; rw [h] at hag; exact_mod_cast hag
    · right; rw [h] at hag; exact_mod_cast hag)
  exact ⟨⟨A, h1, h2, h3, h4⟩⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem card_filter_or_le {α : Type*} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (s : Multiset α) :
    (s.filter fun a ↦ p a ∨ q a).card ≤ (s.filter p).card + (s.filter q).card := by
  have := congrArg Multiset.card (Multiset.filter_add_filter p q s)
  simp only [Multiset.card_add] at this
  omega

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem standingBoundsHold : StandingBoundsHold standingConsts :=
  Classical.epsilon_spec standing_bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem exists_spread {K : ℕ} (m : Fin K → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ τ : Fin K → ℝ, Function.Injective τ ∧ ∀ i, m i ≤ τ i ∧ τ i ≤ 2 * m i := by
  induction K with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ K ih =>
    obtain ⟨τ', hτ', hb⟩ := ih (fun i ↦ m i.succ) (fun i ↦ hm i.succ)
    have hinf : (Set.Icc (m 0) (2 * m 0)).Infinite :=
      Set.Icc_infinite (by linarith [hm 0])
    obtain ⟨x, hx, hxn⟩ := hinf.exists_notMem_finset (Finset.univ.image τ')
    refine ⟨Fin.cons x τ', Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ ↦ hxn ?_, hτ'⟩, ?_⟩
    · rw [← hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hx
      · simpa using hb j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- Definition `def:rational-filter` is consistent: pairwise distinct moved poles can be
chosen. -/
theorem exists_filterData (W : WorkingBlock C) {η : ℝ} (hu : (W.u : ℝ) ≤ n / 128)
    (hη : 0 < η) (hη' : η ≤ W.sigma / 8) : Nonempty (FilterData C W η) := by
  classical
  set s := C.Pc.roots.filter (fun a ↦ η < rootDrift a)
  set L := s.toList
  have hσ : 0 < W.sigma := by linarith
  set m : Fin L.length → ℝ := fun i ↦ max (2 * rootDrift (L.get i)) W.sigma
  obtain ⟨τ, hτinj, hτb⟩ := exists_spread m (fun i ↦ lt_of_lt_of_le hσ (le_max_right _ _))
  refine ⟨{
    u_le := hu
    eta_pos := hη
    eta_le := hη'
    K := L.length
    lam := L.get
    lam_spec := ?_
    tau := τ
    tau_lower := fun i ↦ (hτb i).1
    tau_upper := fun i ↦ (hτb i).2
    mu_injective := ?_ }⟩
  · rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  · intro i j hij
    apply hτinj
    have h := congrArg (fun w : ℂ ↦ ‖w‖) hij
    simp only [norm_neg, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero] at h
    exact Real.exp_injective h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem sa_adm {αt κ w M c₁ cη : ℝ} (hM : 0 < M) (hw : 1 ≤ w)
    (hcη : cη ≤ c₁ / 400) (hκlo : c₁ * w / (4 * M) ≤ κ) (hαlo : 1.99 * κ ≤ αt)
    (hαhi : αt ≤ 2.02 * κ) : cη / M ≤ αt / (160 * w) ∧ αt / (160 * w) ≤ κ / 8 := by
  have hw0 : 0 < w := by linarith
  have hκ : c₁ * w ≤ κ * (4 * M) := (div_le_iff₀ (by positivity)).mp hκlo
  constructor
  · rw [div_le_div_iff₀ hM (by positivity)]
    have h1 : cη * (160 * w) ≤ c₁ / 400 * (160 * w) :=
      mul_le_mul_of_nonneg_right hcη (by positivity)
    have h2 : 1.99 * κ * M ≤ αt * M := mul_le_mul_of_nonneg_right hαlo hM.le
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have hκ0 : 0 ≤ κ := by nlinarith
    nlinarith

variable {W : WorkingBlock C} {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

theorem card_filter_mono {α : Type*} {s : Multiset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    Multiset.card (s.filter p) ≤ Multiset.card (s.filter q) := by
  have : s.filter p = s.filter (fun x ↦ p x ∧ q x) :=
    Multiset.filter_congr fun x hx ↦ ⟨fun hp ↦ ⟨hp, h x hx hp⟩, And.left⟩
  rw [this]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx ↦ hx.2)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

theorem sa_far {αt ε κ : ℝ} (hα0 : 0 < αt) (hε1 : ε ≤ 1 / 10)
    (hαhi : αt ≤ 2.02 * κ) (hκ : κ ≤ 1 / 128) :
    4 * (ε * αt / 4) ≤ αt * (1 + ε) ∧ αt * (1 + ε) + 4 * (ε * αt / 4) ≤ 1 / 16 := by
  constructor
  · nlinarith
  · nlinarith

theorem sa_count {N₁ N₂ N₃ CN CA CB c₁ M ℓ α αt w K₀ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ)
    (hw : 1 ≤ w) (hCA : 0 < CA) (hc₁ : 0 < c₁)
    (hK₀ : K₀ = CN + 0.404 * CA * c₁ + 2 * CB)
    (h6 : N₁ ≤ N₂ + N₃) (h3 : N₂ ≤ CN * M * ℓ)
    (h4 : N₃ ≤ CA * M ^ 2 * ℓ * (α - αt) + 2 * (CB * M * ℓ))
    (hαle : α - αt ≤ αt / (5 * w)) (hκhi : αt ≤ 2.02 * (c₁ * w / M)) :
    N₁ ≤ K₀ * M * ℓ := by
  have hw0 : 0 < w := by linarith
  have hb : α - αt ≤ 0.404 * c₁ / M := by
    refine hαle.trans ?_
    rw [div_le_div_iff₀ (by positivity) hM]
    have := mul_le_mul_of_nonneg_right hκhi hM.le
    rw [show 2.02 * (c₁ * w / M) * M = 2.02 * c₁ * w by field_simp] at this
    nlinarith
  have h5 : CA * M ^ 2 * ℓ * (α - αt) ≤ 0.404 * CA * c₁ * (M * ℓ) := by
    calc CA * M ^ 2 * ℓ * (α - αt) ≤ CA * M ^ 2 * ℓ * (0.404 * c₁ / M) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 0.404 * CA * c₁ * (M * ℓ) := by field_simp
  rw [hK₀]
  nlinarith

theorem sa_floor {N K₀ Λ' ℓ M r : ℝ} (hK₀ : 0 < K₀) (hMℓ : 1 ≤ M * ℓ) (hN : N ≤ K₀ * M * ℓ)
    (hΛ : (K₀ + 1) ^ 2 ≤ Λ') (hr : r = Λ' * ℓ * M) : N ≤ r / Real.sqrt Λ' := by
  have hsq : K₀ + 1 ≤ Real.sqrt Λ' := by
    rw [show K₀ + 1 = Real.sqrt ((K₀ + 1) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hΛ
  have hΛ0 : 0 < Λ' := lt_of_lt_of_le (by positivity) hΛ
  have hsq0 : 0 < Real.sqrt Λ' := lt_of_lt_of_le (by positivity) hsq
  have hr' : r / Real.sqrt Λ' = Real.sqrt Λ' * (M * ℓ) := by
    rw [hr, div_eq_iff hsq0.ne']
    have : Real.sqrt Λ' ^ 2 = Λ' := Real.sq_sqrt hΛ0.le
    nlinarith
  rw [hr']
  have := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ M * ℓ)
  nlinarith

/-- Section 10.1 (short agreement): for large `Λ`, a first defect with `u ≤ n/128` is
impossible. -/
theorem short_agreement_impossible__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C), W.HasDefect → (W.u : ℝ) ≤ n / 128 → False := by
  obtain ⟨CN, hCN, hRN⟩ := roots_near_minus_one
  obtain ⟨-, hFS⟩ := Classical.epsilon_spec far_sector
  have hCA := standingConsts.CA_pos
  have hCB := standingConsts.CB_pos
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hcηle : cEta ≤ cOne / 400 := by
    unfold cEta
    have := min_le_right 1 cOne
    linarith
  set K₀ := CN + 0.404 * standingConsts.CA * cOne + 2 * standingConsts.CB with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  filter_upwards [hRN, hFS, standingBoundsHold, exists_shortAnnihilator, endpoint_comparison,
    agreement_parameter_ranges, defect_angle_range, eventually_ge_atTop (max 1 ((K₀ + 1) ^ 2))]
    with Λs hRN hFS hstb hsa hEC hapr hdar hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : (K₀ + 1) ^ 2 ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [hRN, hFS, hstb, hsa, hEC, hapr, hdar, eventually_scale_comparison hΛ1]
    with n hRN hFS hstb hsa hEC hapr hdar hsc
  intro S C W hD hu
  obtain ⟨A⟩ := hsa S C
  obtain ⟨-, -, -, hint⟩ := hstb S C W A
  obtain ⟨hw1, -, -, hκlo, hκhi⟩ := hapr S C W
  obtain ⟨hαlo, hαhi⟩ := hdar S C W hu
  obtain ⟨hM2n, -, -, hΛlo, -, hr⟩ := hsc
  have hM2 : (2 : ℝ) ≤ (scaleM Λs n : ℝ) := by exact_mod_cast hM2n
  have hM0 : (0 : ℝ) < (scaleM Λs n : ℝ) := by linarith
  have hℓ1 : 1 ≤ ellOf n := (ellOf_gt_one n).le
  have hMℓ : 1 ≤ (scaleM Λs n : ℝ) * ellOf n := by nlinarith
  have hn0 : (0 : ℝ) < n := by
    have := W.two_t_lt; have : 0 < n := by omega
    exact_mod_cast this
  have hκ0 : 0 < W.kappa := by
    have h2 : 0 < cOne * W.w / (4 * scaleM Λs n) :=
      div_pos (mul_pos hc1 (by linarith)) (by positivity)
    linarith
  have hκ128 : W.kappa ≤ 1 / 128 := by
    rw [WorkingBlock.kappa, div_le_iff₀ hn0]; linarith
  set αt := defectAngle n W.t with hαt
  have hαt0 : 0 < αt := by linarith
  have hw0 : 0 < W.w := by linarith
  have hε : W.epsW = 1 / (10 * W.w) := rfl
  have hε0 : 0 < W.epsW := by rw [hε]; positivity
  have hε1 : W.epsW ≤ 1 / 10 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hτs : W.tauS = W.epsW * αt / 4 := rfl
  have hηs : W.etaS = W.tauS / 4 := rfl
  have hα₁ : W.alphaOne = αt * (1 + W.epsW) := rfl
  have hτs0 : 0 < W.tauS := by rw [hτs]; positivity
  have hηs0 : 0 < W.etaS := by rw [hηs]; positivity
  -- admissibility of `η_s`
  have hηs_eq : W.etaS = αt / (160 * W.w) := by
    rw [hηs, hτs, hε]; field_simp; ring
  have hadm : W.Admissible W.etaS := by
    obtain ⟨h1, h2⟩ := sa_adm hM0 hw1 hcηle hκlo hαlo hαhi
    exact ⟨hηs_eq ▸ h1, hηs_eq ▸ h2⟩
  have hσ : W.etaS ≤ W.sigma / 8 := by
    have := hadm.2
    rw [WorkingBlock.sigma]
    linarith
  obtain ⟨F⟩ := exists_filterData W hu hηs0 hσ
  obtain ⟨hf1, hf2⟩ := sa_far hαt0 hε1 hαhi hκ128
  obtain ⟨α, hαF⟩ := hFS S C W W.etaS hadm F W.tauS W.alphaOne (by rw [hηs]; linarith)
    (by rw [hτs, hα₁]; exact hf1) (by rw [hτs, hα₁]; exact hf2)
  apply hEC S C W hD hu F α hαF
  -- the number of near-sector roots
  obtain ⟨⟨hαI1, hαI2⟩, -, -⟩ := hαF
  have hαle : α - αt ≤ αt / (5 * W.w) := by
    have : α ≤ αt * (1 + W.epsW) + 4 * (W.epsW * αt / 4) := by rw [← hα₁, ← hτs]; exact hαI2
    rw [hε] at this
    have e : αt * (1 + 1 / (10 * W.w)) + 4 * (1 / (10 * W.w) * αt / 4) - αt =
        αt / (5 * W.w) := by field_simp; ring
    linarith
  have hαt_le : αt ≤ α := by
    have : αt ≤ αt * (1 + W.epsW) := by nlinarith
    rw [← hα₁] at this
    linarith
  have hPdvd : F.Pret.roots ≤ C.Pc.roots := roots.le_of_dvd C.Pc_monic.ne_zero
    (Dvd.intro _ (monic_eq_rootPart_mul_rootCompl C.Pc_monic F.retained).symm)
  have hcount : ((F.Pret.roots.filter (fun a ↦ rootAngle a < α)).card : ℝ) ≤
      K₀ * scaleM Λs n * ellOf n := by
    have h1 : Multiset.card (F.Pret.roots.filter (fun a ↦ rootAngle a < α)) ≤
        Multiset.card (C.Pc.roots.filter (fun a ↦ rootAngle a < α)) :=
      Multiset.card_le_card (Multiset.filter_le_filter _ hPdvd)
    have h2 : Multiset.card (C.Pc.roots.filter (fun a ↦ rootAngle a < α)) ≤
        Multiset.card (C.Pc.roots.filter (fun a ↦ rootAngle a < αt)) +
          Multiset.card (C.Pc.roots.filter (fun a ↦ αt ≤ rootAngle a ∧ rootAngle a ≤ α)) := by
      refine le_trans (card_filter_mono (q := fun a ↦ rootAngle a < αt ∨
        (αt ≤ rootAngle a ∧ rootAngle a ≤ α)) fun a _ ha ↦ ?_) (card_filter_or_le _ _ _)
      by_cases h : rootAngle a < αt
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.mp h, ha.le⟩
    have h3 := hRN S C W hu
    have h4 := hint αt α hαt_le
    have h6 : (Multiset.card (F.Pret.roots.filter (fun a ↦ rootAngle a < α)) : ℝ) ≤
        Nall C.Pc αt +
          Multiset.card (C.Pc.roots.filter (fun a ↦ αt ≤ rootAngle a ∧ rootAngle a ≤ α)) := by
      exact_mod_cast h1.trans h2
    have hκhi' : αt ≤ 2.02 * (cOne * W.w / scaleM Λs n) := hαhi.trans (by linarith)
    exact sa_count hM0 (by linarith) hw1 hCA hc1 hK₀ h6 h3 h4 hαle hκhi'
  apply Nat.le_floor
  exact sa_floor hK₀pos hMℓ hcount (hΛ2.trans hΛlo) hr

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.short_agreement_impossible__sol := @SymBoolFunc.short_agreement_impossible__sol
