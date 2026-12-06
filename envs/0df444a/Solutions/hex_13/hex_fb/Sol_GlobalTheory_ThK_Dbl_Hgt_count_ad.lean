-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Hgt.count_ad
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:23:03.248537+00:00
-- url     : https://prove2.me/submissions/ea01cc69-033c-4f24-b083-c89e48a6401b

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_1b.hex_d4.Thm_GlobalTheory_CompanionTheory_AdeleModule_distribHaarChar_principal
import Theorems.hex_69.hex_21.Thm_GlobalTheory_ThK_Dbl_Hgt_count_grp
import Theorems.hex_bc.hex_ed.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_cover
import Theorems.hex_5f.hex_99.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_rho
import Theorems.hex_e2.hex_23.Thm_GlobalTheory_ThK_Dbl_Hgt_scale_ad
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
section Lemmas
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
variable [Submodule.IsLattice E L]
end Lemmas
end GlobalTheory.Doubling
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (hF : IsTotallyReal F) {B κ : Type} [Ring B] [Algebra (AF F) B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [ContinuousSMul (AF F) B] [Fintype κ] (c : B ≃ₗ[AF F] (κ → AF F)) (hc : Continuous c) (hc' : Continuous c.symm)
    (H : Subgroup Bˣ) (hH : IsClosed (H : Set Bˣ)) {Ω : Set B} (hΩ : IsCompact Ω) {Ω₀ : Set (AF F)} (h₀ : IsCompact Ω₀)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ (R : ℝ≥0) (C : ℝ≥0∞) (b : ℝ≥0), 1 ≤ R ∧ C ≠ ⊤ ∧ (∀ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω₀ → absE F E u ≤ R) ∧ ∀ j : ℕ,
      μ {g | ∃ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω₀ ∧ (1 / 2 : ℝ) ^ j ≤ absE F E u ∧
        Algebra.norm (AF F) u.1 • g.1.1 ∈ Ω ∧ Algebra.norm (AF F) u.1 • (g⁻¹).1.1 ∈ Ω} ≤ C * b ^ j := by
  have := t2Space_adeleRing' (F := F)
  obtain ⟨ρ, r1, r2⟩ := exists_rho (F := F)
  obtain ⟨i₀, C, hC, c1, c2⟩ := scale_ad (E := E) hF r1 r2 h₀
  obtain ⟨V, hV, hV0⟩ := exists_compact_mem_nhds (0 : AF F)
  obtain ⟨X, U, hX, hU, hcount⟩ := count_grp c hc hc' H hH (hC.smul_set hΩ) (hV.add hV.neg)
  have : BorelSpace (AF F) := ⟨rfl⟩
  let ν : Measure (AF F) := Measure.addHaar
  have : ν.Regular := Measure.regular_of_isAddLeftInvariant hV ⟨0, mem_interior_iff_mem_nhds.2 hV0⟩ hV.measure_lt_top.ne
  have v0 : ν V ≠ 0 := (Measure.measure_pos_of_mem_nhds ν hV0).ne'
  have hZ := (hX.add ((hC.mul hC).mul hV)).measure_lt_top (μ := ν)
  set Z := X + C * C * V
  set δ := distribHaarChar (AF F) ρ⁻¹
  set A := ν Z / ν V
  have hA : A ≠ ⊤ := ENNReal.div_ne_top hZ.ne v0
  set q := Fintype.card κ
  have key : ∀ i m : ℕ, 0 < m → m ≤ 2 ^ i → μ {g | ((m : AF F) * ρ.1 ^ (2 * i)) • g.1.1 ∈ C • Ω ∧
      ((m : AF F) * ρ.1 ^ (2 * i)) • (g⁻¹).1.1 ∈ C • Ω} ≤ (A * (δ ^ 4) ^ i) ^ q * μ U := fun i m m0 hm => by
    let l : (AF F)ˣ := Units.map (algebraMap F (AF F) : F →* AF F) (Units.mk0 (m : F) (Nat.cast_ne_zero.2 m0.ne')) * ρ ^ (2 * i)
    have el : l.1 = m * ρ.1 ^ (2 * i) := by simp [l]
    have dl : distribHaarChar (AF F) (l * l) * (δ ^ 4) ^ i = 1 := by
      have p := GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal F (Units.mk0 (m : F) (Nat.cast_ne_zero.2 m0.ne'))
      simp only [l, δ, map_mul]
      rw [p, one_mul]
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_one (distribHaarChar (G := (AF F)ˣ) (AF F))]
      congr 1; group
    have ev := distribHaarChar_mul ν (l * l) V
    obtain ⟨s, hs, hs'⟩ := exists_cover ν (X := X) (V := (l * l) • V) (Z := Z) (hV.smul _).measurableSet
      (ev ▸ mul_ne_zero (ENNReal.coe_ne_zero.2 (distribHaarChar_pos (g := l * l)).ne') v0) hZ.ne (by
        rintro x hx _ ⟨v, hv, rfl⟩
        exact Set.add_mem_add hx (Set.mul_mem_mul (Set.mul_mem_mul (el ▸ c1 i m hm) (el ▸ c1 i m hm)) hv))
    rw [← el]
    refine (hcount l s (fun x hx => ?_) μ).trans (mul_le_mul_left (pow_le_pow_left' ?_ _) _)
    · obtain ⟨y, hy, _, ⟨v, hv, rfl⟩, _, ⟨v', hv', rfl⟩, e⟩ := hs' x hx
      exact ⟨y, hy, v + -v', Set.add_mem_add hv (Set.neg_mem_neg.2 hv'), e.trans (by rw [← sub_eq_add_neg, mul_sub]; rfl)⟩
    · have : (s.card : ℝ≥0∞) * distribHaarChar (AF F) (l * l) ≤ A := by
        rw [ENNReal.le_div_iff_mul_le (.inl v0) (.inl hV.measure_lt_top.ne), mul_assoc, ev]; exact hs
      refine le_of_eq_of_le ?_ (mul_le_mul_left this _)
      rw [mul_assoc]
      norm_cast
      rw [dl, mul_one]
  refine ⟨2 ^ i₀, A ^ q * μ U * (2 * (δ ^ 4) ^ q : ℝ≥0) ^ i₀, 2 * (δ ^ 4) ^ q, one_le_pow₀ one_le_two,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) hU.measure_lt_top.ne) (ENNReal.pow_ne_top ENNReal.coe_ne_top),
    fun u hu => (c2 u hu).1, fun j => ?_⟩
  refine (measure_mono (t := ⋃ m ∈ Finset.Icc 1 (2 ^ (j + i₀)), _) ?_).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun m hm => key (j + i₀) m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2).trans_eq ?_))
  · rintro g ⟨u, h1, h2, h3, h4⟩
    obtain ⟨m, m0, m1, x, hx, e⟩ := (c2 u h1).2 j h2
    refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨m0, m1⟩, ?_⟩
    rw [Set.mem_ofPred_eq, e, mul_smul, mul_smul]
    exact ⟨Set.smul_mem_smul hx h3, Set.smul_mem_smul hx h4⟩
  · simp only [Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    push_cast
    ring
