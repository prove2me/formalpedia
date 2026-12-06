-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementH.count
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:53:49.518224+00:00
-- url     : https://prove2.me/submissions/8668549e-d0eb-4803-af16-954a24d9b99a

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCountStatement
import Definitions.hex_e9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeightStatement
import Definitions.hex_01.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticIntegralCoefficientsBoundStatement
import Definitions.hex_c6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCountStatement
import Definitions.hex_9e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvertibleExistsNonzeroMinorStatement
import Definitions.hex_51.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PluckerMinorsDetermineColumnSpaceStatement
import Definitions.hex_de.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBoundStatement
import Definitions.hex_40.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMinorHeightBoundStatement
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormFinitePlaceBoundStatement
import Definitions.hex_9f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormInfinitePlaceBoundStatement
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Theorems.hex_88.hex_07.Thm_GlobalTheory_CompanionTheory_GodementH_denom_all
import Theorems.hex_79.hex_32.Thm_GlobalTheory_CompanionTheory_GodementH_exists_embOver
import Theorems.hex_82.hex_13.Thm_GlobalTheory_CompanionTheory_GodementH_le_supInf
import Theorems.hex_ca.hex_d0.Thm_GlobalTheory_CompanionTheory_GodementH_one_le_locFin
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_CompanionTheory_GodementH_one_le_locInf
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_CompanionTheory_GodementH_one_le_supInf
import Theorems.hex_7a.hex_5d.Thm_GlobalTheory_T_integers_bounded_embeddings_count
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {J : Type} [Fintype J]
theorem solution (hcm : IsCMExt F E σ) (J : Type) [Fintype J] : ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    {u : J → E | (∃ f₀, u f₀ = 1) ∧ (vecHt σ u : ℝ) ≤ T}.Finite ∧
    (Set.ncard {u : J → E | (∃ f₀, u f₀ = 1) ∧ (vecHt σ u : ℝ) ≤ T} : ℝ) ≤ C * T ^ c := by
  classical
  obtain ⟨C₀, hC₀, hlat⟩ := GlobalTheory.T.integers_bounded_embeddings_count E
  set Jc := Fintype.card J with hJc
  set d := Module.finrank ℚ E with hd
  refine ⟨C₀ ^ Jc, 2 * Jc + (2 * Jc + 1) * d * Jc, pow_pos hC₀ _, fun T hT => ?_⟩
  set R : ℝ := T ^ (2 * Jc + 1) with hR
  have hR1 : 1 ≤ R := one_le_pow₀ hT
  obtain ⟨hLf, hLc⟩ := hlat R hR1
  set N₀ : ℕ := ⌊T ^ (2 * Jc)⌋₊ with hN₀
  let P : Finset (ℕ × (J → 𝓞 E)) := Finset.Icc 1 N₀ ×ˢ Fintype.piFinset fun _ : J => hLf.toFinset
  let φ : ℕ × (J → 𝓞 E) → J → E := fun p f => (p.2 f : E) / (p.1 : E)
  have hsub : {u : J → E | (∃ f₀, u f₀ = 1) ∧ (vecHt σ u : ℝ) ≤ T} ⊆ φ '' (P : Set _) := by
    rintro u ⟨⟨f₀, hu⟩, huT⟩
    obtain ⟨m, hm, hl, hi⟩ := denom_all hcm hu
    have hHi : 1 ≤ ∏ w : InfinitePlace F, locInf w u := Finset.one_le_prod' fun w _ => one_le_locInf w hu
    have hHf : 1 ≤ ∏ᶠ v, locFin σ v u := one_le_finprod' fun v => one_le_locFin v hu
    have hHf' : ((∏ᶠ v, locFin σ v u : ℝ≥0) : ℝ) ≤ T := by
      refine le_trans ?_ huT
      exact_mod_cast le_mul_of_one_le_left' hHi
    have hHi' : ((∏ w : InfinitePlace F, locInf w u : ℝ≥0) : ℝ) ≤ T := by
      refine le_trans ?_ huT
      exact_mod_cast le_mul_of_one_le_right' hHf
    have hmT : (m : ℝ) ≤ T ^ (2 * Jc) := by
      have h1 : (m : ℝ) ≤ ((∏ᶠ v, locFin σ v u : ℝ≥0) : ℝ) ^ (2 * Jc) := by exact_mod_cast hl
      exact h1.trans (pow_le_pow_left₀ (by positivity) hHf' _)
    have hconj : ∀ (τ : E →+* ℂ) f, ‖τ (u f)‖ ≤ T := by
      intro τ f
      obtain ⟨w, e, rfl⟩ := exists_embOver hcm τ
      have h1 := le_supInf w e u f
      have h2 := one_le_supInf w (u := u) hu
      have h3 : locInf w u ≤ ∏ w : InfinitePlace F, locInf w u :=
        Finset.single_le_prod' (f := fun w : InfinitePlace F => locInf w u) (fun w _ => one_le_locInf w hu) (Finset.mem_univ w)
      have h4 : ‖e.1 (u f)‖₊ ≤ locInf w u := by
        refine h1.trans ?_
        rw [locInf]
        exact le_self_pow₀ h2 two_ne_zero
      have h5 : (‖e.1 (u f)‖₊ : ℝ) ≤ ((∏ w : InfinitePlace F, locInf w u : ℝ≥0) : ℝ) := by exact_mod_cast h4.trans h3
      exact h5.trans hHi'
    refine ⟨(m, fun f => ⟨(m : E) * u f, hi f⟩), ?_, ?_⟩
    · refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm, Nat.le_floor hmT⟩,
        Fintype.mem_piFinset.2 fun f => hLf.mem_toFinset.2 fun τ => ?_⟩)
      change ‖τ ((m : E) * u f)‖ ≤ R
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, hR, pow_succ]
      exact mul_le_mul hmT (hconj τ f) (norm_nonneg _) (by positivity)
    · funext f
      have : (m : E) ≠ 0 := by exact_mod_cast hm.ne'
      change (m : E) * u f / (m : E) = u f
      field_simp
  have hfin : (φ '' (P : Set _)).Finite := P.finite_toSet.image φ
  refine ⟨hfin.subset hsub, ?_⟩
  have h1 : Set.ncard {u : J → E | (∃ f₀, u f₀ = 1) ∧ (vecHt σ u : ℝ) ≤ T} ≤ P.card :=
    (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_image_le P.finite_toSet).trans (Set.ncard_coe_finset P).le)
  have h2 : (P.card : ℝ) ≤ T ^ (2 * Jc) * (C₀ * R ^ d) ^ Jc := by
    have e1 : P.card = N₀ * hLf.toFinset.card ^ Jc := by
      simp [P, Finset.card_product, Fintype.card_piFinset, hJc]
    rw [e1]
    push_cast
    have e2 : (N₀ : ℝ) ≤ T ^ (2 * Jc) := Nat.floor_le (by positivity)
    have e3 : (hLf.toFinset.card : ℝ) ≤ C₀ * R ^ d := by
      rw [← Set.ncard_eq_toFinset_card _ hLf]; exact hLc
    exact mul_le_mul e2 (pow_le_pow_left₀ (by positivity) e3 _) (by positivity) (by positivity)
  calc _ ≤ (P.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2
    _ = _ := by rw [hR]; ring
