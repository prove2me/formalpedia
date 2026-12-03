-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_core_79ac0efb0fa9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:32:12.597567+00:00
-- url     : https://prove2.me/submissions/bc8371ba-1a27-4d9f-95a8-72c808fa8434

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_8b.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExpress
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutPreimage
import Theorems.hex_b4.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_alg_eq_of_support_05c820a48991
import Theorems.hex_29.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_le_of_mem_support_469da1080839
import Theorems.hex_77.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_rename_dropPhi_a5027e19d640
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ef.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_aeval_eq_zero_of_mem_938035ac7e4d
import Theorems.hex_5c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_mem_of_homog_344f22dd36be
import Theorems.hex_c0.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__isMultiHomog_of_1ad9dffa07fb
import Theorems.hex_cb.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__scale_of_9cdefe244f78
import Theorems.hex_7c.hex_42.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__sub_mem_of_ba7efb2a1b4c
import Theorems.hex_52.hex_01.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_isMultiHomogIdeal_pointIdeal_d9ca5e950d3a
import Theorems.hex_fa.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_comap_pointIdeal_blockIncl_bac95bce694c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {O : Type} [CommRing O]
  {M M' : ℕ}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
theorem _root_.solution {Φ : Type} [Field Φ] [Algebra O Φ] (P Q : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ)
    (L : Fin M → MRing (bundleIdx (bundleIdx ι M) M') O) (H : MRing (bundleIdx (bundleIdx ι M) M') O)
    (δ : Option (Option K) → ℕ) (hδ : δ (some none) = 0) (hL : ∀ i, _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (L i) δ)
    (hQ : ∀ i, aeval Q (L i) = aeval Q H * Q ⟨some none, i⟩) (i₀ : Fin M)
    (hrel : ∀ i, L i₀ * X ⟨some none, i⟩ - X ⟨some none, i₀⟩ * L i ∈ pointIdeal O P) :
    ∀ q ∈ pointIdeal O Q, ∃ n : ℕ, L i₀ ^ n * q ∈ pointIdeal O P ⊔
      (pointIdeal O (fun p => Q (FieldNumbers.blockIncl secondFactorBlocks (bundleIdx (bundleIdx ι M) M') p))).map
        (rename (FieldNumbers.blockIncl secondFactorBlocks (bundleIdx (bundleIdx ι M) M'))) := by
  classical
  set f := FieldNumbers.blockIncl (secondFactorBlocks (K := K)) (bundleIdx (bundleIdx ι M) M') with hf
  set A := pointIdeal O P ⊔ (pointIdeal O (fun p => Q (f p))).map (rename f) with hA

  have hfree : ∀ i, rename f (aeval (dropPhi O) (L i)) = L i := by
    intro i
    have := alg_eq_of_support ((rename f).comp (aeval (dropPhi O))) (AlgHom.id O _) (L i)
      (fun m hm p hp => by
        have hle := le_of_mem_support (hL i) hm p
        have hp0 : m p ≠ 0 := Finsupp.mem_support_iff.mp hp
        have hne : p.1 ≠ some none := fun h => by
          rw [h, hδ] at hle
          omega
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        exact rename_dropPhi p hne)
    simpa using this

  let Λ₁ : Option (Option K) → Option (Option K) → ℕ := fun o => if o = some none then δ else Pi.single o 1
  let Λ : (Option (Option K) → ℕ) →+ (Option (Option K) → ℕ) :=
    { toFun := fun d => ∑ o, d o • Λ₁ o
      map_zero' := by simp
      map_add' := fun d d' => by simp [add_smul, Finset.sum_add_distrib] }
  have hΛ : ∀ v : Σ o, bundleIdx (bundleIdx ι M) M' o, Λ (blockWeight _ v) = Λ₁ v.1 := by
    intro v
    simp only [Λ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, blockWeight]
    rw [Finset.sum_eq_single v.1]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hgh : ∀ v, IsWeightedHomogeneous (blockWeight _) (substPhi L v) (Λ (blockWeight _ v)) := by
    intro v
    rw [hΛ]
    rcases v with ⟨_ | _ | k, j⟩
    · simp only [Λ₁, substPhi, if_neg (show (none : Option (Option K)) ≠ some none by simp)]
      exact isWeightedHomogeneous_X O _ _
    · simp only [Λ₁, substPhi, if_pos rfl]
      exact hL j
    · simp only [Λ₁, substPhi, if_neg (show some (some k) ≠ some none by simp)]
      exact isWeightedHomogeneous_X O _ _

  have hform : ∀ (b : Option (Option K) → ℕ) (q : MRing (bundleIdx (bundleIdx ι M) M') O),
      _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog q b → q ∈ pointIdeal O Q → L i₀ ^ b (some none) * q ∈ A := by
    intro b q hqb hqQ
    have hσ : bind₁ (substPhi L) q ∈ pointIdeal O Q := by
      refine mem_of_homog (bind₁_isMultiHomog_of Λ _ hgh hqb) ?_
      rw [aeval_bind₁]
      have hfun : (fun p => aeval Q (substPhi L p)) =
          fun p => aeval Q (H ^ blockWeight (bundleIdx (bundleIdx ι M) M') p (some none) * X p) := by
        funext p
        rcases p with ⟨_ | _ | k, j⟩
        · simp [substPhi, blockWeight]
        · simp only [substPhi, blockWeight, Pi.single_eq_same, pow_one, map_mul, aeval_X]
          exact hQ j
        · simp [substPhi, blockWeight]
      rw [hfun, ← aeval_bind₁, bind₁_scale_of (some none) H X hqb, bind₁_X_left, AlgHom.id_apply, map_mul,
        aeval_eq_zero_of_mem hqQ, mul_zero]
    have e1 := bind₁_scale_of (some none) (L i₀) X hqb
    rw [bind₁_X_left, AlgHom.id_apply] at e1
    have e2 := bind₁_scale_of (some none) (X ⟨some none, i₀⟩) (substPhi L) hqb
    have h1 : L i₀ ^ b (some none) * q - X ⟨some none, i₀⟩ ^ b (some none) * bind₁ (substPhi L) q ∈
        pointIdeal O P := by
      rw [← e1, ← e2]
      refine bind₁_sub_mem_of _ _ _ (fun v => ?_) q
      rcases v with ⟨_ | _ | k, j⟩
      · simp [substPhi, blockWeight]
      · simpa [substPhi, blockWeight] using hrel j
      · simp [substPhi, blockWeight]
    have heq : rename f (aeval (dropPhi O) (bind₁ (substPhi L) q)) = bind₁ (substPhi L) q := by
      have hh : ((rename f).comp ((aeval (dropPhi O)).comp (bind₁ (substPhi L)))) = bind₁ (substPhi L) := by
        apply MvPolynomial.algHom_ext
        intro p
        rw [AlgHom.comp_apply, AlgHom.comp_apply, bind₁_X_right]
        rcases p with ⟨_ | _ | k, j⟩
        · exact rename_dropPhi _ (by simp)
        · exact hfree j
        · exact rename_dropPhi _ (by simp)
      exact congrArg (fun φ => φ q) hh
    have h2 : bind₁ (substPhi L) q ∈ (pointIdeal O (fun p => Q (f p))).map (rename f) := by
      rw [← heq]
      refine Ideal.mem_map_of_mem _ ?_
      rw [← comap_pointIdeal_blockIncl, Ideal.mem_comap, heq]
      exact hσ
    have h3 := A.add_mem (Ideal.mem_sup_left h1)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ (X ⟨some none, i₀⟩ ^ b (some none)) h2))
    rwa [sub_add_cancel] at h3
  intro q hq
  have hsat : ∀ b, ∃ n : ℕ, L i₀ ^ n *
      weightedHomogeneousComponent (blockWeight (bundleIdx (bundleIdx ι M) M')) b q ∈ A := fun b =>
    ⟨_, hform b _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      (isMultiHomogIdeal_pointIdeal Q q hq b)⟩
  choose nn hnn using hsat
  obtain ⟨S, hS⟩ : ∃ S : Finset (Option (Option K) → ℕ),
      q = ∑ b ∈ S, weightedHomogeneousComponent (blockWeight (bundleIdx (bundleIdx ι M) M')) b q := by
    have hfin := weightedHomogeneousComponent_finsupp (w := blockWeight (bundleIdx (bundleIdx ι M) M')) q
    refine ⟨hfin.toFinset, ?_⟩
    conv_lhs => rw [← sum_weightedHomogeneousComponent (blockWeight (bundleIdx (bundleIdx ι M) M')) q]
    exact finsum_eq_sum _ hfin
  refine ⟨∑ b ∈ S, nn b, ?_⟩
  rw [hS, Finset.mul_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := nn) (fun _ _ => Nat.zero_le _) hb), pow_add,
    mul_assoc]
  exact Ideal.mul_mem_left _ _ (hnn b)
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
