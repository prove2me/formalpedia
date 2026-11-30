-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:01.786381+00:00
-- url     : https://prove2.me/submissions/805e7fd4-a60d-4da6-b1d1-09f710d10d82

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_78.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_map_mem_of_span
import Theorems.hex_d8.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_pow_mul_mem
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution {Li : Type} [AddCommGroup Li] [Module Ω Li] (L Vb : Lat ξ Li) (U : X.Opens)
    (hU : IsAffineOpen U) (hall : ∀ x ∈ U, genPt ξ ⤳ x) (hg : genPt ξ ∈ U) (N : ℕ) (hN : (N : Ω) ≠ 0) {r g : ℕ}
    (b : Fin r → Li) (c : Fin g → Li) (hb : LinearIndependent Ω b) (hc : LinearIndependent Ω c)
    (hcs : Submodule.span Ω (Set.range c) = ⊤)
    (hbf : ∀ q : Cpt ξ, q.1 ∈ U → Vb q = Submodule.span (regAt ξ q) (Set.range b))
    (hcf : ∀ q : Cpt ξ, q.1 ∈ U → L q = Submodule.span (regAt ξ q) (Set.range c))
    (T : Li →ₗ[Ω] Li) (D : ℕ) (hD : (D : Ω) ≠ 0) (hTb : ∀ j, T (b j) = (D : Ω) • b j)
    (hsub : ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q N → ∀ e ∈ Vb q, e ∈ L q)
    (hT : ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q N → ∀ e ∈ L q, T e ∈ Vb q) :
    ∃ (m : ℕ) (π : Fin r → Module.Dual Ω Li), 0 < m ∧ (∀ i j, π i (b j) = if i = j then 1 else 0) ∧
      ∀ q : Cpt ξ, q.1 ∈ U → (∀ i, (m : Ω) • b i ∈ L q) ∧ ∀ i, ∀ e ∈ L q, (m : Ω) * π i e ∈ regAt ξ q := by
  classical
  let B := Module.Basis.mk hc hcs.ge
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination Ω b)
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hb))
  let π₀ : Fin r → Module.Dual Ω Li := fun i => LinearMap.proj i ∘ₗ G
  have hπ₀ : ∀ i j, π₀ i (b j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : Fintype.linearCombination Ω b (Pi.single j 1) = b j := by simp
    have h2 := congrArg (fun F => F (Pi.single j (1 : Ω)) i) hG
    simp only [LinearMap.comp_apply, h1, LinearMap.id_apply] at h2
    change G (b j) i = _
    rw [h2, Pi.single_apply]
  have hBc : ∀ j l, B.coord j (c l) = if j = l then 1 else 0 := by
    intro j l
    have : c l = B l := (Module.Basis.mk_apply hc hcs.ge l).symm
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have ha : ∀ i j, ∃ k : ℕ, ∀ q : Cpt ξ, q.1 ∈ U → (N : Ω) ^ k * B.coord j (b i) ∈ regAt ξ q := by
    intro i j
    refine exists_pow_mul_mem U hU hall hg N hN _ fun q hq hu => ?_
    have hm : b i ∈ L q := hsub q hq hu _ (by rw [hbf q hq]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [hcf q hq] at hm
    refine map_mem_of_span (regAt ξ q) c (B.coord j) (fun l => ?_) hm
    rw [hBc]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hu : ∀ i j, ∃ k : ℕ, ∀ q : Cpt ξ, q.1 ∈ U → (N : Ω) ^ k * π₀ i (T (c j)) ∈ regAt ξ q := by
    intro i j
    refine exists_pow_mul_mem U hU hall hg N hN _ fun q hq hu => ?_
    have hm : T (c j) ∈ Vb q := hT q hq hu _ (by rw [hcf q hq]; exact Submodule.subset_span ⟨j, rfl⟩)
    rw [hbf q hq] at hm
    refine map_mem_of_span (regAt ξ q) b (π₀ i) (fun l => ?_) hm
    rw [hπ₀]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  choose ka hka using ha
  choose ku hku using hu
  let k : ℕ := ∑ i, ∑ j, (ka i j + ku i j)
  have hle : ∀ i j, ka i j + ku i j ≤ k := fun i j =>
    (Finset.single_le_sum (f := fun j => ka i j + ku i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (ka i j + ku i j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have mono : ∀ (f : Ω) (k' : ℕ), k' ≤ k → ∀ q : Cpt ξ, (N : Ω) ^ k' * f ∈ regAt ξ q → (N : Ω) ^ k * f ∈ regAt ξ q := by
    intro f k' h q hf
    have : (N : Ω) ^ k * f = (N : Ω) ^ (k - k') * ((N : Ω) ^ k' * f) := by
      rw [← _root_.mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    rw [this]
    exact mul_mem (pow_mem (natCast_mem _ N) _) hf
  have hN0 : N ≠ 0 := fun h => hN (by simp [h])
  have hD0 : D ≠ 0 := fun h => hD (by simp [h])
  refine ⟨N ^ k * D, fun i => (D : Ω)⁻¹ • (π₀ i ∘ₗ T), Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hN0) _) (Nat.pos_of_ne_zero hD0),
    ?_, fun q hq => ⟨fun i => ?_, fun i e he => ?_⟩⟩
  · intro i j
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hTb, map_smul, smul_eq_mul, hπ₀]
    rw [← _root_.mul_assoc, inv_mul_cancel₀ hD, _root_.one_mul]
  · have hs : b i = ∑ j, B.coord j (b i) • c j := by
      conv_lhs => rw [← B.sum_repr (b i)]
      exact Finset.sum_congr rfl fun j _ => by rw [Module.Basis.mk_apply, Module.Basis.coord_apply]
    have e : ((N ^ k * D : ℕ) : Ω) • b i = ∑ j, ((D : Ω) * ((N : Ω) ^ k * B.coord j (b i))) • c j := by
      conv_lhs => rw [hs, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [e]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hr : (D : Ω) * ((N : Ω) ^ k * B.coord j (b i)) ∈ regAt ξ q :=
      mul_mem (natCast_mem _ D) (mono _ _ ((Nat.le_add_right _ _).trans (hle i j)) q (hka i j q hq))
    have hc' : c j ∈ L q := by rw [hcf q hq]; exact Submodule.subset_span ⟨j, rfl⟩
    exact (L q).smul_mem ⟨_, hr⟩ hc'
  · rw [hcf q hq] at he
    induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have e : ((N ^ k * D : ℕ) : Ω) * ((D : Ω)⁻¹ • (π₀ i ∘ₗ T)) (c j) = (N : Ω) ^ k * π₀ i (T (c j)) := by
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        push_cast
        field_simp
      rw [e]
      exact mono _ _ ((Nat.le_add_left _ _).trans (hle i j)) q (hku i j q hq)
    | zero => simpa using zero_mem _
    | add a b' _ _ ha hb' =>
      rw [map_add, mul_add]
      exact add_mem ha hb'
    | smul t a _ ha =>
      have : ((D : Ω)⁻¹ • (π₀ i ∘ₗ T)) (t • a) = (t : Ω) * ((D : Ω)⁻¹ • (π₀ i ∘ₗ T)) a := by
        rw [show t • a = (t : Ω) • a from rfl, map_smul, smul_eq_mul]
      rw [this, mul_left_comm]
      exact mul_mem t.2 ha
end GlobalTheory.CompanionTheory.Ar.Sandwich
