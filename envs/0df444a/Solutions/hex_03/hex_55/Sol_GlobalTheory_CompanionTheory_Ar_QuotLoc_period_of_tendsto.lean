-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.QuotLoc.period_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:52:43.018147+00:00
-- url     : https://prove2.me/submissions/6a844bb7-6fb4-4a9c-a122-12a40b254a2c

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_2e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodSetClosedStatement
import Definitions.hex_15.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodHolomorphicContinuationStatement
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSectionEqOfConnectedStatement
import Definitions.hex_e5.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeDiscreteFreeStatement
import Definitions.hex_38.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpLogCoverBound
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_d2.hex_7e.Thm_GlobalTheory_T_period_lattice_discrete_free
import Theorems.hex_0f.hex_bf.Thm_GlobalTheory_T_period_set_closed
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotLoc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat Metric
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.QuotLoc
theorem _root_.solution (e : FamExp G M B ψ) (hsep : IsSeparated G.hom) (hhol : IsHolPts B ψ)
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B) {bs : ℕ → Fin n → ℂ} {q : ℕ → Fin g → ℂ} {p : Fin g → ℂ}
    (hb : Tendsto bs atTop (𝓝 b₀)) (hq : Tendsto q atTop (𝓝 p))
    (hper : ∀ m, q m ∈ e.per (bs m)) : p ∈ e.per b₀ := by
  by_cases hfreq : ∃ᶠ m in atTop, bs m = b₀
  · obtain ⟨Γ₀, hΓ, hdisc, -, -⟩ := GlobalTheory.T.period_lattice_discrete_free R G g n M B ψ e b₀ hb₀
    have hcl : IsClosed (Γ₀ : Set (Fin g → ℂ)) := by
      haveI := hdisc
      exact AddSubgroup.isClosed_of_discrete (H := Γ₀.toAddSubgroup)
    rw [hΓ] at hcl
    refine hcl.mem_of_frequently_of_tendsto (hfreq.mono fun m hm => ?_) hq
    rw [← hm]
    exact hper m
  · have hne : ∀ᶠ m in atTop, bs m ≠ b₀ := not_frequently.mp hfreq
    classical
    let s : (Fin n → ℂ) → (Fin g → ℂ) := fun b =>
      if h : b ≠ b₀ ∧ ∃ m, bs m = b then q (Nat.find h.2) else p
    have hs₀ : s b₀ = p := dif_neg (fun h => h.1 rfl)
    have hcont : ContinuousAt s b₀ := by
      rw [ContinuousAt, hs₀]
      intro U hU
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hq hU)
      have hV : ∀ᶠ b in 𝓝 b₀, ∀ k ∈ Finset.range K, bs k ≠ b₀ → b ≠ bs k := by
        rw [Filter.eventually_all_finset]
        intro k _
        by_cases hk : bs k = b₀
        · exact Eventually.of_forall fun _ h => absurd hk h
        · filter_upwards [eventually_ne_nhds (Ne.symm hk)] with b hb' _ using hb'
      refine Filter.mem_map.mpr ?_
      filter_upwards [hV] with b hbV
      show s b ∈ U
      by_cases h : b ≠ b₀ ∧ ∃ m, bs m = b
      · have hsb : s b = q (Nat.find h.2) := dif_pos h
        rw [hsb]
        have hspec : bs (Nat.find h.2) = b := Nat.find_spec h.2
        refine hK _ ?_
        by_contra hlt
        refine hbV _ (Finset.mem_range.mpr (not_le.mp hlt)) ?_ hspec.symm
        rw [hspec]
        exact h.1
      · have hsb : s b = p := dif_neg h
        rw [hsb]
        exact mem_of_mem_nhds hU
    have hfr : ∃ᶠ b in 𝓝 b₀, b ∈ B ∧ s b ∈ e.per b := by
      refine hb.frequently (Eventually.frequently ?_)
      filter_upwards [hne, hb (hhol.1.mem_nhds hb₀)] with m hm hmB
      refine ⟨hmB, ?_⟩
      have h : bs m ≠ b₀ ∧ ∃ k, bs k = bs m := ⟨hm, m, rfl⟩
      obtain ⟨k, hk, hsk⟩ : ∃ k, bs k = bs m ∧ s (bs m) = q k := ⟨Nat.find h.2, Nat.find_spec h.2, dif_pos h⟩
      rw [hsk, ← hk]
      exact hper k
    have := GlobalTheory.T.period_set_closed R G g n M B ψ e hsep hhol b₀ hb₀ s hcont hfr
    rwa [hs₀] at this
end GlobalTheory.CompanionTheory.Ar.QuotLoc
