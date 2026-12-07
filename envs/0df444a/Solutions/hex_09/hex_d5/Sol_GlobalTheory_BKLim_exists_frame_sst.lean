-- Prove2me | solution 1 for GlobalTheory.BKLim.exists_frame_sst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:48.745687+00:00
-- url     : https://prove2.me/submissions/c75cd5ab-5a3a-48f5-adee-6653dcadd8da

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_0f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsSemistable
import Definitions.hex_21.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineLatticePeriodsOnDisc
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameHeightOfJumpsLeStatement
import Definitions.hex_7f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeBasisDeRhamLatticeStatement
import Definitions.hex_44.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableSeedOfAcrisPeriodsStatement
import Definitions.hex_fb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTrivialCocycleCrystallinePeriodDataStatement
import Definitions.hex_86.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableLatticePeriodsAcrisStatement
import Definitions.hex_27.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistablePeriodsStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistableBoundedJumps
import Theorems.hex_a2.hex_7a.Thm_GlobalTheory_BKLim_crys_seed
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_MemLoc_fits_inv
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_T_exists_breuilKisinFrame_semistablePeriods
import Theorems.hex_eb.hex_9f.Thm_GlobalTheory_T_exists_breuilKisin_frame_height_of_jumps_le
import Theorems.hex_60.hex_20.Thm_GlobalTheory_T_exists_hodge_basis_deRham_lattice
import Theorems.hex_29.hex_e2.Thm_GlobalTheory_T_exists_semistable_lattice_periods_acris
import Theorems.hex_1c.hex_18.Thm_GlobalTheory_T_exists_trivial_cocycle_crystalline_period_data
import Theorems.hex_79.hex_48.Thm_GlobalTheory_T_semistableSeed_of_acris_periods
import Theorems.hex_03.hex_e7.Thm_GlobalTheory_sst_isDR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
namespace GlobalTheory.BKLim
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (N : ℕ) (d : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]), Continuous ρ → IsSst P (qRep ρ) → (DdR (P.PD K) (qRep ρ) ≤ FilV (P.PD K) (LL := ℚ_[l]) (V := Fin d → ℚ_[l]) (-(N : ℤ)) ∧ DdR (P.PD K) (qRep ρ) ⊓ FilV (P.PD K) (LL := ℚ_[l]) (V := Fin d → ℚ_[l]) ((N : ℤ) + 1) = ⊥) → ∃ F : Frame bk N d fun g => (ρ g).val, F.IsDR ∧ (IsCrys (P.PD K) (qRep ρ) → F.IsCr) := by
  intro l _ K bk τ hτ P AI T N d ρ hρc hsst hjump
  obtain ⟨C, hC⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l P AI T
  have hinv := GlobalTheory.MemLoc.fits_inv l P AI T C hC
  have hdr : IsDR (P.PD K) (qRep ρ) := GlobalTheory.sst_isDR l P AI T K _ (qRep ρ) hsst
  obtain ⟨H, hH⟩ := GlobalTheory.T.exists_hodge_basis_deRham_lattice l K P AI T C hC (bk.ev bk.E) bk.span_ev d ρ hdr
  have hHN := hH N hjump
  have hunit : ∀ g, IsUnit ((ρ g).val) := fun g => (ρ g).isUnit
  obtain ⟨s, hs⟩ : ∃ s : WSeed bk d (fun g => (ρ g).val) τ, IsCrys (P.PD K) (qRep ρ) → ∀ g, s.κ g = 1 := by
    by_cases hc : IsCrys (P.PD K) (qRep ρ)
    · obtain ⟨sd⟩ := GlobalTheory.BKLim.crys_seed l K bk τ hτ P AI T d ρ hρc hc
      obtain ⟨s', hs'⟩ := GlobalTheory.T.exists_trivial_cocycle_crystalline_period_data l K bk τ hτ d _ sd
      exact ⟨s', fun _ => hs'⟩
    · obtain ⟨N', c₁, c₂, c₃, k₀, F, F', X, X', Z, Z', κ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        GlobalTheory.T.exists_semistable_lattice_periods_acris l K bk P AI T C hC d ρ hsst
      obtain ⟨s⟩ := GlobalTheory.T.semistableSeed_of_acris_periods l K bk C τ hτ d (fun g => (ρ g).val) N' c₁ c₂ c₃ k₀ F F' X X' Z Z' κ
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨s, fun h => absurd h hc⟩
  obtain ⟨N', F, hFdr, hFcr⟩ := GlobalTheory.T.exists_breuilKisinFrame_semistablePeriods l K bk τ hτ d _ hunit s
  obtain ⟨F₀, -, hε⟩ := GlobalTheory.T.exists_breuilKisin_frame_height_of_jumps_le l K bk τ hτ C hinv.2 N' N d _ F hFdr H hHN
  refine ⟨F₀, ?_, fun hc => ?_⟩
  · unfold Frame.IsDR Frame.IsBeta at hFdr ⊢
    rw [hε]; exact hFdr
  · have := hFcr (hs hc)
    unfold Frame.IsCr at this ⊢
    rw [hε]; exact this
end GlobalTheory.BKLim
