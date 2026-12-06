-- Prove2me | solution 1 for GlobalTheory.NL.KillLevels.annihilate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:40:21.093256+00:00
-- url     : https://prove2.me/submissions/9172c365-3498-4982-ac44-ec4e06b7fb69

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Theorems.hex_48.hex_57.Thm_GlobalTheory_NL_AtZero_chi_gam_zpow_ne_one
import Theorems.hex_1b.hex_ea.Thm_GlobalTheory_NL_KillLevels_Ex_eq
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_NL_KillLevels_aeval_erase
import Theorems.hex_de.hex_78.Thm_GlobalTheory_NL_KillLevels_algebraMap_uU_zpow
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_NL_KillLevels_exists_jump
import Theorems.hex_3d.hex_e5.Thm_GlobalTheory_NL_KillLevels_kill
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_NL_KillLevels_map_sub_smul
import Theorems.hex_c5.hex_c1.Thm_GlobalTheory_NL_KillLevels_step
import Theorems.hex_70.hex_69.Thm_GlobalTheory_NL_LatFil_lat_eq_fil
import Theorems.hex_dc.hex_8f.Thm_GlobalTheory_NL_Model_ex_mem_Lat
import Theorems.hex_85.hex_30.Thm_GlobalTheory_NL_Model_ex_smul
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_bb.hex_2d.Thm_GlobalTheory_T_mem_wachN_iff_expansion
import Theorems.hex_3f.hex_33.Thm_GlobalTheory_T_wachN_invQPow_gamma_stable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ y : ℕ, 1 ≤ y → ∀ Fs : Finset (↥(OL LL))ˣ, (∀ a ∈ Jumps (PD := (D.loc l).PD K) T, ∀ j : ℕ, 1 ≤ j → j ≤ y → uU W ^ (-(a + j)) ∈ Fs) → ∀ x ∈ invN W T (W.Q ^ y), Polynomial.aeval (W.γ T) (∏ c ∈ Fs, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) x ∈ W.N T := by
  classical
  intro D HW F Cm l _ K s LL h W T hT y hy Fs hFs x hx
  have hx' : W.Q ^ y • x ∈ W.N T := by simpa [invN, smulA] using hx
  obtain ⟨hγ, hgam⟩ := GlobalTheory.T.wachN_invQPow_gamma_stable D HW F Cm l K s LL h T hT y
  let S : W.DD T → Prop := fun z => W.Q ^ y • z ∈ W.N T
  let op : (↥(OL LL))ˣ → W.DD T → W.DD T := fun d z => W.γ T z - (d : ↥(OL LL)) • z
  let Pf : Finset (↥(OL LL))ˣ → W.DD T → W.DD T := fun A z =>
    Polynomial.aeval (W.γ T) (∏ c ∈ A, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) z
  have hP0 : ∀ z, Pf ∅ z = z := by intro z; simp [Pf]
  have hP : ∀ A d z, d ∈ A → Pf A z = Pf (A.erase d) (op d z) := fun A d z hd => aeval_erase W T A d z hd
  have hS : ∀ d z, S z → S (op d z) := fun d z hz =>
    (map_sub_smul W T 0 1 (((Cm l).C K s LL h).tie.levB T 0 1)
      (GlobalTheory.NL.Model.ex_smul (Cm l) h T 0 1) y z (d : ↥(OL LL)) hz (hγ z hz)).1
  have hSA : ∀ A z, S z → S (Pf A z) := by
    intro A
    refine Finset.induction_on A ?_ ?_
    · intro z hz; rw [hP0]; exact hz
    · intro d A hd ih z hz
      rw [hP (insert d A) d z (Finset.mem_insert_self d A), Finset.erase_insert hd]
      exact ih _ (hS d z hz)
  have hQ : S (Pf Fs x) := hSA Fs x hx'
  refine (GlobalTheory.T.mem_wachN_iff_expansion D HW F Cm l K s LL h T hT y (Pf Fs x) hQ).2 ?_
  intro i ζ hζ
  obtain ⟨τ, hτ⟩ := (GlobalTheory.NL.Points.points D HW l K s LL h).1 i ζ hζ
  obtain ⟨w, hw0, hw⟩ := hgam i ζ hζ
  have hlat := GlobalTheory.NL.LatFil.lat_eq_fil D HW F Cm l K s LL h T hT i ζ τ hτ
  let c : ℤ → (↥(OL LL))ˣ := fun k => uU W ^ (k - (y : ℤ))
  have hu0 : algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) ≠ 0 :=
    ((W.χΓ W.gam).isUnit.map (algebraMap ↥(OL LL) ↥LL.1)).ne_zero
  have hc : Function.Injective c := by
    intro a b hab
    by_contra hne
    have h1 : algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) ^ (a - (y : ℤ)) =
        algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) ^ (b - (y : ℤ)) :=
      (algebraMap_uU_zpow W _).symm.trans
        ((congrArg (fun e : (↥(OL LL))ˣ => algebraMap ↥(OL LL) ↥LL.1 (e : ↥(OL LL))) hab).trans
          (algebraMap_uU_zpow W _))
    refine GlobalTheory.NL.AtZero.chi_gam_zpow_ne_one W (a - b) (sub_ne_zero.2 hne) ?_
    have e : a - b = (a - (y : ℤ)) - (b - (y : ℤ)) := by ring
    rw [e, zpow_sub₀ hu0, h1, div_self (zpow_ne_zero _ hu0)]
  have hE : ∀ z, S z → ∀ j, Ex (Cm l) h T i ζ y z j ∈ SubF (HW l) h T i τ j := by
    intro z hz j
    rw [Ex_eq (Cm l) h T i ζ y z hz]
    exact ((hlat _).1 (GlobalTheory.NL.Model.ex_mem_Lat (Cm l) h T i ζ ⟨_, hz⟩)).2 j
  have hbdd : ∀ z, S z → ∃ m : ℤ, ∀ k < m, Ex (Cm l) h T i ζ y z k = 0 := by
    intro z hz
    rw [Ex_eq (Cm l) h T i ζ y z hz]
    exact ((Cm l).C K s LL h).tie.levB_supp T i ζ ⟨_, hz⟩
  obtain ⟨m, hm⟩ := hbdd x hx'
  have key := kill (SubF (HW l) h T i τ) y S (Ex (Cm l) h T i ζ y) c hc Pf op hP0 hP hS hE
    (fun d z k hz hk =>
      ⟨(step (Cm l) h T i ζ τ y w hw0 hγ hw hE (d : ↥(OL LL)) z k hz hk).1, fun hd =>
        (step (Cm l) h T i ζ τ y w hw0 hγ hw hE (d : ↥(OL LL)) z k hz hk).2
          (by rw [hd]; exact algebraMap_uU_zpow W _)⟩)
    Fs x m hx' (fun j hj => by rw [hm j hj]; exact Submodule.zero_mem _)
    (fun k _ hb => by
      obtain ⟨a, ha, h1, h2⟩ := exists_jump (HW l) h T i τ y k hb
      have h3 := hFs a ⟨τ, ha⟩ ((y : ℤ) - k - a).toNat (by omega) (by omega)
      have e : -(a + ((((y : ℤ) - k - a).toNat : ℕ) : ℤ)) = k - (y : ℤ) := by omega
      rw [e] at h3
      exact h3)
  obtain ⟨m', hm'⟩ := hbdd _ hQ
  refine ⟨fun j => Ex (Cm l) h T i ζ y (Pf Fs x) (j + y), (hlat _).2 ⟨⟨m' - y, fun k hk => hm' _ (by omega)⟩,
    fun k => ?_⟩, fun j => ?_⟩
  · have h1 := key (k + y)
    rw [add_sub_cancel_right] at h1
    exact h1
  · show _ = Ex (Cm l) h T i ζ y (Pf Fs x) (j - y + y)
    rw [sub_add_cancel, Ex_eq (Cm l) h T i ζ y _ hQ]
