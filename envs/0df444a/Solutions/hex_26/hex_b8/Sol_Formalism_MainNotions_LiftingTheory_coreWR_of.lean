-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.coreWR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:29.502914+00:00
-- url     : https://prove2.me/submissions/21870ee1-bab2-43e9-80de-32a672933b8b

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_f1.hex_9d.Thm_Formalism_MainNotions_LiftingTheory_gen_ceil_eq
import Theorems.hex_36.hex_11.Thm_Formalism_MainNotions_LiftingTheory_gen_tsum_eq
import Theorems.hex_85.hex_45.Thm_Formalism_MainNotions_LiftingTheory_gen_Oform
import Theorems.hex_8e.hex_7f.Thm_Formalism_MainNotions_LiftingTheory_gen_WR_num
import Theorems.hex_0f.hex_2b.Thm_Formalism_MainNotions_LiftingTheory_gen_resQ_elem
import Theorems.hex_55.hex_25.Thm_Formalism_MainNotions_LiftingTheory_gen_finrank_one
import Theorems.hex_b6.hex_66.Thm_Formalism_MainNotions_LiftingTheory_wmap_n_pos
import Theorems.hex_fd.hex_46.Thm_Formalism_MainNotions_LiftingTheory_wmap_Jumps
import Theorems.hex_c2.hex_63.Thm_Formalism_MainNotions_LiftingTheory_wmap_KillsH
import Theorems.hex_10.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_wmap_sI_mem
import Theorems.hex_19.hex_e5.Thm_Formalism_MainNotions_LiftingTheory_wmap_three
import Theorems.hex_41.hex_ec.Thm_Formalism_MainNotions_LiftingTheory_frobenius_q_pow_mem_letter
import Theorems.hex_b5.hex_01.Thm_Formalism_MainNotions_LiftingTheory_q_pow_smul_mem_frobenius_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_82.hex_81.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_cost_all
import Theorems.hex_b5.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters
import Theorems.hex_c5.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters_extended
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair IsGen Letters lagrange_and_w_all descent_cost_all dual_w_by_letters dual_w_by_letters_extended cost cW)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (g : W.Gam) (z : ℤ_[ℓ]ˣ)
    (hz : algebraMap ℤ_[ℓ] O (z : ℤ_[ℓ]) = (W.χΓ g : O)) (hgen : IsGen ℓ z) (hX : coreWX W)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hJQ : JumpsQuot W) (hB : PhiBasis W)
    (hI : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → PhiLinInj W T) : coreWR W 10 := by
  subst hp
  intro hA T₁ T₂ F Mi hi hS hJ i
  have hn : NeZero n := ⟨(wmap_n_pos W).ne'⟩
  have hs := hA.2.1
  have h3 : 3 ≤ PD.p := wmap_three PD.hp hA.2.2
  have hK := fun i => wmap_KillsH W hs hX F Mi hi hS hJ i
  have hsI := fun i => wmap_sI_mem W F i _ (hK i)
  obtain ⟨w, hw⟩ := ((h9 T₁ hS.1 hs hA.2.2).2.2 (gen_finrank_one hA.1)).1.2.2.1
  obtain ⟨_, E2, _, _, _, E6⟩ := dual_w_by_letters_extended PD.p hA.2.2 (LetA O n) _ n (DZ PD.p W T₂)
    (gLetters W g z hz F hS.1 hS.2.1) (fun i => sI W F i) (Hmax n Mi hi) W.π₀ (w : LetA O n) hgen hw hK
    (fun i => ⟨(hsI i).1, (hsI i).2.2⟩)
  obtain ⟨UnramifiedEulerProductIntegral, E6b⟩ := E6 Mi hi
    (fun i => frobenius_q_pow_mem_letter W hs T₂ Mi hi
      (h5 T₂ Mi hi hS.2.1 (wmap_Jumps W T₂ Mi hi (hJQ T₁ T₂ F Mi hi hS hJ))) i)
    (fun i => q_pow_smul_mem_frobenius_span W hs F Mi hi (h5 T₁ Mi hi hS.1 (wmap_Jumps W T₁ Mi hi hJ)) i)
    hB (hI T₂ hS.2.1)
  have hc : Kills W F i (lp W (cost PD.p 0 (sI W F i))) := by
    have h := descent_cost_all.2.2.2.2.2.1 PD.p hA.2.2 (LetA O n) _ (DZ PD.p W T₂) (gPairπ W g z hz F hS.1 hS.2.1 i)
      (sI W F i) 0 hgen (Nat.zero_le _) (hsI i).1
    rw [pow_zero, mul_one] at h
    exact h
  have hcb := descent_cost_all.2.2.2.2.1 PD.p hA.2.2 0 (sI W F i) (Hmax n Mi hi) (Nat.zero_le _) (hsI i).2.1
  have hceil : 1 + Real.logb PD.p ((Hmax n Mi hi : ℝ) + 1) ≤ (cH PD.p (Hmax n Mi hi) : ℝ) :=
    Nat.le_ceil _
  have hcΔ : KillsΔ W F i (lp W (cost PD.p 0 (sI W F i))) := fun y hy _ => hc y hy
  have hr_le : rI W F i ≤ cost PD.p 0 (sI W F i) := Nat.sInf_le hcΔ
  have hr_mem : KillsΔ W F i (lp W (rI W F i)) :=
    Nat.sInf_mem (s := {r : ℕ | KillsΔ W F i (lp W r)}) ⟨_, hcΔ⟩
  have hr_le' : (rI W F i : ℝ) ≤ (cost PD.p 0 (sI W F i) : ℝ) := by exact_mod_cast hr_le
  have hr : (rI W F i : ℝ) ≤
      (sI W F i : ℝ) * PD.p / ((PD.p : ℝ) - 1) ^ 2 + cH PD.p (Hmax n Mi hi) := by
    rw [Nat.cast_zero, sub_zero] at hcb
    linarith
  have hA2 : KillsΔ W F i (W.π₀ ^ AI W F i) := by
    intro y hy _
    unfold AI
    rw [gen_ceil_eq _ _ h3]
    exact E2 i y hy
  obtain ⟨n1, n2, n3, n4, n5⟩ := gen_WR_num PD.p (sI W F i) (Hmax n Mi hi) (rI W F i) h3
    (hsI i).2.1 hr
  refine ⟨le_of_le_of_eq (UnramifiedEulerProductIntegral i).2 (gen_tsum_eq (PD.p : ℝ) _).symm, hA2, hr, hr_mem, ?_, n1, n2, n3,
    n4, n5, ?_⟩
  · intro y hy hΔ
    exact gen_resQ_elem (Nimg W F i) W.π₀ PD.p (AI W F i) (rI W F i) y (hA2 y hy hΔ)
      (hr_mem y hy hΔ)
  · intro j Gc hG hw'
    exact gen_Oform PD.p h3 (Hmax n Mi hi) j Gc _ hG (le_trans hr_le' (E6b i j Gc hG hw'))
end Formalism.MainNotions.LiftingTheory
