-- Prove2me | solution 1 for UpperTheory.N.liftK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:08:37.2139+00:00
-- url     : https://prove2.me/submissions/1649ff41-a5f0-4c5b-9491-f3a5c3154c20

import Mathlib
import Definitions.hex_6e.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfCrystallineLift
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Definitions.hex_0f.hex_17.Def_Development_AutomorphicArithmetic_ResidueCharacters_LiftKOf
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_56.hex_93.Thm_Formalism_MainNotions_N_Hmax_const_le
import Theorems.hex_a7.hex_6f.Thm_Formalism_MainNotions_N_LiftF_mono
import Theorems.hex_cf.hex_37.Thm_UpperTheory_N_LocNum_exists_up
import Theorems.hex_e7.hex_97.Thm_UpperTheory_N_LocRes_caseB
import Theorems.hex_f6.hex_a4.Thm_UpperTheory_N_LocRes_res_crys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
namespace UpperTheory.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (h54 : LiftingTheory.LiftTheoremAllCases D HW F 23 32 32) (hres : ElementDenominator.CrystallineRestrictionToExtension D.loc)
    (hF : ∀ K LL : FinExt l, TruncatedSeriesCountingIdentities.FontaineAt ((D.loc l).PD K) ↥LL.1 ↥(OL LL)) : LiftK (D.loc l) := by
  intro N h K LL hC T₁ T₂ f hc1 hc2 hon hj
  obtain ⟨K', hKK, hg, hKs, hnor, hidx⟩ := LocNum.exists_up hC
  have hle : GK K' ≤ GK K := GK_le hKK
  have hrn : (Subgroup.inclusion hle).range.Normal := by
    rw [Subgroup.inclusion_range]; exact hnor.subgroupOf _
  have hB := LocRes.caseB (D.loc l) (HW l) hg hKs
  obtain ⟨r1, j1⟩ := LocRes.res_crys D.loc hres hF hKK hle T₁ hc1
  obtain ⟨r2, -⟩ := LocRes.res_crys D.loc hres hF hKK hle T₂ hc2
  have hJ : LiftingTheory.JumpsLet ((HW l).W K' _ LL hg) (LocRes.res hle T₁) (fun _ => h) (fun _ => h) :=
    fun _ τ _ a ha => hj _ a ((j1 τ a).1 ha)
  have h1 := ((h54.2.2.2.2 l K' K hKK hle (hnor.subgroupOf _) _ LL hg).1 hrn T₁ T₂ f (fun _ => h) (fun _ => h)
    ⟨r1, r2, hon⟩ hJ).2 hB
  have h2 := (h54.2.2.2.1 l K' _ LL hg (LocRes.res hle T₁) (fun _ => h) (fun _ => h) r1 hJ).2.1 hB
  refine LiftF_mono _ f ?_ h1
  have hH := Hmax_const_le (Module.finrank ℚ_[l] ↥(K0 K')) h h
  rw [(HW l).W_s] at h2 ⊢
  rw [(D.loc l).PD_p] at h2 ⊢
  have h3 : LiftingTheory.ePB l (sN l N) (LiftingTheory.Mmax (Module.finrank ℚ_[l] ↥(K0 K')) fun _ => h) (LiftingTheory.Hmax (Module.finrank ℚ_[l] ↥(K0 K')) (fun _ => h) fun _ => h)
      (LiftingTheory.jumpSet ((HW l).W K' (sN l N) LL hg) (LocRes.res hle T₁)
        (LiftingTheory.Mmax (Module.finrank ℚ_[l] ↥(K0 K')) fun _ => h) (LiftingTheory.Mmax (Module.finrank ℚ_[l] ↥(K0 K')) fun _ => h)) ≤
      32 * (LiftingTheory.Hmax (Module.finrank ℚ_[l] ↥(K0 K')) (fun _ => h) (fun _ => h) * sN l N + 1) := by
    exact_mod_cast h2
  have h4 : LiftingTheory.Hmax (Module.finrank ℚ_[l] ↥(K0 K')) (fun _ => h) (fun _ => h) * sN l N ≤
      2 * h * sN l N := Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add h3 hidx).trans ?_
  unfold eL lamN
  omega
end UpperTheory.N
