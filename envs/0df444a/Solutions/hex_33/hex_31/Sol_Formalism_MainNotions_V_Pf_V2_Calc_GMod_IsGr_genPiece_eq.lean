-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.genPiece_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:22:41.719645+00:00
-- url     : https://prove2.me/submissions/3990643f-53f4-4507-a9ee-a2680e87b574

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_dc.hex_7c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_eq_of_le_of_iSup_eq_top
import Theorems.hex_71.hex_51.Thm_Formalism_MainNotions_V_Pf_V2_Calc_genPiece_le
import Theorems.hex_e0.hex_f2.Thm_Formalism_MainNotions_V_Pf_V2_Calc_mem_genPiece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace GMod.IsGr
theorem _root_.solution {F : GMod B R k} (hF : F.IsGr 𝒜) (h𝒜 : ⨆ d, 𝒜 d = ⊤)
    {T : Finset F.M} {dg : F.M → Deg k} (hdg : ∀ x ∈ T, x ∈ F.gr (dg x))
    (hspan : Submodule.span R (T : Set F.M) = ⊤) (m : Deg k) :
    genPiece 𝒜 F T dg m = F.gr m := by
  refine eq_of_le_of_iSup_eq_top (G := genPiece 𝒜 F T dg) (H := F.gr) ?_
    hF.internal.submodule_iSupIndep ?_ m
  · intro m
    refine genPiece_le fun x hx a ha => ?_
    have := hF.smul_mem ha (hdg x hx)
    rwa [sub_add_cancel] at this
  · rw [eq_top_iff]
    intro y _
    have key : ∀ x ∈ T, ∀ a : R, a • x ∈ ⨆ m, genPiece 𝒜 F T dg m := by
      intro x hx a
      have ha : a ∈ ⨆ d, 𝒜 d := by rw [h𝒜]; trivial
      refine Submodule.iSup_induction _
        (motive := fun a => a • x ∈ ⨆ m, genPiece 𝒜 F T dg m) ha ?_ ?_ ?_
      · intro d a ha
        refine Submodule.mem_iSup_of_mem (d + dg x) (mem_genPiece hx ?_)
        rwa [add_sub_cancel_right]
      · rw [zero_smul]; exact zero_mem _
      · intro a b ha hb
        rw [add_smul]; exact add_mem ha hb
    have hy : y ∈ Submodule.span R (T : Set F.M) := by rw [hspan]; trivial
    have hall : ∀ a : R, a • y ∈ ⨆ m, genPiece 𝒜 F T dg m := by
      refine Submodule.span_induction
        (p := fun y _ => ∀ a : R, a • y ∈ ⨆ m, genPiece 𝒜 F T dg m) ?_ ?_ ?_ ?_ hy
      · intro x hx a
        exact key x hx a
      · intro a
        rw [smul_zero]; exact zero_mem _
      · intro x y _ _ hx hy a
        rw [smul_add]; exact add_mem (hx a) (hy a)
      · intro r x _ hx a
        rw [smul_smul]; exact hx _
    simpa using hall 1
end GMod.IsGr
end Formalism.MainNotions.V.Pf.V2.Calc
