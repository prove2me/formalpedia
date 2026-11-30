-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.length_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:19:34.970143+00:00
-- url     : https://prove2.me/submissions/c1bf01b6-7edd-4d45-a620-fcbb120ab2ef

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_c7.hex_83.Thm_P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_f_gr__6e9b12fa7aa5
import Theorems.hex_db.hex_68.Thm_P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_g_gr__dc3882b1b774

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
include S
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (m : Deg k) :
    Module.length B (F.gr m) = Module.length B (F'.gr m) + Module.length B (F''.gr m) := by
  refine Module.length_eq_add_of_exact
    (LinearMap.restrict (S.f.restrictScalars B) (p := F'.gr m) (q := F.gr m) (f_gr' S m))
    (LinearMap.restrict (S.g.restrictScalars B) (p := F.gr m) (q := F''.gr m) (g_gr' S m))
    ?_ ?_ ?_
  · intro x y hxy
    exact Subtype.ext (S.inj (congrArg Subtype.val hxy))
  · rintro ⟨x, hx⟩
    rw [S.g_gr] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · intro x
    constructor
    · intro hx
      have hx' : S.g x.1 = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := (S.exact _).1 hx'
      refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
      rw [S.f_gr]
      show S.f y ∈ F.gr m
      rw [hy]
      exact x.2
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((S.exact _).2 ⟨y.1, rfl⟩)
end Formalism.MainNotions.V.Pf.V2.Calc.E1
