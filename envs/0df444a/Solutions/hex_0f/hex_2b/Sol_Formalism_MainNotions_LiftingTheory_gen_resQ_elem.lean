-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gen_resQ_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:33.530818+00:00
-- url     : https://prove2.me/submissions/97fecca2-ba2f-4616-8874-bd89e07505f9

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
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution {A : Type} [CommRing A] {D : Type} [AddCommGroup D] [Module A D]
    (N' : Submodule A D) (π₀ : A) (l a r : ℕ) (y : D) (h1 : π₀ ^ a • y ∈ N')
    (h2 : (l : A) ^ r • y ∈ N') : (π₀ + (l : A)) ^ (a + r) • y ∈ N' := by
  rw [add_pow, Finset.sum_smul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a + r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hia : a ≤ i
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hia
    have e : π₀ ^ (a + t) * (l : A) ^ (a + r - (a + t)) * ((a + r).choose (a + t) : A) =
        (π₀ ^ t * (l : A) ^ (a + r - (a + t)) * ((a + r).choose (a + t) : A)) * π₀ ^ a := by ring
    rw [e, mul_smul]
    exact N'.smul_mem _ h1
  · obtain ⟨t, ht⟩ : ∃ t, a + r - i = r + t := ⟨a - i, by omega⟩
    have e : π₀ ^ i * (l : A) ^ (a + r - i) * ((a + r).choose i : A) =
        (π₀ ^ i * (l : A) ^ t * ((a + r).choose i : A)) * (l : A) ^ r := by rw [ht]; ring
    rw [e, mul_smul]
    exact N'.smul_mem _ h2
end Formalism.MainNotions.LiftingTheory
