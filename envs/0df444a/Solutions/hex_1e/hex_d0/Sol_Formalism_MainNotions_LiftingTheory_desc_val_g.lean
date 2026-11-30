-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.desc_val_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:03:24.483309+00:00
-- url     : https://prove2.me/submissions/4bbedcad-58d4-490e-8fa9-3e388caad8f2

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
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (K K' : FinExt l) (hKK : K'.1 ≤ K.1) (h0 : K0 K ≤ K'.1)
    (hd : Module.finrank ↥(K0 K) ↥K.1 = l - 1) :
    padicValNat l (Module.finrank ℚ_[l] ↥K.1 / Module.finrank ℚ_[l] ↥K'.1) = 0 := by
  have := K.2
  have := K'.2
  have : FiniteDimensional ℚ_[l] ↥(K0 K) :=
    Module.Finite.of_injective (IntermediateField.inclusion h0).toLinearMap
      (IntermediateField.inclusion h0).injective
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨b', hb'⟩ := IntermediateField.finrank_dvd_of_le_right h0
  obtain ⟨g, hg⟩ := IntermediateField.finrank_dvd_of_le_right hKK
  have ha : 0 < Module.finrank ℚ_[l] ↥(K0 K) := Module.finrank_pos
  have hb : 0 < Module.finrank ℚ_[l] ↥K'.1 := Module.finrank_pos
  have hc : Module.finrank ℚ_[l] ↥(K0 K) * Module.finrank ↥(K0 K) ↥K.1 = Module.finrank ℚ_[l] ↥K.1 :=
    Module.finrank_mul_finrank ℚ_[l] ↥(K0 K) ↥K.1
  rw [hg, Nat.mul_div_cancel_left _ hb]
  rw [hd, hg, hb', mul_assoc] at hc
  have h1 : l - 1 = b' * g := Nat.eq_of_mul_eq_mul_left ha hc
  apply padicValNat.eq_zero_of_not_dvd
  intro hdv
  have h2 : l ∣ l - 1 := h1 ▸ Dvd.dvd.mul_left hdv b'
  have h3 := Nat.le_of_dvd (by omega) h2
  omega
end Formalism.MainNotions.LiftingTheory
