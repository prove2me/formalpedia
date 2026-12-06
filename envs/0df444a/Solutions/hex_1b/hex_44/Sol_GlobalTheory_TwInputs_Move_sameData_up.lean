-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.sameData_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:00:16.166495+00:00
-- url     : https://prove2.me/submissions/60a83bdf-e70b-46b4-a914-509539ff505e

import Mathlib
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Theorems.hex_13.hex_68.Thm_GlobalTheory_TwInputs_Move_SameTwist_refl
import Theorems.hex_f5.hex_d1.Thm_GlobalTheory_TwInputs_Move_SameBase_refl
import Theorems.hex_77.hex_82.Thm_GlobalTheory_TwInputs_Move_SameData_refl
import Theorems.hex_fc.hex_f8.Thm_GlobalTheory_TwInputs_Move_sameTwist_dn
import Theorems.hex_53.hex_41.Thm_GlobalTheory_TwInputs_Move_sameBase_up
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}
variable (r : Rest D)
namespace GlobalTheory.TwInputs.Move
theorem _root_.solution (ρ : Setup D.ntw) : SameData ρ (setupUp r ρ) := by
  have hB : ∀ (i i' : D.ntw.Tw), HEq i i' → ∀ (j j' : Fin D.R.m), (j : ℕ) = j' → ∀ b, SameBase (ρ.B i j b) (baseUp r (ρ.B i' j' b)) :=
    fun _ _ hi _ _ hj _ => by cases hi; cases Fin.ext hj; exact sameBase_up r _
  have hC : ∀ (i i' : D.ntw.Tw), HEq i i' → ∀ (j j' : Fin D.R.m), (j : ℕ) = j' → ∀ b (t : Twist D Circle) (t' : Twist (overD D r) Circle),
      SameTwist t t' → ρ.Cl i j b t = ρ.Cl i' j' b (twistDn r t') ∧ HEq (ρ.rep i j b t) (ρ.rep i' j' b (twistDn r t')) :=
    fun _ _ hi _ _ hj _ _ _ ht => by cases hi; cases Fin.ext hj; cases sameTwist_dn r ht; exact ⟨rfl, .rfl⟩
  have hG : ∀ (i i' : D.ntw.Tw), HEq i i' → ∀ (j j' : Fin D.R.m), (j : ℕ) = j' → ∀ b, HEq (ρ.eG i j b) (ρ.eG i' j' b) :=
    fun _ _ hi _ _ hj _ => by cases hi; cases Fin.ext hj; exact .rfl
  exact ⟨(HEq.refl ρ.rc.κ), (HEq.refl ρ.rc.art), (HEq.refl ρ.ch), (HEq.refl ρ.bad), (HEq.refl ρ.e), (HEq.refl ρ.ek), (hB), (HEq.refl ρ.om), (hC),
    (HEq.refl ρ.β), (hG)⟩
end GlobalTheory.TwInputs.Move
