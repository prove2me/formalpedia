-- Prove2me | solution 1 for GlobalTheory.Survey.ClusteredLetterwiseBoxes.order_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:26.508083+00:00
-- url     : https://prove2.me/submissions/a470c790-48c9-4596-8041-a926c573a661

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_87.hex_9e.Thm_Formalism_HC_HostRaw_ne_d_of_not_dvd
import Theorems.hex_d0.hex_79.Thm_Formalism_HC_HostRaw_ne_q_of_not_dvd
import Theorems.hex_06.hex_f0.Thm_Formalism_HC_HostRaw_notMem_small_of_not_dvd
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_29.hex_59.Thm_GlobalTheory_FrobSign_frobG_isArithFrob_and_sign


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec
namespace GlobalTheory.Survey.ClusteredLetterwiseBoxes
theorem _root_.solution (D : D7) (l : ℕ) [hl : Fact l.Prime] (hlN : ¬ l ∣ D.host.condN) :
    orderOf (D.R.hH (DV.frobG D l).2) = TwistedPlaces.ordH D l := by
  have hall := (GlobalTheory.FrobSign.frobG_isArithFrob_and_sign D l (Formalism.HC.HostRaw.notMem_small_of_not_dvd hlN)
    (Formalism.HC.HostRaw.ne_q_of_not_dvd hlN) (Formalism.HC.HostRaw.ne_d_of_not_dvd hlN)).1
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl.out
  have hlI : (Ideal.span {(l : ℤ)}).IsPrime := (Ideal.span_singleton_prime hlZ.ne_zero).2 hlZ
  obtain ⟨⟨P, hPp, hPl⟩⟩ : Nonempty ((Ideal.span {(l : ℤ)}).primesOver (𝓞 D.host.E)) := inferInstance
  have hg : D.host.gal (D.host.sigmaOf (DV.frobG D l)) = DV.frobG D l := MulEquiv.apply_symm_apply _ _
  obtain ⟨u, hu, h⟩ := ((D.host.der.frob l hlN P).2.2.1 _ (hall P)).2.2
  rw [hg] at h
  have key : ∀ o : ℕ, (D.R.hH (DV.frobG D l).2) ^ o = 1 ↔
      ((l : ZMod (2 ^ (D.R.e + 2))) ^ o = 1 ∨ (l : ZMod (2 ^ (D.R.e + 2))) ^ o = -1) := by
    intro o
    rw [h, ← hu]
    change (QuotientGroup.mk' (Subgroup.zpowers (-1 : (ZMod (2 ^ (D.R.e + 2)))ˣ)) u) ^ o = 1 ↔ _
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← Units.val_pow_eq_pow_val]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : (-1 : (ZMod (2 ^ (D.R.e + 2)))ˣ) ^ k = u ^ o := hk
      rcases Int.even_or_odd k with e | e
      · left; rw [← hk', e.neg_one_zpow]; rfl
      · right; rw [← hk', e.neg_one_zpow]; rfl
    · rintro (e | e)
      · have : u ^ o = 1 := Units.ext e
        rw [this]; exact one_mem _
      · have : u ^ o = -1 := Units.ext e
        rw [this]; exact Subgroup.mem_zpowers _
  unfold TwistedPlaces.ordH
  have hpos : 0 < orderOf (D.R.hH (DV.frobG D l).2) := orderOf_pos _
  apply le_antisymm
  · have hne : {o : ℕ | 0 < o ∧ ((l : ZMod (2 ^ (D.R.e + 2))) ^ o = 1 ∨
        (l : ZMod (2 ^ (D.R.e + 2))) ^ o = -1)}.Nonempty := ⟨_, hpos, (key _).1 (pow_orderOf_eq_one _)⟩
    have := Nat.sInf_mem hne
    exact orderOf_le_of_pow_eq_one this.1 ((key _).2 this.2)
  · exact Nat.sInf_le ⟨hpos, (key _).1 (pow_orderOf_eq_one _)⟩
end GlobalTheory.Survey.ClusteredLetterwiseBoxes
