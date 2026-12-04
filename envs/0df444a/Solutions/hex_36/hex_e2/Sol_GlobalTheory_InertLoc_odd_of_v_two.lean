-- Prove2me | solution 1 for GlobalTheory.InertLoc.odd_of_v_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:23:04.409511+00:00
-- url     : https://prove2.me/submissions/3a490a53-d705-47ab-94c5-7d0e801d6ce0

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT bc)
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.InertLoc
theorem _root_.solution (h : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) : Odd q := by
  obtain ⟨-, -, -, -, -, hq, hc⟩ := h
  set V := (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) with hV
  have hc' : Nat.card (IsLocalRing.ResidueField V.valuationSubring) = q ^ 2 := hc
  haveI : Finite (IsLocalRing.ResidueField V.valuationSubring) :=
    Nat.finite_of_card_ne_zero (by rw [hc']; positivity)
  letI := Fintype.ofFinite (IsLocalRing.ResidueField V.valuationSubring)
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 hodd
  have h1 : ringChar (IsLocalRing.ResidueField V.valuationSubring) = 2 := by
    rw [FiniteField.even_card_iff_char_two, ← Nat.card_eq_fintype_card, hc', hk, ← two_mul, mul_pow]
    omega
  have h3 : ((2 : ℕ) : IsLocalRing.ResidueField V.valuationSubring) = 0 := (ringChar.spec _ 2).2 (by rw [h1])
  rw [← map_natCast (IsLocalRing.residue V.valuationSubring), IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff] at h3
  exact absurd h2 (ne_of_lt h3)
end GlobalTheory.InertLoc
