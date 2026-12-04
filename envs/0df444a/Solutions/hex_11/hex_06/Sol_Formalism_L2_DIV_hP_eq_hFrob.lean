-- Prove2me | solution 1 for Formalism.L2.DIV.hP_eq_hFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:06:13.79628+00:00
-- url     : https://prove2.me/submissions/1cd86f04-8565-4577-aaae-bf8eecce5e7f

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_0c.hex_92.Thm_Formalism_L2_DIV_hP_eq_art
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hN : ¬ p ∣ D.host.condN) :
    iotaHInv D.R.e (D.R.hH (D.R.iota (Formalism.MainNotions.G.hP D p))) = hFrob D.R.e p := by
  have hc : Nat.Coprime p D.host.condN := hp.coprime_iff_not_dvd.2 hN
  have hd : 2 ^ (D.R.e + 2) ∣ D.host.condN := (D.host.tower_dvd.mul_right _).mul_right _
  have hc2 : Nat.Coprime p (2 ^ (D.R.e + 2)) := hc.coprime_dvd_right hd
  have h1 := D.host.art_h (ZMod.unitOfCoprime p hc) (ZMod.unitOfCoprime p hc2) (by
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
    exact ((Nat.mod_modEq _ _).of_dvd hd).symm)
  unfold hFrob
  rw [dif_pos hc2, hP_eq_art D hp hc, Formalism.HC.Frame.iota_iotaInv, h1]
end Formalism.L2.DIV
