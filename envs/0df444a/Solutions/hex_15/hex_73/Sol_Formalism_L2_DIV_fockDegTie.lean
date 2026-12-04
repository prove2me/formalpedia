-- Prove2me | solution 1 for Formalism.L2.DIV.fockDegTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:25.730289+00:00
-- url     : https://prove2.me/submissions/364ce1cd-e706-463d-89c6-7e9de7687454

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_0b.hex_fb.Thm_Formalism_L2_DIV_NumDatum_aPlus_ge_one
import Theorems.hex_60.hex_70.Thm_Formalism_L2_DIV_NumDatum_aMinus_ge_one
import Theorems.hex_8a.hex_9f.Thm_Formalism_L2_DIV_tauPl_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution : FockDegTie := by
  intro D L Del h0 hK j h1 h2
  set N := ofRecord D L Del h0 with hN
  unfold fockDeg NumDatum.Dplus NumDatum.Dminus
  rw [← Finset.sum_add_distrib]
  push_cast
  rw [← (tauPl_bijective D).sum_comp (fun τ => (∑ a, |((D.what₂.kaBig j τ a : ℤ) : ℚ)|) + ∑ a, |((D.what₂.kaSmall j τ a : ℤ) : ℚ)|)]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  obtain ⟨hb, hs⟩ := hK j h1 h2 (tauPl D z)
  congr 1
  · rw [Finset.sum_range (fun i => N.aPlus j z i)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hb a]
    exact abs_of_nonneg (le_trans zero_le_one (N.aPlus_ge_one j h1 h2 z a a.2))
  · rw [Finset.sum_range (fun c => N.aMinus j z c)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hs a, abs_neg]
    exact abs_of_nonneg (le_trans zero_le_one (N.aMinus_ge_one j h1 z a a.2))
end Formalism.L2.DIV
