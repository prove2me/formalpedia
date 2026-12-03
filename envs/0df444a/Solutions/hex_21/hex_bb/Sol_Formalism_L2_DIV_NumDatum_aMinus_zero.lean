-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.aMinus_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:55:15.875817+00:00
-- url     : https://prove2.me/submissions/f1f0b6ae-c2be-4e7a-b9e9-ba6104a2479c

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_ae.hex_a8.Thm_Formalism_L2_DIV_NumDatum_sigW_snd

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (j : ℕ) (h1 : 1 ≤ j) (z : RPl N.R) (hq : 0 < (N.R.sigW j).2) : 1 ≤ N.aMinus j z 0 := by
  have hjm : j < N.R.m := by rw [N.sigW_snd] at hq; omega
  have hm' : j + 0 < N.R.m := by omega
  have he : N.eQ j z = (N.hc z).e ⟨j - 1, by omega⟩ := by
    unfold NumDatum.eQ
    rw [dif_pos ⟨h1, hjm.le⟩]
  have g : ((N.R.t : ℚ) + 3) / 2 ≤ (N.hc z).b ⟨j - 1 + 1, by omega⟩ - (N.hc z).e ⟨j - 1, by omega⟩ :=
    (N.hc z).gap_eb ⟨j - 1, by omega⟩ (by show j - 1 + 1 < N.R.m; omega)
  have hb : (N.hc z).b ⟨j - 1 + 1, by omega⟩ = (N.hc z).b ⟨j + 0, hm'⟩ :=
    congrArg (N.hc z).b (Fin.ext (show j - 1 + 1 = j + 0 by omega))
  rw [hb] at g
  unfold NumDatum.aMinus
  rw [dif_pos hm', he]
  push_cast
  linarith
end Formalism.L2.DIV.NumDatum
