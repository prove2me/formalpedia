-- Prove2me | solution 1 for Formalism.L2.Rows.vPar_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:24:27.539085+00:00
-- url     : https://prove2.me/submissions/acd45077-b5bf-4be1-875a-79a958598f3f

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_f2.hex_53.Thm_Formalism_L2_Rows_getQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
namespace Formalism.L2.Rows
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (i : ℕ) : ∃ z : ℤ, vPar D τ i = z := by
  unfold vPar
  split_ifs
  · exact getQ_int _ (D.hc τ).v_int i
  · obtain ⟨z, hz⟩ := getQ_int _ (D.hc τ).b_int (i - (D.R.k - 1))
    exact ⟨-z, by rw [hz]; push_cast; ring⟩
end Formalism.L2.Rows
