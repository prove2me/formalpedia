-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.familyEstimate_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:48:41.139277+00:00
-- url     : https://prove2.me/submissions/61f2d5c5-84bb-42f7-aa29-80c7523f5c28

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_b6.hex_d8.Thm_Formalism_MainNotions_product_first_zeroth_parts_conclusion_of_rest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ) (hC : 0 ≤ C) (h : RestF Fm C) : KudlaFamilyStatement Fm (C + 1) := by
  obtain ⟨x0, h⟩ := h
  rintro ⟨x1, hA⟩
  exact ⟨max x0 x1, fun x hx i u hS => conclusion_of_rest C hC hS (hA x (le_trans (le_max_right _ _) hx) i u)
    (h x (le_trans (le_max_left _ _) hx) i u hS)⟩
end Formalism.MainNotions.product_first_zeroth_parts
