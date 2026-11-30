-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.FF_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:08.387126+00:00
-- url     : https://prove2.me/submissions/933adbb8-a152-4aa9-a5ab-4c8ffff06380

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_7b.hex_ab.Thm_Formalism_MainNotions_product_first_zeroth_parts_ram_of
import Theorems.hex_49.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_ram
import Theorems.hex_96.hex_d3.Thm_Formalism_MainNotions_product_first_zeroth_parts_FF_DGs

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
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {i : ℕ} (hi : i ≤ D.R.m) (v) {φ : Fn D u i} (hφ : φ ∈ MramI D u i) :
    FFop D u i v φ ∈ MramI D u i := by
  rw [FF_DGs hF hM hX hU hi v hφ]
  exact (ram_of hF hM hX hU i hi v _ (Gs_ram hF hM hX hU hi v hφ)).2.1
end Formalism.MainNotions.product_first_zeroth_parts
