-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.K_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:21:45.637369+00:00
-- url     : https://prove2.me/submissions/aa7dc7ad-74b9-47f9-9534-29eb165fbb68

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_9a.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_MramI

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
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hK : KDia D u) (hKF : KFi D u) : ∀ i, i < D.R.m → ∀ φ ∈ MramI D u i, KT D u i φ ∈ MramI D u (i + 1) := by
  intro i hi φ hφ
  obtain ⟨hφF, hφN⟩ := mem_MramI.mp hφ
  refine mem_MramI.mpr ⟨hKF i hi φ hφF, fun v => ?_⟩
  have : Nm D u (i + 1) v (KT D u i φ) = KT D u i (Nm D u i v φ) := by
    unfold Nm; rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl (fun a _ => (hK i hi v a φ hφF).symm)
  rw [this, hφN v, map_zero]
end Formalism.MainNotions.product_first_zeroth_parts
