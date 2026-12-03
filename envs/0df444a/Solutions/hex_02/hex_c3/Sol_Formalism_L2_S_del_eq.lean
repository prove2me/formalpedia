-- Prove2me | solution 1 for Formalism.L2.S.del_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:21:06.549067+00:00
-- url     : https://prove2.me/submissions/00f9bd22-a289-4e5a-9cba-addfc02c8fa8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ValuativeRel
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.S
namespace Formalism.L2.S
theorem _root_.solution (D : D7) (hk : 3 ≤ D.R.k) (w : D.what₂.Word) (τ : D.what₂.Tau) :
    (D.s.Del : ℚ) = delOf (D.hcW w τ) hk := by
  have h : (D.hcW w τ).v ⟨0, by omega⟩ - (D.hcW w τ).v ⟨1, by omega⟩ = 4 * D.s.Del :=
    D.s.cloud_gap w τ 0 (by omega)
  unfold delOf
  linarith
end Formalism.L2.S
