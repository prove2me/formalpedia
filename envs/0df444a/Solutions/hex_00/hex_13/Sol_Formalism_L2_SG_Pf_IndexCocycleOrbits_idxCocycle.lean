-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IndexCocycleOrbits.idxCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:12:38.372852+00:00
-- url     : https://prove2.me/submissions/96b99352-2697-4ba3-91b1-b096bf30244f

import Mathlib
import Definitions.hex_38.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_OrbStabZ
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Theorems.hex_16.hex_9e.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_index_ratio_identity
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IndexCocycleOrbits
namespace Formalism.L2.SG.Pf.IndexCocycleOrbits
theorem _root_.solution : IdxCocycle := by
  intro G _ A B C hBC hn
  have hBinf : B ⊓ C = B := inf_eq_left.mpr hBC
  have e1 : B.relIndex (C ⊓ A) * C.relIndex A = B.relIndex A := by
    have h := Subgroup.relIndex_inf_mul_relIndex B C A
    rwa [hBinf] at h
  have e2 : A.relIndex (B ⊓ C) * B.relIndex C = (A ⊓ B).relIndex C :=
    Subgroup.relIndex_inf_mul_relIndex A B C
  rw [hBinf] at e2
  have e3 : B.relIndex (A ⊓ C) * A.relIndex C = (B ⊓ A).relIndex C :=
    Subgroup.relIndex_inf_mul_relIndex B A C
  rw [inf_comm B A, inf_comm A C] at e3
  have hm : B.relIndex (C ⊓ A) ≠ 0 := fun h =>
    hn (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)
  have key : A.relIndex B * B.relIndex C = B.relIndex (C ⊓ A) * A.relIndex C := by rw [e2, e3]
  unfold IdxRatio
  rw [← e1]
  exact index_ratio_identity _ _ _ _ _ hm hn key
end Formalism.L2.SG.Pf.IndexCocycleOrbits
