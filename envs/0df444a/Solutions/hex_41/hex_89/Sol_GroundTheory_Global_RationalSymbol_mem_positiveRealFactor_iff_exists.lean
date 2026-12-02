-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.mem_positiveRealFactor_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:38:26.824261+00:00
-- url     : https://prove2.me/submissions/1c6fcc57-b9d8-4710-94aa-f9734c0b71cd

import Mathlib
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup IntermediateField Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (x : IdeleClassGroup ℚ) :
    x ∈ positiveRealFactor ↔
      ∃ r : Units.posSubgroup ℝ, RationalIdeles.ideleClassGroupEquiv.symm (r, 1) = x := by
  rw [mem_positiveRealFactor_iff]
  constructor
  · intro h
    refine ⟨(RationalIdeles.ideleClassGroupEquiv x).1, ?_⟩
    rw [ContinuousMulEquiv.symm_apply_eq]
    exact Prod.ext rfl h.symm
  · rintro ⟨r, rfl⟩
    rw [ContinuousMulEquiv.apply_symm_apply]
end GroundTheory.Global.RationalSymbol
