-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.agreesOn_cycRestrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:12.384931+00:00
-- url     : https://prove2.me/submissions/bbd8a873-60e6-4b2e-ab9e-c73bc83033bd

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic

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
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (m : ℕ+) (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) : AgreesOn m g (cycRestrict g) :=
  fun z hz ↦ (coe_cycRestrict_apply g ⟨z, rootsOfUnityField_le_maxCyclotomic m hz⟩).symm
end GroundTheory.Global.CyclotomicSymbol
