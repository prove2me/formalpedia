-- Prove2me | Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:54:59.943225+00:00
-- url     : https://prove2.me/theorems/fc43c0ca-44b3-57ed-80ad-6dd06ace4865
-- title:
--   Is Ultrametric Dist Fin Ext
-- statement:
--   Definitions and structural lemmas for Is Ultrametric Dist Fin Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsUltrametricDistFinExt.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Theorems.hex_88.hex_91.Thm_GlobalTheory_mem_integralClosure_padicInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BK
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
instance isUnitBall_OL : IsUnitBall ↥(OL LL) ↥LL.1 where
  inj := Subtype.val_injective
  mem_range_iff x := ⟨fun ⟨y, h⟩ => h ▸ (GlobalTheory.mem_integralClosure_padicInt_iff LL.1 y).1 y.2,
    fun h => ⟨⟨x, (GlobalTheory.mem_integralClosure_padicInt_iff LL.1 x).2 h⟩, rfl⟩⟩
instance normedAlgebra_finExt : NormedAlgebra ℚ_[l] ↥LL.1 where
  norm_smul_le c x := norm_smul_le c (x : Om l)
instance isUltrametricDist_finExt : IsUltrametricDist ↥LL.1 :=
  IsUltrametricDist.of_normedAlgebra ℚ_[l]
instance completeSpace_finExt : CompleteSpace ↥LL.1 :=
  haveI := LL.2
  FiniteDimensional.complete ℚ_[l] ↥LL.1
example : invL l (S ↥(OL LL) ↥LL.1 8) →+* Ahat ↥(OL LL) ↥LL.1 l 8 := toHatS ↥(OL LL) ↥LL.1 l 8
end GlobalTheory.BK


