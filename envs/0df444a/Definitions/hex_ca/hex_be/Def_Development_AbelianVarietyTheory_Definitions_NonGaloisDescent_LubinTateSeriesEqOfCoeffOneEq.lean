-- Prove2me | Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:41.347088+00:00
-- url     : https://prove2.me/theorems/cabec9da-f1c0-52aa-91d1-be02675583cf
-- title:
--   Lubin Tate Series Eq Of Coeff One Eq
-- statement:
--   Definitions and structural lemmas for Lubin Tate Series Eq Of Coeff One Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
namespace GlobalTheory.PZ.LTModel
def Kb : FinExt 2 := ⟨⊥, inferInstance⟩
section
variable {R : Type} [NormedField R] [NormedAlgebra ℚ_[2] R] [IsUltrametricDist R]
end
def cycZ : ↥(GK Kb) →* ℤ_[2]ˣ :=
  ((cyclotomicCharacter (Om 2) 2).comp (MulSemiringAction.toRingAut (GQ 2) (Om 2))).comp (GK Kb).subtype
def cycK : ↥(GK Kb) →* (↥Kb.1)ˣ := (Units.map (algebraMap ℤ_[2] ↥Kb.1).toMonoidHom).comp cycZ
section General
variable {l : ℕ} [Fact l.Prime]
end General
end GlobalTheory.PZ.LTModel
end


