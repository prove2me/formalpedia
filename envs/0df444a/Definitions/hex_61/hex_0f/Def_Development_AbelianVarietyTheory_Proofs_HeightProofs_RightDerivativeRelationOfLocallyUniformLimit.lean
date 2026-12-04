-- Prove2me | Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeRelationOfLocallyUniformLimit
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeRelationOfLocallyUniformLimit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:30.638327+00:00
-- url     : https://prove2.me/theorems/610f6194-f985-5ee5-a44b-8b17f7342242
-- title:
--   Right Derivative Relation Of Locally Uniform Limit
-- statement:
--   Definitions and structural lemmas for Right Derivative Relation Of Locally Uniform Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RightDerivativeRelationOfLocallyUniformLimit.lean

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Theorems.hex_b4.hex_6f.Thm_GlobalTheory_TypeSum_isUnit_of_UJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped Topology ContDiff
namespace GlobalTheory.TypeSum.CoefClos
variable {n : ℕ} {ε : Fin n → Bool}
noncomputable def mkU (g : Mx n) (hg : g ∈ UJset ε) : UJ ε :=
  ⟨(isUnit_of_UJ hg).unit, show inUJ ε _ from hg⟩
def IsTest (ε : Fin n → Bool) (φ : Mx n → ℂ) : Prop := CSm ε φ ∧ HasCompactSupport fun g : UJ ε => φ (umat g)
end GlobalTheory.TypeSum.CoefClos


