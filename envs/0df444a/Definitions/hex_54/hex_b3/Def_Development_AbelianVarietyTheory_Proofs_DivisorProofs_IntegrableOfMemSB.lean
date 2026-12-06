-- Prove2me | Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:50:48.333997+00:00
-- url     : https://prove2.me/theorems/54b33649-338f-5151-a264-f40d24c74824
-- title:
--   Integrable Of Mem SB
-- statement:
--   Definitions and structural lemmas for Integrable Of Mem SB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMemSB.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace GlobalTheory.FullRankCoinv.LeftScale
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def orbO (n d : ℕ) : Set (Matrix (Fin n) (Fin d) k) :=
  {Y | ∃ κ ∈ KO k (Fin d), Y = Y0 k n d * κ.val}
def matInt [MeasurableSpace k] (ν : Measure k) {n d : ℕ} (φ : Matrix (Fin n) (Fin d) k → ℂ) : ℂ :=
  ∫ v : Fin n × Fin d → k, φ (Matrix.of fun i j => v (i, j)) ∂(Measure.pi fun _ => ν)
end GlobalTheory.FullRankCoinv.LeftScale


