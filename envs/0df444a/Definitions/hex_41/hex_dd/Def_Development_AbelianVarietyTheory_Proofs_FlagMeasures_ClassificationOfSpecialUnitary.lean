-- Prove2me | Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T03:05:06.603129+00:00
-- url     : https://prove2.me/theorems/41ddd70a-86d2-516d-9d0f-59f5faadbc9e
-- title:
--   Classification Of Special Unitary
-- statement:
--   Definitions and structural lemmas for Classification Of Special Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationOfSpecialUnitary.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
import Definitions.hex_2a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescentStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscentStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SUtoU
variable {n : ℕ}
def meanFree (lam : Fin n → ℝ) : Fin n → ℝ := fun a => lam a - (∑ b, lam b) / n
def ExtProp (ε : Fin n → Bool) (F : Fam n) (lam : Fin n → ℝ)
    (π : Matrix (Fin n) (Fin n) ℂ → (F.H (meanFree lam) →L[ℂ] F.H (meanFree lam))) : Prop :=
  ∃ m : ℤ, ∑ a, lam a = (m : ℝ) ∧ Ext ε m (F.π (meanFree lam)) π ∧ IsHCU ε lam π
def famU (ε : Fin n → Bool) (F : Fam n) : Fam n where
  H lam := F.H (meanFree lam)
  nacg _ := inferInstance
  ips _ := inferInstance
  π lam := Classical.epsilon (ExtProp ε F lam)
end GlobalTheory.SUtoU
end


