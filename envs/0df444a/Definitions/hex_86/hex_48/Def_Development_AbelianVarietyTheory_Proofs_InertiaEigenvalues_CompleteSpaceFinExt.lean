-- Prove2me | Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:33.394518+00:00
-- url     : https://prove2.me/theorems/86489d54-8594-4976-a938-5d9c2c44786d
-- title:
--   Complete Space Fin Ext
-- statement:
--   Definitions and structural lemmas for Complete Space Fin Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
def SC (a : K⟦X⟧) : Prop := ∀ r : ℝ, 0 < r → r < 1 → Summable fun k : ℕ => ‖coeff k a‖ * r ^ k
def Ev (y a e : K⟦X⟧) : Prop := ∀ k : ℕ, HasSum (fun m : ℕ => coeff m a * coeff k (y ^ m)) (coeff k e)
variable [IsUltrametricDist K]
variable [CompleteSpace K]
def lg (K : Type) [NormedField K] : K⟦X⟧ := PowerSeries.mk fun k => (-1 : K) ^ (k + 1) / (k : K)
def geo (K : Type) [NormedField K] : K⟦X⟧ := PowerSeries.mk fun k => (-1 : K) ^ k
variable [CharZero K]
end GlobalTheory.HWL.Disc
namespace GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
end GlobalTheory.HWL


