-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.P_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:13:46.281231+00:00
-- url     : https://prove2.me/submissions/c50f078a-6704-47f0-a1b1-3a8028d99ea5

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_RowsOrb_Uniq_P_apply
import Theorems.hex_7d.hex_25.Thm_GlobalTheory_RowsOrb_Uniq_pair_sum_e
import Theorems.hex_ab.hex_b4.Thm_GlobalTheory_RowsOrb_Uniq_pair_sum_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) {r : ℕ}
variable {h}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution {e c : Fin r → V} (hee : ∀ a b, h (e a) (e b) = 0)
    (hd : ∀ a b, h (c a) (e b) = if a = b then 1 else 0) {u : V} (hu : ∀ a, h (e a) u = 0) (b : Fin r) :
    h (e b) (P h e c u) = 0 ∧ h (c b) (P h e c u) = 0 := by
  rw [P_apply, map_sub, map_sub, pair_sum_e hd, pair_sum_zero (hee b), hu, sub_zero, sub_self]
  exact ⟨rfl, rfl⟩
end GlobalTheory.RowsOrb.Uniq
