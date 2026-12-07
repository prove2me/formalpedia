-- Prove2me | solution 1 for GlobalTheory.T.nabla_pow_apply_smul_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:15.272553+00:00
-- url     : https://prove2.me/submissions/4b59f485-1064-442a-bbb7-6bb49b43965c

import Mathlib
import Definitions.hex_d4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NablaPowApplySmulLeibniz
import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_3a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NablaPowApplySmulLeibnizStatement
import Theorems.hex_d5.hex_2a.Thm_GlobalTheory_BKReal_Conn_pow_apply_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι} (C : Conn P) (k : ℕ) (f : ZMod a → K⟦X⟧) (v : Vec K a ι), (C.nabla ^ k) (f • v) = ∑ p ∈ Finset.range (k + 1), (k.choose p : K⟦X⟧) • ((fun τ => (⇑(derivative K))^[p] (f τ)) • (C.nabla ^ (k - p)) v) := by
  first | exact @GlobalTheory.BKReal.Conn.pow_apply_smul | exact GlobalTheory.BKReal.Conn.pow_apply_smul | (intros; apply GlobalTheory.BKReal.Conn.pow_apply_smul <;> assumption)
end _root_.GlobalTheory.T
