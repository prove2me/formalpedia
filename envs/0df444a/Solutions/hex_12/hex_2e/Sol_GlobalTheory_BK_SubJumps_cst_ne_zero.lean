-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.cst_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:11:57.990125+00:00
-- url     : https://prove2.me/submissions/6e8de81d-9d35-4503-a41d-20340c37e965

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
omit [IsUltrametricDist K] [CompleteSpace K] [NeZero a] [TameDescentExponentData K l e a]
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (n : ℕ) : cst (K := K) l e n ≠ 0 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[l] K).injective).1 inferInstance
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    refine mul_ne_zero ?_ ih
    have hl : 0 < l := (Fact.out : l.Prime).pos
    have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
    exact_mod_cast (by positivity : (((n + 1 : ℕ) : ℤ) * e * l : ℤ) ≠ 0)
end GlobalTheory.BK.SubJumps
