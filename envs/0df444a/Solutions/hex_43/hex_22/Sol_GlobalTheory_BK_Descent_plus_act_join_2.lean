-- Prove2me | solution 2 for GlobalTheory.BK.Descent.plus_act_join
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:09:49.117489+00:00
-- url     : https://prove2.me/submissions/77aa86ad-e463-40c5-9208-8a4020efd0eb

import Mathlib
import Definitions.hex_d5.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConnPhiExtensionGeneratorEqZeta
import Definitions.hex_47.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InstTameDescentExponentDataPadicThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [TameDescentExponentData K l e a]
open GlobalTheory.BK.Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P) (g : TameGal K l e a)
theorem solution [NeZero e] {y : Vec K a ι} (hy : y ∈ P.Mext (invE l e (A O K)))
    (hinv : y ∈ Δ.inv) (v : Vec K a ι) (f : ZMod a → K⟦X⟧) :
    (Δ.plus hy hinv).act g (join v f) = join (Δ.act g v) (ringAct g f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
