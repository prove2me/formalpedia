-- Prove2me | solution 2 for GlobalTheory.Tw.PFlag.mem_lieN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:43.23775+00:00
-- url     : https://prove2.me/submissions/5791e50f-eb7f-4870-91c2-d8ac54f359e6

import Mathlib
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemCentIffTwConj
import Definitions.hex_e3.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermitianOfMemRealScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Tw
open GlobalTheory.Tw.PFlag
variable {n : ℕ} {k : Type} [CommRing k] (F : PFlag n k)
variable {F}
theorem solution {X : Matrix (Fin n) (Fin n) k} : X ∈ F.lieN ↔ ∀ V ∈ F.carrier, ∀ v ∈ V, X *ᵥ v ∈ F.pred V := by 
  exact Iff.rfl
