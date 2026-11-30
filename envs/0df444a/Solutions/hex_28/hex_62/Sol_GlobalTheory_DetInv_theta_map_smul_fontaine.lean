-- Prove2me | solution 1 for GlobalTheory.DetInv.theta_map_smul_fontaine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:47.155404+00:00
-- url     : https://prove2.me/submissions/d09693ce-8062-4681-9c69-259408b90fdf

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
    (σ : Λ →+* O) (f : RL p O Λ →+* O) (hf : IsTheta σ f) (a : Ainf p O) (r : RL p O Λ) :
    f (a • r) = WittVector.fontaineTheta O p a * f r := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  have := hf a 1
  simpa [Algebra.TensorProduct.algebraMap_apply] using this
end GlobalTheory.DetInv
