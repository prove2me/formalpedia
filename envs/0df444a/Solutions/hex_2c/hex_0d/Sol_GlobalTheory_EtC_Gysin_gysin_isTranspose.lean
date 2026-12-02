-- Prove2me | solution 1 for GlobalTheory.EtC.Gysin.gysin_isTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:36:00.252166+00:00
-- url     : https://prove2.me/submissions/667628fd-11a0-4033-94d2-099044656405

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
import Theorems.hex_a9.hex_1c.Thm_GlobalTheory_EtC_Gysin_pushWith_isTranspose
import Theorems.hex_be.hex_33.Thm_GlobalTheory_EtC_Gysin_tr_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Gysin
open GlobalTheory.EtC
namespace GlobalTheory.EtC.Gysin
theorem _root_.solution (h : ∃ T, IsTraceFam T) (k : Type) [Field k] [IsAlgClosed k] (q : ℕ) [NeZero q]
    (hq : IsUnit (q : k)) {Z X : Scheme.{0}} (f : Z ⟶ X) (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (dZ dX : ℕ)
    [SmoothOfRelativeDimension dX p] (b i : ℤ) :
    IsTranspose q f dZ dX (tr q Z dZ) (tr q X dX) b i (gysin q f dZ dX b i) :=
  pushWith_isTranspose ((tr_spec h k).1 q hq p dX)
end GlobalTheory.EtC.Gysin
