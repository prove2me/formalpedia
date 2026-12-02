-- Prove2me | solution 1 for GlobalTheory.EtC.Gysin.gysin_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:39:41.028654+00:00
-- url     : https://prove2.me/submissions/d45ffd1d-c4ed-429a-bdaa-8b7effed55f8

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_EtC_Gysin_pushWith_id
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
    (hq : IsUnit (q : k)) {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ)
    [SmoothOfRelativeDimension d p] (b i : ℤ) :
    gysin q (𝟙 X) d d b i = Ht.castHom (by ring) (by ring) :=
  pushWith_id ((tr_spec h k).1 q hq p d)
end GlobalTheory.EtC.Gysin
