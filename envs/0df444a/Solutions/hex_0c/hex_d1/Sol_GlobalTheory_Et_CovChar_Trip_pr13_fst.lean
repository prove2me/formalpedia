-- Prove2me | solution 1 for GlobalTheory.Et.CovChar.Trip.pr13_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:00.335133+00:00
-- url     : https://prove2.me/submissions/6f837605-acd6-4bbb-9070-412577dbac7b

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Pr13Snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.CovChar GlobalTheory.Et.CovChar.Trip
variable {X Y : Scheme.{0}} (f : Y ⟶ X)
namespace GlobalTheory.Et.CovChar.Trip
theorem _root_.solution : pr13 f ≫ pullback.fst f f = pullback.fst _ _ ≫ pullback.fst f f :=
  pullback.lift_fst _ _ _
end GlobalTheory.Et.CovChar.Trip
