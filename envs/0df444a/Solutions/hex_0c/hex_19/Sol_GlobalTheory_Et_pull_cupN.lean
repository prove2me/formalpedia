-- Prove2me | solution 1 for GlobalTheory.Et.pull_cupN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:57:04.549204+00:00
-- url     : https://prove2.me/submissions/5b86a430-8165-4523-964f-8958af801363

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify
import Theorems.hex_b7.hex_f1.Thm_P2M_GlobalTheory_Et_mk__comp_cupExt_3d58f73f897c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [instance] FlatCoef.preservesFiniteLimits_tensorRight
variable [FlatCoef R]
namespace GlobalTheory.Et
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) (i j n : ℕ) (h : i + j = n) (a : H R i Y) (b : H R j Y) :
    pull R n f (cupN R Y i j n h a b) = cupN R X i j n h (pull R i f a) (pull R j f b) :=
  mk₀_comp_cupExt R f h a b
end GlobalTheory.Et
