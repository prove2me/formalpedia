-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.TorsLift.extendAway_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:12:13.812664+00:00
-- url     : https://prove2.me/submissions/c9adc6ac-5900-4799-b1b3-6a195b442cf6

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_87.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.TorsLift
namespace GlobalTheory.GroupBplus.Aff.TorsLift
theorem _root_.solution {R : Type} [CommRing R] (r : R) {A T : Type} [CommRing A] [Algebra R A]
    [Algebra (Localization.Away r) A] [IsScalarTower R (Localization.Away r) A] [CommRing T] [Algebra R T]
    [Algebra (Localization.Away r) T] [IsScalarTower R (Localization.Away r) T] (f : A →ₐ[R] T) (a : A) :
    extendAway r f a = f a := rfl
end GlobalTheory.GroupBplus.Aff.TorsLift
