-- Prove2me | solution 1 for GlobalTheory.HTConst.exists_intValuation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:58:46.154408+00:00
-- url     : https://prove2.me/submissions/cef9e9a3-24d0-4a68-869a-35ce5815cea3

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.HTConst
namespace GlobalTheory.HTConst
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] (w : HeightOneSpectrum R) {x : R}
    (hx : x ≠ 0) : ∃ n : ℕ, w.intValuation x = WithZero.exp (-(n : ℤ)) :=
  ⟨_, w.intValuation_if_neg hx⟩
end GlobalTheory.HTConst
