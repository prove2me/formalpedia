-- Prove2me | Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
-- name    : Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:12:02.775719+00:00
-- url     : https://prove2.me/theorems/e4e34370-a9d3-5ab3-854b-eea4b55b9e7c
-- title:
--   Pderiv Double Multiplication Jacobian
-- statement:
--   Definitions and structural lemmas for Pderiv Double Multiplication Jacobian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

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
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
abbrev P0 : Pt C 2 dd := pt C (n := 2) dd 0
abbrev P1 : Pt C 2 dd := pt C (n := 2) dd 1
def J2 (G : FGLaw C dd) (k i : Fin dd) : PS C 2 dd := ev ![(P0 : Pt C 2 dd)] (JF G k i)
def logJacobianTwoPoints {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (k i : Fin dd) : PS C 2 dd :=
  ev ![(P0 : Pt C 2 dd)] (Jac Y.lg k i)
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
def gk (Y : FBChart C V O dd) (k : Fin dd) : PS C 2 dd := pderiv C ((0 : Fin 2), k) Y.h
def Dh (Y : FBChart C V O dd) (m : Fin dd) : PS C 2 dd := ∑ k, gk Y k * J2 Y.B.G k m
def Az (Y : FBChart C V O dd) (m : Fin dd) : PS C 2 dd := ev (n := 2) ![0, P1] (gk Y m)
def Pm (Y : FBChart C V O dd) (m : Fin dd) : PS C 2 dd :=
  ev (n := 2) ![P0, 0, P1] (pderiv C ((1 : Fin 3), m) Y.B.ph1)
abbrev evl (Y : FBChart C V O dd) (n : ℕ) (f : PS C 2 dd) : PS C 2 dd := ev (n := 2) ![mm2 Y.B.G n, P1] f
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
namespace Formalism.L2.FormalSeriesBounds
open LiftedCoordinateEvaluation MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
end Formalism.L2.FormalSeriesBounds


