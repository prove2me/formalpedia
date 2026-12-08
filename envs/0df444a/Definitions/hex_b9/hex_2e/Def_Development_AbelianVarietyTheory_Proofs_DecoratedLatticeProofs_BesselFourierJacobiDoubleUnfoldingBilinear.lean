-- Prove2me | Definitions.hex_b9.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiDoubleUnfoldingBilinear
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiDoubleUnfoldingBilinear
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:35:40.884784+00:00
-- url     : https://prove2.me/theorems/b92e33da-0c96-5485-9bfe-abee2d0f35b4
-- title:
--   Bessel Fourier Jacobi Double Unfolding Bilinear
-- statement:
--   Definitions and structural lemmas for Bessel Fourier Jacobi Double Unfolding Bilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFourierJacobiDoubleUnfoldingBilinear.lean

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DoubleStepLin
end GlobalTheory.DoubleStepLin


