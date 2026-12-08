-- Prove2me | Definitions.hex_b2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmooth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:14:40.912269+00:00
-- url     : https://prove2.me/theorems/b25b3e36-3cce-5229-94e6-481d1024d773
-- title:
--   Bessel Theta Contraction Extend By Zero Vacuum Smooth
-- statement:
--   Definitions and structural lemmas for Bessel Theta Contraction Extend By Zero Vacuum Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselThetaContractionExtendByZeroVacuumSmooth.lean

import Mathlib
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOHZeroRight
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixQuotientPeriodicIntegralContinuousPa
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionIntegrandContinuousPeriodicStatement
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionIsBiSmoothStatement
import Definitions.hex_28.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionQuasiPeriodicRationalStatement
import Definitions.hex_2a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionExtendByZeroDoubleCombinationStatement
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroLeftMemCoreLatticeStatement
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroRightMemCoreLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ContrComb
end GlobalTheory.ContrComb
end


