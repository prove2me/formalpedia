-- Prove2me | Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfGeneratedPointActsScalarOnLatticeVacua
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfGeneratedPointActsScalarOnLatticeVacua
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T02:17:04.823176+00:00
-- url     : https://prove2.me/theorems/d6537d1e-fa9e-5b22-9c99-0622224128e3
-- title:
--   Half Generated Point Acts Scalar On Lattice Vacua
-- statement:
--   Definitions and structural lemmas for Half Generated Point Acts Scalar On Lattice Vacua, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HalfGeneratedPointActsScalarOnLatticeVacua.lean

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfGenScalar
end GlobalTheory.HalfGenScalar
end


