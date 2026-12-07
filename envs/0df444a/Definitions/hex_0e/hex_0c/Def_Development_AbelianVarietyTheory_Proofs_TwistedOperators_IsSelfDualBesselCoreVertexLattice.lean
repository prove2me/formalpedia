-- Prove2me | Definitions.hex_0e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualBesselCoreVertexLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualBesselCoreVertexLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:30:28.164133+00:00
-- url     : https://prove2.me/theorems/0e0c0910-f6fc-5db0-9aee-c0e9b559fdeb
-- title:
--   Is Self Dual Bessel Core Vertex Lattice
-- statement:
--   Definitions and structural lemmas for Is Self Dual Bessel Core Vertex Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualBesselCoreVertexLattice.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
namespace GlobalTheory.AscFin.CoreSelfDual
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
end GlobalTheory.AscFin.CoreSelfDual
namespace GlobalTheory.AscFin
end GlobalTheory.AscFin
end


