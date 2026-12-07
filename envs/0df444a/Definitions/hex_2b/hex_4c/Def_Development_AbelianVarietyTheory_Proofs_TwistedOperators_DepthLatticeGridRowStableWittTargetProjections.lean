-- Prove2me | Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:29:30.151561+00:00
-- url     : https://prove2.me/theorems/2b4cbf12-0c85-5896-a309-78b91f0add1d
-- title:
--   Depth Lattice Grid Row Stable Witt Target Projections
-- statement:
--   Definitions and structural lemmas for Depth Lattice Grid Row Stable Witt Target Projections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
namespace GlobalTheory.AscFin.ProjTgt
variable {D : D7}
def mulLeftHom {m n : ℕ} (A : Mx D m m) : Mx D m n →+ Mx D m n where
  toFun u := HMul.hMul (α := Mx D m m) (β := Mx D m n) A u
  map_zero' := Matrix.mul_zero _
  map_add' u v := Matrix.mul_add _ _ _
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end GlobalTheory.AscFin.ProjTgt
noncomputable section
namespace GlobalTheory.AscFin.ProjTgt
variable {D : D7}
section SlopeTestRemainingChoices
variable {A B B₀ : HSp D} {c ρ : ℕ} {ε : D.host.E}
end SlopeTestRemainingChoices
end GlobalTheory.AscFin.ProjTgt
noncomputable section
namespace GlobalTheory.AscFin.ProjTgt
variable {D : D7}
section Keep
variable {A B B₀ : HSp D} {c ρ : ℕ} {ε : D.host.E} (a : HermitianOrthogonalExtensionData A B c ε) (d : HypDec B B₀ ρ) (h : ρ ≤ c) (h2 : 2 * ρ ≤ c)
  (s : Fin ρ → D.host.E)
include h2
end Keep
end GlobalTheory.AscFin.ProjTgt


