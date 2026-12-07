-- Prove2me | Definitions.hex_5b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalOrbitPointEqBesselBasePoint
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalOrbitPointEqBesselBasePoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T20:59:42.785579+00:00
-- url     : https://prove2.me/theorems/5b9da7a0-ca80-5b91-bfab-417253351757
-- title:
--   Exists Rational Orbit Point Eq Bessel Base Point
-- statement:
--   Definitions and structural lemmas for Exists Rational Orbit Point Eq Bessel Base Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRationalOrbitPointEqBesselBasePoint.lean

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
namespace GlobalTheory.Unf.FB
variable {D : D7} {σ : ℕ}
def selFirst (D : D7) (σ : ℕ) : Matrix (Fin σ) (Fin (σ + 1)) D.host.E :=
  Matrix.of fun i j => if j = i.castSucc then 1 else 0
def lastE (D : D7) (σ : ℕ) : Fin (σ + 1) → D.host.E := Pi.single (Fin.last σ) 1
def besselRationalBasePointMatrix (B : BesLev D σ) : Matrix (Fin B.V.rank) (Fin (σ + 1)) D.host.E :=
  B.d.e * selFirst D σ + B.d.i₀ * vecMulVec (vecB B.o B.ζ) (lastE D σ)
end GlobalTheory.Unf.FB
end


