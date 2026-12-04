-- Prove2me | Definitions.hex_4c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockMatrixTwoByTwoFinStandardSkewMap
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockMatrixTwoByTwoFinStandardSkewMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:34:13.51315+00:00
-- url     : https://prove2.me/theorems/4c16cd3c-f50a-519a-baac-b2a8e02dd202
-- title:
--   Block Matrix Two By Two Fin Standard Skew Map
-- statement:
--   Definitions and structural lemmas for Block Matrix Two By Two Fin Standard Skew Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BlockMatrixTwoByTwoFinStandardSkewMap.lean

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.StdUnn.Frame
section Generic
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
def frm (K : Matrix (Fin n) (Fin n) R) (e t t' : R) : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  blk4 1 ((e * t) • K) 1 ((-(e * t')) • K)
def frmInv (H : Matrix (Fin n) (Fin n) R) (e' t t' : R) : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  blk4 (t' • 1) (t • 1) (e' • H) ((-e') • H)
variable {H K : Matrix (Fin n) (Fin n) R} {e e' t t' : R}
end Generic
variable {D : D7}
end GlobalTheory.StdUnn.Frame
end


