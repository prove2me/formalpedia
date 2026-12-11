-- Prove2me | Definitions.hex_53.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiVertexLatticeSplitsAlongWittAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiVertexLatticeSplitsAlongWittAtPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:07:36.471813+00:00
-- url     : https://prove2.me/theorems/53c70ac4-1938-56d4-8467-0a586ad32615
-- title:
--   Fourier Jacobi Vertex Lattice Splits Along Witt At Place
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Vertex Lattice Splits Along Witt At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiVertexLatticeSplitsAlongWittAtPlace.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_64.Thm_GlobalTheory_SeeSaw_SplitLat_colMul_rat
import Theorems.hex_eb.hex_63.Thm_GlobalTheory_SeeSaw_SplitLat_colProj_mulVec
import Theorems.hex_ea.hex_f0.Thm_GlobalTheory_SeeSaw_SplitLat_mulVec_eq_sum_colMul
import Theorems.hex_5a.hex_49.Thm_GlobalTheory_SeeSaw_SplitLat_rat_mulVec_mem_latV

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
namespace GlobalTheory.AscFin.MonoJac
variable {D : D7}
open GlobalTheory.SeeSaw.SplitLat (colProj colProj_mulVec colMul_rat rat_mulVec_mem_latV mulVec_eq_sum_colMul)
open GlobalTheory.SeeSaw.SplitLat (colProj)
section SlopeTestRemainingChoices
variable {A B : HSp D} {c ρ : ℕ}
def cfE (c : ℕ) : Matrix (Fin ρ) (Fin c) D.host.E := fun p q => if p.1 = q.1 then ((-D.host.xi0) ^ (p.1 + 1))⁻¹ else 0
def cfE' (c : ℕ) (s : Fin ρ → D.host.E) : Matrix (Fin ρ) (Fin c) D.host.E := fun p q => if q.1 + p.1 + 1 = c then (s p)⁻¹ else 0
end SlopeTestRemainingChoices
open GlobalTheory.SeeSaw.SplitLat (colProj)
end GlobalTheory.AscFin.MonoJac
end


