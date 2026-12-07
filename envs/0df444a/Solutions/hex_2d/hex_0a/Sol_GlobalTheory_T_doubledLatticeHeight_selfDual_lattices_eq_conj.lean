-- Prove2me | solution 1 for GlobalTheory.T.doubledLatticeHeight_selfDual_lattices_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:48:44.183857+00:00
-- url     : https://prove2.me/submissions/c17fdfb5-4b3d-458c-91c8-2d470f354a86

import Mathlib
import Definitions.hex_ce.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightSelfDualLatticesEqConj
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_e0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightSelfDualLatticesEqConjStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_75.hex_a9.Thm_GlobalTheory_Core_Rk_IP_hgtL_eq_conj_of_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : HSp D) (L L' : Lat A), IsSelfDualC A L → IsSelfDualC A L' → ∃ k ∈ GfC A, ∀ (a : GL (Fin A.rank) (AE D)), IsMaj A a → ∀ g, hgtL A L' a g = hgtL A L a (k⁻¹ * g * k) := by
  first | exact @GlobalTheory.Core.Rk.IP.hgtL_eq_conj_of_selfDual | exact GlobalTheory.Core.Rk.IP.hgtL_eq_conj_of_selfDual | (intros; apply GlobalTheory.Core.Rk.IP.hgtL_eq_conj_of_selfDual <;> assumption)
end _root_.GlobalTheory.T
