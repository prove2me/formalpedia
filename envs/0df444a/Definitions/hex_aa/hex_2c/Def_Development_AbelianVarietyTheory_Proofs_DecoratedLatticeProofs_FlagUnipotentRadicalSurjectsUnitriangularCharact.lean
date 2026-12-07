-- Prove2me | Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:00:50.932768+00:00
-- url     : https://prove2.me/theorems/aa2c1ecb-e351-5cbd-9019-73b417379eb9
-- title:
--   Flag Unipotent Radical Surjects Unitriangular Charact
-- statement:
--   Definitions and structural lemmas for Flag Unipotent Radical Surjects Unitriangular Charact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnipotentRadicalSurjectsUnitriangularCharact.lean

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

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
namespace GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
end GlobalTheory.Unf.FB.UniRad
namespace GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
end GlobalTheory.Unf.FB.UniRad
namespace GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
end GlobalTheory.Unf.FB.UniRad
namespace GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
def blk (U : Mx D (σ + 1) (σ + 1)) : Mx D σ σ := fun i j => U (Fin.castSucc i) (Fin.castSucc j)
theorem det_blk {U : Mx D (σ + 1) (σ + 1)} (hU : ∀ i j : Fin (σ + 1), (j < i → U i j = 0) ∧ U i i = 1) :
    (blk U).det = 1 := by
  have hT : (blk U).BlockTriangular id := fun i j h => (hU _ _).1 (Fin.castSucc_lt_castSucc_iff.2 h)
  rw [Matrix.det_of_upperTriangular hT]
  exact Finset.prod_eq_one fun i _ => (hU (Fin.castSucc i) (Fin.castSucc i)).2
def blkU {U : Mx D (σ + 1) (σ + 1)} (hU : ∀ i j : Fin (σ + 1), (j < i → U i j = 0) ∧ U i i = 1) :
    GL (Fin σ) (AE D) :=
  Matrix.nonsingInvUnit (blk U) (by rw [det_blk hU]; exact isUnit_one)
def blkQ (γ : Matrix (Fin (σ + 1)) (Fin (σ + 1)) D.host.E) : Matrix (Fin σ) (Fin σ) D.host.E :=
  fun i j => γ (Fin.castSucc i) (Fin.castSucc j)
end GlobalTheory.Unf.FB.UniRad
namespace GlobalTheory.Unf.FB
end GlobalTheory.Unf.FB
end


