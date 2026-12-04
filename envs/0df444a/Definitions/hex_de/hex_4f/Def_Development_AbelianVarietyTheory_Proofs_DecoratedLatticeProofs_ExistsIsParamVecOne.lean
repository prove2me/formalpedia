-- Prove2me | Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:11:36.252712+00:00
-- url     : https://prove2.me/theorems/de4f8c4f-f54d-5569-83f0-5c9dfbc5c681
-- title:
--   Exists Is Param Vec One
-- statement:
--   Definitions and structural lemmas for Exists Is Param Vec One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsParamVecOne.lean

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
namespace GlobalTheory.Core.Rk.TrivCoef
open GlobalTheory.LFun GlobalTheory.PRep
open Formalism.MainNotions.SchurIrreducible (IsSplit)
section Lin
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ)
def trivParGL : Fin n → ℂˣ := fun i =>
  Units.mk0 ((Formalism.UG.qV E w : ℂ) ^ (((n : ℂ) - 1 - 2 * (i : ℂ)) / 2))
    (by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => qV_ne_zero w (by exact_mod_cast h.1))
end Lin
section Unit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} (q n : ℕ)
def trivParU (hq : q ≠ 0) : Fin (n / 2) → ℂˣ := fun i =>
  Units.mk0 ((q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ))) (zpow_ne_zero _ (by exact_mod_cast hq))
variable [CompleteSpace L]
end Unit
section Global
variable {D : D7}
end Global
end GlobalTheory.Core.Rk.TrivCoef


