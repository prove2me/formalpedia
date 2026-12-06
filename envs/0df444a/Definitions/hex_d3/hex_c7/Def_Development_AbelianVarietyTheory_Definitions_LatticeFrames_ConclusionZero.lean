-- Prove2me | Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:03:54.47801+00:00
-- url     : https://prove2.me/theorems/d3c72543-543e-5854-b9e1-639cf367e5b3
-- title:
--   Conclusion Zero
-- statement:
--   Definitions and structural lemmas for Conclusion Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ConclusionZero.lean

import Mathlib
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SiegelWeilFock
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorFiniteUnderCompactCommutingCartan
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_84.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSeesawTensorMapPolynomialFockVector
import Definitions.hex_e2.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramAtP
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Rk.IP.FockModel
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def Hyp (A B : HSp D) : Prop :=
  ∃ (ψ : AddChar (AF D.host.F) ℂ) (χB : (AE D)ˣ →* Circle) (omh : WRep (dblSp A) B) (a : GL (Fin A.rank) (AE D))
    (θ : InfFam D) (sS : RealMat (dblSp A)) (sB : RealMat B) (ν : Measure (WO A B)) (𝓕 : Set (WO A B))
    (mH : Measure (GA D B)) (φ : WO (dblSp A) B → ℂ),
    IsWeilDatumO ψ (dblSp A) B 1 χB omh ∧ IsMaj A a ∧ IsInfFam θ ∧
    (∀ τ, IsCartanInv (gramAt D (dblSp A) τ) (sS τ)) ∧ (∀ τ, IsCartanInv (gramAt D B τ) (sB τ)) ∧
    (∀ k ∈ Khat A a, ∀ τ, compAt θ τ (Formalism.L2.Theta.mt (dblSp A) k) * sS τ =
      sS τ * compAt θ τ (Formalism.L2.Theta.mt (dblSp A) k)) ∧
    IsCovolOne (ratL B A) ν 𝓕 ∧ mH.IsHaarMeasure ∧ IsFockVec ψ θ (dblSp A) B sS sB φ ∧ swSec A B omh ν 𝓕 φ 1 = 1
end GlobalTheory.Core.Rk.IP.FockModel
end


