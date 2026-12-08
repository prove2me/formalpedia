-- Prove2me | Definitions.hex_cc.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThetaFunctionSchrodingerFunctionEq
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThetaFunctionSchrodingerFunctionEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T04:19:01.285227+00:00
-- url     : https://prove2.me/theorems/ccb6cb4c-02b7-52ab-bde4-0101d504c2f4
-- title:
--   Exists Theta Function Schrodinger Function Eq
-- statement:
--   Definitions and structural lemmas for Exists Theta Function Schrodinger Function Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsThetaFunctionSchrodingerFunctionEq.lean

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_6d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContDiffOfHeisenbergDerivativeClosedClassStatement
import Definitions.hex_fd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaSeriesLawAndLevelStatement
import Definitions.hex_03.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSeriesSchwartzBruhatContinuousSchrodingerStatement
import Definitions.hex_c2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtHeisenbergThetaSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open scoped ContDiff
namespace GlobalTheory.SchwOnto
noncomputable def ser (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (φ : Mx D B.rank A.rank → ℂ) :
    WO (dblSp A) B → ℂ := fun w =>
  ψ (-(symplOH (dblSp A) B ((dblDec A).extX B (HMul.hMul w (dblDec A).jX)) ((dblDec A).extY B (HMul.hMul w (dblDec A).jY)))) * ∑' ξ : Matrix (Fin B.rank) (Fin A.rank) D.host.E, ψ (symplO (dblSp A) B ((dblDec A).extX B (HMul.hMul w (dblDec A).jX + rat ξ)) ((dblDec A).extY B (HMul.hMul w (dblDec A).jY))) * φ (HMul.hMul w (dblDec A).jX + rat ξ)
end GlobalTheory.SchwOnto


