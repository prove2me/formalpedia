-- Prove2me | Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalDoublingZetaFormSelfDualLatticeTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalDoublingZetaFormSelfDualLatticeTransfer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:57.64271+00:00
-- url     : https://prove2.me/theorems/89f2a529-8717-57b3-9da6-24800022d97c
-- title:
--   Global Doubling Zeta Form Self Dual Lattice Transfer
-- statement:
--   Definitions and structural lemmas for Global Doubling Zeta Form Self Dual Lattice Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GlobalDoublingZetaFormSelfDualLatticeTransfer.lean

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_e0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightSelfDualLatticesEqConjStatement
import Definitions.hex_46.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepPreservesFockDegreeOfCommuteCartanStatement
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsArchimedeanKFiniteRightTranslateFiniteAStatement
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometry
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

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
namespace GlobalTheory.Core.Rk.GlobMove
variable {D : D7}
theorem rmul_one' {V : HSp D} (q : AutomorphicL2Unitary.Quot (GQ V)) : AutomorphicL2Unitary.rmul (GQ V) 1 q = q := by
  induction q using Quotient.inductionOn' with
  | h x => exact congrArg _ (mul_one x)
def rmulEquiv {V : HSp D} (y : GA D V) : AutomorphicL2Unitary.Quot (GQ V) ≃ᵐ AutomorphicL2Unitary.Quot (GQ V) where
  toFun := AutomorphicL2Unitary.rmul (GQ V) y
  invFun := AutomorphicL2Unitary.rmul (GQ V) y⁻¹
  left_inv q := by rw [← AutomorphicL2Unitary.rmul_mul, mul_inv_cancel, rmul_one']
  right_inv q := by rw [← AutomorphicL2Unitary.rmul_mul, inv_mul_cancel, rmul_one']
  measurable_toFun := AutomorphicL2Unitary.measurable_rmul y
  measurable_invFun := AutomorphicL2Unitary.measurable_rmul y⁻¹
section Quot
variable {V : HSp D} (m : Measure (GA D V)) [m.IsHaarMeasure] [m.IsMulRightInvariant]
end Quot
section Conj
variable {V : HSp D} (m : Measure (GA D V)) [m.IsHaarMeasure] [m.IsMulRightInvariant]
end Conj
end GlobalTheory.Core.Rk.GlobMove
namespace GlobalTheory.Core.Rk.GlobMove
variable {D : D7}
section Weil
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χA χB : (AE D)ˣ →* Circle} {om : WRep A B}
end Weil
section Cusp
variable {V : HSp D} (m : Measure (GA D V)) [m.IsHaarMeasure] [m.IsMulRightInvariant]
end Cusp
end GlobalTheory.Core.Rk.GlobMove
namespace GlobalTheory.Core.Rk.GlobMove
variable {D : D7}
end GlobalTheory.Core.Rk.GlobMove


