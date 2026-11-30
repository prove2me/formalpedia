-- Prove2me | Definitions.hex_bf.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinates
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinates
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:18.234122+00:00
-- url     : https://prove2.me/theorems/bfb35c0a-c4bd-5ff0-815b-da58d706ac0a
-- title:
--   Flag Domain Cell Coordinates
-- statement:
--   Definitions and structural lemmas for Flag Domain Cell Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagDomainCellCoordinates.lean

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
def headEquiv {r k : ℕ} (hk : k ≤ r) : Fin k ≃ {a : Fin r // (a : ℕ) < k} where
  toFun a := ⟨Fin.castLE hk a, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
section Coord
variable {Ψ : Type} [Fintype Ψ] {e : ℕ}
def sig (X : Data E r) (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e) : Fin (nd X) ≃ Fin e :=
  ((Fintype.equivFin (Ent X)).symm.trans (Equiv.prodCongr lab (Equiv.refl _)).symm).trans q
def toChart (X : Data E r) (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e) :
    (Fin e → ℂ) ≃ᵐ ReciprocityTheory.L2DbarEstimates.V (nd X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (nd X) => ℂ) (sig X lab q).symm).trans
    (MeasurableEquiv.toLp 2 (Fin (nd X) → ℂ))
end Coord
end GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
namespace GlobalTheory.CompanionTheory.Ar.Cmp
end GlobalTheory.CompanionTheory.Ar.Cmp


