-- Prove2me | Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:59:27.439465+00:00
-- url     : https://prove2.me/theorems/1117459b-0473-48a0-9cdf-b29ea889ce1e
-- title:
--   XPer Cell
-- statement:
--   Definitions and structural lemmas for XPer Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerCell.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace PositivityTheory.Xgp.per_cell
variable {N : ℕ}
noncomputable def ent (a b : Fin N) : (Pairs N → ℂ) →L[ℂ] ℂ :=
  if h : b < a then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Pairs N => ℂ) ⟨(b, a), h⟩ else 0
noncomputable def low : (Fin N → Fin N → ℂ) →L[ℂ] (Pairs N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M p => M p.1.2 p.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
noncomputable def up : (Fin N → Fin N → ℂ) →L[ℂ] (Fin N → Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M a b => if b < a then 0 else M a b
      map_add' := fun _ _ => by ext a b; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by ext a b; simp only [Pi.smul_apply]; split_ifs <;> simp }
noncomputable def FF (M : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun a b => (cellMat N (low M) * Matrix.of (up M)) a b
noncomputable def LL (b₀ : Matrix (Fin N) (Fin N) ℂ) : (Fin N → Fin N → ℂ) →L[ℂ] (Fin N → Fin N → ℂ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    (∑ c, b₀ c b • (ent a c).comp low) +
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) b).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) a).comp up))
end PositivityTheory.Xgp.per_cell


