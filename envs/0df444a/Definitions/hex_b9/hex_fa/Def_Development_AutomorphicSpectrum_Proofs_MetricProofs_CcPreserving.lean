-- Prove2me | Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:08:23.761745+00:00
-- url     : https://prove2.me/theorems/b9fa24a2-ce50-5fb6-9a8c-08f83b330965
-- title:
--   Cc Preserving
-- statement:
--   Definitions and structural lemmas for Cc Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CcPreserving.lean

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_de.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinatesStatement
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityPropertiesStatement
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def sg (X : Data E r) {Ψ : Type} [Fintype Ψ] {e : ℕ} (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e) :
    Fin (nd X) ≃ Fin e :=
  (Fintype.equivFin (Ent X)).symm.trans ((Equiv.prodCongr lab (Equiv.refl _)).symm.trans q)
def cc (X : Data E r) {Ψ : Type} [Fintype Ψ] {e : ℕ} (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e)
    (z : Fin e → ℂ) : ReciprocityTheory.L2DbarEstimates.V (nd X) :=
  WithLp.toLp 2 fun i => z (q ((Equiv.prodCongr lab (Equiv.refl _)).symm ((Fintype.equivFin (Ent X)).symm i)))
end GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece


