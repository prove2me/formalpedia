-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge.toChart_preserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:36.901076+00:00
-- url     : https://prove2.me/submissions/ced4c2fd-2a1d-4e80-b6ff-4fbb956dadd6

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_bf.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinates
import Theorems.hex_f4.hex_8b.Thm_GlobalTheory_volume_preserving_ofLp_complex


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {Ψ : Type} [Fintype Ψ] {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
theorem _root_.solution (X : Data E r) (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e) :
    MeasurePreserving (toChart X lab q) volume volume := by
  have hl : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (nd X) → ℂ)).symm :=
    GlobalTheory.volume_preserving_ofLp_complex (Fin (nd X))
  exact hl.symm.comp (volume_measurePreserving_piCongrLeft (fun _ : Fin (nd X) => ℂ) (sig X lab q).symm)
end GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
