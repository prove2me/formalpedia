-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.continuous_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:13:59.45939+00:00
-- url     : https://prove2.me/submissions/ee511ef2-0845-4a69-ab6f-1c8e09ee833e

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
import Theorems.hex_07.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_proj_eq_of_sameOrbit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_3e.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
import Theorems.hex_dc.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isOpen_blocksNe_4bc4fdf13d8c
import Theorems.hex_24.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Geo_continuousOn_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Manifold
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
open GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
theorem _root_.solution (R : AnLogRes P ⊤ D) :
    Continuous fun x => HermExtend.proj (R.lift x x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hU : R.U x₀ ∈ 𝓝 x₀ := (R.isOpen_U x₀).mem_nhds (R.mem_U x₀)
  have hl : ContinuousAt (fun y => R.lift x₀ y) x₀ :=
    continuousAt_pi.2 fun q => (continuousOn_lift R x₀ q).continuousAt hU
  have hb : R.lift x₀ x₀ ∈ HermExtend.blocksNe ι := (R.mem x₀ x₀ (R.mem_U x₀)).1
  have hp : ContinuousAt HermExtend.proj (R.lift x₀ x₀) :=
    HermExtend.contDiffOn_proj.continuousOn.continuousAt (HermExtend.isOpen_blocksNe.mem_nhds hb)
  have hc : ContinuousAt (fun y => HermExtend.proj (R.lift x₀ y)) x₀ :=
    ContinuousAt.comp (f := fun y => R.lift x₀ y) hp hl
  refine hc.congr ?_
  filter_upwards [hU] with y hy
  exact (proj_eq_of_sameOrbit (R.compat y x₀ y ⟨R.mem_U y, hy⟩)).symm
end GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
