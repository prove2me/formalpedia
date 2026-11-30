-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.lin_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:23:27.169432+00:00
-- url     : https://prove2.me/submissions/50223ee4-79ef-4ec7-aaff-fd34a0f83c0b

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
import Theorems.hex_d1.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_eval_linForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]
variable [DecidableEq σ]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
theorem _root_.solution {U : Submodule F (σ → F)} (l : (σ → F) →ₗ[F] F) (h : U ≤ LinearMap.ker l) :
    lin U ≤ RingHom.ker (eval fun q => l (Pi.single q 1)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  change eval _ _ = 0
  rw [eval_linForm]
  exact h hc
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
