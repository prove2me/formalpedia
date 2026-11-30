-- Prove2me | solution 1 for GlobalTheory.ShellMass.locDens_contOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:40:07.228958+00:00
-- url     : https://prove2.me/submissions/6fe3cd49-4b61-4d94-949a-1b16d598ca34

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_ShellMass_smoothOn_contDiffAt
import Theorems.hex_9a.hex_d2.Thm_GlobalTheory_ShellMass_levi_add_fun
import Theorems.hex_20.hex_a8.Thm_GlobalTheory_ShellMass_maDens_mono_pt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_78.hex_91.Thm_ReciprocityTheory_AnForm_M_maDens_continuousOn
import Theorems.hex_27.hex_68.Thm_ReciprocityTheory_AnForm_M_potSmoothAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.ShellMass
theorem _root_.solution {Z : Set X} (hZ : IsClosed Z) {θ : Fin e → LocPot X} {u : Fin e → X → ℝ}
    (hθ : ∀ i, IsPotential A (θ i)) (hu : ∀ i, A.SmoothOn Zᶜ (u i))
    (hp : ∀ i, PshOff A Z (θ i + LocPot.ofFun (u i))) (j : Fin A.n) :
    ContinuousOn (locDens A (fun i => θ i + LocPot.ofFun (u i)) j)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) := by
  intro y0 hy0
  apply ContinuousAt.continuousWithinAt
  have hVo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹'
      ((⋂ i, (θ i).U ((A.chart j).symm y0)) ∩ Zᶜ)) :=
    (A.chart j).isOpen_inter_preimage_symm
      ((isOpen_iInter_of_finite fun i => (θ i).isOpen_U _).inter hZ.isOpen_compl)
  have hy0V : y0 ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹'
      ((⋂ i, (θ i).U ((A.chart j).symm y0)) ∩ Zᶜ) :=
    ⟨hy0.1, Set.mem_iInter.2 fun i => (θ i).mem_U _, hy0.2⟩
  have hcd : ∀ i x, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ (θ i).U x → (A.chart j).symm y ∉ Z →
      ContDiffAt ℝ 2 ((fun z => (θ i).φ x z + u i z) ∘ (A.chart j).symm) y := fun i x y hy h1 h2 =>
    (potSmoothAt A _ (hθ i) x j ⟨hy, h1⟩).add (smoothOn_contDiffAt hZ.isOpen_compl (hu i) j hy h2)
  have heq : maDens (fun i => (fun z => (θ i).φ ((A.chart j).symm y0) z + u i z) ∘ (A.chart j).symm)
      =ᶠ[nhds y0] locDens A (fun i => θ i + LocPot.ofFun (u i)) j := by
    filter_upwards [hVo.mem_nhds hy0V] with y hy
    have m1 : ∀ i, (A.chart j).symm y ∈ (θ i).U ((A.chart j).symm y0) := fun i => Set.mem_iInter.1 hy.2.1 i
    have hl : ∀ i w, levi ((fun z => (θ i).φ ((A.chart j).symm y0) z + u i z) ∘ (A.chart j).symm) y w =
        levi ((fun z => (θ i).φ ((A.chart j).symm y) z + u i z) ∘ (A.chart j).symm) y w := fun i w => by
      have := smoothOn_contDiffAt hZ.isOpen_compl (hu i) j hy.1 hy.2.2
      rw [levi_add_fun (hθ i) _ j hy.1 (m1 i) this, levi_add_fun (hθ i) _ j hy.1 ((θ i).mem_U _) this]
    have h0 : ∀ i w, 0 ≤ levi ((fun z => (θ i).φ ((A.chart j).symm y) z + u i z) ∘ (A.chart j).symm) y w :=
      fun i w => hp i j y hy.1 hy.2.2 w
    have c1 := fun i => hcd i _ y hy.1 (m1 i) hy.2.2
    have c2 := fun i => hcd i _ y hy.1 ((θ i).mem_U _) hy.2.2
    exact le_antisymm (maDens_mono_pt _ _ y c1 c2 (fun i w => (hl i w).symm ▸ h0 i w)
      fun i w => (hl i w).le).2 (maDens_mono_pt _ _ y c2 c1 h0 fun i w => (hl i w).ge).2
  refine ContinuousAt.congr ?_ heq
  refine (maDens_continuousOn _ _ hVo fun i y hy => ?_).continuousAt (hVo.mem_nhds hy0V)
  exact (hcd i _ y hy.1 (Set.mem_iInter.1 hy.2.1 i) hy.2.2).contDiffWithinAt
end GlobalTheory.ShellMass
