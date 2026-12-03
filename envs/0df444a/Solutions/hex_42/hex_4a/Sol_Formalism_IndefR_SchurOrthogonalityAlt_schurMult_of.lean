-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.schurMult_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:00:03.507331+00:00
-- url     : https://prove2.me/submissions/4355d961-f3b0-4a31-ba95-35f32bc3549e

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_57.hex_ce.Thm_Formalism_IndefR_SchurOrthogonalityAlt_prod_of_place
import Theorems.hex_73.hex_93.Thm_Formalism_IndefR_SchurOrthogonalityAlt_integrable_star_mul
import Theorems.hex_ba.hex_b3.Thm_Formalism_IndefR_SchurOrthogonalityAlt_good_of_mem
import Theorems.hex_89.hex_fc.Thm_Formalism_IndefR_SchurOrthogonalityAlt_place
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_a4.Thm_Formalism_IndefR_PeterssonHilbertSpace_smNonzero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (M : DSModel V S)
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {M θ} {J : Set (GA D V)} {χ : GA D V → ℂ} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
open Classical
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (hSC : Formalism.IndefR.Leaf.SchurClosable) (hL2 : MultiplicitySquareIntegrable M θ J χ μ 𝓕)
    (hR : RightRegularUnitary V θ μ 𝓕) (hcl : ClosableInSquareIntegrable M θ μ 𝓕) : SchurMult θ M J χ μ 𝓕 := by
  intro hθ hμ h𝓕 T hT T' hT'
  have gT := good_of_mem hL2 hθ hμ h𝓕 hT
  have gT' := good_of_mem hL2 hθ hμ h𝓕 hT'
  have hne : ∀ τ, ∃ e : M.sm τ, ⟪(e : M.H τ), (e : M.H τ)⟫_ℂ ≠ 0 := by
    intro τ
    obtain ⟨e, he⟩ := Formalism.IndefR.PeterssonHilbertSpace.smNonzero M τ
    refine ⟨e, ?_⟩
    rw [inner_self_ne_zero]
    exact fun h => he (Subtype.ext h)
  choose e he using hne
  have hP : (∏ τ, ⟪(e τ : M.H τ), (e τ : M.H τ)⟫_ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => he τ
  have key := prod_of_place (fun v v' : M.Vec => ∫ g in 𝓕, star (T v g) * T' v' g ∂μ)
    (fun τ (x y : M.sm τ) => ⟪(x : M.H τ), (y : M.H τ)⟫_ℂ)
    (fun τ v v' => place hSC hR hcl hθ hμ h𝓕 gT gT' τ v v') e
  refine ⟨(∫ g in 𝓕, star (T e g) * T' e g ∂μ) / ∏ τ, ⟪(e τ : M.H τ), (e τ : M.H τ)⟫_ℂ,
    fun v v' => ⟨integrable_star_mul (gT.l2 v) (gT'.l2 v'), ?_⟩⟩
  have := key v v'
  beta_reduce at this
  rw [div_mul_eq_mul_div, eq_div_iff hP]
  linear_combination this
end Formalism.IndefR.SchurOrthogonalityAlt
