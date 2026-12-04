-- Prove2me | solution 1 for GlobalTheory.TypeSum.SobFun.translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:01.954074+00:00
-- url     : https://prove2.me/submissions/a14942a7-49e9-4e62-a107-97a546bc298f

import Mathlib
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Theorems.hex_a2.hex_51.Thm_GlobalTheory_TypeSum_Sm_translate
import Theorems.hex_5d.hex_4e.Thm_GlobalTheory_TypeSum_sobNorm_translate
import Theorems.hex_f4.hex_bc.Thm_GlobalTheory_LowTypeDetermined_conj_mem_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.TypeSum
namespace SobFun
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {ξ : H → ℂ} (h : SobFun ε σ ξ) {g : Mx n} (hg : g ∈ UJset ε) :
    SobFun ε σ fun w => ξ (σ g w) := by
  obtain ⟨h1, h2, S, C, hS, hC⟩ := h
  refine ⟨fun x y hx hy => by beta_reduce; rw [map_add, h1 _ _ (hx.translate hσ hg) (hy.translate hσ hg)],
    fun c x hx => by beta_reduce; rw [map_smul, h2 _ _ (hx.translate hσ hg)], S.map fun l => l.map fun X => g⁻¹ * X * g, C, ?_,
    fun w hw => by rw [← sobNorm_translate hσ hg hw hS]; exact hC _ (hw.translate hσ hg)⟩
  intro l hl X hX
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
  exact conj_mem_lie (isUnit_Jm ε) hg (hS l' hl' Y hY)
end SobFun
end GlobalTheory.TypeSum
