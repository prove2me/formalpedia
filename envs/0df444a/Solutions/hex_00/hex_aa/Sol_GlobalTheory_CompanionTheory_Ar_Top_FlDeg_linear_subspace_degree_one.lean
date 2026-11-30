-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.linear_subspace_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:57:50.289347+00:00
-- url     : https://prove2.me/submissions/0ab5154e-6739-4930-96c0-8f85c6f1f968

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
import Theorems.hex_66.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_eq_linForm
import Theorems.hex_30.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_degree_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
  GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg
theorem _root_.solution : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (k₀ : K), (∀ a : K, a = k₀) → ∀ (J : IFamily F ι), IsFieldIntersection J →
    ∀ (S : Set (MRingOver F ι)), (∀ f ∈ S, IsMultiHomog f fun _ => 1) → ∀ r : ℕ,
    IsProjVarF (Ideal.span S) r → J (Ideal.span S) r (fun _ _ => 1) = 1 := by
  intro F _ K _ ι _ k₀ hK J hJ S hS r hV
  set U : Submodule F ((Σ k, ι k) → F) :=
    ((Ideal.span S).restrictScalars F).comap LinDeg.linForm with hU
  have hlin : Ideal.span S = LinDeg.lin U := by
    refine le_antisymm (Ideal.span_le.2 fun f hf => ?_) (Ideal.span_le.2 ?_)
    · rw [LinDeg.eq_linForm k₀ hK (hS f hf)]
      refine LinDeg.linForm_mem ?_
      change LinDeg.linForm _ ∈ Ideal.span S
      rw [← LinDeg.eq_linForm k₀ hK (hS f hf)]
      exact Ideal.subset_span hf
    · rintro _ ⟨c, hc, rfl⟩
      exact hc
  rw [hlin] at hV ⊢
  exact LinDeg.degree_lin k₀ hK J hJ r U hV
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg
