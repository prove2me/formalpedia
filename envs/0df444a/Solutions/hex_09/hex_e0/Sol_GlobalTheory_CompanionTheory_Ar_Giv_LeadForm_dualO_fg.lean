-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.dualO_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:06.254302+00:00
-- url     : https://prove2.me/submissions/c30f977e-d56d-43ad-91f6-09fb15ebacb6

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
theorem _root_.solution {K : Type} [Field K] [NumberField K] {i : ℕ} (F : HermLattice K i) {T : Type} [Fintype T]
    (b : Module.Basis T ℤ (dualLattice F)) : (dualO F).FG := by
  have : dualO F = Submodule.span (𝓞 K) (Set.range fun t => (b t : Fin i → K)) := by
    apply le_antisymm
    · intro x hx
      have hx' := b.sum_repr ⟨x, hx⟩
      have hxs : x = ∑ t, (b.repr ⟨x, hx⟩ t) • (b t : Fin i → K) := by
        calc x = ((∑ t, b.repr ⟨x, hx⟩ t • b t : dualLattice F) : Fin i → K) := by rw [hx']
          _ = _ := by rw [AddSubmonoidClass.coe_finset_sum]; rfl
      rw [hxs]
      refine Submodule.sum_mem _ fun t _ => ?_
      have hm : (b t : Fin i → K) ∈ Submodule.span (𝓞 K) (Set.range fun t => (b t : Fin i → K)) :=
        Submodule.subset_span ⟨t, rfl⟩
      exact (Submodule.span (𝓞 K) (Set.range fun t => (b t : Fin i → K))).toAddSubgroup.zsmul_mem hm _
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨t, rfl⟩
      exact (b t).2
  rw [this]
  exact Submodule.fg_span (Set.finite_range _)
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
