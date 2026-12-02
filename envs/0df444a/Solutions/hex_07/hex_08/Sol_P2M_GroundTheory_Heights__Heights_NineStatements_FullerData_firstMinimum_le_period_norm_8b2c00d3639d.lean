-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_firstMinimum_le_period_norm_8b2c00d3639d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:35.15499+00:00
-- url     : https://prove2.me/submissions/c27c2b43-269e-49fe-b143-09b953f780d4

import Mathlib
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
namespace GroundTheory.Heights₂.Heights.NineStatements.FullerData
theorem _root_.solution (z : (Σ k, ι k) → ℂ) {v : Fin D.N → Em} (hv : v ∈ D.herm.L) (hv0 : v ≠ 0) :
    D.lam1 z ≤ Real.sqrt (D.hodgeNormSq z v) :=
  csInf_le ⟨0, by rintro r ⟨w, -, -, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨v, hv, hv0, rfl⟩
end GroundTheory.Heights₂.Heights.NineStatements.FullerData
