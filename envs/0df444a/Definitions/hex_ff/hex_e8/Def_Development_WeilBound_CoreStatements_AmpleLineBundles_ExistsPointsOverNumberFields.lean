-- Prove2me | Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:01:03.770284+00:00
-- url     : https://prove2.me/theorems/ffe8629f-6c33-53fa-ae8b-ea50aa1f3618
-- title:
--   Exists Points Over Number Fields
-- statement:
--   Definitions and structural lemmas for Exists Points Over Number Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
namespace CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
section Chart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def aff (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : (Σ k, ι k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩
def affRing (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : Subring Ω := Subring.closure (Set.range (aff y c))
instance (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : IsNoetherianRing (affRing y c) :=
  is_noetherian_subring_closure _ (Set.finite_range (aff y c))
def affEl (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Σ k, ι k) : affRing y c :=
  ⟨aff y c p, Subring.subset_closure ⟨p, rfl⟩⟩
end Chart
end CoverDenseAlt.CoverDense


