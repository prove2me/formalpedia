-- Prove2me | solution 1 for GlobalTheory.T.connected_special_fibre_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:25.526906+00:00
-- url     : https://prove2.me/submissions/0738f328-6bd4-4ea7-b757-cf029fbb98b4

import Mathlib
import Definitions.hex_f2.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedSpecialFibreConstant
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_1f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedSpecialFibreConstantStatement
import Theorems.hex_a1.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_unitAt_of_localLifts_of_unitAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O)) [IsProper s] (ϖ : O), Irreducible ϖ → Function.Injective (algebraMap O Ω) → ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) → IsCptGen ξ → _root_.IsConnected (zeroSet ξ (algebraMap O Ω ϖ)) → ∀ h : Cpt ξ → Ω, (∀ p : Cpt ξ, ¬ unitAt ξ p (algebraMap O Ω ϖ) → ∃ U : X.Opens, p.1 ∈ U ∧ ∀ q : Cpt ξ, q.1 ∈ U → ¬ unitAt ξ q (algebraMap O Ω ϖ) → h p ∈ regAt ξ q ∧ (h p - h q) / algebraMap O Ω ϖ ∈ regAt ξ q) → (∃ p, ¬ unitAt ξ p (algebraMap O Ω ϖ) ∧ unitAt ξ p (h p)) → ∀ p, ¬ unitAt ξ p (algebraMap O Ω ϖ) → unitAt ξ p (h p) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.unitAt_of_localLifts_of_unitAt | exact GlobalTheory.CompanionTheory.Ar.Flat.unitAt_of_localLifts_of_unitAt | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.unitAt_of_localLifts_of_unitAt <;> assumption)
end _root_.GlobalTheory.T
