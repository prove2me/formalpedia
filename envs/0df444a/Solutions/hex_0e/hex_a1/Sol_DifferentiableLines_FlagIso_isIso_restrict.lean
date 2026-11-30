-- Prove2me | solution 1 for DifferentiableLines.FlagIso.isIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:51.535128+00:00
-- url     : https://prove2.me/submissions/473cdd90-deb0-461d-80ee-c0c8f182d183

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {X Z : Scheme.{0}} (f : X ⟶ Z) [IsProper f] [IsReduced Z] (O : Z.Opens)
    (mono : ∀ (W : Scheme.{0}) (a a' : W ⟶ X), (∀ w, f (a w) ∈ O) → a ≫ f = a' ≫ f → a = a')
    (surj : ∀ z ∈ O, ∃ x, f x = z) : IsIso (f ∣_ O) := by
  have hm : Mono (f ∣_ O) := ⟨fun {W} a a' e => by
    rw [← cancel_mono (f ⁻¹ᵁ O).ι]
    refine mono W _ _ (fun w => (a w).2) ?_
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, e, Category.assoc]⟩
  have hp : IsProper (f ∣_ O) := IsZariskiLocalAtTarget.restrict (P := @IsProper) ‹_› O
  have : IsClosedImmersion (f ∣_ O) := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hp, hm⟩
  have : Surjective (f ∣_ O) := ⟨fun z => by
    obtain ⟨x, hx⟩ := surj z.1 z.2
    exact ⟨⟨x, show f x ∈ O from hx ▸ z.2⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hx)⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective _
end DifferentiableLines.FlagIso
