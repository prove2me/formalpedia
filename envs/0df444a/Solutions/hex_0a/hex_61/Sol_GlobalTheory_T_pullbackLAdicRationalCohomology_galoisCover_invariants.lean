-- Prove2me | solution 1 for GlobalTheory.T.pullbackLAdicRationalCohomology_galoisCover_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:17:35.648666+00:00
-- url     : https://prove2.me/submissions/47a77fa5-9882-4cfb-884b-d74323b11f5b

import Mathlib
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLAdicRationalCohomologyGaloisCoverInvari
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLAdicRationalCohomologyGaloisCoverInvariStatement
import Theorems.hex_b9.hex_43.Thm_GlobalTheory_pullHQ_galoisCover_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] {Y X : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] [Etale f] [Surjective f] (G : Type) [Fintype G]
  (a : G → (Y ⟶ Y)) (ha : ∀ g, a g ≫ f = f),
  IsIso (Sigma.desc (fun g => pullback.lift (a g) (𝟙 Y) (by rw [ha g, Category.id_comp])) : ∐ (fun _ : G => Y) ⟶ pullback f f) → ∀ n i : ℤ, Function.Injective (pullHQ l (sch.map f) n i) ∧
  LinearMap.range (pullHQ l (sch.map f) n i) = ⨅ g, LinearMap.ker (pullHQ l (sch.map (a g)) n i - LinearMap.id) := by
  first | (exact @GlobalTheory.pullHQ_galoisCover_inv) | (exact GlobalTheory.pullHQ_galoisCover_inv) | (intros; apply GlobalTheory.pullHQ_galoisCover_inv  <;> assumption)
end _root_.GlobalTheory.T
