-- Prove2me | solution 1 for GlobalTheory.T.exists_freeSch_hom_glue_of_etale_covering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:27.15063+00:00
-- url     : https://prove2.me/submissions/e98f22c0-2561-457c-8eb5-fd58d40e5278

import Mathlib
import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomGlueOfCovering
import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomGlueOfCoveringStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {S : Scheme.{0}} (F : GlobalTheory.EtC.Shv R) (T : Sieve S), T ∈ Scheme.etaleTopology S → ∀ (σ : ∀ ⦃V : Scheme.{0}⦄ (v : V ⟶ S), T v → (GlobalTheory.EtC.Tr.freeSch R V ⟶ F)), (∀ ⦃V W : Scheme.{0}⦄ (v : V ⟶ S) (hv : T v) (g : W ⟶ V), (GlobalTheory.EtC.free R).map (yoneda.map g) ≫ σ v hv = σ (g ≫ v) (T.downward_closed hv g)) → ∃ t : GlobalTheory.EtC.Tr.freeSch R S ⟶ F, ∀ ⦃V : Scheme.{0}⦄ (v : V ⟶ S) (hv : T v), (GlobalTheory.EtC.free R).map (yoneda.map v) ≫ t = σ v hv := by
  first | (exact @GlobalTheory.EtC.Tr.free_hom_glue_of_covering) | (exact GlobalTheory.EtC.Tr.free_hom_glue_of_covering) | (intros; apply GlobalTheory.EtC.Tr.free_hom_glue_of_covering  <;> assumption)
end _root_.GlobalTheory.T
