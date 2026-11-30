-- Prove2me | solution 1 for CoverDenseAlt.std_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:06.826375+00:00
-- url     : https://prove2.me/submissions/76b5be72-4ce3-4f96-8778-a366ee285d7a

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_af.hex_11.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_StandardHermitianBundleSemistable
import Theorems.hex_a8.hex_65.Thm_CoverDenseAlt_integers_deg_le
import Theorems.hex_82.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_arithDegree_integers_b696023dcbfa
import Theorems.hex_49.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_degree_bot_8fbec8549ade
import Theorems.hex_40.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_degree_top_eq_arithDegree_8d3e6fe17684
import Theorems.hex_15.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_arithDegree_eq_add_d3246defcd21
import Theorems.hex_4d.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_degree_submodule_le_fccfab8f4814


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
namespace CoverDenseAlt
theorem _root_.solution (r : ℕ) : (∀ F, (HermitianBundle.standard K r).degree F ≤ 0) ∧
    (HermitianBundle.standard K r).degree ⊤ = 0 := by
  induction r with
  | zero =>
    have hs : ∀ F : Submodule (𝓞 K) (HermitianBundle.standard K 0).carrier, F = ⊥ := by
      intro F
      refine (Submodule.eq_bot_iff F).2 fun x _ => ?_
      show (x : Fin 0 → 𝓞 K) = 0
      funext i
      exact i.elim0
    refine ⟨fun F => ?_, ?_⟩
    · rw [hs F, HermitianBundle.degree_bot]
    · rw [hs ⊤, HermitianBundle.degree_bot]
  | succ r ih =>
    refine ⟨fun F => ?_, ?_⟩
    · have h1 := ih.1 (Submodule.comap (stdExt K r).incl F)
      have h2 := integers_deg_le (Submodule.map (stdExt K r).proj F)
      have h3 := (stdExt K r).degree_submodule_le F
      linarith
    · rw [HermitianBundle.degree_top_eq_arithDegree, (stdExt K r).arithDegree_eq_add,
        ← HermitianBundle.degree_top_eq_arithDegree, ih.2, HermitianBundle.arithDegree_integers, add_zero]
end CoverDenseAlt
