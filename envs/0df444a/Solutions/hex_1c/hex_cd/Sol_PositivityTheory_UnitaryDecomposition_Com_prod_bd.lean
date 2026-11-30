-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.prod_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:28.095054+00:00
-- url     : https://prove2.me/submissions/232c1226-1026-460f-8655-d9faa833fc58

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {E : Fin n → Fin n → Module.End ℂ V}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution {v : V} {S : ℕ} {M R : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hW : ∀ W : List (Fin n × Fin n), W.length ≤ S → ‖(W.map fun p => E p.1 p.2).prod v‖ ≤ M ^ W.length * ‖v‖) :
    ∀ (L : List (ℂ × Fin n × Fin n)), (∀ p ∈ L, ‖p.1‖ ≤ R) → ∀ W : List (Fin n × Fin n), W.length + L.length ≤ S →
      ‖(W.map fun p => E p.1 p.2).prod ((L.map fun p => Tm E p.1 p.2.1 p.2.2).prod v)‖ ≤
        (R + M) ^ L.length * M ^ W.length * ‖v‖
  | [], _, W, h => by simpa using hW W (by simpa using h)
  | p :: L, hL, W, h => by
    have hL' : ∀ q ∈ L, ‖q.1‖ ≤ R := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have h1 := solution hR hM hW L hL' W (by simp at h; omega)
    have h2 := solution hR hM hW L hL' (W ++ [p.2]) (by simp at h ⊢; omega)
    set y := (L.map fun p => Tm E p.1 p.2.1 p.2.2).prod v with hy
    have e : (((p :: L).map fun p => Tm E p.1 p.2.1 p.2.2).prod v) = (if p.2.1 = p.2.2 then p.1 else 0) • y + E p.2.1 p.2.2 y := by
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← hy]
      unfold Tm
      split_ifs <;> simp [Module.algebraMap_end_apply]
    have hc : ‖(if p.2.1 = p.2.2 then p.1 else 0)‖ ≤ R := by
      split_ifs
      · exact hL p List.mem_cons_self
      · simpa [Function.comp_def] using hR
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Module.End.mul_apply, List.length_append, List.length_cons, List.length_nil, zero_add] at h2
    rw [e, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, List.length_cons]
    calc _ ≤ R * ((R + M) ^ L.length * M ^ W.length * ‖v‖) + (R + M) ^ L.length * M ^ (W.length + 1) * ‖v‖ :=
          add_le_add (mul_le_mul hc h1 (norm_nonneg _) hR) h2
      _ = _ := by ring
end PositivityTheory.UnitaryDecomposition.Com
