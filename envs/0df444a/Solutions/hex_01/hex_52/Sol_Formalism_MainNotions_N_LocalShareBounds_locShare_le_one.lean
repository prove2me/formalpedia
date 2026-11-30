-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.locShare_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:44.652679+00:00
-- url     : https://prove2.me/submissions/150d8890-2ee6-403a-b02a-4cd3507b39b2

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Theorems.hex_d3.hex_55.Thm_Formalism_MainNotions_N_LocalShareBounds_wtOf_off
import Theorems.hex_5f.hex_7a.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_wtOf_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution (eV : VecAt D) (CL : ℝ) (hL : lawL D eV CL) (k : Fin 2) (S : Finset (Tup D k)) :
    locShare D eV k S ≤ 1 := by
  classical
  obtain ⟨L0, hL0, hsum0⟩ := D.ntypes.eSer_sum k
  have hw0 : ∀ v f, 0 ≤ wtOf D k (eV k v) f := fun v f => (hL k v).1 f
  have hfilt : ∑ t ∈ S.filter (fun t => ∀ v, t v ∈ L0), ∏ v, wtOf D k (eV k v) (t v) =
      ∑ t ∈ S, ∏ v, wtOf D k (eV k v) (t v) := by
    apply Finset.sum_filter_of_ne
    intro t _ ht v
    by_contra hv
    apply ht
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    exact wtOf_off k _ _ (fun h => hv ((hL0 _).2 h))
  calc locShare D eV k S = ∑ t ∈ S.filter (fun t => ∀ v, t v ∈ L0), ∏ v, wtOf D k (eV k v) (t v) := by
        unfold locShare; exact hfilt.symm
    _ ≤ ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => L0), ∏ v, wtOf D k (eV k v) (t v) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => Fintype.mem_piFinset.2 (Finset.mem_filter.1 ht).2)
          (fun t _ _ => Finset.prod_nonneg fun v _ => hw0 v _)
    _ = ∏ v, ∑ f ∈ L0, wtOf D k (eV k v) f :=
        (Finset.prod_univ_sum (fun _ => L0) (fun v f => wtOf D k (eV k v) f)).symm
    _ ≤ 1 := Finset.prod_le_one (fun v _ => Finset.sum_nonneg fun f _ => hw0 v f)
        (fun v _ => sum_wtOf_le_one k _ L0 hsum0)
end Formalism.MainNotions.N.LocalShareBounds
