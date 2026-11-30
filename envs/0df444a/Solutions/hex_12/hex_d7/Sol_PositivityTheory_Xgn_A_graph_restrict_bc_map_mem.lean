-- Prove2me | solution 1 for PositivityTheory.Xgn.A_graph_restrict_bc.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:37:15.790485+00:00
-- url     : https://prove2.me/submissions/83953706-b6f7-4179-98f4-762bab20c682

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_graph_restrict_bc
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] {RC : Subalgebra o C}
  {A B : Type} [AddCommGroup A] [Module C A] [AddCommGroup B] [Module C B]
namespace PositivityTheory.Xgn.A_graph_restrict_bc
theorem _root_.solution (T : A →ₗ[C] B) {S : Set A} {S' : Set B} (h : ∀ e ∈ S, T e ∈ spanOver RC S')
    {x : A} (hx : x ∈ spanOver RC S) : T x ∈ spanOver RC S' := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, e, he, rfl⟩ := hx
    rw [map_smul]
    exact smul_mem hc (h e he)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx
end PositivityTheory.Xgn.A_graph_restrict_bc
