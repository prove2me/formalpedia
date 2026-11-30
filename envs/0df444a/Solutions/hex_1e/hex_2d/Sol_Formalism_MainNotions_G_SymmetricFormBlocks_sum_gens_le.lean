-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.sum_gens_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:50.615155+00:00
-- url     : https://prove2.me/submissions/4dbacb55-0091-4f3e-9ca1-8dcaa538161f

import Definitions.hex_12.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestSumSpan
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
import Definitions.hex_5c.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationOverZpHolds
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
import Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
import Theorems.hex_c0.hex_a6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_sum_finrank_le_of_indep
import Theorems.hex_48.hex_d3.Thm_Formalism_GM_semisimple_direct_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N) (hB : G.BlockOK)
    (hr : 1 ≤ r) (s : Finset ((Fin G.T.t → ℕ) × ℕ)) (hs : ∀ x ∈ s, G.LevelOK x.1 x.2)
    [FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] ((G.SSZ p (r := r) :
      Submodule ℤ_[p] (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p])) : Set (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p])))] :
    ∑ x ∈ s, Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (G.gens p (r := r) x.1 x.2)) ≤
      Module.finrank ℚ_[p] (Submodule.span ℚ_[p] ((G.SSZ p (r := r) :
        Submodule ℤ_[p] (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p])) : Set (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]))) := by
  classical
  have hind := (Formalism.GM.semisimple_direct_sum p N r G hB hr).1
  let g : {x // x ∈ s} → {ij : (Fin G.T.t → ℕ) × ℕ // G.LevelOK ij.1 ij.2} := fun y => ⟨y.1, hs y.1 y.2⟩
  have hg : Function.Injective g := fun y y' h => by
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have hind' := iSupIndep.comp hind hg
  rw [← Finset.sum_attach]
  refine sum_finrank_le_of_indep _ hind' _ s.attach fun y _ => ?_
  apply Submodule.span_le.2
  intro z hz
  apply Submodule.subset_span
  show z ∈ ((G.SSZ p (r := r) : Submodule ℤ_[p] (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p])) :
    Set (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]))
  unfold Formalism.GM.M.BlockData.SSZ
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨y.1.1, Set.mem_iUnion.2 ⟨y.1.2, Set.mem_iUnion.2 ⟨hs y.1 y.2, hz⟩⟩⟩)
end Formalism.MainNotions.G.SymmetricFormBlocks
