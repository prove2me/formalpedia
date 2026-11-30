-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.MonomialInJ.nlo_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:55:19.007622+00:00
-- url     : https://prove2.me/submissions/6868f57a-4305-41f2-bbfa-1cc7f732da4c

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_31.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermEqOneOfMonomialMem
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones
import Theorems.hex_1a.hex_36.Thm_GlobalTheory_SmGL_mem_parabLower_iff
import Theorems.hex_0d.hex_fb.Thm_GlobalTheory_SmGL_mem_unipRadLower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc GlobalTheory.CompanionTheory.LbElem.ConjMonomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.MonomialInJ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.MonomialInJ
theorem _root_.solution {N : ℕ} {a : GL (Fin N) k}
    (ha : a ∈ unipRadLower k (stdBlocks (ones N) (sum_ones N))) :
    (∀ i j : Fin N, i < j → (a : Matrix (Fin N) (Fin N) k) i j = 0) ∧
      ∀ i : Fin N, (a : Matrix (Fin N) (Fin N) k) i i = 1 := by
  obtain ⟨h1, h2⟩ := (mem_unipRadLower k).1 ha
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have := (mem_parabLower_iff k).1 h1 i j (o i) (o j) hij
    rwa [stdBlocks_ones, stdBlocks_ones] at this
  · have := h2 i (o i) (o i)
    rwa [stdBlocks_ones, Matrix.one_apply_eq] at this
end GlobalTheory.CompanionTheory.LbElem.MonomialInJ
