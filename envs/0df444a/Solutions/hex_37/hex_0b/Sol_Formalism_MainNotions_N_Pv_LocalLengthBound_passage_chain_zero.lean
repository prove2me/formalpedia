-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.passage_chain_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:36.056794+00:00
-- url     : https://prove2.me/submissions/1560a42f-fbb7-4259-987f-be94f8eb1822

import Definitions.hex_59.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_32.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ContentBoundLevel
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Theorems.hex_e7.hex_64.Thm_Formalism_CL_CSharpG_gen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d3.hex_13.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution {O FF : Type} [CommRing O] [AddCommGroup FF] [Module O FF] {lenO : ℕ∞} {c : ℝ}
    {A Bs : Submodule O FF} {ng : ℕ} (h : Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain lenO 0 c A Bs ng 0) : Bs = A := by
  obtain ⟨k, Fl, gen, h0, hk, hsub, hg, hl, hs⟩ := h
  have hall : ∀ i < k, i ∈ gen := by
    intro i hi
    by_contra hig
    have hsub' : gen ⊆ (Finset.range k).erase i := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => hig (h ▸ hx), hsub hx⟩
    have := Finset.card_le_card hsub'
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range] at this
    omega
  have step : ∀ i < k, Fl (i + 1) = Fl i := by
    intro i hi
    obtain ⟨hle, Q, _, _, ob, hker, hgen, -⟩ := hs i hi
    obtain ⟨s, hs0, hspan⟩ := hgen (hall i hi)
    have hsE : s = ∅ := Finset.card_eq_zero.1 (by omega)
    refine le_antisymm hle fun x hx => ?_
    have h1 : ob ⟨x, hx⟩ = 0 := by
      have hm : ob ⟨x, hx⟩ ∈ Submodule.span O (↑s : Set Q) := by rw [hspan]; trivial
      rw [hsE, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hm
      exact hm
    exact (hker ⟨x, hx⟩).1 h1
  have hall' : ∀ i ≤ k, Fl i = Fl 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [step j (by omega), ih (by omega)]
  rw [← hk, ← h0]
  exact hall' k le_rfl
end Formalism.MainNotions.N.Pv.LocalLengthBound
