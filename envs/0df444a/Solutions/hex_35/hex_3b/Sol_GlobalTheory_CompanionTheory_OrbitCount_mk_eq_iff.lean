-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:45:35.376042+00:00
-- url     : https://prove2.me/submissions/355fbebf-804e-4695-8bb5-7e5760007f3e

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (y y' : H × H) :
    DoubleCoset.mk Δ M y = DoubleCoset.mk Δ M y' ↔
      ∃ t ∈ Z, ∃ l ∈ L, ∃ l' ∈ L, y'.1 = t * y.1 * l ∧ y'.2 = t * y.2 * l' := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨d, hd, m, hm, e⟩
    obtain ⟨e1, hz⟩ := (hΔ d).1 hd
    obtain ⟨m1, m2⟩ := (hM m).1 hm
    refine ⟨d.1, hz, m.1, m1, m.2, m2, ?_, ?_⟩
    · rw [e]
      rfl
    · rw [e, e1]
      rfl
  · rintro ⟨t, ht, l, hl, l', hl', e1, e2⟩
    exact ⟨(t, t), (hΔ _).2 ⟨rfl, ht⟩, (l, l'), (hM _).2 ⟨hl, hl'⟩, Prod.ext e1 e2⟩
end GlobalTheory.CompanionTheory.OrbitCount
