-- Prove2me | solution 1 for SheetDecomposition.regular_function_chart_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:42.407431+00:00
-- url     : https://prove2.me/submissions/0c541443-a327-4a5c-a46f-d4bd81771d1c

import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Theorems.hex_e1.hex_04.Thm_SheetDecomposition_BBase_chart
import Theorems.hex_0d.hex_da.Thm_SheetDecomposition_BBase_ev_mem
import Theorems.hex_0d.hex_27.Thm_SheetDecomposition_BBase_exists_frac
import Theorems.hex_28.hex_83.Thm_SheetDecomposition_BBase_unitAt_ev_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
namespace SheetDecomposition
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (o : Type) [CommRing o] [Algebra o Ω] (κ : Type) (x : κ → Ω), CoordTie o ξ x → ∀ (c : κ) (p : Cpt ξ), InChart ξ x c p → ∀ a : Ω, a ∈ regAt ξ p ↔ ∃ s ∈ Algebra.adjoin o (Set.range fun j => x j / x c), unitAt ξ p s ∧ s * a ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by
  intro X Ω _ ξ o _ _ κ x h c p hp a
  obtain ⟨U, hU, hg, hm, -, hr⟩ := BBase.chart h c hp.1
  have hq : p.1 ∈ U := (hm _).2 ⟨p.2, hp⟩
  constructor
  · intro ha
    obtain ⟨s, t, ht, e⟩ := BBase.exists_frac hU p hq hg ha
    exact ⟨_, (hr _).1 ⟨t, rfl⟩, (BBase.unitAt_ev_iff h.gen hU p hq hg t).2 ht, (hr _).1 ⟨s, e.symm⟩⟩
  · rintro ⟨s, -, ⟨h0, -, hi⟩, hsa⟩
    obtain ⟨t, ht⟩ := (hr _).2 hsa
    have e : a = s⁻¹ * (s * a) := by rw [inv_mul_cancel_left₀ h0]
    rw [e, ← ht]
    exact mul_mem hi (BBase.ev_mem p U hq hg t)
end SheetDecomposition
