-- Prove2me | solution 1 for Kyprianou.Ch02.prmPrefixCountENNRealInterfaceV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T05:45:08.181757+00:00
-- url     : https://prove2.me/submissions/42069afd-6c06-402e-bb34-18f0e0a0309f

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (s : MeasurableSpace Ω)
    (f g : Ω → ℝ≥0∞) (hf : Measurable[s] f) (hg : Measurable[s] g)
    (h : ℕ → Ω → ℝ≥0∞) (hh : ∀ n, Measurable[s] (h n)) :
    Measurable[s] (fun ω => f ω + g ω) ∧
    Measurable[s] (fun ω => f ω - g ω) ∧
    Measurable[s] (fun ω => ⨆ n, h n ω) := by
  refine ⟨Measurable.add hf hg, Measurable.sub hf hg, Measurable.iSup hh⟩
