-- Prove2me | solution 1 for LefebvreVariations.suzuki_no_definable_reinhardt_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-27T09:32:00.3894+00:00
-- url     : https://prove2.me/submissions/8acfa932-f0e3-4761-9de3-ee0abd3af83a

import Mathlib.ModelTheory.Semantics
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Theorems.hex_03.hex_7d.Thm_KunenZF_suzuki_no_definable_reinhardt_nonempty

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M]
    (δ : ContinuumHypothesis.SFormula) :
    ¬ (M ⊨ KunenZF.reinhardtDefinableTheory δ) :=
  KunenZF.suzuki_no_definable_reinhardt_nonempty δ
