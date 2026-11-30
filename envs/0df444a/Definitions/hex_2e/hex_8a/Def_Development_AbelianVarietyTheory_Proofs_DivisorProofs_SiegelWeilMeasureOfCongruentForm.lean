-- Prove2me | Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilMeasureOfCongruentForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilMeasureOfCongruentForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:02.195004+00:00
-- url     : https://prove2.me/theorems/2e8a417f-bc74-59cd-9146-52726f0c3f4c
-- title:
--   Siegel Weil Measure Of Congruent Form
-- statement:
--   Definitions and structural lemmas for Siegel Weil Measure Of Congruent Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilMeasureOfCongruentForm.lean

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_6c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOver
import Theorems.hex_36.hex_84.Thm_GlobalTheory_HTGroupOver_liesOver_or_conj
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
namespace GlobalTheory.StabFinOver
theorem liesOver_comp_complexConj_of_not_liesOver : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p)
    (ψ : G.F →+* PadicAlgCl p), ¬ LiesOver G.Kq G.u ψ →
      LiesOver G.Kq G.u (ψ.comp (IsCMField.complexConj G.F : G.F →+* G.F)) := by
  intro p _ G ψ h x
  exact (GlobalTheory.HTGroupOver.liesOver_or_conj p G ψ).resolve_left h x
end GlobalTheory.StabFinOver
example : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (ψ : G.F →+* PadicAlgCl p), ¬ LiesOver G.Kq G.u ψ → LiesOver G.Kq G.u (ψ.comp (IsCMField.complexConj G.F : G.F →+* G.F)) :=
  GlobalTheory.StabFinOver.liesOver_comp_complexConj_of_not_liesOver


