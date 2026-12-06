-- Prove2me | solution 1 for GlobalTheory.TwOrbFin.Bnd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:01.976938+00:00
-- url     : https://prove2.me/submissions/5126befe-e389-4e8b-8638-559ed5bdca68

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentativesStatement
import Definitions.hex_31.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecompositionStatement
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecompositionStatement
import Definitions.hex_a2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedDoubleCosetsLocal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TwOrbFin
variable {H : Type} [Group H]
variable {K₀ : Subgroup H}
namespace GlobalTheory.TwOrbFin
namespace Bnd
theorem _root_.solution (hc : Cmd K₀) {D E : Set H} (hD : Bnd K₀ D) (hE : Bnd K₀ E) :
    Bnd K₀ {g | ∃ d ∈ D, ∃ e ∈ E, g = d * e} := by
  choose Sc hSc using hc
  obtain ⟨S, hS⟩ := hD
  obtain ⟨T, hT⟩ := hE
  refine ⟨S.biUnion fun s => T.biUnion fun t => (Sc t).image (s * ·), ?_⟩
  rintro g ⟨d, hd, e, he, rfl⟩
  obtain ⟨s, hs, k, hk, rfl⟩ := hS d hd
  obtain ⟨t, ht, l, hl, rfl⟩ := hT e he
  obtain ⟨s', hs', k', hk', e'⟩ := hSc t k hk
  refine ⟨s * s', Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨s', hs', rfl⟩⟩⟩,
    k' * l, K₀.mul_mem hk' hl, ?_⟩
  calc s * k * (t * l) = s * (k * t) * l := by group
    _ = _ := by rw [e']; group
end Bnd
end GlobalTheory.TwOrbFin
