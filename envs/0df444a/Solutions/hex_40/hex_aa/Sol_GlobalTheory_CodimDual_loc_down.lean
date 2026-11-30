-- Prove2me | solution 1 for GlobalTheory.CodimDual.loc_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:29.657347+00:00
-- url     : https://prove2.me/submissions/7658f9f0-7ddc-446b-9bda-1e695f0e6c13

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
variable {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B'] (M : Submonoid B) [IsLocalization M B']
include M
namespace GlobalTheory.CodimDual
theorem _root_.solution {K : Type} [CommRing K] [Algebra B K] [Algebra B' K] [IsScalarTower B B' K] (Q' : Ideal B')
    [hQ : Q'.IsPrime] (w : K) (c r : B') (hr : r ∉ Q') (h : algebraMap B' K r * w = algebraMap B' K c) :
    ∃ c r : B, r ∉ Q'.under B ∧ algebraMap B K r * w = algebraMap B K c := by
  obtain ⟨⟨r0, m1⟩, h1⟩ := IsLocalization.surj M r
  obtain ⟨⟨c0, m2⟩, h2⟩ := IsLocalization.surj M c
  have hu : ∀ m : M, algebraMap B B' m ∉ Q' := fun m hm =>
    hQ.ne_top (Q'.eq_top_of_isUnit_mem hm (IsLocalization.map_units B' m))
  refine ⟨c0 * m1, r0 * m2, fun hm => ?_, ?_⟩
  · rw [Ideal.under_def, Ideal.mem_comap, map_mul, ← h1] at hm
    exact (hQ.mem_or_mem hm).elim (fun h' => (hQ.mem_or_mem h').elim hr (hu m1)) (hu m2)
  · have e1 := congrArg (algebraMap B' K) h1
    have e2 := congrArg (algebraMap B' K) h2
    simp only [map_mul, ← IsScalarTower.algebraMap_apply] at e1 e2 ⊢
    linear_combination (algebraMap B K m1 * algebraMap B K m2) * h - (algebraMap B K m2 * w) * e1
      + algebraMap B K m1 * e2
end GlobalTheory.CodimDual
