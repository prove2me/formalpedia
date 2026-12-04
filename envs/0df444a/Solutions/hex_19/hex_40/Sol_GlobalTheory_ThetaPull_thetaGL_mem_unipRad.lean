-- Prove2me | solution 1 for GlobalTheory.ThetaPull.thetaGL_mem_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:14.932842+00:00
-- url     : https://prove2.me/submissions/39a7c65e-13de-4a9a-a2dd-eed5f18bc7fd

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_c5.hex_fc.Thm_GlobalTheory_ThetaPull_blocks_rev
import Theorems.hex_e4.hex_ae.Thm_GlobalTheory_ThetaPull_blocks_sign
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
variable {R : Type} [CommRing R] {d N : ℕ}
namespace GlobalTheory.ThetaPull
theorem _root_.solution (h : ∑ _ : Fin d, a = N) (c : R →+* R) {u : GL (Fin N) R}
    (hu : u ∈ unipRad R (stdBlocks (fun _ : Fin d => a) h)) :
    thetaGL N c u ∈ unipRad R (stdBlocks (fun _ : Fin d => a) h) := by
  obtain ⟨h1, h2⟩ := mem_unipRad.1 (inv_mem hu)
  refine mem_unipRad.2 ⟨mem_parab_iff.2 fun b b' i j e => ?_, fun b i j => ?_⟩
  · rw [thetaGL_apply, blocks_rev, blocks_rev, mem_parab_iff.1 h1 _ _ _ _ (Fin.rev_lt_rev.2 e), map_zero, mul_zero]
  · rw [thetaGL_apply, blocks_rev, blocks_rev, h2, blocks_sign]
    by_cases e : i = j
    · subst e
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one, mul_one, Even.neg_one_pow ⟨_, rfl⟩]
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun e' => e (Fin.rev_injective e').symm), map_zero, mul_zero]
end GlobalTheory.ThetaPull
