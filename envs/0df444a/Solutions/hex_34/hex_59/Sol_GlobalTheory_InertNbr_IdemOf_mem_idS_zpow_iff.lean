-- Prove2me | solution 1 for GlobalTheory.InertNbr.IdemOf.mem_idS_zpow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:41.354035+00:00
-- url     : https://prove2.me/submissions/21f7e45b-77c3-401f-b89f-bb825eb93c9c

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e2.hex_0d.Thm_GlobalTheory_InertNbr_IdemOf_mem_idS_pow_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F}
namespace GlobalTheory.InertNbr
namespace IdemOf
theorem _root_.solution (h : IdemOf F Q ε) {ϖ : 𝓞 E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) (d : ℤ)
    (a : Formalism.L2.Herm.intAf F E) :
    a ∈ idS F (Q.asIdeal ^ d.toNat) ↔ (ε * iA F E (((ϖ : E) ^ d)⁻¹) + (1 - ε)) * a ∈ Formalism.L2.Herm.intAf F E := by
  rw [add_mul, add_mem_cancel_right (mul_mem h.one_sub_mem a.2)]
  obtain ⟨m, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [Int.toNat_natCast, zpow_natCast]
    exact h.mem_idS_pow_iff h1 h2 m a
  · rw [Int.toNat_neg_natCast, _root_.zpow_neg, inv_inv, zpow_natCast]
    refine iff_of_true ?_ (mul_mem (mul_mem h.mem ?_) a.2)
    · unfold idS
      rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]; trivial
    · rw [map_pow]; exact pow_mem (iA_mem ϖ) m
end IdemOf
end GlobalTheory.InertNbr
