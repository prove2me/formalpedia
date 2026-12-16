-- Prove2me | solution 1 for GlobalTheory.UPel.HT.ES.KerUPart.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:33.107588+00:00
-- url     : https://prove2.me/submissions/02f45304-f297-4a27-897b-33c747303d98

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
import Definitions.hex_eb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
import Definitions.hex_9d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactor
import Definitions.hex_d7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroOfIsUnit
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e5.hex_5f.Thm_GlobalTheory_KS_Sym_tr_eq
import Theorems.hex_dd.hex_4f.Thm_GlobalTheory_UPel_HT_ES_p_mem_uIdeal
import Theorems.hex_1c.hex_49.Thm_GlobalTheory_UPel_HT_ES_sub_mem_uIdeal
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerUPart
namespace GlobalTheory.UPel.HT.ES.KerUPart
theorem _root_.solution {p : ℕ} [Fact p.Prime] (D : Datum p) (r : ℤ) (w : Ideal (𝓞 D.F)) (hw : w ≠ ⊤)
    (hu : uIdeal D r ≤ w) :
    ∃ J : Ideal (𝓞 D.F), IsCoprime (uIdeal D r) J ∧ uIdeal D r * J ≤ Ideal.span {(p : 𝓞 D.F)} := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have htr := D.tr_eq
  have hnm := D.nm_eq
  have hM : (D.ω - r) * (D.bar D.ω - r) = ((r ^ 2 - D.tr * r + D.nm : ℤ) : 𝓞 D.F) := by
    push_cast
    linear_combination hnm - r * htr
  have hdvd : (p : ℤ) ∣ r ^ 2 - D.tr * r + D.nm := by
    by_contra hn
    obtain ⟨x, y, hxy⟩ := hp.coprime_iff_not_dvd.2 hn
    have h := congrArg (Int.cast : ℤ → 𝓞 D.F) hxy
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, ← hM, Int.cast_one, Int.cast_natCast] at h
    refine hw ((Ideal.eq_top_iff_one w).2 (h ▸ w.add_mem (w.mul_mem_left _ (hu (p_mem_uIdeal D r)))
      (w.mul_mem_left _ (w.mul_mem_right _ (hu (sub_mem_uIdeal D r))))))
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Int.cast_mul, Int.cast_natCast] at hM
  refine ⟨Ideal.span {(p : 𝓞 D.F), D.bar D.ω - r}, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hp.coprime_iff_not_dvd.2 D.disc_p
    have h := congrArg (Int.cast : ℤ → 𝓞 D.F) hxy
    push_cast at h
    refine Ideal.isCoprime_iff_exists.2 ⟨x * p + y * (D.ω - D.bar D.ω) * (D.ω - r),
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (p_mem_uIdeal D r)) (Ideal.mul_mem_left _ _ (sub_mem_uIdeal D r)),
      -(y * (D.ω - D.bar D.ω)) * (D.bar D.ω - r),
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), ?_⟩
    linear_combination h + y * (D.ω + D.bar D.ω + D.tr) * htr - 4 * y * hnm
  · rw [uIdeal, Ideal.span_pair_mul_span_pair, Ideal.span_le]
    rintro z (rfl | rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.2 (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.2 (hM ▸ dvd_mul_right _ _)
end GlobalTheory.UPel.HT.ES.KerUPart
