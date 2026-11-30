-- Prove2me | solution 1 for GlobalTheory.prod_norm_gramR_le_prod_gram_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:04:24.675362+00:00
-- url     : https://prove2.me/submissions/0f32d3ff-411e-4a15-9539-a1c98a90ff4e

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
import Theorems.hex_9d.hex_1f.Thm_GlobalTheory_GramPlacesCS_gram_det_re_nonneg
import Theorems.hex_f8.hex_0b.Thm_GlobalTheory_GramPlacesCS_place_sq_le
import Theorems.hex_db.hex_49.Thm_Formalism_DivisionValues_Rb_plc_plc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory
open GramPlacesCS
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (K0 : Subfield K), IsCMSub K0 →
    ∀ (n j : ℕ) (G : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ),
    IsRatHerm K0 G X → ∀ e : Fin j → Fin n → K,
      ∏ v : InfinitePlace K, ‖v.embedding (gramR G e)‖ ≤
        ∏ v : InfinitePlace K, (gram X v e).det.re := by
  intro K _ _ _ K0 hK0 n j G X hX e
  have hperm : ∏ v : InfinitePlace K, (gram X (Rb.plc v) e).det.re =
      ∏ v : InfinitePlace K, (gram X v e).det.re :=
    Equiv.prod_comp (Function.Involutive.toPerm _ Rb.plc_plc) (fun v => (gram X v e).det.re)
  have hsq : (∏ v : InfinitePlace K, ‖v.embedding (gramR G e)‖) ^ 2 ≤
      (∏ v : InfinitePlace K, (gram X v e).det.re) ^ 2 := by
    calc (∏ v : InfinitePlace K, ‖v.embedding (gramR G e)‖) ^ 2
        = ∏ v : InfinitePlace K, ‖v.embedding (gramR G e)‖ ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ v : InfinitePlace K, ((gram X (Rb.plc v) e).det.re * (gram X v e).det.re) :=
        Finset.prod_le_prod (fun v _ => by positivity) (fun v _ => place_sq_le K0 hK0 G X hX e v)
      _ = (∏ v : InfinitePlace K, (gram X v e).det.re) ^ 2 := by
        rw [Finset.prod_mul_distrib, hperm, sq]
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun v _ => norm_nonneg _)
    (Finset.prod_nonneg fun v _ => gram_det_re_nonneg K0 G X hX e v) two_ne_zero).mp hsq
end GlobalTheory
