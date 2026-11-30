-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:45.329489+00:00
-- url     : https://prove2.me/submissions/9a42eb2f-3b4d-4020-bf8c-abd2a4a88722

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_15.hex_cd.Thm_GlobalTheory_NormLevelCompare_ringHom_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) : ∃ c : K ≃ₐ[ℚ] K, c δ = -δ := by
  haveI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hK.2.2.2.1 }
  have hc : Nat.card (K ≃ₐ[ℚ] K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hK.2.2.2.1]
  haveI : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨c, hc⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have h1 : c δ ^ 2 = δ ^ 2 := by rw [← map_pow, hK.2.2.2.2]; simp
  refine ⟨c, (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left fun h => hc ?_⟩
  have := ringHom_ext hK (f := (c : K →+* K)) (g := RingHom.id K) h
  exact AlgEquiv.ext fun x => RingHom.congr_fun this x
end GlobalTheory.NormLevelCompare
