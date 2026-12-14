-- Prove2me | solution 1 for GlobalTheory.T.rowTypeCharacter_blockSumOne_eq
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:29:12.670956+00:00
-- url     : https://prove2.me/submissions/254c5d2c-93ba-41fb-979a-f57247f2047f

import Mathlib
import Definitions.hex_a3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTypeCharacterBlockSumOneEq
import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_29.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTypeCharacterBlockSumOneEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
set_option maxHeartbeats 1000000

theorem solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {N n : ℕ} (hN : N = n + 1) (r : ℕ), r ≤ n → ∀ j : Sp E n ≃ₗ[E] Sp E n, LocE.lamQB ξ r N (sumE hN j 1).toLinearMap = LocE.lamQB ξ r n j.toLinearMap := by
  intro E K _ _ _ _ P ξ N n hN r hr j
  have hent : ∀ a b : ℕ, b < N →
      Formalism.L2.Col.Loc.atN ((GlobalTheory.TopStep.sumE hN j 1).toLinearMap (Formalism.L2.Col.Loc.eN E N a)) b =
        if b < n then Formalism.L2.Col.Loc.atN (j.toLinearMap (Formalism.L2.Col.Loc.eN E n a)) b
        else (if b = a then 1 else 0) := by
    intro a b hb
    unfold Formalism.L2.Col.Loc.atN
    rw [dif_pos hb]
    by_cases hbn : b < n
    · rw [if_pos hbn, dif_pos hbn]
      have h1 : (⟨b, hb⟩ : Fin N) = Formalism.L2.Col.Br.iC hN ⟨b, hbn⟩ := rfl
      rw [h1, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        ← GlobalTheory.TopStep.prH_apply hN ((GlobalTheory.TopStep.sumE hN j 1) (Formalism.L2.Col.Loc.eN E N a)) ⟨b, hbn⟩,
        GlobalTheory.TopStep.prH_sumE]
      have h2 : GlobalTheory.TopStep.prH E hN (Formalism.L2.Col.Loc.eN E N a) = Formalism.L2.Col.Loc.eN E n a := by
        funext i
        rw [GlobalTheory.TopStep.prH_apply]
        rfl
      rw [h2]
    · rw [if_neg hbn]
      have hbn' : b = n := by omega
      have h1 : (⟨b, hb⟩ : Fin N) = Formalism.L2.Col.Br.iL hN := Fin.ext hbn'
      rw [h1, LinearEquiv.coe_toLinearMap, GlobalTheory.TopStep.sumE_last, Units.val_one, one_mul]
      show (if n = a then (1 : E) else 0) = if b = a then 1 else 0
      rw [hbn']
  have key : ∀ (m : ℕ) (g : ℕ → ℕ → E), (∀ t, t < m → g m t = 0) → g m m = 1 →
      Matrix.det (Matrix.of fun s t : Fin (m + 1) => g s.1 t.1) =
        Matrix.det (Matrix.of fun s t : Fin m => g s.1 t.1) := by
    intro m g h0 h1
    rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
    · simp only [Matrix.of_apply, Fin.val_last, h1, Fin.succAbove_last, mul_one]
      rw [show ((m : ℕ) + m) = 2 * m by ring, pow_mul, neg_one_sq, one_pow, one_mul]
      rfl
    · intro i _
      simp only [Matrix.of_apply, Fin.val_last, Fin.val_castSucc, h0 i.1 i.2, mul_zero, zero_mul]
  have hm : N - r = (n - r) + 1 := by omega
  unfold Formalism.L2.Col.LocE.lamQB
  congr 2
  rw [← Matrix.det_reindex_self (finCongr hm)]
  have e1 : Matrix.reindex (finCongr hm) (finCongr hm)
      (Matrix.of fun s t : Fin (N - r) => Formalism.L2.Col.Loc.atN
        ((GlobalTheory.TopStep.sumE hN j 1).toLinearMap (Formalism.L2.Col.Loc.eN E N (r + t.1))) (r + s.1)) =
      Matrix.of fun s t : Fin ((n - r) + 1) => (fun a b : ℕ => Formalism.L2.Col.Loc.atN
        ((GlobalTheory.TopStep.sumE hN j 1).toLinearMap (Formalism.L2.Col.Loc.eN E N (r + b))) (r + a)) s.1 t.1 := by
    ext s t
    rfl
  rw [e1]
  refine (key (n - r) (fun a b : ℕ => Formalism.L2.Col.Loc.atN
        ((GlobalTheory.TopStep.sumE hN j 1).toLinearMap (Formalism.L2.Col.Loc.eN E N (r + b))) (r + a)) ?_ ?_).trans ?_
  · intro t ht
    beta_reduce
    rw [hent _ _ (by omega), if_neg (by omega), if_neg (by omega)]
  · beta_reduce
    rw [hent _ _ (by omega), if_neg (by omega), if_pos rfl]
  · congr 1
    ext s t
    simp only [Matrix.of_apply]
    rw [hent _ _ (by omega), if_pos (by omega)]
