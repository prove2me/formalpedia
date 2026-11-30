-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.weierstrass_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:35:05.710921+00:00
-- url     : https://prove2.me/submissions/f5958964-01e7-4292-b8ee-d42dde936524

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_NL_WDiv_Q_test
import Theorems.hex_39.hex_89.Thm_GlobalTheory_NL_WDiv_X_test
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_NL_WDiv_lev_dense
import Theorems.hex_40.hex_c3.Thm_GlobalTheory_NL_WDiv_lev_dense_van
import Theorems.hex_ab.hex_25.Thm_GlobalTheory_NL_WDiv_root_integral
import Theorems.hex_af.hex_00.Thm_GlobalTheory_NL_WDiv_exists_prim
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
namespace GlobalTheory.NL.WDiv
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; (∀ (k : ℕ) (a : AA K LL), (∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → a ∈ van W i ζ k) → W.Q ^ k ∣ a) ∧ (∀ (k : ℕ) (a : AA K LL), (∀ (i : Let K) (ζ : ↥LL.1), ζ ^ (l ^ (s - 1)) = 1 → a ∈ van W i ζ k) → W.X ^ k ∣ a) ∧ (∀ (i : Let K) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → ∀ (f : PowerSeries ↥LL.1) (m : ℕ), ∃ (a : AA K LL) (c : ↥LL.1), c ≠ 0 ∧ PowerSeries.X ^ m ∣ c • W.lev i ζ a - f) ∧ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∀ (f : PowerSeries ↥LL.1) (m : ℕ), ∃ (a : AA K LL) (c : ↥LL.1), c ≠ 0 ∧ PowerSeries.X ^ m ∣ c • W.lev i ζ a - f ∧ ∀ (i' : Let K) (ζ' : ↥LL.1), IsPrimitiveRoot ζ' (l ^ s) → (i', ζ') ≠ (i, ζ) → a ∈ van W i' ζ' m := by
  intro D HW l _ K s LL h W
  obtain ⟨_, hc, -, hl, -, -, hf⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hp : l.Prime := Fact.out
  have e : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have es : W.s = s := (HW l).W_s K s LL h
  obtain ⟨μ₀, h₀⟩ := exists_prim h
  refine ⟨fun k a ha => Q_test W (by rwa [e]) (μ₀ := μ₀) (by rwa [e, es]) k a (by rwa [e, es]),
    fun k a ha => X_test W (by rwa [e]) (μ₀ := μ₀) (by rwa [e, es]) k a (by rwa [e, es]), ?_, ?_⟩
  · rintro i ζ ⟨j, hj⟩ f m
    obtain ⟨μ, rfl⟩ := root_integral LL (pow_pos hp.pos j) hj.pow_eq_one
    exact lev_dense W i μ (j := j) (by rwa [e]) f m
  · intro i ζ hζ f m
    have := lev_dense_van W (j := s) (by
      rw [e]; exact fun ζ hζ => root_integral LL (pow_pos hp.pos s) hζ.pow_eq_one) i ζ (by rwa [e]) f m
    rwa [e] at this
end GlobalTheory.NL.WDiv
