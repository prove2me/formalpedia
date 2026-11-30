-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.OLC.isAdicComplete_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:22:36.726345+00:00
-- url     : https://prove2.me/submissions/6e3e61d6-5f49-4ab5-bdf5-c3f6fc30371e

import Mathlib
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_2b.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LMemMaxOL
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_98.hex_8f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_mono
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_90.hex_fb.Thm_Formalism_MainNotions_WachCoordinates_JumpsAtE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
theorem _root_.solution {R : Type} [CommRing R] (I J : Ideal R) (a : ℕ) (ha : 1 ≤ a)
    (h1 : I ^ a ≤ J) (h2 : J ≤ I) [hJ : IsAdicComplete J R] : IsAdicComplete I R := by
  have hpow : ∀ n, I ^ (a * n) ≤ J ^ n := fun n => by
    rw [pow_mul]; exact Ideal.pow_right_mono h1 n
  have hJI : ∀ n, J ^ n ≤ I ^ n := fun n => Ideal.pow_right_mono h2 n
  have hsm : ∀ (K L : Ideal R), K ≤ L → K • (⊤ : Submodule R R) ≤ L • ⊤ := fun K L h =>
    Submodule.smul_mono_left h
  have hH : IsHausdorff I R := ⟨fun x hx => by
    apply IsHausdorff.haus hJ.toIsHausdorff x
    intro n
    exact (hx (a * n)).mono (hsm _ _ (hpow n))⟩
  have hP : IsPrecomplete I R := ⟨fun f hf => by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec hJ.toIsPrecomplete (f := fun k => f (a * k)) (fun {m n} hmn =>
      (hf (Nat.mul_le_mul_left a hmn)).mono (hsm _ _ (hpow m)))
    refine ⟨L, fun n => ?_⟩
    have h3 : f n ≡ f (a * n) [SMOD I ^ n • (⊤ : Submodule R R)] := hf (by nlinarith)
    exact h3.trans ((hL n).mono (hsm _ _ (hJI n)))⟩
  exact ⟨⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
