-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.pairAt_of_tsop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:13.087077+00:00
-- url     : https://prove2.me/submissions/8b9c492e-3465-4504-b76a-1336c8acea80

import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Theorems.hex_5c.hex_df.Thm_Formalism_MainNotions_TestSideCounting_ts_sub
import Theorems.hex_09.hex_ec.Thm_Formalism_MainNotions_TestSideCounting_ts_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
variable (p n' : ℕ) {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [Field Kf]
  [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) {m : ℕ} (r : ℕ)
variable (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ)
variable {p n' ι σ w r}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (c0 : ℕ) (bK : ℝ) (e : Edge W Qq (m + 1)) (he : IsEdge p n' r e)
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hsize : ((kap1 p lam + kap1 p (flW (m := m) d) : ℕ) : ℝ) ≤ bK)
    (hon : OntoAt p n' ι σ w r d rest lam e.dual)
    (h : TSOpAt p n' (W := W) ι σ w r TT d rest lam c0 Θ) : PairAt p n' ι σ w r TT d rest lam c0 bK e Θ := by
  obtain ⟨Ψ0, Ψf, h0, hf, hop⟩ := h
  refine ⟨kap1 p lam, kap1 p (flW (m := m) d), Ψ0, Ψf, hsize, ts_sub (hf.1 e.tgt he.2.1).1,
    fun e' he' _ => ts_sub (hf.2 e' he').1, ts_sup (hf.2 e he).2, ts_sup (h0.1 e.tgt he.2.1).2,
    fun e' he' _ => ts_sup (h0.2 e' he').2, ts_sub (h0.2 e he).1, hon, hop⟩
end Formalism.MainNotions.TestSideCounting
