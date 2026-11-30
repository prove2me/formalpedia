-- Prove2me | solution 1 for GlobalTheory.AlmostEt.derOn_mem_span_of_trData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:20.410094+00:00
-- url     : https://prove2.me/submissions/f50b4d26-dec0-4474-9c9b-df968e7b6138

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_87.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSqStatement
import Definitions.hex_20.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostDualTraceDerivationMemSpanValues
import Theorems.hex_75.hex_63.Thm_GlobalTheory_T_derivationOn_vanishing_on_subalgebra_killed_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open GlobalTheory GlobalTheory.AlmostEt
namespace GlobalTheory.AlmostEt
theorem _root_.solution : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module S M] (B C : Subalgebra A S) (tr : S → S) (n : ℕ) (a b : Fin n → S) (e : S),
    IsTrData B C tr a b e → ∀ D : S → M, IsDerOn C D → ∀ x ∈ C,
      (e * e) • D x ∈ Submodule.span S (D '' (B : Set S)) := by
  intro A S M _ _ _ _ _ B C tr n a b e ht D hD x hx
  set N : Submodule S M := Submodule.span S (D '' (B : Set S))
  have hD' : IsDerOn C (fun s => N.mkQ (D s)) :=
    { add := fun u hu v hv => by simp only [hD.add u hu v hv, map_add]
      mul := fun u hu v hv => by simp only [hD.mul u hu v hv, map_add, map_smul]
      alg := fun r => by simp only [hD.alg r, map_zero] }
  have hB : ∀ β ∈ B, N.mkQ (D β) = 0 := fun β hβ => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨β, hβ, rfl⟩
  have h := GlobalTheory.T.derivationOn_vanishing_on_subalgebra_killed_sq A S (M ⧸ N) B C tr n a b e ht (fun s => N.mkQ (D s)) hD' hB x hx
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact h
end GlobalTheory.AlmostEt
