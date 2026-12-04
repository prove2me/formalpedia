-- Prove2me | solution 1 for GlobalTheory.Per.untilt_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:42.371694+00:00
-- url     : https://prove2.me/submissions/85b96641-4c48-4c47-b9fd-dd3f501b3190

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory GlobalTheory.Per
namespace GlobalTheory.Per
theorem _root_.solution {O : Type} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (σ : O →+* O) (τ : PreTilt O p →+* PreTilt O p)
    (h : ∀ (x : PreTilt O p) (n : ℕ) (y : O),
      PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) y →
        PreTilt.coeff n (τ x) = Ideal.Quotient.mk (Ideal.span {(p : O)}) (σ y))
    (x : PreTilt O p) : (τ x).untilt = σ x.untilt := by
  refine Perfection.teichmuller_spec (I := Ideal.span {(p : O)}) fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : O)}) (PreTilt.coeff n x)
  refine ⟨σ y, (h x n y hy.symm).symm, ?_⟩
  have h1 := (Perfection.teichmuller_sModEq (I := Ideal.span {(p : O)}) (x := x) hy).symm
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1 ⊢
  have h2 := map_dvd σ h1
  rw [map_pow, map_natCast, map_sub, map_pow] at h2
  exact h2
end GlobalTheory.Per
