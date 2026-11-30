-- Prove2me | solution 1 for GlobalTheory.Glue.exists_isReb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:34.259331+00:00
-- url     : https://prove2.me/submissions/0e7c05c6-86d7-4cb4-a6ae-13ce86a83164

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_8c.hex_70.Thm_GlobalTheory_K5_QRoot_vL_coeff
import Theorems.hex_80.hex_fe.Thm_GlobalTheory_K5_QRoot_vL_coeff_of_not_dvd
import Theorems.hex_93.hex_98.Thm_GlobalTheory_K5_QRoot_fY_monic
import Theorems.hex_66.hex_39.Thm_GlobalTheory_K5_QRoot_phiInv_bij
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Glue
open GlobalTheory.K5 GlobalTheory.K5.QRoot
namespace GlobalTheory.Glue
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : GlobalTheory.K5.Tower p Ω) (n : ℕ), ∃ ψ : O0 p →+* Ω, IsReb T n ψ := by
  intro p _ Ω _ _ hC T n
  let e : AdjoinRoot (fY p n) ≃+* O0 p := RingEquiv.ofBijective (phiInv p n) (phiInv_bij p n)
  let ι : AdjoinRoot (fY p n) →+* Ω :=
    AdjoinRoot.lift (algebraMap (O0 p) Ω) (T.qq n) (by simp [fY, GlobalTheory.K5.Basic.qq_pow])
  haveI : IsDomain (AdjoinRoot (fY p n)) := Function.Injective.isDomain (phiInv p n) (phiInv_bij p n).1
  haveI : Module.Finite (O0 p) (AdjoinRoot (fY p n)) := (AdjoinRoot.powerBasis' (fY_monic p n)).finite
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hI := Ideal.comap_ne_bot_of_integral_mem (R := O0 p) hne (show x ∈ RingHom.ker ι from hx)
      (Algebra.IsIntegral.isIntegral x)
    apply hI
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker] at ha
    rw [Ideal.mem_bot]
    apply hC.inj
    rw [map_zero, ← ha]
    exact (AdjoinRoot.lift_of _).symm
  refine ⟨ι.comp e.symm.toRingHom, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hιinj.comp e.symm.injective
  · show ι (e.symm (qO p)) = T.qq n
    have : e.symm (qO p) = AdjoinRoot.root (fY p n) := by
      rw [RingEquiv.symm_apply_eq]
      show qO p = phiInv p n (AdjoinRoot.root _)
      rw [phiInv, AdjoinRoot.lift_root]
    rw [this]; exact AdjoinRoot.lift_root _
  · intro a b hb hb0
    have hbv : b = vL p n a := by
      ext r
      by_cases hr : (p : ℤ) ^ n ∣ r
      · obtain ⟨i, rfl⟩ := hr; rw [hb i, vL_coeff]
      · rw [hb0 r hr, vL_coeff_of_not_dvd p n a r hr]
    show ι (e.symm _) = _
    have : e.symm (algebraMap (Lau p) (O0 p) b) = AdjoinRoot.of _ (algebraMap (Lau p) (O0 p) a) := by
      rw [RingEquiv.symm_apply_eq, hbv, ← vO_alg]
      show _ = phiInv p n (AdjoinRoot.of _ _)
      rw [phiInv, AdjoinRoot.lift_of]
    rw [this]; exact AdjoinRoot.lift_of _
  · ext y
    simp only [RingHom.mem_range, Subalgebra.mem_toSubring, Algebra.adjoin_singleton_eq_range_aeval,
      AlgHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (e.symm x)
      refine ⟨g, ?_⟩
      show _ = ι (e.symm x)
      rw [← hg, AdjoinRoot.lift_mk]; rfl
    · rintro ⟨g, rfl⟩
      refine ⟨e (AdjoinRoot.mk _ g), ?_⟩
      show ι (e.symm (e _)) = _
      rw [e.symm_apply_apply, AdjoinRoot.lift_mk]; rfl
end GlobalTheory.Glue
