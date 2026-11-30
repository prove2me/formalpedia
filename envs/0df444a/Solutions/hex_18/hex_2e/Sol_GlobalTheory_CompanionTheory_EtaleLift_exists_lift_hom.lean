-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtaleLift.exists_lift_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:46:53.204384+00:00
-- url     : https://prove2.me/submissions/7ba41239-2708-4a00-843a-cb96faf3ee6e

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Theorems.hex_ba.hex_93.Thm_GlobalTheory_CompanionTheory_EtaleLift_exists_etale_lift_of_surjective
import Theorems.hex_57.hex_07.Thm_GlobalTheory_CompanionTheory_EtaleLift_tensor_existsUnique_lift
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct
namespace GlobalTheory.CompanionTheory.EtaleLift
theorem _root_.solution {P Q Qb R : Type} [CommRing P] [CommRing Q] [CommRing Qb] [CommRing R]
    (ρ : P →+* R) (μ : P →+* Qb) (π : Q →+* Qb) (hs : Function.Surjective π) (hρ : ρ.Etale) :
    ∃ (D : Type) (_ : CommRing D) (q : Q →+* D), q.Etale ∧ ∀ L : Ideal D, L = (RingHom.ker π).map q →
      ∃ (jb : Qb →+* D ⧸ L) (j : R →+* D ⧸ L), (∀ x, jb (π x) = Ideal.Quotient.mk L (q x)) ∧
        j.comp ρ = jb.comp μ ∧
        ∀ (B : Type) [CommRing B] (u : Qb →+* B) (g : R →+* B), g.comp ρ = u.comp μ →
          ∃! w : (D ⧸ L) →+* B, w.comp jb = u ∧ w.comp j = g := by
  letI := ρ.toAlgebra
  letI := μ.toAlgebra
  letI := π.toAlgebra
  haveI : Algebra.Etale P R := hρ
  obtain ⟨D, _, _, hD, ⟨e⟩⟩ := exists_etale_lift_of_surjective (Q := Q) (Qb := Qb) hs (Qb ⊗[P] R)
  refine ⟨D, inferInstance, algebraMap Q D, RingHom.etale_algebraMap.mpr hD, ?_⟩
  rintro L rfl
  set L : Ideal D := (RingHom.ker π).map (algebraMap Q D) with hL
  let c : Q →+* D ⧸ L := (Ideal.Quotient.mk L).comp (algebraMap Q D)
  have hc : RingHom.ker π ≤ RingHom.ker c := by
    intro x hx
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let jb0 : Qb →+* D ⧸ L := π.liftOfSurjective hs ⟨c, hc⟩
  have hjb0 : ∀ x, jb0 (π x) = c x := fun x =>
    RingHom.liftOfRightInverse_comp_apply π _ _ ⟨c, hc⟩ x
  let jba : Qb →ₐ[Q] D ⧸ L := { jb0 with commutes' := hjb0 }
  let F1 : Qb ⊗[Q] D →ₐ[Q] D ⧸ L := Algebra.TensorProduct.productMap jba (Ideal.Quotient.mkₐ Q L)
  have hF1 : ∀ b d, F1 (b ⊗ₜ[Q] d) = jb0 b * Ideal.Quotient.mk L d := fun b d => by
    simp [F1, jba]
  have hone : ∀ x : Q, (1 : Qb) ⊗ₜ[Q] (algebraMap Q D x) = (π x) ⊗ₜ[Q] (1 : D) := fun x => by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one]
    rfl
  let ir : D →+* Qb ⊗[Q] D := (Algebra.TensorProduct.includeRight : D →ₐ[Q] Qb ⊗[Q] D).toRingHom
  have hkill : ∀ a ∈ L, ir a = 0 := by
    have : L ≤ RingHom.ker ir := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change (1 : Qb) ⊗ₜ[Q] (algebraMap Q D x) = 0
      rw [hone, RingHom.mem_ker.mp hx, TensorProduct.zero_tmul]
    exact fun a ha => this ha
  let F2 : D ⧸ L →+* Qb ⊗[Q] D := Ideal.Quotient.lift L ir hkill
  have hF2 : ∀ d, F2 (Ideal.Quotient.mk L d) = (1 : Qb) ⊗ₜ[Q] d := fun d => rfl
  let F : Qb ⊗[Q] D ≃+* D ⧸ L := RingEquiv.ofRingHom F1.toRingHom F2
    (by
      apply Ideal.Quotient.ringHom_ext
      ext d
      change F1 (F2 (Ideal.Quotient.mk L d)) = _
      rw [hF2, hF1, map_one, one_mul]
      rfl)
    (by
      refine RingHom.ext fun x => ?_
      change F2 (F1 x) = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b d =>
        obtain ⟨x, rfl⟩ := hs b
        rw [hF1, hjb0, map_mul]
        change F2 (Ideal.Quotient.mk L (algebraMap Q D x)) * F2 (Ideal.Quotient.mk L d) = _
        rw [hF2, hF2, hone]
        simp)
  have hFl : ∀ b d, F (b ⊗ₜ[Q] d) = jb0 b * Ideal.Quotient.mk L d := hF1
  let ψ : Qb ⊗[P] R ≃+* D ⧸ L := e.symm.toRingEquiv.trans F
  have hψ : ∀ b, ψ (b ⊗ₜ[P] (1 : R)) = jb0 b := fun b => by
    have h1 : e.symm (b ⊗ₜ[P] (1 : R)) = b ⊗ₜ[Q] (1 : D) :=
      e.symm.commutes b
    change F (e.symm (b ⊗ₜ[P] (1 : R))) = _
    rw [h1, hFl, map_one, mul_one]
  let il : Qb →+* Qb ⊗[P] R := (Algebra.TensorProduct.includeLeft : Qb →ₐ[P] Qb ⊗[P] R).toRingHom
  let ir' : R →+* Qb ⊗[P] R := (Algebra.TensorProduct.includeRight : R →ₐ[P] Qb ⊗[P] R).toRingHom
  refine ⟨jb0, (ψ : _ →+* _).comp ir', hjb0, ?_, ?_⟩
  · ext p
    change ψ ((1 : Qb) ⊗ₜ[P] (algebraMap P R p)) = jb0 (algebraMap P Qb p)
    rw [← hψ]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one]
  · intro B _ u g hg
    obtain ⟨w, ⟨h1, h2⟩, hw⟩ := tensor_existsUnique_lift (P := P) u g
      (fun p => DFunLike.congr_fun hg p)
    refine ⟨w.comp (ψ.symm : _ →+* _), ⟨?_, ?_⟩, ?_⟩
    · ext b
      change w (ψ.symm (jb0 b)) = u b
      rw [← hψ, RingEquiv.symm_apply_apply, h1]
    · ext r
      change w (ψ.symm (ψ ((1 : Qb) ⊗ₜ[P] r))) = g r
      rw [RingEquiv.symm_apply_apply, h2]
    · rintro w' ⟨h3, h4⟩
      have : w'.comp (ψ : _ →+* _) = w := by
        refine hw _ ⟨fun b => ?_, fun r => ?_⟩
        · change w' (ψ (b ⊗ₜ[P] 1)) = u b
          rw [hψ]
          exact DFunLike.congr_fun h3 b
        · exact DFunLike.congr_fun h4 r
      rw [← this]
      ext x
      simp
end GlobalTheory.CompanionTheory.EtaleLift
