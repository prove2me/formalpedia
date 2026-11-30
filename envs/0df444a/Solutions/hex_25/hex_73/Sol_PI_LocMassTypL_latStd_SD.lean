-- Prove2me | solution 1 for PI.LocMassTypL.latStd_SD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:27.659132+00:00
-- url     : https://prove2.me/submissions/5c016ac3-e464-4bb6-8bed-a4abade189c9

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Theorems.hex_74.hex_dc.Thm_PI_LocMassTypL_fst_coordinate_mk
import Theorems.hex_23.hex_84.Thm_PI_LocMassTypL_snd_coordinate_mk
import Theorems.hex_92.hex_00.Thm_PI_LocMassTypL_hermitian_snd_projection
import Theorems.hex_bb.hex_d5.Thm_PI_LocMassTypL_hermitian_fst_projection
import Theorems.hex_e1.hex_de.Thm_PI_LocMassTypL_mem_lat_iff
import Theorems.hex_ce.hex_96.Thm_PI_LocMassTypL_mem_second_projection_iff
import Theorems.hex_06.hex_8c.Thm_PI_LocMassTypL_span_first_projection
import Theorems.hex_78.hex_1e.Thm_PI_LocMassTypL_isUnit_Mj
import Theorems.hex_9e.hex_e9.Thm_PI_LocMassTypL_dot_int_iff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ea.hex_f5.Thm_PI_LocMassTypL_lat_basis
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_7f.hex_49.Thm_PI_LocMassTypW_SD_extV
import Theorems.hex_e8.hex_11.Thm_PI_LocMassTypW_SD_fst_proj_split_matrix_mulVec
import Theorems.hex_3a.hex_2d.Thm_PI_LocMassTypW_SD_fst_proj_standard_hermitian_form
import Theorems.hex_76.hex_bd.Thm_PI_LocMassTypW_SD_kS_mul
import Theorems.hex_fb.hex_9d.Thm_PI_LocMassTypW_SD_kS_one
import Theorems.hex_59.hex_a1.Thm_PI_LocMassTypW_SD_snd_proj_split_matrix_mulVec
import Theorems.hex_0c.hex_ba.Thm_PI_LocMassTypW_SD_snd_proj_standard_hermitian_form
import Theorems.hex_ec.hex_6a.Thm_PI_LocMassTypW_dot_mulVec_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}
include D
namespace PI.LocMassTypL
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} {Λ : Set (Fin n → E)} (hJ : IsHermND σ J)
    (hSD : IsSDLoc σ J v Λ) (hLat : LocMassOrdW.IsLatLoc v Λ) :
    ∃ Q : GL (Fin n) (Fv F v ⊗[F] E),
      (∀ y, y ∈ latLoc (E := E) v Λ ↔
        ∃ x : Fin n → Fv F v ⊗[F] E, (∀ i, x i ∈ OEv (E := E) v) ∧
          y = (Q : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ x) ∧
      ∀ x y : Fin n → Fv F v ⊗[F] E,
        hR (Fv F v) σ J ((Q : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ x)
          ((Q : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ y) = ∑ i, sigR (Fv F v) σ (x i) * y i := by
  classical
  obtain ⟨A, hAu, hA⟩ := lat_basis v ((latLoc (E := E) v Λ).map (pr1 D)) (hLat.1.map _)
    (span_first_projection D hLat.2)
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hAu
  have hMd := isUnit_Mj D hJ.2
  set N := Aᵀ * Mj D J with hNdef
  have hNd : IsUnit N.det := by
    rw [hNdef, Matrix.det_mul, Matrix.det_transpose]; exact hAd.mul hMd
  set B := N⁻¹ with hBdef
  have hL2 : ∀ b, b ∈ (latLoc (E := E) v Λ).map (pr2 D) ↔
      ∃ d : Fin n → Fv F v, (∀ i, d i ∈ v.adicCompletionIntegers F) ∧ b = B *ᵥ d := by
    intro b
    rw [mem_second_projection_iff D hSD hJ.1]
    constructor
    · intro h
      refine ⟨N *ᵥ b, (dot_int_iff (N *ᵥ b)).1 fun c hc => ?_, ?_⟩
      · have := h (A *ᵥ c) ((hA _).2 ⟨c, hc, rfl⟩)
        rwa [show A *ᵥ c ⬝ᵥ (Mj D J *ᵥ b) = c ⬝ᵥ (N *ᵥ b) by
          rw [dot_mulVec_mulVec, hNdef]] at this
      · rw [hBdef, mulVec_mulVec, nonsing_inv_mul _ hNd, one_mulVec]
    · rintro ⟨d, hd, rfl⟩ a ha
      obtain ⟨c, hc, rfl⟩ := (hA a).1 ha
      rw [show A *ᵥ c ⬝ᵥ (Mj D J *ᵥ (B *ᵥ d)) = c ⬝ᵥ d by
        rw [mulVec_mulVec, dot_mulVec_mulVec, ← Matrix.mul_assoc, ← hNdef, hBdef,
          mul_nonsing_inv _ hNd, one_mulVec]]
      exact (dot_int_iff d).2 hd c hc
  let Q : GL (Fin n) (Fv F v ⊗[F] E) :=
    ⟨D.kS A B, D.kS A⁻¹ N, by rw [D.kS_mul, mul_nonsing_inv _ hAd, hBdef, nonsing_inv_mul _ hNd, D.kS_one],
      by rw [D.kS_mul, nonsing_inv_mul _ hAd, hBdef, mul_nonsing_inv _ hNd, D.kS_one]⟩
  have hQ1 : ∀ x, c1 D ((Q : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ x) = A *ᵥ c1 D x := fun x => by
    funext i; exact D.fst_proj_split_matrix_mulVec A B x i
  have hQ2 : ∀ x, c2 D ((Q : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ x) = B *ᵥ c2 D x := fun x => by
    funext i; exact D.snd_proj_split_matrix_mulVec A B x i
  refine ⟨Q, fun y => ?_, fun x y => ?_⟩
  · rw [mem_lat_iff D hSD, hA, hL2]
    constructor
    · rintro ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩
      refine ⟨mkV D c d, fun i => (D.hO _).2 ⟨?_, ?_⟩, ?_⟩
      · rw [show D.π₁ (mkV D c d i) = c i from congrFun (fst_coordinate_mk D c d) i]; exact hc i
      · rw [show D.π₂ (mkV D c d i) = d i from congrFun (snd_coordinate_mk D c d) i]; exact hd i
      · apply D.extV
        · intro i
          have := congrFun (hQ1 (mkV D c d)) i
          rw [fst_coordinate_mk] at this
          exact (congrFun h1 i).trans this.symm
        · intro i
          have := congrFun (hQ2 (mkV D c d)) i
          rw [snd_coordinate_mk] at this
          exact (congrFun h2 i).trans this.symm
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨c1 D x, fun i => ((D.hO _).1 (hx i)).1, hQ1 x⟩,
        ⟨c2 D x, fun i => ((D.hO _).1 (hx i)).2, hQ2 x⟩⟩
  · show _ = stdH σ x y
    apply D.ext
    · rw [hermitian_fst_projection D hJ.1, SD.fst_proj_standard_hermitian_form, hQ1, hQ2, mulVec_mulVec, dot_mulVec_mulVec, ← Matrix.mul_assoc,
        ← hNdef, hBdef, mul_nonsing_inv _ hNd, one_mulVec, dotProduct_comm]
      rfl
    · rw [hermitian_snd_projection, SD.snd_proj_standard_hermitian_form, hQ1, hQ2, mulVec_mulVec, dot_mulVec_mulVec, ← Matrix.mul_assoc,
        ← hNdef, hBdef, mul_nonsing_inv _ hNd, one_mulVec]
      rfl
end PI.LocMassTypL
