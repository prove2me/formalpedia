-- Prove2me | solution 1 for GlobalTheory.SphEisModel.exists_crd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:33.96469+00:00
-- url     : https://prove2.me/submissions/c76788d2-06b1-4d80-b28c-406e6678be40

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Theorems.hex_54.hex_ac.Thm_GlobalTheory_SphEisModel_gram_of_unitary
import Theorems.hex_c4.hex_e4.Thm_GlobalTheory_SphEisModel_gram_unip_iff
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_SphEisModel_mul_inv_ad
import Theorems.hex_88.hex_71.Thm_GlobalTheory_SphEisModel_cT_inv_ad
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0e.hex_9e.Thm_Formalism_QuantumDeterminants_GBasic_sig_sig
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.SphEisModel
open GlobalTheory.SphEis
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) E} {C D : Matrix (Fin n) (Fin j) E}
  {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.SphEisModel
theorem _root_.solution (f : Fr σ J C D Z J₀) (b : Matrix (Fin j) (Fin m) (AF F ⊗[F] E))
    (c : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) :
    (∃ u, Crd σ J C D Z J₀ u b c) ↔ c + cT (sigR (AF F) σ) c + b * plus σ J₀ b = 0 := by
  rw [plus, ← gram_unip_iff (sig_sig f.cm) (gram_ad f) (cT_inv_ad f) (mul_inv_ad f)]
  constructor
  · rintro ⟨u, h⟩
    have := gram_of_unitary (gram_ad f) (M := (matHom _ σ J u).1) u.2
    rwa [h.onC, h.onZ, h.onD] at this
  · intro g
    obtain ⟨e1, e2, e3⟩ := carry_frame (C' := adMat F C) (D' := adMat F D - adMat F Z * plus σ J₀ b + adMat F C * c)
      (Z' := adMat F Z + adMat F C * b) (gram_ad f) (inv_mul_ad f)
    have hu := unitary (gram_ad f) g (sum_ad f) e1 e2 e3
    have hJ : IsUnit (JR (F := F) (AF F) J).det := by
      rw [JR, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (Ne.isUnit f.herm.2).map _
    rw [← hu, Matrix.det_mul] at hJ
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hJ)
    rw [← hU] at hu e1 e2 e3
    exact ⟨⟨U, hu⟩, e1, e2, e3⟩
end GlobalTheory.SphEisModel
