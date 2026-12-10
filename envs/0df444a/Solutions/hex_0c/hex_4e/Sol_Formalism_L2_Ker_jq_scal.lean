-- Prove2me | solution 1 for Formalism.L2.Ker.jq_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:22:27.198367+00:00
-- url     : https://prove2.me/submissions/14f8a145-67ee-495f-b74c-0104d7b8f9ac

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_56.hex_52.Thm_Formalism_L2_Ker_fE_val
import Theorems.hex_2b.hex_b0.Thm_Formalism_L2_Ker_det_LLzC
import Theorems.hex_59.hex_f7.Thm_Formalism_L2_Ker_xiZ_ne_zero
import Theorems.hex_6f.hex_e7.Thm_Formalism_L2_Ker_jq_LLzG
import Theorems.hex_d2.hex_df.Thm_Formalism_L2_Ker_redMQ_inv_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_Col_redP_det
import Theorems.hex_b5.hex_ad.Thm_Formalism_L2_Ker_eN_inB
import Theorems.hex_eb.hex_86.Thm_Formalism_L2_Ker_glint_int
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_44.hex_40.Thm_Formalism_L2_Ker_xiZ_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ kj n c : ℕ} (h : k₀ ≤ n) (hk : k₀ ≤ kj)
    (hkn : kj ≤ n) {r : ℕ} (e : kj + c = r) (hr : r ≤ n + c) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ LocE.JQ P q kj n c) :
    xiZ ξ (((redMQ P g.toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h)).submatrix (Fin.castLE hr) (Fin.castLE hr)).det =
      xiZ ξ (redMQ P g.toLinearMap).det * LocE.lamQB ξ kj n g.toLinearMap := by
  subst e
  have hgG : g ∈ GLint E (n + c) P := hg.1
  have hN : n + c = (kj + c) + (n - kj) := by omega
  have lA := jq_LLzG hq hq0 h hk hg
  have hdet := det_LLzC hN hr _ lA
  rw [Matrix.det_submatrix_equiv_self] at hdet
  have hu1 : IsUnit (redMQ P g.toLinearMap).det :=
    IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, redMQ_inv_mul hgG, Matrix.det_one])
  have hDD : LocE.lamQB ξ kj n g.toLinearMap =
      (xiZ ξ (((redMQ P g.toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h)).submatrix (brI hN) (brI hN)).det)⁻¹ := by
    have hm : (Matrix.of fun s t : Fin (n - kj) => Loc.atN (g.toLinearMap (Loc.eN E (n + c) (kj + t.1))) (kj + s.1)) =
        Matrix.of fun s t : Fin (n - kj) => g.toLinearMap (Pi.single (fE k₀ c n h (brI hN t)) 1) (fE k₀ c n h (brI hN s)) := by
      ext s t
      have ht : kj + t.1 < n + c := by have := t.2; omega
      have hs : kj + s.1 < n + c := by have := s.2; omega
      have et : fE k₀ c n h (brI hN t) = ⟨kj + t.1, ht⟩ := by
        apply Fin.ext
        rw [fE_val]
        show LocE.fIdx k₀ c n (kj + c + t.1) = kj + t.1
        unfold LocE.fIdx
        split_ifs <;> omega
      have es : fE k₀ c n h (brI hN s) = ⟨kj + s.1, hs⟩ := by
        apply Fin.ext
        rw [fE_val]
        show LocE.fIdx k₀ c n (kj + c + s.1) = kj + s.1
        unfold LocE.fIdx
        split_ifs <;> omega
      rw [Matrix.of_apply, Matrix.of_apply, et, es, eN_inB _ _ ht]
      unfold Loc.atN
      rw [dif_pos hs]
    unfold LocE.lamQB
    rw [hm, unitV_eq, redP_det (Matrix.of fun s t : Fin (n - kj) => g.toLinearMap (Pi.single (fE k₀ c n h (brI hN t)) 1) (fE k₀ c n h (brI hN s)))
      fun s t => glint_int P hgG _ _]
    exact congrArg (fun N => (xiZ ξ (Matrix.det N))⁻¹) (Matrix.ext fun _ _ => rfl)
  rw [hDD, hdet, xiZ_mul, mul_assoc, mul_inv_cancel₀, mul_one]
  rw [hdet] at hu1
  exact xiZ_ne_zero ξ (isUnit_of_mul_isUnit_right hu1)
end Formalism.L2.Ker
