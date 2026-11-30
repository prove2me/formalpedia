-- Prove2me | solution 1 for Formalism.L2.Col.pairV_nfAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:25:36.648541+00:00
-- url     : https://prove2.me/submissions/2cfd25bb-5e6e-4ff4-8404-16c25fd32352

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_9f.hex_9b.Thm_Formalism_L2_Col_map_pairP
import Theorems.hex_42.hex_16.Thm_Formalism_L2_Col_eq_of_frame
import Theorems.hex_a3.hex_a3.Thm_Formalism_L2_Col_det_inv_of_frame
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (o : Frames (gramC J (embAt s emb))) (ho : ∀ τ, (o.1 τ)ᴴ * gramC J (embAt s emb) τ * o.1 τ = 1)
    (F F' : VV K lam) (hF : ∀ m, s (star (F.1.coeff m)) = star (s (F.1.coeff m))) :
    s (pairV emb lam J F F') = ((∏ τ, ‖(o.1 τ).det‖ ^ (-(2 * shiftOf lam τ)) : ℝ) : ℂ) *
      nfAll lam (blockAct ℂ (fun τ => ((o.1 τ)⁻¹)ᵀ) (MvPolynomial.map s F'.1))
        (blockAct ℂ (fun τ => ((o.1 τ)⁻¹)ᵀ) (MvPolynomial.map s F.1)) := by
  have e0 : ∀ τ, (gramK emb J τ).map s = gramC J (embAt s emb) τ := fun τ => by
    rw [gramK, gramC, embAt, Matrix.map_map]
    rfl
  have h := map_pairP s lam (gramK emb J) (fun τ => ((o.1 τ)⁻¹)ᵀ) (fun τ => by
    rw [e0, eq_of_frame _ _ (ho τ), transpose_mul, ← conjTranspose_nonsing_inv]
    congr 1) F.1 F'.1 hF
  have e1 : pairV emb lam J F F' = pairP lam (gramK emb J) F.1 F'.1 := rfl
  rw [e1, h]
  congr 1
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have e2 : (gramC J (embAt s emb) τ).det = (((‖(o.1 τ).det‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [← det_inv_of_frame _ _ (ho τ), det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]
  rw [e0, e2, shiftOf, _root_.zpow_neg, _root_.zpow_mul, Complex.ofReal_inv, Complex.ofReal_zpow, _root_.inv_zpow]
  congr 2
end Formalism.L2.Col
