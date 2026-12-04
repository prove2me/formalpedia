-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RswNoFrame.congrOver_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:31.902965+00:00
-- url     : https://prove2.me/submissions/5e4003ec-5920-47ec-b11b-df6fe51b9ceb

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_e1.hex_ba.Thm_GlobalTheory_CompanionTheory_RswNoFrame_congrOver_of_frame
import Theorems.hex_e7.hex_2f.Thm_GlobalTheory_CompanionTheory_RswNoFrame_baseConj_baseConj
import Theorems.hex_86.hex_1a.Thm_GlobalTheory_CompanionTheory_RswNoFrame_map_baseConj
import Theorems.hex_be.hex_0c.Thm_GlobalTheory_CompanionTheory_RswNoFrame_map_one_tmul
import Theorems.hex_88.hex_30.Thm_GlobalTheory_CompanionTheory_RswNoFrame_frame_of_free
import Theorems.hex_60.hex_e7.Thm_GlobalTheory_CompanionTheory_RswNoFrame_hsum_map
import Theorems.hex_f0.hex_5e.Thm_GlobalTheory_CompanionTheory_RswNoFrame_sgE_sgE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU GlobalTheory.MixModel
open PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.CompanionTheory.RswNoFrame
theorem _root_.solution (A : Type*) [CommRing A] [Algebra D.host.F A] (ev : AF D.host.F →ₐ[D.host.F] A)
    {B : HSp D} {r t : ℕ} (ε : (Fin t ⊕ Fin t) ⊕ Fin r ≃ Fin B.rank) (b₀ : HermE D r) (hb : b₀.1.det ≠ 0)
    {e : AE D} (he : Algebra.TensorProduct.map ev (AlgHom.id D.host.F D.host.E) e = 1)
    {z : Mx D B.rank r × Mx D B.rank t} (hf : Free e z)
    (h1 : ip B z.1 z.1 = e • rat b₀.1) (h4 : qv B b₀ z = 0) :
    GlobalTheory.HermGlobal.CongrOver (sgE D) A B.gram (hhat ε b₀.1) := by
  let π : AE D →+* A ⊗[D.host.F] D.host.E :=
    (Algebra.TensorProduct.map ev (AlgHom.id D.host.F D.host.E)).toRingHom
  let c : A ⊗[D.host.F] D.host.E →+* A ⊗[D.host.F] D.host.E := (GlobalTheory.HermGlobal.baseConj (sgE D) A).toRingHom
  let inc : D.host.E →+* A ⊗[D.host.F] D.host.E := Algebra.TensorProduct.includeRight.toRingHom
  have hcc : ∀ x, c (c x) = x := baseConj_baseConj (sgE D) A sgE_sgE
  have hπc : ∀ x, π (cA D x) = c (π x) := map_baseConj (sgE D) A D.sp.cm.sig (fun _ => rfl) ev
  have hπi : ∀ x, π (incA D x) = inc x := fun x => map_one_tmul ev x
  have hci : ∀ x, c (inc x) = inc (D.sp.cm.sig x) := fun x => rfl
  obtain ⟨T, hT⟩ := frame_of_free π c inc hcc hπc hπi hci b₀ hb he hf h1 h4
  refine congrOver_of_frame (sgE D) A sgE_sgE ε hb (T := T) ?_
  rw [← hsum_map inc] at hT
  exact hT
end GlobalTheory.CompanionTheory.RswNoFrame
