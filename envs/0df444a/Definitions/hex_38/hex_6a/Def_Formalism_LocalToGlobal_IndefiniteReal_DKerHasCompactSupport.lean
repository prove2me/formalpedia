-- Prove2me | Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:30:10.691418+00:00
-- url     : https://prove2.me/theorems/386a3e14-433b-5385-b973-b28c6b42431a
-- title:
--   DKer Has Compact Support
-- statement:
--   Definitions and structural lemmas for DKer Has Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c1.hex_8d.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_isURepOn_bridge
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9c.hex_ce.Thm_PI_KFinSmoothW_Gard_integrable_orbit
import Theorems.hex_45.hex_6e.Thm_PI_KFinSmoothW_Gard_umat_closedEmb
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
section Gen
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
theorem gvS_integrable {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) (x : H) :
    Integrable (fun h => Φ (umat h) • τ (umat h) x) (muG ε) :=
  Gard.integrable_orbit hτ (Φ ∘ umat) (hΦ.comp (Gard.umat_closedEmb ε).continuous)
    (hΦc.comp_isClosedEmbedding (Gard.umat_closedEmb ε)) x
theorem gvS_add {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) (x y : H) :
    gv ε τ Φ (x + y) = gv ε τ Φ x + gv ε τ Φ y := by
  unfold gv
  rw [← integral_add (gvS_integrable hτ hΦ hΦc x) (gvS_integrable hτ hΦ hΦc y)]
  congr 1
  funext h
  rw [map_add, smul_add]
theorem gvS_smul {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (c : ℂ) (x : H) :
    gv ε τ Φ (c • x) = c • gv ε τ Φ x := by
  unfold gv
  rw [← integral_smul]
  congr 1
  funext h
  rw [map_smul, smul_comm]
theorem gvS_norm_le {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) (x : H) :
    ‖gv ε τ Φ x‖ ≤ (∫ h, ‖Φ (umat h)‖ ∂(muG ε)) * ‖x‖ := by
  unfold gv
  calc ‖∫ h, Φ (umat h) • τ (umat h) x ∂(muG ε)‖ ≤ ∫ h, ‖Φ (umat h) • τ (umat h) x‖ ∂(muG ε) :=
        norm_integral_le_integral_norm _
    _ = ∫ h, ‖Φ (umat h)‖ * ‖x‖ ∂(muG ε) := by
        congr 1
        funext h
        rw [norm_smul, hτ.2.1 _ h.2 x]
    _ = _ := integral_mul_const _ _
theorem expS_mul_neg (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp (t • Z) * NormedSpace.exp (t • -Z) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Z).neg_right.smul_left t).smul_right t)]
  simp [smul_neg]
theorem expS_neg_mul (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp (t • -Z) * NormedSpace.exp (t • Z) = 1 := by
  have h := expS_mul_neg (-Z) t
  rwa [neg_neg] at h
def expU (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  ⟨NormedSpace.exp (t • Z), NormedSpace.exp (t • -Z), expS_mul_neg Z t, expS_neg_mul Z t⟩
def dKer (Z : Matrix (Fin n) (Fin n) ℂ) (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun m => fderiv ℝ Φ m (-Z * m)
end Gen
section Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
def gvT (M : DSModel V S) (τ : D.what₂.Tau) (Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ) (w : M.H τ) : M.H τ :=
  PI.KFinSmoothW.gv (M.ε τ) (M.σ τ) Φ w
theorem urep (M : DSModel V S) (τ : D.what₂.Tau) :
    PI.UpqRep.IsURepOn (PI.UpqRep.UJset (M.ε τ)) (M.σ τ) :=
  Formalism.IndefR.PeterssonHilbertSpace.sm_isURepOn_bridge (M.ε τ) (M.σ τ) (M.ds τ).2.2.1
def gvTL (M : DSModel V S) (τ : D.what₂.Tau) (Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ)
    (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) : M.H τ →ₗ[ℂ] M.H τ where
  toFun := gvT M τ Φ
  map_add' x y := by
    have : CompleteSpace (M.H τ) := (M.ds τ).1
    exact gvS_add (urep M τ) hΦ hΦc x y
  map_smul' c x := by
    have : CompleteSpace (M.H τ) := (M.ds τ).1
    exact gvS_smul c x
theorem gvT_norm_le (M : DSModel V S) (τ : D.what₂.Tau) (Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ)
    (w : M.H τ) :
    ‖gvT M τ Φ w‖ ≤ (∫ h, ‖Φ (PI.UpqRep.umat h)‖ ∂(PI.UpqRep.muG (M.ε τ))) * ‖w‖ := by
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  exact gvS_norm_le (urep M τ) Φ w
def gvTC (M : DSModel V S) (τ : D.what₂.Tau) (Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ)
    (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) : M.H τ →L[ℂ] M.H τ :=
  (gvTL M τ Φ hΦ hΦc).mkContinuous _ (gvT_norm_le M τ Φ)
end Model
section Meet
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
def GvPair : Prop :=
  ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
    (Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    ∀ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ → ∀ w ∈ M.sm τ,
      ℓ (gvT M τ Φ w) =
        ∫ h, Φ (PI.UpqRep.umat h) * ℓ (M.σ τ (PI.UpqRep.umat h) w) ∂(PI.UpqRep.muG (M.ε τ))
def DerivUnifOn (M : DSModel V S) (τ : D.what₂.Tau) (A : M.sm τ →ₗ[ℂ] (GA D V → ℂ)) (K : Set (GA D V)) : Prop :=
  ∃ (L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ))) (C : ℝ), (∀ l ∈ L, ∀ X ∈ l, X ∈ lieAt V τ) ∧
    ∀ y ∈ K, ∀ (w : M.H τ) (hw : SmoothVec (lieAt V τ) (M.rep τ) w),
      ‖A ⟨w, Submodule.subset_span hw⟩ y‖ ≤ C * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) w‖).sum
end Meet
end Formalism.IndefR.SchurOrthogonalityAlt
end


