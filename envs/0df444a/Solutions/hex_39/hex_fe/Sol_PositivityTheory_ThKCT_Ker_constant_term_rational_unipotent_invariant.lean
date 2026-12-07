-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ker.constant_term_rational_unipotent_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:05.794369+00:00
-- url     : https://prove2.me/submissions/8500ad6b-826e-4f18-9401-e15140e280f6

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_c5.hex_2a.Def_Development_WeilBound_ThetaLifts_SmallCones_KerUni
import Definitions.hex_b5.hex_05.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneForm
import Definitions.hex_da.hex_99.Def_Development_WeilBound_ThetaLifts_SmallCones_ConstantTermRationalUnipotentInvariant
import Theorems.hex_7e.hex_37.Thm_PositivityTheory_ThKCT_Ker_tm_eq
import Theorems.hex_56.hex_2f.Thm_PositivityTheory_ThKCT_Ker_tm_mul
import Theorems.hex_7d.hex_95.Thm_PositivityTheory_ThKCT_Ker_mid_vv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_9a.hex_a5.Thm_PositivityTheory_Mix_inc_mulVec
import Theorems.hex_7b.hex_9f.Thm_PositivityTheory_ThKCT_Ker_ev_I
import Theorems.hex_e9.hex_60.Thm_PositivityTheory_ThKCT_Ker_ev_mid
import Theorems.hex_b0.hex_3d.Thm_PositivityTheory_ThKCT_Ker_incM_add
import Theorems.hex_83.hex_e7.Thm_PositivityTheory_ThKCT_Ker_incM_vv
import Theorems.hex_a6.hex_0f.Thm_PositivityTheory_ThKCT_Ker_incV_smul
import Theorems.hex_cf.hex_1f.Thm_PositivityTheory_ThKCT_Ker_om_mem
import Theorems.hex_73.hex_75.Thm_PositivityTheory_ThKCT_Ker_psi_rat
import Theorems.hex_2b.hex_48.Thm_PositivityTheory_ThKCT_Ker_theta_rho_rat
import Theorems.hex_64.hex_c1.Thm_PositivityTheory_ThKCT_Ker_unip_y_rat
import Theorems.hex_77.hex_8f.Thm_PositivityTheory_ThKCT_Ker_vv_mul_r
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {H : Plane E n n₁} {H' : Plane E d d₁} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
variable {μ : Measure (unip σ W H')} {𝓕 : Set (unip σ W H')}
variable {M₁ : Model σ X W₁} {e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁}
namespace PositivityTheory.ThKCT.Ker
theorem _root_.solution (hp : IsPair B M χX χW om r s r' s') (h' : PG σ W W₁ H' (-1)) (hM₁ : M₁.IsGood B.ψ)
    (he : IsEv B M M₁ 1 H'.ι (iso0 n H') e₀)
    (hi : ∀ u ∈ unip σ W H', ∀ Φ ∈ schA F (Fin n × Fin d), e₀ (om (1, u) Φ) = e₀ Φ) (x : Fin n → E) {Φ}
    (hΦ : Φ ∈ schA F (Fin n × Fin d)) (γ : unip σ W H') (hγ : γ.1 ∈ ratU σ W.J) (u : unip σ W H') :
    tm B M om H' e₀ (vecMulVec x H'.y) Φ (γ * u) = tm B M om H' e₀ (vecMulVec x H'.y) Φ u := by
  obtain ⟨a, z, e⟩ := unip_y_rat h' (inv_mem γ.2) (inv_mem hγ)
  have h := hp.base.std
  have hΨ := om_mem hp (1, u.1) hΦ
  have e1 : vecMulVec (incV F x) (incV F (H'.ι *ᵥ z)) =
      incM F (1 : Matrix (Fin n) (Fin n) E) * incM F (vecMulVec x z) * (incM F H'.ι)ᵀ := by rw [← inc_mulVec, mid_vv, incM_vv]
  rw [tm_mul, tm_eq hp hi _ hΨ, incM_vv, vv_mul_r, e, Matrix.vecMulVec_add, Matrix.vecMulVec_add, add_assoc,
    ev_I h he ⟨inclR (F := F) (AF F) a • incV F x, by rw [incV_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]⟩ _ hΨ,
    ← incM_vv, ← incM_vv, ← incM_vv, ← incM_add, psi_rat h, one_smul, incM_add, incM_vv x (H'.ι *ᵥ z), e1, ev_mid h he _ _ hΨ, ← e1,
    ← incM_vv, psi_rat h, one_smul, theta_rho_rat h hM₁]
  rfl
end PositivityTheory.ThKCT.Ker
