-- Prove2me | Definitions.hex_63.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DerivativeVacuumDilationsAlt
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DerivativeVacuumDilationsAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:38:30.851123+00:00
-- url     : https://prove2.me/theorems/63ed8310-ab5f-507e-b095-594d548ae056
-- title:
--   Derivative Vacuum Dilations Alt
-- statement:
--   Definitions and structural lemmas for Derivative Vacuum Dilations Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DerivativeVacuumDilationsAlt.lean

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
def KR (n : ℕ) : Subgroup (GR n) where
  carrier := {k | InK (mR k)}
  one_mem' := by
    refine ⟨(GR n).one_mem, ?_⟩
    simp [mR]
  mul_mem' := by
    intro a b ha hb
    refine ⟨(a * b).2, ?_⟩
    simp only [mR, Subgroup.coe_mul, Units.val_mul, Matrix.conjTranspose_mul] at *
    calc b.1.1ᴴ * a.1.1ᴴ * (a.1.1 * b.1.1) = b.1.1ᴴ * (a.1.1ᴴ * a.1.1) * b.1.1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ha.2, Matrix.mul_one, hb.2]
  inv_mem' := by
    intro a ha
    refine ⟨(a⁻¹).2, ?_⟩
    have h1 : a.1.1 * (a⁻¹).1.1 = 1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    have ha2 : a.1.1ᴴ * a.1.1 = 1 := ha.2
    have h2 : (a⁻¹).1.1 = a.1.1ᴴ := by
      calc (a⁻¹).1.1 = (a.1.1ᴴ * a.1.1) * (a⁻¹).1.1 := by rw [ha2, Matrix.one_mul]
        _ = a.1.1ᴴ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    simp only [mR]
    rw [h2, Matrix.conjTranspose_conjTranspose]
    calc a.1.1 * a.1.1ᴴ = a.1.1 * (a⁻¹).1.1 := by rw [h2]
      _ = 1 := h1
def IsUp (p : GR n) : Prop := (mR p).toBlocks₂₁ = 0
def Iwa : Prop := ∀ (n : ℕ) (y : GR n), ∃ p k : GR n, IsUp p ∧ k ∈ KR n ∧ y = p * k
def CayleyBlocksInvertible : Prop := ∀ (n : ℕ) (y : GR n), (u1 (mR y)).det ≠ 0 ∧ (u2 (mR y)).det ≠ 0
def KAK : Prop := ∀ (n : ℕ) (y : GR n), ∃ (k₁ k₂ a : GR n) (X : Fin n → ℝ), k₁ ∈ KR n ∧ k₂ ∈ KR n ∧ IsDil X 1 a ∧ y = k₁ * a * k₂
def Mult : Prop := ∀ (n p q : ℕ) (e : ℤ),
  (∀ (g : GR n) (k : GR n), k ∈ KR n → F0 p q e (g * k) = F0 p q e g * F0 p q e k ∧ hLoc (g * k) = hLoc g) ∧
  ∀ (y g : GR n), IsUp y → F0 p q e (y * g) = F0 p q e y * F0 p q e g ∧ hLoc (y * g) = hLoc y * hLoc g
def SecZero : Prop := ∀ (m n : ℕ) (ε : Fin m → Bool) (c t : ℝ) (p q : ℕ) (e : ℤ) (sL : PX m n →ₗ[ℂ] (GR n → ℂ))
  (ρ : GR n → PX m n →ₗ[ℂ] PX m n), LocData ε c t p q e sL ρ → ∀ P, NullSec ε c P ↔ ∀ y, sL P y = 0
def DerivativeVacuumDilations : Prop := ∀ (m n : ℕ) (ε : Fin m → Bool) (c t : ℝ) (p q : ℕ) (e : ℤ) (sL : PX m n →ₗ[ℂ] (GR n → ℂ))
  (ρ : GR n → PX m n →ₗ[ℂ] PX m n), LocData ε c t p q e sL ρ → ∀ (X : Fin n → ℝ) (a : ℝ → GR n), (∀ s, IsDil X s (a s)) →
    ∀ (y : GR n) (r : ℕ), HasDerivAt (fun s : ℝ => iteratedDeriv r (fun s' : ℝ => F0 p q e (y * a s')) s)
      (sL ((dil c X ^ (r + 1)) 1) y) 0 ∧ iteratedDeriv r (fun s : ℝ => F0 p q e (y * a s)) 0 = sL ((dil c X ^ r) 1) y
def CycSec : Prop := ∀ (m n : ℕ) (ε : Fin m → Bool) (c t : ℝ) (p q : ℕ) (e : ℤ) (sL : PX m n →ₗ[ℂ] (GR n → ℂ))
  (ρ : GR n → PX m n →ₗ[ℂ] PX m n), LocData ε c t p q e sL ρ →
    ∀ L : C(KR n, ℂ) →L[ℂ] ℂ, (∀ y : GR n, ∀ h : C(KR n, ℂ), (∀ k, h k = F0 p q e ((k : GR n) * y)) → L h = 0) →
      ∀ P (h : C(KR n, ℂ)), (∀ k, h k = sL P (k : GR n)) → L h = 0
def Sph : Prop := ∀ (n p q : ℕ) (e : ℤ) [MeasurableSpace (KR n)] [BorelSpace (KR n)] (μ : Measure (KR n)) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ] (y z : GR n),
  ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * F0 p q e (y * (k : GR n) * z) ∂μ =
    F0 p q e y * ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * z) ∂μ
def LocOp : Prop := ∀ (n p q : ℕ) (e : ℤ), GoodSig n p q → ∀ [MeasurableSpace (KR n)] [BorelSpace (KR n)] (μ : Measure (KR n))
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
  ∃ (ψ : (Fin n → Fin n → ℝ) → ℂ) (a b : GR n) (nb : (Fin n → Fin n → ℝ) → GR n) (cz : ℂ → ℂ),
    IsSingTest ψ ∧ (∀ x, mR (nb x) = nU (herm x)) ∧ Continuous nb ∧ Differentiable ℂ cz ∧ cz 0 ≠ 0 ∧
    ∀ (w : ℂ) (y : GR n), ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * (∫ x, ((hLoc (y * (k : GR n) * a * nb x * b) : ℂ) ^ w *
        F0 p q e (y * (k : GR n) * a * nb x * b)) * ψ x) ∂μ = cz w * ((hLoc y : ℂ) ^ w * F0 p q e y)
def HolParam : Prop := ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] (C : Set X), IsCompact C → μ Cᶜ = 0 → ∀ (U : Set ℂ) (F : X → ℂ → ℂ), IsOpen U →
    ContinuousOn (fun y : X × ℂ => F y.1 y.2) (C ×ˢ U) → (∀ x ∈ C, DifferentiableOn ℂ (F x) U) →
    DifferentiableOn ℂ (fun z => ∫ x, F x z ∂μ) U ∧
      ∀ z ∈ U, ∀ r : ℕ, iteratedDeriv r (fun z => ∫ x, F x z ∂μ) z = ∫ x, iteratedDeriv r (F x) z ∂μ
def RightConn : Prop := ∀ U : Set ℂ, IsOpen U → GlobalTheory.Cont.IsRightDomain U → IsPreconnected U
def Glue : Prop := ∀ (U : Set ℂ) (f h : ℂ → ℂ) (σ : ℝ) (s₀ : ℂ), IsOpen U → GlobalTheory.Cont.IsRightDomain U → s₀ ∈ U →
  MeromorphicOn f U → AnalyticAt ℂ f s₀ → GlobalTheory.Cont.rightOf σ ⊆ U → DifferentiableOn ℂ h (GlobalTheory.Cont.rightOf σ) →
  (∀ z ∈ GlobalTheory.Cont.rightOf σ, ∀ᶠ w in 𝓝[≠] z, f w = h w) → GlobalTheory.Cont.HolValueAt h s₀ (f s₀)
end PositivityTheory.Rg.Sw.AbsSt


