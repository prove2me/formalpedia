-- Prove2me | Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:17.198008+00:00
-- url     : https://prove2.me/theorems/f5461732-ecce-5da9-b811-ba343ef28c65
-- title:
--   Measurable Set Hs Ball
-- statement:
--   Definitions and structural lemmas for Measurable Set Hs Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.IwConst
variable {n d : ℕ}
def nrm (X : Matrix (Fin n) (Fin n) ℂ) : ℝ := Real.sqrt (Formalism.REAL.hs X)
def len (x : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)
def crd (E : Fin d → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : Fin d → ℝ :=
  fun i => ((X * (E i)ᴴ).trace).re
def cmb (E : Fin d → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ := ∑ i, x i • E i
def IsON (E : Fin d → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0
def IsCut (ε : Fin n → Bool) (S : Set (Formalism.REAL.UJ ε)) (E : Fin d → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) ∧ IsON E ∧
    (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) ∧ S = {g | uMat g - 1 ∈ A}
def ballVol (d : ℕ) : ENNReal := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
def Vag {α V : Type} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    (μ : Measure α) (c : α → V) (lam : Measure V) (d : ℕ) : Prop :=
  ∀ φ : V → ℝ, Continuous φ → HasCompactSupport φ →
    Filter.Tendsto (fun r : ℝ => (r ^ d)⁻¹ * ∫ g, φ (r⁻¹ • c g) ∂μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t, φ t ∂lam))
def gau {a b c e : ℕ} (EN : Fin a → Matrix (Fin n) (Fin n) ℂ) (EM : Fin b → Matrix (Fin n) (Fin n) ℂ)
    (EK : Fin c → Matrix (Fin n) (Fin n) ℂ) (EL : Fin e → Matrix (Fin n) (Fin n) ℂ)
    (v : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) : ℝ :=
  max (nrm (cmb EN v.1 + cmb EM v.2.1 + cmb EK v.2.2)) (len (crd EL (cmb EK v.2.2)))
def LieRel {a b c e : ℕ} (EN : Fin a → Matrix (Fin n) (Fin n) ℂ) (EM : Fin b → Matrix (Fin n) (Fin n) ℂ)
    (EK : Fin c → Matrix (Fin n) (Fin n) ℂ) (EL : Fin e → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i k, (EN i * (EM k)ᴴ).trace = 0) ∧ (∀ i k, (EN i * EM k).trace = 0) ∧ (∀ i k, (EN i * EN k).trace = 0) ∧
    (∀ i, EL i ∈ Submodule.span ℝ (Set.range EM)) ∧ (∀ i, EL i ∈ Submodule.span ℝ (Set.range EK)) ∧
    (∀ i, (EL i)ᴴ = -EL i) ∧ ∀ i, EN i - (EN i)ᴴ ∈ Submodule.span ℝ (Set.range EK)
def slab (ε : Fin n → Bool) (E : Fin d → Matrix (Fin n) (Fin n) ℂ) (ρ r : ℝ) : Set (Formalism.REAL.UJ ε) :=
  {k | nrm (uMat k - 1) < ρ ∧ len (crd E (uMat k - 1)) ≤ r}
def hsBall (ε : Fin n → Bool) (r : ℝ) : Set (Formalism.REAL.UJ ε) := {g | nrm (uMat g - 1) ≤ r}
def dlt {ε : Fin n → Bool} {a : ℕ} (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
    (m : Formalism.REAL.UJ ε) : ENNReal := ENNReal.ofReal (layerProd n 1 j (locSize j W (uMat m)) id)
def perp (ε : Fin n → Bool) (V : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {y | ∀ x ∈ V, star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro y z hy hz x hx
    rw [Matrix.mulVec_add, dotProduct_add, hy x hx, hz x hx, add_zero]
  smul_mem' := by
    intro c y hy x hx
    rw [Matrix.mulVec_smul, dotProduct_smul, hy x hx, smul_zero]
def into (V V' : Submodule ℂ (Fin n → ℂ)) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | ∀ y ∈ V, X *ᵥ y ∈ V'}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY y hy
    rw [Matrix.add_mulVec]
    exact V'.add_mem (hX y hy) (hY y hy)
  smul_mem' := by
    intro c X hX y hy
    rw [Matrix.smul_mulVec]
    exact V'.smul_of_tower_mem c (hX y hy)
def lowers (ε : Fin n → Bool) {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  (⨅ i : Fin a, into (W i.succ) (W i.castSucc)) ⊓ into (perp ε (W (Fin.last a))) (W (Fin.last a)) ⊓
    ⨅ i : Fin a, into (perp ε (W i.castSucc)) (perp ε (W i.succ))
def keeps (ε : Fin n → Bool) {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  (⨅ i, into (W i) (W i)) ⊓ ⨅ i, into (perp ε (W i)) (perp ε (W i))
section Norm
open scoped Matrix.Norms.Frobenius
end Norm
end GlobalTheory.IwConst


