-- Prove2me | Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:54:54.549053+00:00
-- url     : https://prove2.me/theorems/70fac264-5457-40c9-96ce-b924638b73a8
-- title:
--   Cross MSmul Right
-- statement:
--   Definitions and structural lemmas for Cross MSmul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_2b.Thm_PI_VolStabSW_hR_add_left
import Theorems.hex_da.hex_55.Thm_PI_VolStabSW_hR_add_right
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
namespace PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
section Alg
variable {R : Type} [CommRing R] [Algebra F R]
def crossM {a : ℕ} (x W : Fin a → Fin n → R ⊗[F] E) : Matrix (Fin a) (Fin a) (R ⊗[F] E) :=
  fun i j => hR R σ J (x i) (W j) + hR R σ J (W i) (x j)
theorem hR_add_left (x x' y : Fin n → R ⊗[F] E) :
    hR R σ J (x + x') y = hR R σ J x y + hR R σ J x' y := by
  unfold hR
  simp only [Formalism.UG.hform]
  simp [Finset.sum_add_distrib, add_mul, mul_add, map_add, Pi.add_apply, Matrix.mulVec_add,
    Matrix.add_mulVec, dotProduct_add, add_dotProduct]
theorem hR_add_right (x y y' : Fin n → R ⊗[F] E) :
    hR R σ J x (y + y') = hR R σ J x y + hR R σ J x y' := by
  unfold hR
  simp only [Formalism.UG.hform]
  simp [Finset.sum_add_distrib, add_mul, mul_add, map_add, Pi.add_apply, Matrix.mulVec_add,
    Matrix.add_mulVec, dotProduct_add, add_dotProduct]
theorem gramR_add {a : ℕ} (x W : Fin a → Fin n → R ⊗[F] E) :
    gramR R σ J (x + W) = gramR R σ J x + crossM σ J x W + gramR R σ J W := by
  ext i j
  first
  | (simp only [gramR, crossM, Matrix.add_apply, Pi.add_apply, Matrix.of_apply, hR_add_left, hR_add_right]; abel)
  | (simp [gramR, crossM, hR_add_left, hR_add_right]; abel)
end Alg
section Rem
end Rem
section D
theorem crossM_add_right {R : Type} [CommRing R] [Algebra F R] {a : ℕ} (x W W' : Fin a → Fin n → R ⊗[F] E) :
    crossM σ J x (W + W') = crossM σ J x W + crossM σ J x W' := by
  ext i j
  simp only [crossM, Matrix.add_apply, Pi.add_apply, hR_add_left, hR_add_right]
  abel
theorem crossM_zero_right {R : Type} [CommRing R] [Algebra F R] {a : ℕ} (x : Fin a → Fin n → R ⊗[F] E) :
    crossM σ J x 0 = 0 := by
  have h0 : ∀ u : Fin n → R ⊗[F] E, hR R σ J u 0 = 0 := by
    intro u
    have h := hR_add_right σ J u 0 0
    rw [add_zero] at h
    linear_combination -h
  have h0' : ∀ u : Fin n → R ⊗[F] E, hR R σ J 0 u = 0 := by
    intro u
    have h := hR_add_left σ J 0 0 u
    rw [add_zero] at h
    linear_combination -h
  ext i j
  simp only [crossM, Pi.zero_apply, Matrix.zero_apply, h0, h0', add_zero]
variable (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
def dH {a : ℕ} (y : TupV (E := E) v n a) : TupV (E := E) v n a →+ HermR (Fv F v) σ a where
  toFun W := PI.VolStabSW.gramH (Fv F v) σ hσ J hJ (y + W) - PI.VolStabSW.gramH (Fv F v) σ hσ J hJ y -
    PI.VolStabSW.gramH (Fv F v) σ hσ J hJ W
  map_zero' := by
    apply Subtype.ext
    show gramR (Fv F v) σ J (y + 0) - gramR (Fv F v) σ J y - gramR (Fv F v) σ J 0 = 0
    rw [gramR_add, crossM_zero_right]
    abel
  map_add' W W' := by
    apply Subtype.ext
    show gramR (Fv F v) σ J (y + (W + W')) - gramR (Fv F v) σ J y - gramR (Fv F v) σ J (W + W') =
      (gramR (Fv F v) σ J (y + W) - gramR (Fv F v) σ J y - gramR (Fv F v) σ J W) +
      (gramR (Fv F v) σ J (y + W') - gramR (Fv F v) σ J y - gramR (Fv F v) σ J W')
    rw [gramR_add σ J y (W + W'), gramR_add σ J y W, gramR_add σ J y W', crossM_add_right]
    abel
end D
section Hens
variable (ψ : AddChar (AF F) ℂ)
def HensOnto (a : ℕ) (Y : TupV (E := E) v n a) : Prop :=
  GoodY σ J ψ v Λ a Y → ∀ ϖ : Fv F v, IsUnif v ϖ → ∀ y ∈ LamT v Λ a,
    (∀ i j, gramR (Fv F v) σ J y i j - gramR (Fv F v) σ J Y i j ∈ PO (E := E) v ϖ) →
    ∀ S : HermR (Fv F v) σ a, S ∈ hermOE σ v a →
      ∃ W0 ∈ LamT v Λ a, crossM σ J y W0 = (S : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E))
end Hens
end PI.OmLocU


