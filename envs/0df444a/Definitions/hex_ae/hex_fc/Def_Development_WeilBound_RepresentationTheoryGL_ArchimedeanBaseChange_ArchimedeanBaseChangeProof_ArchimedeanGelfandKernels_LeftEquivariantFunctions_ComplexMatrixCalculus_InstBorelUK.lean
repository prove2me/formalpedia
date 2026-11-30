-- Prove2me | Definitions.hex_ae.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InstBorelUK
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InstBorelUK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:44.305057+00:00
-- url     : https://prove2.me/theorems/aefc0f2d-c292-5314-88b9-f83b0e846718
-- title:
--   Inst Borel UK
-- statement:
--   Definitions and structural lemmas for Inst Borel UK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InstBorelUK.lean

import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Matrix
open scoped ComplexConjugate Kronecker
namespace PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ}
abbrev Md (n : ℕ) := Fin (n * n)
def hbM (m : Md n) : Mat n := hb (finProdFinEquiv.symm m)
def cf (n : ℕ) : Mat n →ₗ[ℝ] (Md n → ℂ) where
  toFun H m := (((H * hbM m).trace).re : ℂ)
  map_add' H H' := by ext m; simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' r H := by ext m; simp [Matrix.trace_smul]
def Mt (y : Mat n) : Matrix (Md n) (Md n) ℂ := fun p q => cf n (y * hbM q * yᴴ) p
abbrev abelian₂ (n : ℕ) := ExteriorAlgebra ℂ (Md n → ℂ)
def fb (n : ℕ) : Module.Basis (Finset (Md n)) ℂ (abelian₂ n) := (Pi.basisFun ℂ (Md n)).ExteriorAlgebra
def matL (n : ℕ) : (abelian₂ n →ₗ[ℂ] abelian₂ n) ≃ₗ[ℂ] Matrix (Finset (Md n)) (Finset (Md n)) ℂ := LinearMap.toMatrix (fb n) (fb n)
def dualOf (w : Md n → ℂ) : Module.Dual ℂ (Md n → ℂ) where
  toFun v := w ⬝ᵥ v
  map_add' v v' := dotProduct_add w v v'
  map_smul' c v := dotProduct_smul c w v
def creL (n : ℕ) : (Md n → ℂ) →ₗ[ℂ] Matrix (Finset (Md n)) (Finset (Md n)) ℂ :=
  (matL n).toLinearMap ∘ₗ (LinearMap.mul ℂ (abelian₂ n)) ∘ₗ ExteriorAlgebra.ι ℂ
def annL (n : ℕ) : (Md n → ℂ) →ₗ[ℂ] Matrix (Finset (Md n)) (Finset (Md n)) ℂ where
  toFun w := matL n (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Md n → ℂ))) (dualOf w))
  map_add' w w' := by
    rw [← map_add, ← map_add]; congr 2; ext v; simp [dualOf, add_dotProduct]
  map_smul' c w := by
    rw [RingHom.id_apply, ← map_smul, ← map_smul]; congr 2; ext v; simp [dualOf, smul_dotProduct]
def gamM (g : Matrix (Md n) (Md n) ℂ) : Matrix (Finset (Md n)) (Finset (Md n)) ℂ :=
  matL n (ExteriorAlgebra.map (Matrix.toLin' g)).toLinearMap
def dw (lam : Fin n → ℤ) : Formalism.BasicNotions.DomWeight n :=
  if h : Antitone lam then ⟨lam, h⟩ else ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
abbrev Jd (n : ℕ) (lam : Fin n → ℤ) := Fin (Module.finrank ℂ (Formalism.BasicNotions.nablaSq ℂ n (dw lam)))
def wb (lam : Fin n → ℤ) : Module.Basis (Jd n lam) ℂ (Formalism.BasicNotions.nablaSq ℂ n (dw lam)) := Module.finBasis ℂ _
open Classical in

def Rm (lam : Fin n → ℤ) (x : Mat n) : Matrix (Jd n lam) (Jd n lam) ℂ :=
  if h : IsUnit x.det then LinearMap.toMatrix (wb lam) (wb lam) (GlobalTheory.Branching.sqRep ℂ n (dw lam) (Matrix.nonsingInvUnit x h))
  else 0
def rhoW (lam : Fin n → ℤ) (x : Mat n) : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ :=
  ((Rm lam x)⁻¹)ᵀ ⊗ₖ (Rm lam xᴴ)ᵀ
def swapJ (lam : Fin n → ℤ) : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0
abbrev Ix (n : ℕ) (lam : Fin n → ℤ) := Finset (Md n) × (Jd n lam × Jd n lam)
abbrev EV (n : ℕ) (lam : Fin n → ℤ) := EuclideanSpace ℂ (Ix n lam)
def clm (lam : Fin n → ℤ) (A : Matrix (Ix n lam) (Ix n lam) ℂ) : EV n lam →L[ℂ] EV n lam := Matrix.toEuclideanCLM (𝕜 := ℂ) A
def fr0 (lam : Fin n → ℤ) (x : Mat n) : Matrix (Ix n lam) (Ix n lam) ℂ := gamM (Mt x⁻¹)ᵀ ⊗ₖ rhoW lam x
instance instMeasUK : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _
instance instBorelUK : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩
def gramQ (lam : Fin n → ℤ) : EV n lam →L[ℂ] EV n lam :=
  ∫ k : Matrix.unitaryGroup (Fin n) ℂ, ContinuousLinearMap.adjoint (clm lam (fr0 lam k.1)) * clm lam (fr0 lam k.1)
    ∂MeasureTheory.Measure.haar
def sqQ (lam : Fin n → ℤ) : EV n lam →L[ℂ] EV n lam := CFC.sqrt (gramQ lam)
def cjL (lam : Fin n → ℤ) : Matrix (Ix n lam) (Ix n lam) ℂ →ₗ[ℂ] (EV n lam →L[ℂ] EV n lam) :=
  (LinearMap.mulLeft ℂ (sqQ lam) ∘ₗ LinearMap.mulRight ℂ (Ring.inverse (sqQ lam))) ∘ₗ
    { toFun := clm lam, map_add' := fun A B => map_add _ A B, map_smul' := fun c A => map_smul _ c A }
def krL (n : ℕ) (lam : Fin n → ℤ) :
    Matrix (Finset (Md n)) (Finset (Md n)) ℂ →ₗ[ℂ] Matrix (Ix n lam) (Ix n lam) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ)
  map_add' A B := Matrix.add_kronecker A B _
  map_smul' c A := by simp [Matrix.smul_kronecker]
def lefFr (n : ℕ) (lam : Fin n → ℤ) (x : Mat n) : EV n lam →L[ℂ] EV n lam := cjL lam (fr0 lam x)
def lefε (n : ℕ) (lam : Fin n → ℤ) : Mat n →ₗ[ℝ] (EV n lam →L[ℂ] EV n lam) :=
  ((cjL lam ∘ₗ krL n lam ∘ₗ
    creL n).restrictScalars ℝ) ∘ₗ cf n
def lefι (n : ℕ) (lam : Fin n → ℤ) : Mat n →ₗ[ℝ] (EV n lam →L[ℂ] EV n lam) :=
  ((cjL lam ∘ₗ krL n lam ∘ₗ
    annL n).restrictScalars ℝ) ∘ₗ cf n
def lefS (n : ℕ) (lam : Fin n → ℤ) (s : ℝ) : EV n lam →L[ℂ] EV n lam :=
  cjL lam (gamM ((s : ℂ) • (1 : Matrix (Md n) (Md n) ℂ)) ⊗ₖ (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ))
def lefΓ (n : ℕ) (lam : Fin n → ℤ) : EV n lam →L[ℂ] EV n lam :=
  cjL lam (gamM (-1 : Matrix (Md n) (Md n) ℂ) ⊗ₖ (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ))
def lefT (n : ℕ) (lam : Fin n → ℤ) : EV n lam →L[ℂ] EV n lam :=
  cjL lam ((1 : Matrix (Finset (Md n)) (Finset (Md n)) ℂ) ⊗ₖ swapJ lam)
end PositivityTheory.RgBcC


