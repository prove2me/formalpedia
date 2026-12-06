-- Prove2me | Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:49:14.42548+00:00
-- url     : https://prove2.me/theorems/d98a99ce-4ca4-5346-92ba-1699fc5393cb
-- title:
--   Fock Operator Acts By Noncompact Quadratic Ops
-- statement:
--   Definitions and structural lemmas for Fock Operator Acts By Noncompact Quadratic Ops, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_20.hex_3a.Thm_GlobalTheory_FockCompare_hD_eq_fderiv
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FockIndep_dRho_add
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_FockIndep_dRho_smul
import Theorems.hex_58.hex_19.Thm_GlobalTheory_FockIndep_piW_lineAt
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ff.hex_eb.Thm_GlobalTheory_OrientedHeis_dLine_eq_hD
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_OrientedHeis_isRealDir_lineAt
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_94.hex_4a.Thm_GlobalTheory_OrientedHeis_theta_dRho
import Theorems.hex_19.hex_43.Thm_GlobalTheory_OrientedHeis_theta_sm
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_OrientedHeis_theta_zero
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_Size_dRho_add
import Theorems.hex_3d.hex_6f.Thm_GlobalTheory_Size_dRho_smul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FockLieQuad
open Complex MvPolynomial
open scoped ComplexConjugate
section Comb
variable {W : Type} [AddCommGroup W] [Module ℂ W] (φ : ℂ →+* ℂ)
variable {m n pS pT : ℕ} {YS : Matrix (Fin n) (Fin n) ℂ} {YT : Matrix (Fin m) (Fin m) ℂ}
def lin (pS pT : ℕ) (N : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (d : Fin n) : ℂ :=
  if (i.val < pT ↔ d.val < pS) then N i d else conj (N i d)
def act (YS : Matrix (Fin n) (Fin n) ℂ) (YT : Matrix (Fin m) (Fin m) ℂ) (N : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ := YT * N - N * YS
end Comb
section Poly
variable {D : D7} {m n pS pT : ℕ} {YS : Matrix (Fin n) (Fin n) ℂ} {YT : Matrix (Fin m) (Fin m) ℂ} {τ : D.what₂.Tau}
end Poly
section Ops
variable {M : Type} [AddCommGroup M] [Module ℂ M] {m n : ℕ}
def sg {k : ℕ} (p : ℕ) (i : Fin k) : ℂ := if i.val < p then 1 else -1
def cplx (pS pT : ℕ) (N : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  cplxO (diagonal (sg pS)) (diagonal (sg pT)) N
def cre (pS pT : ℕ) (d : Matrix (Fin m) (Fin n) ℂ →+ Module.End ℂ M) (N : Matrix (Fin m) (Fin n) ℂ) :
    Module.End ℂ M := d N - I • d (cplx pS pT N)
def ann (pS pT : ℕ) (d : Matrix (Fin m) (Fin n) ℂ →+ Module.End ℂ M) (N : Matrix (Fin m) (Fin n) ℂ) :
    Module.End ℂ M := d N + I • d (cplx pS pT N)
variable {pS pT : ℕ} {YS : Matrix (Fin n) (Fin n) ℂ} {YT : Matrix (Fin m) (Fin m) ℂ}
variable {D : D7} {pS pT : D.what₂.Tau → ℕ} {τ : D.what₂.Tau}
  {d : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ →+ Module.End ℂ M} {c : D.what₂.Tau → ℂ} {G : Module.End ℂ M}
  {E : MvPolynomial (FVar D m n) ℂ →ₗ[ℂ] M}
end Ops
section Laws
open GlobalTheory.FockCompare GlobalTheory.FockIndep GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T V W : HSp D}
variable (V W) in

def thetaSub (ψ : AddChar (AF D.host.F) ℂ) : Submodule ℂ (WO V W → ℂ) where
  carrier := {g | IsThetaFunO ψ V W g}
  add_mem' := GlobalTheory.OrientedHeis.theta_add
  zero_mem' := GlobalTheory.OrientedHeis.theta_zero
  smul_mem' c _ h := GlobalTheory.OrientedHeis.theta_smul c h
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
include hψ hθ
open Classical in
theorem dRho_dir_add (τ : D.what₂.Tau) (z z' : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) :
    Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ (z + z') f = Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z f + Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z' f := by
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  have hE : ∀ z g, Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z g =
      FockCompare.hD (iotaW σ T S) (piW θ T S) (omO S T) (piW θ T S (lineAt θ τ z 1)) g := fun z g =>
    dLine_eq_hD h hψ (isRealDir_lineAt hθ τ z) g
  have hs := theta_sm h hf
  have e : piW θ T S (lineAt θ τ (z + z') 1) = piW θ T S (lineAt θ τ z 1) + piW θ T S (lineAt θ τ z' 1) := by
    rw [piW_lineAt hθ, piW_lineAt hθ, piW_lineAt hθ, Pi.single_add]
    rfl
  funext w
  rw [Pi.add_apply, hE, hE, hE, e, hD_eq_fderiv _ _ _ _ hs, hD_eq_fderiv _ _ _ _ hs, hD_eq_fderiv _ _ _ _ hs,
    LinearMap.map_add, ContinuousLinearMap.map_add]
  push_cast
  ring
end Laws
section Model
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
def der (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (B : Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (B' : Matrix (Fin T.rank) (Fin T.rank) ℂ) :
    Matrix (Fin T.rank) (Fin S.rank) ℂ →+ Module.End ℂ (thetaSub S T ψ) :=
  AddMonoidHom.mk' (fun N =>
    { toFun := fun g => ⟨Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ (B' * N * B⁻¹) g, theta_dRho hθ hψ τ _ g.2⟩
      map_add' := fun g g' => Subtype.ext (dRho_add hψ hθ τ _ g.2 g'.2)
      map_smul' := fun c g => Subtype.ext (dRho_smul hψ hθ τ _ c g.2) }) fun N N' =>
    LinearMap.ext fun g => Subtype.ext (by
      have := dRho_dir_add hψ hθ τ (B' * N * B⁻¹) (B' * N' * B⁻¹) g.2
      rw [← Matrix.add_mul, ← Matrix.mul_add] at this
      exact this)
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
  {sS BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {pS pT : D.what₂.Tau → ℕ}
  (hS : ∀ ρ, IsCartanInv (gramAt D S ρ) (sS ρ)) (hT : ∀ ρ, IsCartanInv (gramAt D T ρ) (sT ρ))
  (bS : ∀ ρ, IsONBasis (gramAt D S ρ) (sS ρ) (BS ρ) (pS ρ)) (bT : ∀ ρ, IsONBasis (gramAt D T ρ) (sT ρ) (BT ρ) (pT ρ))
include hψ hθ hS hT bS bT
end Model
end GlobalTheory.FockLieQuad
end


