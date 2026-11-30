-- Prove2me | Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_GramMatrixAdjoint
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_GramMatrixAdjoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:45.199554+00:00
-- url     : https://prove2.me/theorems/b5a26021-034d-52fb-b0d8-4d5f3f096091
-- title:
--   Gram Matrix Adjoint
-- statement:
--   Definitions and structural lemmas for Gram Matrix Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/GramMatrixAdjoint.lean

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ModerateGrowthSchwartz
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open scoped TensorProduct NNReal Matrix ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def blocks {R : Type} {n : ℕ} (a b c d : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  (Matrix.fromBlocks a b c d).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
def upperLeft {R : Type} {n : ℕ} (g : Matrix (Fin (n + n)) (Fin (n + n)) R) : Matrix (Fin n) (Fin n) R :=
  g.submatrix (Fin.castAdd n) (Fin.castAdd n)
def blockIdx (n : ℕ) (i : Fin (n + n)) : ℕ := if (i : ℕ) < n then 0 else 1
variable (D : D7)
def skewJ (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E := blocks 0 1 (-1) 0
abbrev UA {k : ℕ} (T : Matrix (Fin k) (Fin k) D.host.E) : Type := AdelicU.GAd D.sp.cm.sig T
abbrev GG (n : ℕ) : Type := UA D (skewJ D n)
variable {D}
def mat {k : ℕ} {T : Matrix (Fin k) (Fin k) D.host.E} (g : UA D T) : Matrix (Fin k) (Fin k) (AE D) :=
  (AdelicU.matHom (AF D.host.F) D.sp.cm.sig T g).1
def mmul {k l r : ℕ} (x : Mx D k l) (y : Mx D l r) : Mx D k r := HMul.hMul x y
def adj {k l : ℕ} (x : Mx D k l) : Mx D l k := Formalism.UG.cT (cA D) x
variable (D)
def siegel (n : ℕ) : Subgroup (GG D n) where
  carrier := {g | (mat g).BlockTriangular (blockIdx n)}
  one_mem' := by
    change (mat (1 : GG D n)).BlockTriangular _
    rw [mat, map_one]; exact Matrix.blockTriangular_one
  mul_mem' := fun {g h} hg hh => by
    change (mat (g * h)).BlockTriangular _
    rw [mat, map_mul]; exact Matrix.BlockTriangular.mul hg hh
  inv_mem' := fun {g} hg => by
    change (mat g⁻¹).BlockTriangular _
    rw [mat, map_inv, Matrix.coe_units_inv]
    letI := (AdelicU.matHom (AF D.host.F) D.sp.cm.sig (skewJ D n) g).invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hg
def maxCpt (n : ℕ) : Subgroup (GG D n) :=
  AdelicU.levelAll D.sp.cm.sig (skewJ D n) (AdelicU.stdLattice D.host.E (n + n)) 1
abbrev rat {k : ℕ} (T : Matrix (Fin k) (Fin k) D.host.E) : Subgroup (UA D T) := AdelicU.ratPts D.sp.cm.sig T
def Cosets (n : ℕ) : Type := Quotient (QuotientGroup.rightRel ((siegel D n).subgroupOf (rat D (skewJ D n))))
variable {D}
def Cosets.rep {n : ℕ} (c : Cosets D n) : GG D n := (Quotient.out c : rat D (skewJ D n))
def absDet {n : ℕ} (a : GL (Fin n) (AE D)) : ℝ≥0 :=
  Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a)
def IsAbsLevi {n : ℕ} (α : GG D n → ℝ≥0) : Prop :=
  ∀ p ∈ siegel D n, ∀ a : GL (Fin n) (AE D), upperLeft (mat p) = a.1 → ∀ k ∈ maxCpt D n, α (p * k) = absDet a
section Space
variable {m n : ℕ} (T : Matrix (Fin m) (Fin m) D.host.E)
def wittIdx : ℕ :=
  sSup {r | ∃ W : Submodule D.host.E (Fin m → D.host.E),
    (∀ x ∈ W, ∀ y ∈ W, hE D.sp.cm.sig T x y = 0) ∧ Module.finrank D.host.E W = r}
def gramQ (x y : Mx D m n) : Mx D n n :=
  mmul (mmul (adj x) (T.map (incA D))) y
def trA (z : AE D) : AF D.host.F := Algebra.trace (AF D.host.F) (AE D) z
def quadTr (b : Mx D n n) (x : Mx D m n) : AF D.host.F :=
  algebraMap D.host.F (AF D.host.F) (1 / 2) * trA (Matrix.trace (mmul b (gramQ T x x)))
def pairing (ψ : AddChar (AF D.host.F) ℂ) (x y : Mx D m n) : ℂ := ψ (trA (Matrix.trace (gramQ T x y)))
end Space
abbrev Sch (θ : InfFam D) (m n : ℕ) : Type := ModerateGrowthSchwartz.schwartzA θ m n
abbrev Rep (θ : InfFam D) (n : ℕ) {m : ℕ} (T : Matrix (Fin m) (Fin m) D.host.E) : Type :=
  GG D n × UA D T →* Module.End ℂ (Sch θ m n)
section Weil
variable {θ : InfFam D} {m n : ℕ} {T : Matrix (Fin m) (Fin m) D.host.E}
structure IsWeil (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (ω : Rep θ n T) : Prop where

  levi : ∀ (g : GG D n) (a : GL (Fin n) (AE D)), mat g = blocks a.1 0 0 (adj (a⁻¹).1) → ∀ (Φ : Sch θ m n) (x : Mx D m n),
    (ω (g, 1) Φ).1 x = (χ (Matrix.GeneralLinearGroup.det a) : ℂ) * ((((absDet a : ℝ) ^ ((m : ℝ) / 2) : ℝ)) : ℂ) *
      Φ.1 (mmul x a.1)

  unip : ∀ (g : GG D n) (b : Mx D n n), mat g = blocks 1 b 0 1 → ∀ (Φ : Sch θ m n) (x : Mx D m n),
    (ω (g, 1) Φ).1 x = ψ (quadTr T b x) * Φ.1 x

  weyl : ∀ g : GG D n, mat g = blocks 0 1 (-1) 0 → ∀ μ : Measure (Mx D m n), SelfDual μ (pairing T ψ) →
    ∀ (Φ : Sch θ m n) (x : Mx D m n), (ω (g, 1) Φ).1 x = ∫ y, Φ.1 y * pairing T ψ x y ∂μ

  lin : ∀ (h : UA D T) (Φ : Sch θ m n) (x : Mx D m n), (ω (1, h) Φ).1 x = Φ.1 (mmul (mat h⁻¹) x)
def IsRealPart (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (c : D.what₂.Tau → ℝ) : Prop :=
  ∀ t : Ainf D.host.F, psiInf D.host.F ψ t =
    Complex.exp (2 * Real.pi * Complex.I * ∑ τ, (c τ : ℂ) * θ τ (t ⊗ₜ[D.host.F] (1 : D.host.E)))
variable (T) in

def gauss (c : D.what₂.Tau → ℝ) (s : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ)
    (z : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi) * ∑ τ, ((|c τ| : ℝ) : ℂ) * Matrix.trace ((z τ)ᴴ * (T.map (tauE D τ) * s τ) * z τ))
def polyVal (P : MvPolynomial (D.what₂.Tau × Fin m × Fin n × Bool) ℂ) (z : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  MvPolynomial.eval (fun v => if v.2.2.2 then conj (z v.1 v.2.1 v.2.2.1) else z v.1 v.2.1 v.2.2.1) P
variable (θ n T) in

def fockSpace (c : D.what₂.Tau → ℝ) (s : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) : Submodule ℂ (Mx D m n → ℂ) :=
  Submodule.span ℂ {Φ | ∃ (P : MvPolynomial (D.what₂.Tau × Fin m × Fin n × Bool) ℂ)
    (f : (Fin m → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ),
      f ∈ WeilM.SB (Fin m → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) ∧
      Φ = fun x => polyVal P (fun τ => compAt θ τ x) * gauss T c s (fun τ => compAt θ τ x) *
        f (fun i j => finPart D (x i j))}
def s0 (m n : ℕ) : ℂ := (m : ℂ) / 2 - (n : ℂ) / 2
def sect (α : GG D n → ℝ≥0) (ω : Rep θ n T) (Φ : Sch θ m n) (s : ℂ) (g : GG D n) : ℂ :=
  ((α g : ℝ) : ℂ) ^ (s - s0 m n) * (ω (g, 1) Φ).1 0
def eisTerm (α : GG D n → ℝ≥0) (ω : Rep θ n T) (Φ : Sch θ m n) (g : GG D n) (s : ℂ) (γ : Cosets D n) : ℂ :=
  sect α ω Φ s (γ.rep * g)
def thetaTerm (ω : Rep θ n T) (Φ : Sch θ m n) (g : GG D n) (h : UA D T) (x : Matrix (Fin m) (Fin n) D.host.E) : ℂ :=
  (ω (g, h) Φ).1 (x.map (incA D))
def theta (ω : Rep θ n T) (Φ : Sch θ m n) (g : GG D n) (h : UA D T) : ℂ := ∑' x, thetaTerm ω Φ g h x
def FormulaAt (α : GG D n → ℝ≥0) (ω : Rep θ n T) (Φ : Sch θ m n) (g : GG D n) : Prop :=
  (∀ s : ℂ, (n : ℝ) / 2 < s.re → Summable fun γ => ‖eisTerm α ω Φ g s γ‖) ∧
  ∃ Eis : ℂ → ℂ, MeromorphicOn Eis Set.univ ∧ (∀ s : ℂ, (n : ℝ) / 2 < s.re → Eis s = ∑' γ, eisTerm α ω Φ g s γ) ∧
    AnalyticAt ℂ Eis (s0 m n) ∧
    (∀ h, Summable fun x => ‖thetaTerm ω Φ g h x‖) ∧
    ∀ (μ : Measure (UA D T)) (𝓕 : Set (UA D T)), μ.IsHaarMeasure → IsFundamentalDomain (rat D T) 𝓕 μ → μ 𝓕 = 1 →
      IntegrableOn (theta ω Φ g) 𝓕 μ ∧ Eis (s0 m n) = ∫ h in 𝓕, theta ω Φ g h ∂μ
end Weil
def FormulaFor (n : ℕ) {m : ℕ} (T : Matrix (Fin m) (Fin m) D.host.E) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (θ : InfFam D),
    IsCharAF D.host.F ψ → IsHeckeChar D χ → ResEta D χ m → IsInfFam θ →
    AllSome (IsWeil (θ := θ) (n := n) (T := T) ψ χ) fun ω =>
      ∀ α : GG D n → ℝ≥0, IsAbsLevi α →
      ∀ c : D.what₂.Tau → ℝ, IsRealPart ψ θ c →
      ∀ s : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ, (∀ τ, IsCartanInv (T.map (tauE D τ)) (s τ)) →
      ∀ Φ : Sch θ m n, Φ.1 ∈ fockSpace θ n T c s → ∀ g, FormulaAt α ω Φ g
def SiegelWeil (D : D7) : Prop :=
  ∀ (n m : ℕ) (T : Matrix (Fin m) (Fin m) D.host.E), IsHermND D.sp.cm.sig T →
    n < m → m ≤ 2 * n → n + wittIdx T < m → FormulaFor n T
example {θ : InfFam D} {m n : ℕ} {T : Matrix (Fin m) (Fin m) D.host.E} (α : GG D n → ℝ≥0) (ω : Rep θ n T)
    (Φ : Sch θ m n) (g : GG D n) : sect α ω Φ (s0 m n) g = (ω (g, 1) Φ).1 0 := by simp [sect]
end GlobalTheory.IndefiniteRowSideFullHecke.GramMatrixBlocks
end


