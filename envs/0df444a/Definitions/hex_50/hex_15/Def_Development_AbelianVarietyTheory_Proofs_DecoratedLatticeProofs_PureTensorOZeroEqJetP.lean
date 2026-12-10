-- Prove2me | Definitions.hex_50.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOZeroEqJetP
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOZeroEqJetP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T14:01:33.143349+00:00
-- url     : https://prove2.me/theorems/50152504-ccf7-5f4a-a7e3-8c6ca2bc5415
-- title:
--   Pure Tensor OZero Eq Jet P
-- statement:
--   Definitions and structural lemmas for Pure Tensor OZero Eq Jet P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PureTensorOZeroEqJetP.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_2c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianTwistedRealReadingEntireAndInjectiveStatement
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FoldrHolDEqIteratedFDeriv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdForm.JetRead
open Complex
open scoped ComplexConjugate
section Pure
variable {ι : Type} [Fintype ι] {a b : ℕ}
def pr (z U : VCx ι a b) : ℂ := ∑ τ, ∑ i, ∑ j, z τ i j * conj (U τ i j)
def gs (sc : ℝ) (z : VCx ι a b) : ℂ := cexp (-((Real.pi : ℂ) / 2 * HV sc z z))
end Pure
section Adelic
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
def zW (θ : InfFam D) (S T : HSp D) (δ : ℂ) (w : WO S T) : VCx D.what₂.Tau S.rank T.rank := -δ • piW θ T S w
def ux (τ : D.what₂.Tau) (u : Matrix (Fin T.rank) (Fin S.rank) ℂ) : VCx D.what₂.Tau S.rank T.rank :=
  fun τ' i j => if τ' = τ then u i j else 0
end Adelic
section Form
variable {D : D7} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
end Form
section Step
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
def lamU (D : D7) {ι : Type} [Fintype ι] {a b : ℕ} (δ : ℂ) (U z : VCx ι a b) : ℂ :=
  2 * Real.pi * ((Real.sqrt D.host.d)⁻¹ : ℝ) * conj (pr z U / δ)
end Step
section Crea
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
def cK (D : D7) : ℂ := ((Real.sqrt (2 * Real.pi * (Real.sqrt D.host.d)⁻¹) : ℝ) : ℂ)⁻¹
def dOp (D : D7) {ι : Type} [Fintype ι] {a b : ℕ} (δ : ℂ) (l : DVar ι a b) (Φ : VCx ι a b → ℂ) (z : VCx ι a b) : ℂ :=
  lamU D δ (coordX l) z * Φ z +
    (1 / 2 : ℂ) * (fderiv ℝ Φ z (-δ • coordX l) - I * fderiv ℝ Φ z (I • (-δ • coordX l)))
end Crea
section Main
variable {D : D7}
end Main
end GlobalTheory.AdForm.JetRead


