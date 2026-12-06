-- Prove2me | solution 1 for GlobalTheory.Ker.om_Th_vac
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:17:19.704737+00:00
-- url     : https://prove2.me/submissions/23e982c1-af5f-468c-a490-65e594de2916

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNorm
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLineStatement
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransportStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectorsStatement
import Definitions.hex_7d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InnerProductTranslatedVacuaEqGaussianKernelStatement
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinitePointsCarryLatticeVacuumToMovedVacuum
import Theorems.hex_60.hex_74.Thm_GlobalTheory_Ker_ScalarProduct_ip_basic
import Theorems.hex_ae.hex_f7.Thm_GlobalTheory_Ker_ipO_Th_self_eq
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_be.hex_07.Thm_GlobalTheory_T_completedTensorLattice_lattice_vacuum_transport
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_T_fockPolynomialVector_testTheta_zero_eq_thetaSeries
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_T_latticeVacua_tensor_correspond_line
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
import Theorems.hex_11.hex_a0.Thm_GlobalTheory_T_weakWeilRep_carries_derivatives_vacua_fockVectors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker
theorem solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om → ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ Λ' ∈ Vset D.host.E S.rank M, ∀ L L' : Lt D.host.E T.rank, SelfD C.X L → SelfD C.X L' → ∀ h ∈ GfC S, ∀ g ∈ GfC T, IsMov (fmtC S h) Λ Λ' → IsMov (fmt T g) L L' → ∀ v v', IsVac C.X C.bas w (tens Λ L) v → IsVac C.X C.bas w (tens Λ' L') v' → ∀ B, C.IsB B → ∃ c : ℂ, ‖c‖ = 1 ∧ om (h, g) (C.Th (C.xB B) v) = c • (C.Th (C.xB B) v') := by
  intro D S T C om hom w hwi hw1 hw2 M Λ hΛ Λ' hΛ' L L' hL hL' h hh g hg hmS hmT v v' hv hv' B hB
  have hBB := (GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB
  have hx : C.xB B ∈ C.X.dom := hBB.2.1
  have hfix : C.mvB g B = B := (hBB.2.2.2.2.2 g).2.2.1 hg
  set f := C.Th (C.xB B) v with hf
  set f' := C.Th (C.xB B) v' with hf'
  have hfT : C.IsTh f := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C _ hx v hv.1).1.1
  have hfT' : C.IsTh f' := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C _ hx v' hv'.1).1.1

  have hLat : IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f :=
    ((GlobalTheory.T.latticeVacua_tensor_correspond_line D S T C w hwi hw1 hw2 M Λ hΛ L hL).1 _ hx v hv.1).2 hv.2.2
  have hLat' : IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ' L')) (om (h, g) f) :=
    (GlobalTheory.T.completedTensorLattice_lattice_vacuum_transport D S T C h g Λ Λ' L L' hmS hmT).2 om hom f hfT hLat
  have hTh : C.IsTh (om (h, g) f) := hom.om_pres (h, g) f hfT
  have hFock : C.IsFock B (om (h, g) f) := by
    have h1 := ((GlobalTheory.T.weakWeilRep_carries_derivatives_vacua_fockVectors D S T C om hom h g f hfT).2 B hB).1
      ((GlobalTheory.T.fockPolynomialVector_testTheta_zero_eq_thetaSeries D S T C).2 B hB v hv.1).1
    rwa [hfix] at h1
  obtain ⟨t, ht⟩ :=
    (GlobalTheory.T.latticeVacua_tensor_correspond_line D S T C w hwi hw1 hw2 M Λ' hΛ' L' hL').2 B hB v' hv' _ hTh hFock hLat'

  obtain ⟨⟨μ, 𝓕, hμ⟩, hip⟩ := ScalarProduct.ip_basic D S T C
  have hsame : ipO μ 𝓕 f f = ipO μ 𝓕 f' f' :=
    ipO_Th_self_eq D S T C μ 𝓕 hμ _ hx v v' hv.1 hv'.1 (by rw [hv.2.1, hv'.2.1])
  have hom_eq : ipO μ 𝓕 (om (h, g) f) (om (h, g) f) = ipO μ 𝓕 f f :=
    ((hip μ 𝓕 hμ f hfT).2.2.2 f hfT).2.2.2.2.2 om hom (h, g)
  have hsc : ipO μ 𝓕 (t • f') (t • f') = t * conj t * ipO μ 𝓕 f' f' := by
    simp only [ipO, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← integral_const_mul]
    congr 1
    ext y
    ring
  by_cases h0 : ipO μ 𝓕 f' f' = 0
  · have hz' : f' = 0 := (hip μ 𝓕 hμ f' hfT').2.1 h0
    have hz : f = 0 := (hip μ 𝓕 hμ f hfT).2.1 (hsame.trans h0)
    refine ⟨1, by simp, ?_⟩
    rw [hz, hz', map_zero, smul_zero]
  · refine ⟨t, ?_, ht⟩
    have h2 : t * conj t = 1 := by
      have := hom_eq
      rw [ht, hsc, hsame] at this
      exact (mul_left_eq_self₀.mp this).resolve_right h0
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
    have h3 : ‖t‖ ^ 2 = 1 := by exact_mod_cast h2
    have h4 : 0 ≤ ‖t‖ := norm_nonneg t
    nlinarith [sq_nonneg (‖t‖ - 1), sq_nonneg (‖t‖ + 1)]
