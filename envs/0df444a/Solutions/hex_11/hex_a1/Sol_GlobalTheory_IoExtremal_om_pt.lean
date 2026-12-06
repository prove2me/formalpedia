-- Prove2me | solution 1 for GlobalTheory.IoExtremal.om_pt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:45:53.334438+00:00
-- url     : https://prove2.me/submissions/e8c22940-c989-48d2-93ae-3beb417a8f70

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_ac.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowersStatement
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImageStatement
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslatesStatement
import Definitions.hex_da.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothVectorsIsKStableStatement
import Definitions.hex_57.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuumStatement
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitutStatement
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhatStatement
import Definitions.hex_5f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLiftStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Theorems.hex_e6.hex_5d.Thm_Formalism_IndefR_FWT_kset_uj
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_e0.hex_52.Thm_GlobalTheory_IoExtremal_det_pow
import Theorems.hex_7b.hex_dd.Thm_GlobalTheory_IoExtremal_half_one
import Theorems.hex_a6.hex_ef.Thm_GlobalTheory_IoExtremal_pureTensorO_smul
import Theorems.hex_06.hex_c8.Thm_GlobalTheory_IoExtremal_tw_one
import Theorems.hex_ed.hex_be.Thm_GlobalTheory_OrientedHeis_om_pureTensorO
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_T_fockPolynomialVector_maximalCompact_basis_substitution
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_T_maximalCompact_acts_on_realVacua_by_detPowers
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IoExtremal
variable {D : D7}
open Classical
theorem solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ)
    (kS : S.SigOK) (kT : T.SigOK) {S' : D.what₂.Tau → SPar} (M : DSModel T S')
    (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (hS : ∀ τ, IsCartanInv (gramAt D S τ) 1)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hv : ∀ τ, IsFockVacAt (heisO ψ S T) θ τ (cplxO 1 (cart M τ)) f)
    (τ : D.what₂.Tau) : ∃ (χ : Matrix (Fin T.rank) (Fin T.rank) ℂ → ℂ) (x y : ℝ),
      (∀ t : Fin T.rank → ℝ, χ (diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) =
        Complex.exp (((∑ a, (if M.ε τ a then x else y) * t a : ℝ) : ℂ) * Complex.I)) ∧
      ∀ k ∈ Formalism.REAL.Kset (M.ε τ), ∀ P, om (1, atTau θ T τ ((M.fr τ)⁻¹ * k * M.fr τ))
          (pureTensorO ψ θ S T (fun _ => 1) (cart M) BS (onb M) f P) =
        pureTensorO ψ θ S T (fun _ => 1) (cart M) BS (onb M) f
          (χ k • sub (Function.update (fun _ => 1) τ (tw (M.ε τ) k)) P) := by
  obtain ⟨x₁, x₂, y₁, y₂, h⟩ := GlobalTheory.T.maximalCompact_acts_on_realVacua_by_detPowers D ψ θ S T χS χT om hW hθ kS kT (fun _ => 1) (cart M) hS
    (GlobalTheory.Chain.VacVec.cart_isCartanInv M)
  refine ⟨fun k => ((1 / 2 : ℂ) • (1 + cart M τ) * ((M.fr τ)⁻¹ * k * M.fr τ) + (1 / 2 : ℂ) • (1 - cart M τ)).det ^ x₁ τ *
    ((1 / 2 : ℂ) • (1 - cart M τ) * ((M.fr τ)⁻¹ * k * M.fr τ) + (1 / 2 : ℂ) • (1 + cart M τ)).det ^ x₂ τ, x₁ τ, x₂ τ,
    fun t => det_pow (M.fr_unit τ) _ t _ _, fun k hk P => ?_⟩
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit τ)
  have h1 : M.fr τ * (M.fr τ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hU : (M.fr τ)⁻¹ * k * M.fr τ ∈ Formalism.QuantumDeterminants.UH (gramAt D T τ) := by
    have hk' : kᴴ * Formalism.REAL.Jm (M.ε τ) * k = Formalism.REAL.Jm (M.ε τ) := kset_uj hk
    have h3 : ((M.fr τ)⁻¹)ᴴ * (M.fr τ)ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
    show _ᴴ * _ * _ = _
    rw [← M.fr_gram τ]
    calc _ = (M.fr τ)ᴴ * (kᴴ * (((M.fr τ)⁻¹)ᴴ * (M.fr τ)ᴴ) * Formalism.REAL.Jm (M.ε τ) * (M.fr τ * (M.fr τ)⁻¹) * k) *
          M.fr τ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1, h3, Matrix.mul_one, Matrix.mul_one, hk']
  have ha : atTau θ T τ ((M.fr τ)⁻¹ * k * M.fr τ) ∈ GinfC T ∧
      compAt θ τ (mt T (atTau θ T τ ((M.fr τ)⁻¹ * k * M.fr τ))) = (M.fr τ)⁻¹ * k * M.fr τ ∧
      ∀ ρ, ρ ≠ τ → compAt θ ρ (mt T (atTau θ T τ ((M.fr τ)⁻¹ * k * M.fr τ))) = 1 :=
    GlobalTheory.PointAtPlaceHom.atTau_spec hθ T τ hU
  generalize atTau θ T τ ((M.fr τ)⁻¹ * k * M.fr τ) = g at ha ⊢
  obtain ⟨a1, a2, a3⟩ := ha
  have e1 : ∀ ρ, compAt θ ρ (mt S 1) = 1 := fun ρ => GlobalTheory.PointAtPlaceHom.infMat_one S _
  have hc : ∀ ρ, cart M ρ * compAt θ ρ (mt T g) = compAt θ ρ (mt T g) * cart M ρ := by
    intro ρ
    by_cases e : ρ = τ
    · subst e
      rw [a2]
      unfold cart
      calc _ = (M.fr ρ)⁻¹ * (Formalism.REAL.Jm (M.ε ρ) * (M.fr ρ * (M.fr ρ)⁻¹) * k) * M.fr ρ := by
            simp only [Matrix.mul_assoc]
        _ = (M.fr ρ)⁻¹ * (k * (M.fr ρ * (M.fr ρ)⁻¹) * Formalism.REAL.Jm (M.ε ρ)) * M.fr ρ := by
            rw [h1, Matrix.mul_one, Matrix.mul_one, hk.2]
        _ = _ := by simp only [Matrix.mul_assoc]
    · rw [a3 ρ e, Matrix.mul_one, Matrix.one_mul]
  have hone : ∀ ρ, (1 : Matrix (Fin T.rank) (Fin T.rank) ℂ) ∈ Formalism.REAL.Kset (M.ε ρ) := fun ρ =>
    ⟨one_mem _, by rw [Matrix.mul_one, Matrix.one_mul]⟩
  rw [(GlobalTheory.OrientedHeis.om_pureTensorO D ψ θ S T χS χT om hW hθ (fun _ => 1) (fun _ => 1) BS BS (cart M) (cart M)
      (onb M) (fun ρ => onb M ρ * Function.update (fun _ => (1 : Matrix (Fin T.rank) (Fin T.rank) ℂ)) τ k ρ) 1 g (fun ρ => by rw [e1]) hc
      (fun ρ => by rw [e1, Matrix.one_mul]) (fun ρ => ?_) f hf P).2,
    h f hf hv 1 (one_mem _) g a1 (fun ρ => by rw [e1]) hc, pureTensorO_smul, map_smul,
    GlobalTheory.T.fockPolynomialVector_maximalCompact_basis_substitution D ψ θ S T S' M BS f _ (Function.update (fun _ => 1) τ (tw (M.ε τ) k)) hW.std hθ hS hf (fun ρ => ?_)
      (fun ρ a b => ?_)]
  · congr 1
    rw [Finset.prod_eq_single τ (fun ρ _ e => ?_) (fun e => (e (Finset.mem_univ _)).elim)]
    · rw [e1, a2, (half_one _).1, (half_one _).2, _root_.one_zpow, _root_.one_zpow, mul_one, mul_one]
    · rw [e1, a3 ρ e, (half_one _).1, (half_one _).2, (half_one _).1, (half_one _).2]
      simp
  · by_cases e : ρ = τ
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact hone ρ
  · by_cases e : ρ = τ
    · subst e; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact (congrFun (congrFun (tw_one (M.ε ρ)) b) a).symm
  · by_cases e : ρ = τ
    · subst e
      rw [Function.update_self, a2, onb, Matrix.mul_assoc, h1, Matrix.mul_one]
    · rw [Function.update_of_ne e, a3 ρ e, Matrix.mul_one, Matrix.one_mul]
