-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.determinant_capelli_from_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:44:23.775897+00:00
-- url     : https://prove2.me/submissions/ab49f350-c491-46ea-a564-faf57155828e

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_37.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_TJM_apply
import Theorems.hex_7c.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx8_MJT_apply
import Theorems.hex_e8.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx8_loc_capLft
import Theorems.hex_9e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_exists
import Theorems.hex_73.hex_cd.Thm_Formalism_FourierDecayAlt_P_Qx8_TV_comp
import Theorems.hex_a0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Qx8_restriction_irrelevant_double_level_operator
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx8_isRTT_of_entries
import Theorems.hex_70.hex_83.Thm_Formalism_FourierDecayAlt_P_Qx8_J_apply
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Q.DetCoreFromSteps := by
  intro hR hQ hDH hRT hLT hP hT Wp Wq _ _ _ _ _ _ P z z' π π' D hPl hD J hJ g hg Y c d
  obtain ⟨hOK, hz, hz', hTz, hTz', hπ, hπ'⟩ := id hPl
  obtain ⟨-, hrep, hcont, -, -, hcap⟩ := id hπ
  obtain ⟨-, hrep', hcont', -, -, hcap'⟩ := id hπ'
  have hTpos : 0 < Tz P.k P.r z := by rw [hTz]; exact hOK.T_pos
  have hTpos' : 0 < Tz P.k P.r z' := by rw [hTz']; exact hOK.T'_pos
  obtain ⟨Bs, hBs⟩ := frame_exists hz hTpos
  obtain ⟨Bs', hBs'⟩ := frame_exists hz' hTpos'
  set t := TV (π := π) (π' := π') hT hP hz hz' hD with ht
  set QQ : ℂ → Matrix (Fin 2) (Fin 2) (Module.End ℂ (FFV P.k P.r z z' π π' (Fin.last P.r) D)) :=
    fun Y => Matrix.of (t Y) with hQQ
  have hrtt : W.IsRTT QQ := by
    apply isRTT_of_entries
    intro u v a b c d
    apply LinearMap.ext
    intro Φ
    apply FFV_ext
    intro x hx
    simp only [hQQ, Matrix.of_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply]
    rw [ht, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hx, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hx,
      TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hx, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hx]
    exact hR P.k P.r (Fin.last P.r) Wp Wq z z' π π' D hz hz' hD _ Φ.2.1 x hx u v a b c d
  obtain ⟨qh, h1, h2, -⟩ := hQ _ QQ hrtt Y

  have hqh : qh = M.qC P Y • 1 := by
    have e := congrFun (congrFun h1 0) 1
    rw [TJM_apply, Matrix.smul_apply, J_apply] at e
    have e1 : epsJ 0 1 = 1 := by simp [epsJ]
    rw [e1, map_one, smul_eq_mul, mul_one] at e
    rw [← e]
    apply LinearMap.ext
    intro Φ
    apply FFV_ext
    intro x hx
    simp only [hQQ, Matrix.of_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, Module.End.one_apply]
    rw [ht, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hx, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hx]
    have hdh := hDH _ P.k P.r z z' D (Φ : Mx P.k P.r → (Wq →L[ℂ] Wp)) hz hz' hTpos hTpos' hD.1 Φ.2.1.1 Bs Bs' hBs
      hBs' x hx Y
    unfold qhat at hdh
    rw [hdh]
    set w : ℂ := Y + (P.k : ℂ) / 2 with hw
    set c' : ℂ := ∏ i ∈ Finset.Icc 1 P.k, (w - (P.k : ℂ) / 2 + 1 / 2 + (P.u' i : ℂ)) with hc'
    set c₀ : ℂ := ∏ i ∈ Finset.Icc 1 P.k, (w - (P.k : ℂ) / 2 + 1 / 2 + (P.u i : ℂ)) with hc₀
    have hA : ∀ y ∈ Glev P.k P.r (Fin.last P.r) ∩ D,
        capR P.k P.r Bs' w (Φ : Mx P.k P.r → (Wq →L[ℂ] Wp)) y = (c' • (Φ : Mx P.k P.r → (Wq →L[ℂ] Wp))) y := by
      intro y hy
      ext v
      rw [hRT Wp Wq P.k P.r P.k z z' π π' D hz hz' hD hrep' hcont' _ Φ.2.1 y hy Bs' hBs' w v, hcap' Bs' hBs' w v,
        map_smul]
      rfl
    have hB : capLft P.k P.r Bs w (c' • (Φ : Mx P.k P.r → (Wq →L[ℂ] Wp))) x =
        c₀ • (c' • (Φ : Mx P.k P.r → (Wq →L[ℂ] Wp))) x := by
      ext v
      rw [hLT Wp Wq P.k P.r P.k z z' π π' D hz hz' hD hrep hcont _ (FFl_smul Φ.2.1 c') x hx Bs hBs w v,
        hcap Bs hBs w _]
      rfl
    rw [loc_capLft hD.1 Bs hBs.1 w _ _ hA x hx, hB, Pi.smul_apply, smul_smul, smul_smul]
    congr 1
    rw [hc', hc₀, hw, M.qC, hTz, hTz', Finset.prod_mul_distrib]
    have e2 : ∀ a : ℂ, Y + (P.k : ℂ) / 2 - (P.k : ℂ) / 2 + 1 / 2 + a = Y + 1 / 2 + a := fun a => by ring
    simp only [e2]
    push_cast
    ring
  set Φ := cutV hD J hJ with hΦ
  constructor
  · have e := congrFun (congrFun h1 c) d
    rw [TJM_apply, Matrix.smul_apply, J_apply, hqh, smul_eq_mul, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
      one_mul] at e
    have e' := congrFun (congrArg (fun (Ψ : FFV P.k P.r z z' π π' (Fin.last P.r) D) =>
      (Ψ : Mx P.k P.r → (Wq →L[ℂ] Wp))) (LinearMap.congr_fun e Φ)) g
    simp only [hQQ, Matrix.of_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, Module.End.one_apply] at e'
    rw [ht, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hg, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hg, hΦ,
      restriction_irrelevant_double_level_operator hT hP hz hz' hD _ _ _ _ _ _ hJ hg, restriction_irrelevant_double_level_operator hT hP hz hz' hD _ _ _ _ _ _ hJ hg,
      cutV_apply hD J hJ hg] at e'
    exact e'
  · have e := congrFun (congrFun h2 c) d
    rw [MJT_apply, Matrix.smul_apply, J_apply, hqh, smul_eq_mul, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
      one_mul] at e
    have e' := congrFun (congrArg (fun (Ψ : FFV P.k P.r z z' π π' (Fin.last P.r) D) =>
      (Ψ : Mx P.k P.r → (Wq →L[ℂ] Wp))) (LinearMap.congr_fun e Φ)) g
    simp only [hQQ, Matrix.of_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, Module.End.one_apply] at e'
    rw [ht, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hg, TV_comp hT hP hz hz' hD _ _ _ _ _ _ Φ hg, hΦ,
      restriction_irrelevant_double_level_operator hT hP hz hz' hD _ _ _ _ _ _ hJ hg, restriction_irrelevant_double_level_operator hT hP hz hz' hD _ _ _ _ _ _ hJ hg,
      cutV_apply hD J hJ hg] at e'
    exact e'
end Formalism.FourierDecayAlt.P
