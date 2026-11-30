-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_A_cube_mem__5fbdb2892e97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:04:21.80608+00:00
-- url     : https://prove2.me/submissions/0d76ad9d-d3e7-4505-b2e8-028395cd6430

import Definitions.hex_3c.hex_a5.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementQ
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_f0.hex_fd.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DifferenceLinearCoeff
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_5c.hex_44.Thm_Formalism_L2_Th1_A_Q1_X_cc
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_16.hex_cf.Thm_Formalism_L2_Th1_A_Q1_second
import Theorems.hex_3c.hex_c7.Thm_Formalism_ELL_FormalGroupPointsHom_hasSubst2
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_21.hex_28.Thm_Formalism_L2_Th1_A_CubeR_hasSubst2
import Theorems.hex_bc.hex_4b.Thm_Formalism_L2_Th1_A_CubeR_iSer_subst_cc
import Theorems.hex_fc.hex_61.Thm_Formalism_L2_Th1_A_CubeR_map_cubic_lhs
import Theorems.hex_2d.hex_b5.Thm_Formalism_L2_Th1_A_CubeR_map_cubic_sum
import Theorems.hex_dd.hex_fa.Thm_Formalism_L2_Th1_A_CubeR_map_diff2
import Theorems.hex_45.hex_86.Thm_Formalism_L2_Th1_A_CubeR_map_quadratic_lhs
import Theorems.hex_1b.hex_75.Thm_Formalism_L2_Th1_A_CurveSer_map_iSer
import Theorems.hex_c4.hex_75.Thm_Formalism_L2_Th1_A_Fgl1_fgl_map
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_37.hex_a9.Thm_Formalism_L2_Th1_A_cubeThreeR
import Theorems.hex_47.hex_dd.Thm_Formalism_L2_Th1_A_cubeTwoR
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e0.hex_8c.Thm_Formalism_L2_Th1_A_divSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Q1 CubeR
namespace Formalism.L2.Th1.A
theorem _root_.solution : CubeMem.{u} := by
  intro R _ W S h1 h2 h3 h4 h6
  let WS : WeierstrassCurve S := ⟨⟨W.a₁, h1⟩, ⟨W.a₂, h2⟩, ⟨W.a₃, h3⟩, ⟨W.a₄, h4⟩, ⟨W.a₆, h6⟩⟩
  have hW : WS.map S.subtype = W := by ext <;> rfl
  have mem : ∀ {σ : Type} (c : MvPowerSeries σ S) (d : σ →₀ ℕ),
      MvPowerSeries.coeff d (MvPowerSeries.map S.subtype c) ∈ S := by
    intro σ c d
    rw [MvPowerSeries.coeff_map]
    exact (MvPowerSeries.coeff d c).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h⟩ := cubeTwoR S WS
    refine ⟨MvPowerSeries.map S.subtype c, mem c, ?_, ?_⟩
    · rw [MvPowerSeries.constantCoeff_map, hc, map_neg, map_one]
    · have := congrArg (MvPowerSeries.map S.subtype) (show lhs2 WS = c * fgl WS * diff2 WS from h)
      rw [map_mul, map_mul, map_quadratic_lhs, map_diff2, Fgl1.fgl_map, hW] at this
      exact this
  · obtain ⟨e, he, h⟩ := cubeThreeR S WS
    refine ⟨MvPowerSeries.map S.subtype e, mem e, ?_, ?_⟩
    · rw [MvPowerSeries.constantCoeff_map, he, map_neg, map_one]
    · have := congrArg (MvPowerSeries.map S.subtype)
        (show lhs3 WS = e * sum3 WS * (MvPowerSeries.X 0 - MvPowerSeries.X 1)
          * (MvPowerSeries.X 0 - MvPowerSeries.X 2) * (MvPowerSeries.X 1 - MvPowerSeries.X 2) from h)
      simp only [map_mul, map_sub, map_cubic_lhs, map_cubic_sum, MvPowerSeries.map_X, hW] at this
      exact this
  · obtain ⟨n₁, h0, h⟩ := first WS
    have hi := iSer_subst_cc WS (X_cc (R := S) 0)
    have hs := hasSubst2 (X_cc (R := S) 1) hi
    have h' := second WS h
    refine ⟨MvPowerSeries.map S.subtype n₁, MvPowerSeries.map S.subtype (n₁.subst
      ![(U₂ : MvPowerSeries (Fin 2) S), (iSer WS).subst (U₁ : MvPowerSeries (Fin 2) S)]),
      mem _, mem _, ?_, ?_, ?_, ?_⟩
    · rw [MvPowerSeries.constantCoeff_map, h0, map_one]
    · rw [MvPowerSeries.constantCoeff_map, cc_subst hs (Fin.forall_fin_two.2 ⟨X_cc 1, hi⟩), h0,
        map_one]
    · have := congrArg (MvPowerSeries.map S.subtype) h
      rw [map_mul, map_sub, map_diff2, MvPowerSeries.map_X, MvPowerSeries.map_X, hW] at this
      exact this
    · have := congrArg (MvPowerSeries.map S.subtype) h'
      rw [map_mul, map_sub, Fgl1.fgl_map, PowerSeries.map_subst (HasSubst.X 0), CurveSer.map_iSer,
        MvPowerSeries.map_X, MvPowerSeries.map_X, hW] at this
      exact this
  · rintro n ⟨h, hh, hn⟩ k
    have hu : IsUnit ((n : ℤ) : S) := by
      refine IsUnit.of_mul_eq_one (⟨h, hh⟩ : S) ?_
      apply Subtype.ext
      simpa using hn
    have := (divSpec.{u, u} S WS n hu).2.2.2.2.1 R S.subtype
    rw [hW] at this
    rw [← this, coeff_map]
    exact (coeff k (divSer WS n)).2
end Formalism.L2.Th1.A
