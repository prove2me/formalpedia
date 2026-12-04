-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI.sendsB_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:26:53.969494+00:00
-- url     : https://prove2.me/submissions/a5acc7a6-c093-4733-831f-43240afe8d6c

import Mathlib
import Definitions.hex_53.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SendsB
import Definitions.hex_36.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartialIsometryExtension
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Definitions.hex_34.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetZhatSwapUnit
import Definitions.hex_55.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIE
import Theorems.hex_d1.hex_a6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sub_add_eq
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
variable (p : PlF D) (γ : TermDef.Term D u u' F0 what₂) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (ψ : (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂))
  (β₀ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
theorem _root_.solution {m₁ m₂ : (VS D).V}
    (h₁ : baseChange₂ D p m₁ ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))
    (h₂ : baseChange₂ D p m₂ ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))
    (k₁ : baseChange₂ D p (β₀ m₁) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂)))
    (k₂ : baseChange₂ D p (β₀ m₂) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂)))
    (s₁ : SendsB Zd p γ F'₂ ψ β₀ m₁) (s₂ : SendsB Zd p γ F'₂ ψ β₀ m₂) : SendsB Zd p γ F'₂ ψ β₀ (m₁ + m₂) := by
  intro hm hm₂
  have e1 : (⟨baseChange₂ D p (m₁ + m₂), hm⟩ : ↥((locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))) =
      ⟨baseChange₂ D p m₁, h₁⟩ + ⟨baseChange₂ D p m₂, h₂⟩ :=
    sub_add_eq h₁ h₂ hm ((baseChange₂ D p).map_add m₁ m₂)
  have e2 : (⟨baseChange₂ D p (β₀ (m₁ + m₂)), hm₂⟩ : ↥((locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂)))) =
      ⟨baseChange₂ D p (β₀ m₁), k₁⟩ + ⟨baseChange₂ D p (β₀ m₂), k₂⟩ :=
    sub_add_eq k₁ k₂ hm₂ (by rw [LinearEquiv.map_add, (baseChange₂ D p).map_add])
  have f1 : (locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p (m₁ + m₂), hm⟩ =
      (locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p m₁, h₁⟩ + (locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p m₂, h₂⟩ :=
    (congrArg _ e1).trans (LinearMap.map_add _ _ _)
  have f2 : (locH Zd p).mkW (locF' Zd p F'₂) ⟨baseChange₂ D p (β₀ (m₁ + m₂)), hm₂⟩ =
      (locH Zd p).mkW (locF' Zd p F'₂) ⟨baseChange₂ D p (β₀ m₁), k₁⟩ +
        (locH Zd p).mkW (locF' Zd p F'₂) ⟨baseChange₂ D p (β₀ m₂), k₂⟩ :=
    (congrArg _ e2).trans (LinearMap.map_add _ _ _)
  exact ((congrArg ψ f1).trans (LinearEquiv.map_add ψ _ _)).trans
    ((congrArg₂ (· + ·) (s₁ h₁ k₁) (s₂ h₂ k₂)).trans f2.symm)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
