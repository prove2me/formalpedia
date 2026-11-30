-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.stepPairG_of_fwd_bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:13.654419+00:00
-- url     : https://prove2.me/submissions/c209c815-2254-4304-83d5-98c0335a6c5f

import Definitions.hex_3a.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_PairGSteps
import Definitions.hex_79.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_GsLinSpec
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
import Definitions.hex_3f.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_StepsL
import Definitions.hex_d2.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LiftRepMem
import Definitions.hex_9b.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleG
import Theorems.hex_52.hex_48.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_kap_eq
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq
import Theorems.hex_fe.hex_8a.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_elim_eta
import Theorems.hex_c1.hex_ca.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lam_keep
import Theorems.hex_08.hex_cf.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_mk_elim
import Theorems.hex_fd.hex_e1.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_eta_nzd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution (hf : FwdEx) (hb : BwdEx) : StepPairG := by
  intro E _ O cj hcj hO r T T' hT hT' hcT hcT' Z₁ Z₂ hu₁ hu₂ hrel hG₁ hG₂
  let t : O := ⟨T, hT⟩
  let t' : O := ⟨T', hT'⟩
  have hk : kap O Z₂ = kap O Z₁ := kap_eq O Z₁ Z₂ hu₁ hu₂ hrel
  have hη₂ : EtaNZD O cj Z₂ (t : E) (t' : E) := fun u h => eta_nzd O cj hcj Z₂ hu₂ T T' hG₂ u h
  have hf' := hf E O cj hcj hO r t t' hcT hcT' Z₁ Z₂ hu₁ hu₂ hk hG₁ hG₂
  have hb' := hb E O cj hcj hO r t t' hcT hcT' Z₁ Z₂ hu₁ hu₂ hk hG₁ hG₂
  choose F hF using hf'
  choose B hBmem hB using hb'
  have lamP : ∀ (p : PairSet O cj hO Z₁ Z₂) (m : MbMod Z₁),
      lamLQ O Z₂ hu₂ (p.1.1 m) = lamLQ O Z₁ hu₁ m := by
    intro p m
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨y₂, hy₂⟩ := Submodule.Quotient.mk_surjective _ (p.1.1 (Submodule.Quotient.mk y))
    rw [← hy₂]
    exact lam_keep O hu₁ hu₂ p.1.1.toLinearMap p.2.1.1 y y₂ hy₂.symm
  have lamSP : ∀ (p : PairSet O cj hO Z₁ Z₂) (m : MbMod (cjT O cj hO Z₁)),
      lamSQ O cj hO Z₂ hu₂ (p.1.2 m) = lamSQ O cj hO Z₁ hu₁ m := by
    intro p m
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨y₂, hy₂⟩ := Submodule.Quotient.mk_surjective _ (p.1.2 (Submodule.Quotient.mk y))
    rw [← hy₂]
    exact p.2.2.1 y y₂ hy₂.symm
  refine Nat.card_congr
    { toFun := fun θ => F θ.1 θ.2
      invFun := fun p => ⟨B p, hBmem p⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨θ, hθ⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro d
    obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    show B (F θ hθ) (Submodule.Quotient.mk Y) = θ (Submodule.Quotient.mk Y)
    rw [elim_eta O Y, mk_elim O cj hO Z₁ t t', map_add, map_add, (hB _).1, (hB _).2, (hF θ hθ).1,
      (hF θ hθ).2]
  · intro p
    set q := F (B p) (hBmem p)
    have hq := hF (B p) (hBmem p)
    apply Subtype.ext
    refine Prod.ext (LinearEquiv.ext fun m => ?_) (LinearEquiv.ext fun m => ?_)
    · refine uniqL O cj hO Z₂ hu₂ t t' hη₂ _ _ ?_ ?_
      · show iL O cj hO Z₂ t t' (q.1.1 m) = iL O cj hO Z₂ t t' (p.1.1 m)
        rw [← hq.1, (hB p).1]
      · show lamLQ O Z₂ hu₂ (q.1.1 m) = lamLQ O Z₂ hu₂ (p.1.1 m)
        rw [lamP, lamP]
    · refine uniqR O cj hO Z₂ hu₂ t t' hη₂ _ _ ?_ ?_
      · show iR O cj hO Z₂ t t' (q.1.2 m) = iR O cj hO Z₂ t t' (p.1.2 m)
        rw [← hq.2, (hB p).2]
      · show lamSQ O cj hO Z₂ hu₂ (q.1.2 m) = lamSQ O cj hO Z₂ hu₂ (p.1.2 m)
        rw [lamSP, lamSP]
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
