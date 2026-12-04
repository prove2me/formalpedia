-- Prove2me | solution 1 for Formalism.IndefR.Eqv.om_md
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:15:44.757845+00:00
-- url     : https://prove2.me/submissions/2c14433a-918e-4192-b53e-885cbdd3801e

import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
import Theorems.hex_a0.hex_fc.Thm_Formalism_IndefR_Eqv_md_fun_succ
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b3.hex_19.Thm_Formalism_IndefR_Eqv_actO_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hω : IsWeilDatumO ψ S T χS χT om)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (L : (Fin k → ℝ) →+ WO S T) (hL : IsRealFrame L) (g : GA D S)
    (h : GA D T) :
    ∀ (n : ℕ) (v : Fin n → (Fin k → ℝ)) (r : ℝ) (a : Fin k → ℝ),
      om (g, h) (fun y => md (Gf ψ ((actOAdd g⁻¹ h⁻¹).comp L) f y) n v r a) =
        fun x => md (Gf ψ L (om (g, h) f) x) n v r a
  | 0, v, r, a => by
    show om (g, h) (heisO ψ S T (actO S T g⁻¹ h⁻¹ (L a)) f) = heisO ψ S T (L a) (om (g, h) f)
    rw [hω.om_heis g h _ f hf, actO_inv]
  | n + 1, v, r, a => by
    rw [md_fun_succ, md_fun_succ (fun x => Gf ψ L (om (g, h) f) x), map_smul, map_add, map_smul,
      solution hω hf L hL g h n, solution hω hf L hL g h n]
end Formalism.IndefR.Eqv
