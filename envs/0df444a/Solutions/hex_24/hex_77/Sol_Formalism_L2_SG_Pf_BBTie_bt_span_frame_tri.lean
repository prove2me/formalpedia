-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_span_frame_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:44:59.358661+00:00
-- url     : https://prove2.me/submissions/941ec9b4-20a5-4a09-9ef8-f600ca10e6f5

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_3d.hex_7b.Thm_Formalism_L2_SG_Pf_BBTie_bt_sq_one_mem
import Theorems.hex_d4.hex_95.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_units
import Theorems.hex_26.hex_0b.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_tri
import Theorems.hex_21.hex_bb.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_step
import Theorems.hex_13.hex_98.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hD : LocDiffC D Z) {T : D.host.E} (F : FlagG (VS D) D.R.rS T)
    (sg : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (hsg : ∀ a, sg a * sg a = 1)
    (ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))
    (h1' : ∀ a b, b < a → ξ a b = 0) (h2' : ∀ a, ξ a a = 1) :
    Submodule.span (Z.M p).L.O (Set.range fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) =
      lattice₂ D Z.M p (XS D F ⊔ Submodule.span (𝓞 D.host.E) {F.z}) := by
  have e1 : (fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) =
      fun a => sg a • (frFac Z.δ p a • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) := by
    funext a; rw [mul_smul]
  have hsg' := fun a => bt_sq_one_mem Z p (hsg a)
  have hU := bt_span_units Z p sg sg (fun a => frFac Z.δ p a • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) hsg' hsg' hsg
  have h1 := bt_span_frame Z p hD F (fun _ => 1) (fun _ => one_mul 1)
  have e2 : (fun a => ((1 : (D.s.atP p).Ep) * frFac Z.δ p a) • baseChange₂ D p (F.fvec a)) =
      fun a => frFac Z.δ p a • baseChange₂ D p (F.fvec a) := by
    funext a; rw [one_mul]
  have h3 := bt_span_tri Z p (frFac Z.δ p) (bt_frFac_step Z p hD) F.fvec ξ h1' h2'
  calc Submodule.span (Z.M p).L.O (Set.range fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a))
      = Submodule.span (Z.M p).L.O (Set.range fun a => sg a • (frFac Z.δ p a • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a))) :=
        congrArg (fun f => Submodule.span (Z.M p).L.O (Set.range f)) e1
    _ = Submodule.span (Z.M p).L.O (Set.range fun a => frFac Z.δ p a • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) := hU
    _ = Submodule.span (Z.M p).L.O (Set.range fun a => frFac Z.δ p a • baseChange₂ D p (F.fvec a)) := h3
    _ = Submodule.span (Z.M p).L.O (Set.range fun a => ((1 : (D.s.atP p).Ep) * frFac Z.δ p a) • baseChange₂ D p (F.fvec a)) :=
        (congrArg (fun f => Submodule.span (Z.M p).L.O (Set.range f)) e2).symm
    _ = _ := h1
end Formalism.L2.SG.Pf.BBTie
