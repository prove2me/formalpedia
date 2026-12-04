-- Prove2me | Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:56.018279+00:00
-- url     : https://prove2.me/theorems/be0055e5-61d8-50f8-831c-88e926d8c844
-- title:
--   To Term Act
-- statement:
--   Definitions and structural lemmas for To Term Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ToTermAct.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KernelOfEmbedding
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
import Theorems.hex_7f.hex_a0.Thm_Formalism_L2_SG_NormCut_ratLink_incl
import Theorems.hex_e6.hex_37.Thm_Formalism_L2_SG_Pf_Act_inclCrd_inj
import Theorems.hex_bd.hex_c6.Thm_Formalism_L2_SG_Pf_LatDictK_ratLink_incl
import Theorems.hex_3d.hex_0a.Thm_Formalism_L2_SG_Pf_SatGramActL_betaLift_holds
import Theorems.hex_6e.hex_da.Thm_Formalism_L2_SG_Pf_SatGramActR_autFConjN_holds
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.unitaryCongruence
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Act
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem eq_isoG {g : Gam X u'} {β : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X (g : X.B.I.GA) β) :
    β = Formalism.L2.SG.Pf.Act.isoG g := by
  apply LinearEquiv.ext
  intro y
  apply Formalism.L2.SG.Pf.Act.inclCrd_inj
  rw [Formalism.L2.SG.Pf.Act.isoG_spec, ← Formalism.L2.SG.Pf.LatDictK.ratLink_incl X hx y]
theorem kB_mem (q : {Λ // Λ ∈ Y.what₂ u'}) (γ : Formalism.L2.SG.Pf.Act.GamL (Y.cs u') q) :
    Formalism.L2.SG.Pf.SatGramActL.kB (Y.cs u') q.1 γ.1 ∈ X.B.I.Kset := by
  unfold Formalism.L2.SG.Pf.SatGramActL.kB
  rw [Formalism.L2.SG.Pf.Act.aK_eq]
  exact γ.2
variable (Y) in

theorem isoG_lift (q : {Λ // Λ ∈ Y.what₂ u'}) (γ : Formalism.L2.SG.Pf.Act.GamL (Y.cs u') q) :
    RatLink X (γ.1 : X.B.I.GA) (Formalism.L2.SG.Pf.Act.isoG γ.1) ∧
      Formalism.L2.SG.Pf.Act.isoG γ.1 ∈ Formalism.L2.SG.Saturated.AutF q.1 (lf D (X.Fu u')) := by
  obtain ⟨β, hx, hβ⟩ :=
    Formalism.L2.SG.Pf.SatGramActL.betaLift_holds D X u' (Y.what₂ u') (Y.cs u') q.1 q.2 γ.1 (kB_mem q γ)
  have e := eq_isoG hx
  subst e
  exact ⟨hx, hβ⟩
variable (Y) in

def act (q : {Λ // Λ ∈ Y.what₂ u'}) (γ : Formalism.L2.SG.Pf.Act.GamL (Y.cs u') q) (t : TT Y u u') : TT Y u u' :=
  Formalism.L2.SG.Pf.SatGramActR.tmap (γ.1 : X.B.I.GA) (Formalism.L2.SG.Pf.Act.isoG γ.1)
    Formalism.L2.SG.Pf.SatGramActR.autFConjN_holds (isoG_lift Y q γ).1 t
end Act
end Formalism.L2.SG.Pf.KernelOfEmbedding


