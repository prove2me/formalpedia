-- Prove2me | solution 1 for GlobalTheory.FrComb.latVac_opR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:27:53.605583+00:00
-- url     : https://prove2.me/submissions/a029aba5-9025-4eb0-8f5e-104f7db3d31b

import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrComb
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.FrComb
theorem _root_.solution {A S A' : HSp D} {Λ : AddSubgroup (WO A S)} {K : WO A S → WO S A' → ℂ}
    (hK : ∀ v, IsLatVac (heisO ψ A S) Λ (fun u => K u v)) (T : Module.End ℂ (WO S A' → ℂ)) (v : WO S A') :
    IsLatVac (heisO ψ A S) Λ (fun u => T (K u) v) := by
  have key : ∀ w, (∀ v', heisO ψ A S w (fun u => K u v') = fun u => K u v') →
      heisO ψ A S w (fun u => T (K u) v) = fun u => T (K u) v := by
    intro w hw
    funext u
    have e : K u = ψ (symplOH A S u w) • K (u + w) := funext fun v' => (congrFun (hw v') u).symm
    rw [e, map_smul]
    rfl
  exact ⟨fun u hu => key _ fun v' => (hK v').1 u hu, fun e he u hu hu' => key _ fun v' => (hK v').2 e he u hu hu'⟩
end GlobalTheory.FrComb
