-- Prove2me | solution 2 for GlobalTheory.GalLift.BaseEquiv.reading_actG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:27.947829+00:00
-- url     : https://prove2.me/submissions/1e709550-cc7f-49a6-890c-fd7706595315

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_04.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftEquivarianceWeilModelStatement
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelsEvaluateFirst
import Theorems.hex_f8.hex_1f.Thm_GlobalTheory_GalLift_BaseEquiv_alg_step
import Theorems.hex_12.hex_48.Thm_GlobalTheory_GalLift_BaseEquiv_ev_base
import Theorems.hex_4b.hex_eb.Thm_Formalism_IndefR_FWT_base_embedding_good
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_8e.Thm_GlobalTheory_T_lift_equivariance_weil_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
open GlobalTheory GlobalTheory.GalLift GlobalTheory.GalLift.BaseEquiv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κw : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
namespace GlobalTheory.GalLift.BaseEquiv
theorem _root_.solution (F : Face D A) (hc : R.Char F) (fw : FWTie T R κw v₀) (i : Fin D.R.m) (hev : fw.Evaluates)
    (hinj : EvInj T R v₀) (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0))
    (hE : (O i).EquivAt (κw i) (T.cE ((i : ℕ) + 1) (O i).s0)) (g : G) (f : Cu T κw i) :
    ∃ f₁ : Cu T κw i, (f₁ : T.R ((i : ℕ) + 1)) = actG (O i) g (f : T.R ((i : ℕ) + 1)) ∧
      fw.jK i (sg0 D A) f₁ =
        D.what₂.embLL (((R.FW i).chi g : D.what₂.LLˣ) : D.what₂.LL) • R.gW i (sg0 D A) g (fw.jK i (sg0 D A) f) := by
  have ht := GlobalTheory.T.lift_equivariance_weil_model R F hc i
  have hk := ht.1 g
  obtain ⟨k, hk⟩ := hk
  have hq := hE g k hk (f : T.R ((i : ℕ) + 1)) f.2
  refine ⟨⟨_, hq.1⟩, rfl, hinj i (sg0 D A) (base_embedding_good T R fw.alg_eq fw.laws.pins.2.2.1) (funext fun h => ?_)⟩
  have h1 := ev_base T R κw v₀ fw i hev O ⟨_, hq.1⟩ h
  have h2 := ev_base T R κw v₀ fw i hev O f (h * k)
  have h3 := (ht.2 (sg0 D A)).1 g k hk (fw.jK i (sg0 D A) f) (v₀ i (sg0 D A)) h
  have h4 := (hq.2 h).trans (congrArg (· * _) (hc.grp.chiW i g).symm)
  have h5 := alg_step h1 h4 (h3.trans h2)
  refine h5.trans ?_
  exact (congrFun (congrArg (fun y => y (v₀ i (sg0 D A))) (map_smul (R.HW i (sg0 D A)).e _ _)) h).symm
end GlobalTheory.GalLift.BaseEquiv
