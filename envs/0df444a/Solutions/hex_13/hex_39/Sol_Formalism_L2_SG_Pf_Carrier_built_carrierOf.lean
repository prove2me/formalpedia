-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.built_carrierOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:30:53.144015+00:00
-- url     : https://prove2.me/submissions/420b157f-d346-418d-8835-bf91d257a213

import Mathlib
import Definitions.hex_7e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergy
import Definitions.hex_39.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
attribute [instance] CarrierIn.pN CarrierIn.pI CarrierIn.qN CarrierIn.qI CarrierIn.pF CarrierIn.qF
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier
theorem _root_.solution (I : CarrierIn X u u') (Mo : ModelsFor (sOf I))
    (hsg : ∀ v, I.sg v = Formalism.FourierDecayAlt.M.sgn (Formalism.FourierDecayAlt.D.parOf (sOf I) v) ((sOf I).l + 1))
    (hrest : Formalism.FourierDecayAlt.C6.IsCut0 I.χ ∧ ∀ v,
      Formalism.FourierDecayAlt.D.TowerNormalised (I.T v) ∧ Formalism.FourierDecayAlt.D.IsBaseFrame (I.T v).base (I.ν' v) (I.m₀ v) ∧
      Formalism.FourierDecayAlt.Q.IsPlace (Formalism.FourierDecayAlt.D.parOf (sOf I) v) (I.T v).base.z (I.T v).base.z' (I.T v).base.π (I.T v).base.π' ∧
      (∀ m : ℕ, Formalism.FourierDecayAlt.B.InCC I.A₀ m (I.fc v)) ∧
      ∀ Y : ℝ, ∀ g ∈ Formalism.FourierDecayAlt.B.GV I.G.k I.G.r, Formalism.FourierDecayAlt.Q.CV I.G.k I.G.r (Y : ℂ) (I.fc v) g =
        (((sOf I).P v Y : ℝ) : ℂ) • I.fc v g) :
    (CarrierOf I Mo).Built := by
  refine ⟨hrest.1, fun v => ⟨?_, (hrest.2 v).1, (hrest.2 v).2.1, (hrest.2 v).2.2.1,
    (hrest.2 v).2.2.2.1, (hrest.2 v).2.2.2.2⟩⟩
  exact congrArg (fun t => Formalism.FourierDecayAlt.D.componentFamilySetting_ofSetting (I.T v) (I.fc v) I.χ t (I.ν' v) (I.m₀ v) (I.top v)
    ((I.G.g1 * I.G.g2 : ℕ) : ℝ) (Formalism.FourierDecayAlt.S6.rd D.host.E) 1) (hsg v)
end Formalism.L2.SG.Pf.Carrier
