-- Prove2me | solution 2 for GlobalTheory.TiedUnif.chi_eq_chiTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:24.203318+00:00
-- url     : https://prove2.me/submissions/d1e08ff2-a57f-4485-91fb-e30c5c4906da

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (hc : R.grp_chiW) (i : Fin D.R.m) : (R.FW i).chi = chiTop R i := by
  have h1 : ChiIs R i (R.FW i).chi := fun g => (hc i g).trans (Units.coe_prod _ _).symm
  have h2 : ChiIs R i (chiTop R i) := by
    have hex : ∃ chi, ChiIs R i chi := ⟨_, h1⟩
    rw [chiTop, dif_pos hex]
    exact hex.choose_spec
  exact MonoidHom.ext fun g => Units.ext (D.what₂.embLL.injective ((h1 g).trans (h2 g).symm))
end GlobalTheory.TiedUnif
