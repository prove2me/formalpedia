-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.formFn_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:46:05.340343+00:00
-- url     : https://prove2.me/submissions/ae7cd932-d3e1-4bfe-8ef2-ac6792aaf162

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
variable {R i t c'}
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution (hV : R.models_HV) (x : A.fam.amb.FL i t) (γ : GQ (Vc D i)) (g : Bridge.Gf (Vc D i)) (k : levJ R i t) :
    formFn R i t x (Bridge.ratF (Vc D i) γ * g * k) =
      (((levEnv (Vc D i) (R.βV i) (R.datVt i t)).χ k : ℂˣ) : ℂ) • (R.cV i).coef.ρ γ (formFn R i t x g) := by
  have hm := (hV i t).2.1.le (LinearMap.mem_range_self (R.HV i t).e (R.jV i t x))
  exact hm γ g k
end GlobalTheory.Proof.PlaceExtensionValues
