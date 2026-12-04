-- Prove2me | solution 1 for Formalism.IndefR.Links.exists_localWeil_vacuum_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:48.842549+00:00
-- url     : https://prove2.me/submissions/dba6857a-f90d-41d1-9cac-a6d8c813e59f

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace Formalism.IndefR.Links
theorem _root_.solution (hW : WeilExistsFull D) (hV : VacExistsO D) (hS : ThPVecExists D) (hPt : PtStable D) (hC : CartanOK D)
    (hD : SelfDualOK D) (hT : Formalism.IndefR.Fin.VecThetaSD D) (hF : SeedFacts D A Ks F) (R : RealDat D A Ks) (h : R.Pre1 F) :
    ∃ ωP vacP vP, (R.upd4 ωP vacP vP R.ioP R.thF R.thG).KerP := by
  obtain ⟨hsp, hid⟩ := hF R h.1
  have sdV : ∀ i, IsSelfDualC (Vc D i) (R.ΛV i) ∧ IsFrame (R.βV i) (R.ΛV i) := fun i => by
    obtain ⟨c, hc⟩ := h.1.lev.βV i
    exact ⟨hD _ _ _ _ hc, hc.1⟩
  have sdW : ∀ i, IsSelfDualC (Wc D i) (R.ΛW i) ∧ IsFrame (R.βW i) (R.ΛW i) := fun i => by
    obtain ⟨c, hc⟩ := h.1.lev.βW i
    exact ⟨hD _ _ _ _ hc, hc.1⟩
  choose ωP hωP using fun (i : Fin D.R.m) t => hW R.ψ (Vc D i) (Wc D i) _ _ h.1.std ((hsp t).2.2 i).1 ((hsp t).2.2 i).2.1
    ((hsp t).2.2 i).2.2.1 ((hsp t).2.2 i).2.2.2
  choose vacP hvac using fun i : Fin D.R.m => hV R.ψ R.θ h.1.std h.1.inf (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A)))
    (D.sp.V_sig _) (D.sp.W_sig _) (hC.2 _ (D.sp.V_sig _) (h.1.vpos i)) (hC.1 _ _ _ (D.sp.W_sig _)) (R.ΛV i) (R.ΛW i) (sdV i).1 (sdW i).1
  choose vP hvP using fun (i : Fin D.R.m) t => hS R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.ΛV i) (R.ΛW i)
    (R.βV i) (R.βW i) R.Pg (R.Q t) (R.xiR t) (sdV i).1 (sdW i).1 (sdV i).2 (sdW i).2 (hid t).1 (hid t).2 (vacP i) (hvac i)
  exact ⟨ωP, vacP, vP, hωP, hvP, fun i t P => hPt R.ψ R.θ h.1.std h.1.inf _ _ _ _ _ _ _ P
    (hT.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sdV i).1 (sdW i).1 (sdV i).2 (sdW i).2 (hvP i t))⟩
end Formalism.IndefR.Links
