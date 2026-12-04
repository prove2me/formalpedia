-- Prove2me | solution 1 for GlobalTheory.SeriesTie.CellTie.thU_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:12:37.075026+00:00
-- url     : https://prove2.me/submissions/1a25bdf7-06a1-4d28-aed8-ace16bedea66

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Theorems.hex_c0.hex_47.Thm_GlobalTheory_SeriesTie_Setup_xi_of_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
attribute [instance] Setup.finCl
variable {ρ : Setup X} (hρ : ρ.Good) (Y : NExp D.R D.host D.what₂ D.LL0 N X) {i : X.Tw} {j : Fin D.R.m} {b : Bool}
  (rd : Rd ρ Y i j b)
variable {Y}
open GlobalTheory.SeriesTie.CellTie
variable {hρ rd} (T : CellTie hρ Y rd)
include T
namespace GlobalTheory.SeriesTie.CellTie
theorem _root_.solution {Q : Finset (Pl D.host.E)} {M : ℕ} (hQ : InRange X i Q) (h0 : half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M) = ∅)
    (d : Y.Dat i ((j : ℕ) + 1) b) : Y.thU i _ b Q M d = Y.th i _ b d ⊗ₜ[X.O i] 1 := by
  haveI : IsEmpty ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)) := ⟨fun P => Finset.eq_empty_iff_forall_notMem.1 h0 P.1 P.2⟩
  rw [T.thU_eq Q M d hQ (fun _ => Y.th i _ b d) fun a => by rw [T.th_eq, ρ.xi_of_empty i j b Y h0], grpSum,
    Finset.sum_eq_single 0 (fun a _ h => absurd (funext fun P => isEmptyElim P) h) (fun h => absurd (@Finset.mem_univ _ (_) _) h), map_zero]
  rfl
end GlobalTheory.SeriesTie.CellTie
