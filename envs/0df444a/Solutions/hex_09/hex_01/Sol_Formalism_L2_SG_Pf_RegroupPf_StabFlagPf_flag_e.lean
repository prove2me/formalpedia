-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.StabFlagPf.flag_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:18.635833+00:00
-- url     : https://prove2.me/submissions/55cd7870-6e10-41d4-adf5-4b3717f73c62

import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6d.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabFlag
import Theorems.hex_f7.hex_18.Thm_Formalism_L2_SG_Pf_RegroupPf_StabFlagPf_toV_span
import Theorems.hex_c4.hex_69.Thm_Formalism_L2_SG_Pf_Level_descend
import Theorems.hex_f4.hex_d4.Thm_Formalism_L2_SG_Pf_Level_inclHom_apply
import Theorems.hex_ec.hex_13.Thm_Formalism_L2_SG_Pf_Vanish2_inclHom_apply
import Theorems.hex_8b.hex_81.Thm_Formalism_L2_SG_Pf_Vanish2_mcrd
import Theorems.hex_a2.hex_f8.Thm_Formalism_L2_SG_Pf_Vanish2_tr_sub
import Theorems.hex_5d.hex_e6.Thm_Formalism_L2_SG_PoincareInHH_Cut_sratComp_holds
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
open Formalism.L2.SG.Pf.RegroupPf.StabFlagPf
open Matrix
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.RegroupPf.StabFlagPf
theorem _root_.solution {u' : D.what₂.Word} {s : X.B.I.GA} {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hs : RatLink X s σ) (hS : s ∈ Srat X u') (a : Fin D.R.rS) :
    σ (X.eX a) - X.eX a ∈ Submodule.span D.host.E (X.eX '' {b | b.1 < a.1}) := by
  obtain ⟨M, -, -, h2, h3⟩ := hs
  obtain ⟨-, hsf⟩ := Formalism.L2.SG.PoincareInHH.Cut.sratComp_holds X u' _ hS
  obtain ⟨hfe, -⟩ := hsf
  have hf := hfe a
  have hG : ∀ y, X.B.I.fmat s.2 *ᵥ Formalism.L2.SG.Pf.Vanish2.inclHom X.B.I y =
      Formalism.L2.SG.Pf.Vanish2.inclHom X.B.I ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y) := by
    intro y
    rw [Formalism.L2.SG.Pf.Vanish2.inclHom_apply, Formalism.L2.SG.Pf.Vanish2.inclHom_apply, h2]
    exact Formalism.L2.SG.Pf.Level.incl_mulVec X _ y
  have e := Formalism.L2.SG.Pf.Vanish2.tr_sub (Formalism.L2.SG.Pf.Vanish2.inclHom X.B.I) _ _ hG (X.eR a)
  rw [Formalism.L2.SG.Pf.Vanish2.inclHom_apply, Formalism.L2.SG.Pf.Vanish2.inclHom_apply] at e
  rw [e] at hf
  have hd := Formalism.L2.SG.Pf.Level.descend X _ _ hf
  have hm : ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) - 1) *ᵥ X.eR a = X.crd (σ (X.eX a) - X.eX a) :=
    Formalism.L2.SG.Pf.Vanish2.mcrd X h3 (X.eX a)
  rw [hm] at hd
  have ht := toV_span X hd
  rw [Formalism.L2.SG.Pf.Level.toV_crd, Set.image_image] at ht
  have e2 : (fun b => Formalism.L2.SG.Pf.Level.toV X (X.eR b)) = X.eX :=
    funext fun b => Formalism.L2.SG.Pf.Level.toV_crd X (X.eX b)
  rwa [e2] at ht
end Formalism.L2.SG.Pf.RegroupPf.StabFlagPf
