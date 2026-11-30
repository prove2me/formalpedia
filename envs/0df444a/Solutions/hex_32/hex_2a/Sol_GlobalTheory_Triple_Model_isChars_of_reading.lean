-- Prove2me | solution 1 for GlobalTheory.Triple.Model.isChars_of_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:32:15.616663+00:00
-- url     : https://prove2.me/submissions/884887af-2246-4daf-a655-13417ee95523

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Theorems.hex_57.hex_e4.Thm_GlobalTheory_Triple_Model_isGal_of_reading
import Theorems.hex_39.hex_54.Thm_GlobalTheory_Triple_Model_notMem_l
import Theorems.hex_5f.hex_ed.Thm_GlobalTheory_GalChar_exists_unit
import Theorems.hex_2e.hex_07.Thm_GlobalTheory_Triple_Reading_toC_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple GlobalTheory.Triple.Model
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open scoped TensorProduct
variable {D : D7}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  {i : X.Tw} {b : Bool}
namespace GlobalTheory.Triple.Model
theorem _root_.solution (ha : IsGlobalArtin art) (hC : ValLL0 D C) (ρ ρ' : Reading X i b) (h : IsChars C art ρ) :
    IsChars C art ρ' := by
  refine ⟨fun j => let ⟨_, hn⟩ := h.chi j; isGal_of_reading ha hC ρ ρ' hn, fun j k hk v => ?_⟩
  obtain ⟨u, hu, e⟩ := h.tame j k hk v
  obtain ⟨n, hn⟩ := h.chi j
  obtain ⟨n', hn'⟩ := isGal_of_reading ha hC ρ ρ' hn
  obtain ⟨x, -, hx⟩ := GlobalTheory.GalChar.exists_unit ha (D.nd.plOm.2 (D.naut.plGw k v)) (D.ntypes.tg_mem k v)
  refine ⟨u, hu, ?_⟩
  rw [← e, Reading.toC_apply, Reading.toC_apply, hn.loc (Or.inl (notMem_l hk v)) hx, hn'.loc (Or.inl (notMem_l hk v)) hx]
end GlobalTheory.Triple.Model
