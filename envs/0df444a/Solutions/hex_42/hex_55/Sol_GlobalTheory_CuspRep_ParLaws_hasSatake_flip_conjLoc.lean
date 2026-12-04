-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLaws.hasSatake_flip_conjLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:11:40.725959+00:00
-- url     : https://prove2.me/submissions/34234cda-8b34-45e6-ac86-da742468ecfe

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_19.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FixedNeBotOfEquiv_e36500a4a0ecb708
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsBorelSphRevInv
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Theorems.hex_11.hex_da.Thm_GlobalTheory_CuspRep_ParLaws_hasSatake_flip
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_CuspRep_ParLaws_valuation_le_one_iff
import Theorems.hex_b8.hex_ae.Thm_GlobalTheory_AntiLAdic_normV_conjPl
import Theorems.hex_a1.hex_68.Thm_GlobalTheory_LocLanglands_resCard_eq_normV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_87.hex_ff.Thm_GlobalTheory_SmGL_SphCompletion_ord_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip
open GlobalTheory.Mem.Chr hiding HChar
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLaws
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.CuspRep.ParLaws
theorem _root_.solution (c : E ≃+* E) (w : HeightOneSpectrum (𝓞 E)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin a) (w.adicCompletion E)) V} {α : Fin a → ℂˣ} (h : HasSatake π α) :
    HasSatake (π.comp (flip (conjLoc c w) a) : Representation ℂ _ V) fun i => (α i.rev)⁻¹ :=
  hasSatake_flip (conjLoc_spec c w).1 (conjLoc_surjective c w)
    (fun x hx => by rwa [valuation_le_one_iff, (conjLoc_spec c w).2.2, ← valuation_le_one_iff])
    (fun x => by
      rw [SphCompletion.ord_completion, SphCompletion.ord_completion]
      exact congrArg (fun z => -WithZero.log z) ((conjLoc_spec c w).2.2 x))
    (by rw [resCard_eq_normV, resCard_eq_normV, GlobalTheory.AntiLAdic.normV_conjPl (conjPl_conjSrc c w)]) h
end GlobalTheory.CuspRep.ParLaws
