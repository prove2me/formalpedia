-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLaws.exists_irreducible_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:44:12.18613+00:00
-- url     : https://prove2.me/submissions/18f36a24-f069-436d-ae5f-936240c53bf8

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
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
variable {G G' V W : Type} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CuspRep.ParLaws
theorem _root_.solution (ρ : Representation ℂ G V) (K : Subgroup G) (hK : fixed ρ K ≠ ⊥) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (σ : Representation ℂ G Y),
      σ.IsIrreducible ∧ fixed σ K ≠ ⊥ ∧ IsSubquotient σ ρ := by
  obtain ⟨v, hf, hv⟩ := (Submodule.ne_bot_iff _).1 hK
  let R := MonoidAlgebra ℂ G
  let v' : ρ.asModule := v
  let S : Submodule R ρ.asModule := Submodule.span R {v'}
  have hS : v' ∈ S := Submodule.mem_span_singleton_self v'
  have hne : (⊥ : Submodule R S) ≠ ⊤ := by
    intro h
    have : (⟨v', hS⟩ : S) ∈ (⊥ : Submodule R S) := by
      rw [h]; trivial
    exact hv (congrArg Subtype.val ((Submodule.mem_bot R).1 this))
  obtain ⟨T, hT, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R S)).resolve_left hne
  have h1 : (S.mapIic T).1 ⋖ S := (covBy_iff_coatom_Iic (S.mapIic T).2).2 ((S.mapIic.isCoatom_iff T).2 hT)
  let φ := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  refine ⟨_, _, _, subQuot (φ.symm S) (φ.symm (S.mapIic T).1), isIrreducible_subQuot ((apply_covBy_apply_iff φ.symm).2 h1),
    (Submodule.ne_bot_iff _).2 ⟨Submodule.Quotient.mk ⟨v, hS⟩, fun x => ?_, fun h => h1.lt.not_ge ?_⟩,
    φ.symm S, ⟨Submodule.mkQ _, fun _ => rfl⟩, Submodule.Quotient.mk_surjective _⟩
  · rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((hf x).trans (one_smul _ _)))
  · have h2 := (Submodule.Quotient.mk_eq_zero _).1 h
    exact (Submodule.span_singleton_le_iff_mem _ _).2 h2
end GlobalTheory.CuspRep.ParLaws
