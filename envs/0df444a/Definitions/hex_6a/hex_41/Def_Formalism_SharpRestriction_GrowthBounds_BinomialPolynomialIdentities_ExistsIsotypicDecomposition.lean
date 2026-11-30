-- Prove2me | Definitions.hex_6a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsIsotypicDecomposition
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsIsotypicDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:05:55.097722+00:00
-- url     : https://prove2.me/theorems/6a4193b3-24bf-5aca-b8ea-c450b06588d6
-- title:
--   Exists Isotypic Decomposition
-- statement:
--   Definitions and structural lemmas for Exists Isotypic Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsIsotypicDecomposition.lean

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_c7.hex_d7.Thm_Formalism_MainNotions_G_Joints_isoDecomp
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
abbrev GLWeightLabels (N r K : ℕ) : Fin (N + 1) ⊕ Fin (N + 1) → Type
  | .inl _ => Fin r → ℤ
  | .inr _ => Fin K → ℤ
structure ExternalProductHyps : Prop where
  p16 : ExternalProductBasis
  e1 : GlOperatorsFormRepresentation
  e2 : IsotypicZeroOfNonDominant
  e3 : ProjectorsPreserveMultidegree
  e5a : ProjectorsCommuteNested
  e5b : ProjectorsCommuteDisjoint
  lowPl : RestLowPl
  lowTan : RestLowTan
  sum : RestJointSum
section
variable (D : Formalism.BasicNotions.D7) (H : ExternalProductHyps) {F : Type} [Field F] [CharZero F] {N : ℕ} (r K : ℕ) (LL : Letters (Fin N))
  (B : Fin N → ℕ)
include D H in
theorem exists_decSys_isoSub_glOpsE_of_injective {m k : ℕ} (S : Set (Fin N)) (e : Fin m → Fin k) (he : Function.Injective e) :
    ∃ pr : (Fin m → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F), DecSys (isoSub (glOpsE F LL S e)) pr :=
  isoDecomp (glOpsE F LL S e) D (weight_condition_from_integral_form D) (H.e1 F N m k LL S e he)
abbrev EPl (F : Type) [Field F] {N : ℕ} (r K : ℕ) (LL : Letters (Fin N)) (i : Fin (N + 1)) :
    GLOps r F (MvPolynomial (Fin N × Fin (r + K)) F) := glOpsE F LL {j | j.val < i.val} (Fin.castAdd K)
abbrev ETan (F : Type) [Field F] {N : ℕ} (r K : ℕ) (LL : Letters (Fin N)) (i : Fin (N + 1)) :
    GLOps K F (MvPolynomial (Fin N × Fin (r + K)) F) := glOpsE F LL {j | j.val < i.val} (Fin.natAdd r)
def prPl (i : Fin (N + 1)) : (Fin r → ℤ) → Module.End F (MvPolynomial (Fin N × Fin (r + K)) F) :=
  Classical.choose (exists_decSys_isoSub_glOpsE_of_injective (F := F) D H LL {j | j.val < i.val} (Fin.castAdd K) (Fin.castAdd_injective r K))
def prTan (i : Fin (N + 1)) : (Fin K → ℤ) → Module.End F (MvPolynomial (Fin N × Fin (r + K)) F) :=
  Classical.choose (exists_decSys_isoSub_glOpsE_of_injective (F := F) D H LL {j | j.val < i.val} (Fin.natAdd r) (Fin.natAdd_injective K r))
theorem prPl_sys (i : Fin (N + 1)) : DecSys (isoSub (EPl F r K LL i)) (prPl D H r K LL i) :=
  Classical.choose_spec (exists_decSys_isoSub_glOpsE_of_injective (F := F) D H LL {j | j.val < i.val} (Fin.castAdd K) (Fin.castAdd_injective r K))
theorem prTan_sys (i : Fin (N + 1)) : DecSys (isoSub (ETan F r K LL i)) (prTan D H r K LL i) :=
  Classical.choose_spec (exists_decSys_isoSub_glOpsE_of_injective (F := F) D H LL {j | j.val < i.val} (Fin.natAdd r) (Fin.natAdd_injective K r))
theorem initialSegments_nested (i j : Fin (N + 1)) :
    ({l : Fin N | l.val < i.val} ⊆ {l : Fin N | l.val < j.val}) ∨
      ({l : Fin N | l.val < j.val} ⊆ {l : Fin N | l.val < i.val}) := by
  rcases le_total i j with h | h
  · exact Or.inl fun l (hl : l.val < i.val) => lt_of_lt_of_le hl h
  · exact Or.inr fun l (hl : l.val < j.val) => lt_of_lt_of_le hl h
theorem fin_castAdd_ne_natAdd (a : Fin r) (b : Fin K) : Fin.castAdd K a ≠ Fin.natAdd r b := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega
def externalProductJointData : JointData F (MvPolynomial (Fin N × Fin (r + K)) F) (Fin (N + 1) ⊕ Fin (N + 1)) (GLWeightLabels N r K)
    (PIdx r K LL B) where
  le := fun s => match s with
    | .inl _ => DomLE
    | .inr _ => DomLE
  dom := fun s => match s with
    | .inl _ => Dominant
    | .inr _ => Dominant
  le_refl := fun s => match s with
    | .inl _ => fun a => dominance_refl a
    | .inr _ => fun a => dominance_refl a
  le_trans := fun s => match s with
    | .inl _ => fun _ _ _ h1 h2 => dominance_trans h1 h2
    | .inr _ => fun _ _ _ h1 h2 => dominance_trans h1 h2
  le_antisymm := fun s => match s with
    | .inl _ => fun _ _ h1 h2 => dominance_antisymm h1 h2
    | .inr _ => fun _ _ h1 h2 => dominance_antisymm h1 h2
  W := fun s => match s with
    | .inl i => isoSub (EPl F r K LL i)
    | .inr i => isoSub (ETan F r K LL i)
  e := fun s => match s with
    | .inl i => prPl D H r K LL i
    | .inr i => prTan D H r K LL i
  sys := fun s => match s with
    | .inl i => prPl_sys D H r K LL i
    | .inr i => prTan_sys D H r K LL i
  comm := fun s t => match s, t with
    | .inl i, .inl j => fun a b => H.e5a F N r (r + K) LL _ _ _ (Fin.castAdd_injective r K) (initialSegments_nested i j) _ _
        (prPl_sys D H r K LL i) (prPl_sys D H r K LL j) a b
    | .inr i, .inr j => fun a b => H.e5a F N K (r + K) LL _ _ _ (Fin.natAdd_injective K r) (initialSegments_nested i j) _ _
        (prTan_sys D H r K LL i) (prTan_sys D H r K LL j) a b
    | .inl i, .inr j => fun a b => H.e5b F N r K (r + K) LL _ _ _ _ (Fin.castAdd_injective r K)
        (Fin.natAdd_injective K r) (fin_castAdd_ne_natAdd r K) _ _ (prPl_sys D H r K LL i) (prTan_sys D H r K LL j) a b
    | .inr i, .inl j => fun a b => (H.e5b F N r K (r + K) LL _ _ _ _ (Fin.castAdd_injective r K)
        (Fin.natAdd_injective K r) (fin_castAdd_ne_natAdd r K) _ _ (prPl_sys D H r K LL j) (prTan_sys D H r K LL i) b a).symm
  bot := fun s => match s with
    | .inl i => fun a h => H.e2 F N r (r + K) LL _ _ (Fin.castAdd_injective r K) a h
    | .inr i => fun a h => H.e2 F N K (r + K) LL _ _ (Fin.natAdd_injective K r) a h
  Pl := Pol F (r + K) B
  stab := fun s => match s with
    | .inl i => fun a x hx => H.e3 F N r (r + K) LL _ _ (Fin.castAdd_injective r K) _ (prPl_sys D H r K LL i) B a x hx
    | .inr i => fun a x hx => H.e3 F N K (r + K) LL _ _ (Fin.natAdd_injective K r) _ (prTan_sys D H r K LL i) B a x hx
  b := pvec F r K LL B
  P := fun x s => match s with
    | .inl i => x.1.1.1 i
    | .inr i => x.1.2.1 i
  Pdom := fun x s => match s with
    | .inl i => by
        obtain ⟨_, _, _, ⟨P1, h1⟩, _⟩ := x.2.1
        exact h1 ▸ P1.dom i
    | .inr i => by
        obtain ⟨_, _, _, _, ⟨P2, h2⟩⟩ := x.2.1
        exact h2 ▸ P2.dom i
  li := (H.p16 F N r K LL B).1
  span := (H.p16 F N r K LL B).2
  low := fun s => match s with
    | .inl i => fun pi h1 h2 => H.lowPl F N r K LL B i pi ⟨h1, h2⟩
    | .inr i => fun pi h1 h2 => H.lowTan F N r K LL B i pi ⟨h1, h2⟩
end
end Formalism.MainNotions.G.ColumnFamilies


