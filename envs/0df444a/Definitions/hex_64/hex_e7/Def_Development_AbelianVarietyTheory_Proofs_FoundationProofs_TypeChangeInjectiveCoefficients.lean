-- Prove2me | Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:45:25.739459+00:00
-- url     : https://prove2.me/theorems/64e7e57c-39a9-5c91-8d44-f4f2c48d3960
-- title:
--   Type Change Injective Coefficients
-- statement:
--   Definitions and structural lemmas for Type Change Injective Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.SelmerFlat
section QB
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type}
def Gen (O : Type) [CommRing O] [Algebra O O'] (b : ι → O') : Prop :=
  ∀ d : O, d ≠ 0 → ∀ c : O', ∃ (s : Finset ι) (r : ι → O) (c' : O'),
    c = ∑ a ∈ s, algebraMap O O' (r a) * b a + algebraMap O O' d * c'
def Ind (O : Type) [CommRing O] [Algebra O O'] (b : ι → O') : Prop :=
  ∀ d : O, d ≠ 0 → ∀ (s : Finset ι) (r : ι → O),
    algebraMap O O' d ∣ ∑ a ∈ s, algebraMap O O' (r a) * b a → ∀ a ∈ s, d ∣ r a
end QB
section Comp
variable (O : Type) {O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} (b : ι → O')
structure Comp (A A' : Type) [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A'] where
  inc : A →+ A'
  p : ι → A' →+ A
  inc_smul : ∀ (o : O) x, inc (o • x) = algebraMap O O' o • inc x
  sum_p : ∀ x, ∃ s : Finset ι, (∀ a ∉ s, p a x = 0) ∧ ∑ a ∈ s, b a • inc (p a x) = x
  p_same : ∀ a x, p a (b a • inc x) = x
  p_ne : ∀ a a' x, a ≠ a' → p a (b a' • inc x) = 0
  tors : ∀ x : A, ∃ d : O, d ≠ 0 ∧ d • x = 0
variable {O b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
namespace Comp
variable (S : Comp O b A A')
theorem sum_p' {x : A'} {t : Finset ι} (ht : ∀ a ∉ t, S.p a x = 0) :
    ∑ a ∈ t, b a • S.inc (S.p a x) = x := by
  classical
  obtain ⟨s, hs, h⟩ := S.sum_p x
  refine Eq.trans ?_ h
  exact (Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun a _ ha => by simp [ht a ha]).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := t)) fun a _ ha => by simp [hs a ha]).symm
theorem p_sum (s : Finset ι) (m : ι → A) {a : ι} (ha : a ∈ s) :
    S.p a (∑ a' ∈ s, b a' • S.inc (m a')) = m a := by
  rw [map_sum, Finset.sum_eq_single_of_mem a ha fun a' _ h => S.p_ne _ _ _ h.symm, S.p_same]
theorem p_sum_not (s : Finset ι) (m : ι → A) {a : ι} (ha : a ∉ s) :
    S.p a (∑ a' ∈ s, b a' • S.inc (m a')) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun a' h => S.p_ne _ _ _ fun e => ha (e ▸ h)
theorem p_comm (u : A →+ A) (u' : A' →ₗ[O'] A') (h : ∀ x, S.inc (u x) = u' (S.inc x)) (a : ι) (x : A') :
    S.p a (u' x) = u (S.p a x) := by
  obtain ⟨s, hs, hx⟩ := S.sum_p x
  conv_lhs => rw [← hx]
  simp only [map_sum u', map_smul, ← h]
  by_cases ha : a ∈ s
  · exact S.p_sum s (fun a => u (S.p a x)) ha
  · rw [S.p_sum_not s (fun a => u (S.p a x)) ha, hs a ha, map_zero]
def sub (N : Submodule O A) (N' : Submodule O' A') (hi : ∀ x ∈ N, S.inc x ∈ N')
    (hp : ∀ a, ∀ x ∈ N', S.p a x ∈ N) : Comp O b N N' where
  inc := { toFun x := ⟨S.inc x, hi _ x.2⟩
           map_zero' := Subtype.ext (map_zero _)
           map_add' x y := Subtype.ext (map_add _ _ _) }
  p a := { toFun x := ⟨S.p a x, hp a _ x.2⟩
           map_zero' := Subtype.ext (map_zero _)
           map_add' x y := Subtype.ext (map_add _ _ _) }
  inc_smul o x := Subtype.ext (S.inc_smul o x)
  sum_p x := by
    obtain ⟨s, hs, h⟩ := S.sum_p x
    exact ⟨s, fun a ha => Subtype.ext (hs a ha), Subtype.ext (by simpa using h)⟩
  p_same a x := Subtype.ext (S.p_same a x)
  p_ne a a' x h := Subtype.ext (S.p_ne a a' x h)
  tors x := by
    obtain ⟨d, hd, h⟩ := S.tors x.1
    exact ⟨d, hd, Subtype.ext h⟩
end Comp
end Comp
section Coh
variable {O O' : Type} [CommRing O] [CommRing O'] {A A' : Type} [AddCommGroup A] [Module O A]
  [AddCommGroup A'] [Module O' A']
  [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A']
section Map
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Representation O Γ A} {ρ' : Representation O' Γ A'}
  (φ : A →+ A') (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
def mapZ : Z1 ρ →+ Z1 ρ' where
  toFun z := ⟨φ ∘ z.1, (continuous_of_discreteTopology (f := φ)).comp z.2.1, fun g h => by
    simp only [Function.comp_apply]
    rw [z.2.2, map_add, hφ]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)
def mapH : H1 ρ →+ H1 ρ' :=
  QuotientAddGroup.map ((B1 ρ).comap (Z1 ρ).subtype).toAddSubgroup
    ((B1 ρ').comap (Z1 ρ').subtype).toAddSubgroup (mapZ φ hφ) fun z hz => by
      obtain ⟨m, hm⟩ := (mem_coboundaries1 ρ _).1 hz
      refine (mem_coboundaries1 ρ' _).2 ⟨φ m, fun g => ?_⟩
      rw [← hφ, ← map_sub]
      exact congrArg φ (hm g)
theorem mapH_mk (z : Z1 ρ) :
    mapH φ hφ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (mapZ φ hφ z) := rfl
end Map
theorem finite_range {X B : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace B]
    [DiscreteTopology B] {z : X → B} (hz : Continuous z) : (Set.range z).Finite :=
  (isCompact_range hz).finite_of_discrete
theorem tors_of_finite [IsDomain O] {X B : Type} [AddCommGroup B] [Module O B]
    (ht : ∀ x : B, ∃ d : O, d ≠ 0 ∧ d • x = 0) {z : X → B} (hz : (Set.range z).Finite) :
    ∃ d : O, d ≠ 0 ∧ ∀ x, d • z x = 0 := by
  classical
  choose d hd h using ht
  refine ⟨∏ y ∈ hz.toFinset, d y, Finset.prod_ne_zero_iff.2 fun y _ => hd y, fun x => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (hz.mem_toFinset.2 ⟨x, rfl⟩)
  rw [hc, mul_comm, mul_smul, h, smul_zero]
variable [IsDomain O] [Algebra O O'] {ι : Type} {b : ι → O'} (S : Comp O b A A')
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] {ρ : Representation O Γ A}
  {ρ' : Representation O' Γ A'} (hi : ∀ g m, S.inc (ρ g m) = ρ' g (S.inc m))
omit [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A']
  [IsDomain O] [TopologicalSpace Γ] [CompactSpace Γ] in
include hi in
theorem Comp.p_rep (a : ι) (g : Γ) (m : A') : S.p a (ρ' g m) = ρ g (S.p a m) :=
  S.p_comm (ρ g).toAddMonoidHom (ρ' g) (hi g) a m
def Comp.h1 : Comp O b (H1 ρ) (H1 ρ') where
  inc := mapH S.inc hi
  p a := mapH (S.p a) (S.p_rep hi a)
  inc_smul o x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, mapH_mk, mapH_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (funext fun g => S.inc_smul _ _))
  sum_p x := by
    classical
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hz := finite_range z.2.1
    choose s hs _ using S.sum_p
    have h0 : ∀ a ∉ hz.toFinset.biUnion s, ∀ g, S.p a (z.1 g) = 0 := fun a ha g =>
      hs _ a fun h => ha (Finset.mem_biUnion.2 ⟨_, hz.mem_toFinset.2 ⟨g, rfl⟩, h⟩)
    refine ⟨hz.toFinset.biUnion s, fun a ha => ?_, ?_⟩
    · rw [mapH_mk, show mapZ (S.p a) (S.p_rep hi a) z = 0 from Subtype.ext (funext (h0 a ha))]
      rfl
    · simp only [mapH_mk, ← Submodule.Quotient.mk_smul]
      simp only [← Submodule.mkQ_apply, ← map_sum]
      refine congrArg _ (Subtype.ext (funext fun g => ?_))
      rw [← S.sum_p' fun a ha => h0 a ha g, Submodule.coe_sum, Finset.sum_apply]
      rfl
  p_same a x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapH_mk, ← Submodule.Quotient.mk_smul, mapH_mk]
    exact congrArg _ (Subtype.ext (funext fun g => S.p_same _ _))
  p_ne a a' x h := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapH_mk, ← Submodule.Quotient.mk_smul, mapH_mk, ← Submodule.Quotient.mk_zero]
    exact congrArg _ (Subtype.ext (funext fun g => S.p_ne _ _ _ h))
  tors x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨d, hd, h⟩ := tors_of_finite S.tors (finite_range z.2.1)
    refine ⟨d, hd, ?_⟩
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_zero]
    exact congrArg _ (Subtype.ext (funext h))
end Coh
section Len
variable {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [IsLocalHom (algebraMap O O')]
  {ι : Type} {b : ι → O'}
end Len
section Div
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']
variable [IsDiscreteValuationRing O] [IsDiscreteValuationRing O'] [Algebra O O']
  [IsLocalHom (algebraMap O O')] (hg : Function.Injective (algebraMap O O'))
end Div
section Ext
variable {O₀ O O' : Type} [CommRing O₀] [IsDomain O₀] [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']
  [Algebra O O'] (f : O₀ →+* O) (hf : Function.Injective f) (hg : Function.Injective (algebraMap O O'))
  {ι : Type} {b : ι → O'} {k : ℕ} (S : Comp O b (KOG O k) (KOG O' k))
  (hS : S.inc = (pushKO (algebraMap O O') hg k).toAddMonoidHom)
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  (ρ₀ : Representation O₀ Γ (KOG O₀ k)) (L₀ : Submodule O₀ (H1 ρ₀))
  {ρ : Representation O Γ (KOG O k)} {ρ' : Representation O' Γ (KOG O' k)}
include hS
end Ext
end GlobalTheory.SelmerFlat
end


