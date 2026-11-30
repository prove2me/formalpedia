-- Prove2me | Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
-- name    : Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:44:23.063575+00:00
-- url     : https://prove2.me/theorems/d3d14733-5d5c-447c-b41d-e93e200cb349
-- title:
--   Growth Galois Invariants Mod Prime Power Lattice
-- statement:
--   Definitions and structural lemmas for Growth Galois Invariants Mod Prime Power Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GrowthGaloisInvariantsModPrimePowerLattice.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_TateTop_IsCoc_add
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
namespace GlobalTheory.CompanionTheory.GrowthOfInvariants
section Rep
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
  (A : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ)
def fixT : Submodule O ↥LA.T := ((H0V A.ρ).restrictScalars O).comap LA.T.subtype
theorem mem_fixT {m : ↥LA.T} : m ∈ fixT A LA ↔ ∀ g, A.ρ g (m : A.V) = m := by
  change (m : A.V) ∈ H0V A.ρ ↔ _
  simp [H0V, Submodule.mem_iInf, sub_eq_zero]
theorem cob_apply (v : A.V) (g : G) : cob A.ρ v g = A.ρ g v - v := rfl
def coW : Submodule O A.V where
  carrier := {v | ∀ g, A.ρ g v - v ∈ LA.T}
  zero_mem' := fun g => by simp
  add_mem' := by
    intro a b ha hb g
    have : A.ρ g (a + b) - (a + b) = (A.ρ g a - a) + (A.ρ g b - b) := by rw [map_add]; abel
    rw [this]
    exact LA.T.add_mem (ha g) (hb g)
  smul_mem' := by
    intro c a ha g
    have : A.ρ g (c • a) - c • a = c • (A.ρ g a - a) := by
      rw [(A.ρ g).map_smul_of_tower, smul_sub]
    rw [this]
    exact LA.T.smul_mem c (ha g)
theorem cob_mem_Z1T (v : A.V) (hv : v ∈ coW A LA) : cob A.ρ v ∈ latticeCocycles LA := by
  refine ⟨⟨?_, ?_⟩, fun g _ => hv g⟩
  · have h : cob A.ρ v = fun g => A.ρ g v + -v := funext fun g => sub_eq_add_neg _ _
    rw [h]
    exact (A.cont v).add continuous_const
  · intro g h
    simp only [cob_apply, map_mul, Module.End.mul_apply, map_sub]
    abel
def cobW : ↥(coW A LA) →ₗ[O] ↥(latticeCocycles LA) where
  toFun v := ⟨cob A.ρ v, cob_mem_Z1T A LA v v.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := by
    refine Subtype.ext (funext fun g => ?_)
    change A.ρ g (c • (a : A.V)) - c • (a : A.V) = c • (A.ρ g a - a)
    rw [(A.ρ g).map_smul_of_tower, smul_sub]
def connW : ↥(coW A LA) →ₗ[O] LatticeCohomology LA := Submodule.mkQ _ ∘ₗ cobW A LA
theorem mem_span_smul_top {M : Type} [AddCommGroup M] [Module O M] {a : O} {x : M} :
    x ∈ (Ideal.span {a} • ⊤ : Submodule O M) ↔ ∃ y, x = a • y := by
  rw [Submodule.ideal_span_singleton_smul]
  constructor
  · intro hx
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨z, rfl⟩
  · rintro ⟨y, rfl⟩
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, trivial, rfl⟩
def fixQ (I : Submodule O ↥LA.T) (hI : StableSub LA I) : Submodule O (↥LA.T ⧸ I) where
  carrier := {x | ∀ g, actQ LA I hI g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g]
  smul_mem' := by
    intro c a ha g
    rw [map_smul, ha g]
theorem actT_of_mem_fixT {m : ↥LA.T} (hm : m ∈ fixT A LA) (g : G) : actT LA g m = m :=
  Subtype.ext ((mem_fixT A LA).mp hm g)
def phi0 (I : Submodule O ↥LA.T) (hI : StableSub LA I) : ↥(fixT A LA) →ₗ[O] ↥(fixQ A LA I hI) :=
  LinearMap.codRestrict _ (I.mkQ ∘ₗ (fixT A LA).subtype) fun m g => by
    change I.mkQ (actT LA g m) = I.mkQ m
    rw [actT_of_mem_fixT A LA m.2 g]
theorem quotient_invariant_map_val (I : Submodule O ↥LA.T) (hI : StableSub LA I) (m : ↥(fixT A LA)) :
    ((phi0 A LA I hI m : ↥(fixQ A LA I hI)) : ↥LA.T ⧸ I) = I.mkQ (m : ↥LA.T) := rfl
def phi (a : O) (hI : StableSub LA (Ideal.span {a} • ⊤ : Submodule O ↥LA.T)) :
    (↥(fixT A LA) ⧸ (Ideal.span {a} • ⊤ : Submodule O ↥(fixT A LA))) →ₗ[O] ↥(fixQ A LA _ hI) :=
  Submodule.liftQ _ (phi0 A LA _ hI) (by
    intro m hm
    obtain ⟨y, rfl⟩ := mem_span_smul_top.mp hm
    refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
    rw [quotient_invariant_map_val]
    refine (Submodule.Quotient.mk_eq_zero _).mpr (mem_span_smul_top.mpr ⟨(y : ↥LA.T), rfl⟩))
end Rep
end GlobalTheory.CompanionTheory.GrowthOfInvariants


