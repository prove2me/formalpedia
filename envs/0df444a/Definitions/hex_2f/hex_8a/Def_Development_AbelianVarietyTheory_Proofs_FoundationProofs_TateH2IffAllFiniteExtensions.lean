-- Prove2me | Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:24:29.625459+00:00
-- url     : https://prove2.me/theorems/2f8a73ec-7de4-528c-99ec-4f4e69d0c803
-- title:
--   Tate H2 Iff All Finite Extensions
-- statement:
--   Definitions and structural lemmas for Tate H2 Iff All Finite Extensions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_36.Thm_ReciprocityTheory_Gal_mem_cocycles2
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
noncomputable section
namespace GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
section Transport
variable {O O' G M M' : Type} [CommRing O] [CommRing O'] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O' M'] [TopologicalSpace M']
  [DiscreteTopology M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul O' M']
  {σ : O →+* O'} {σ' : O' →+* O} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (π : Representation O G M) (ρ : Representation O' G M') (e : M ≃ₛₗ[σ] M')
def postEquiv (X : Type) : (X → M) ≃ₛₗ[σ] (X → M') where
  toFun c := fun x => e (c x)
  invFun c := fun x => e.symm (c x)
  map_add' a b := by funext x; simp
  map_smul' a c := by funext x; simp [LinearEquiv.map_smulₛₗ]
  left_inv c := by funext x; simp
  right_inv c := by funext x; simp
theorem locallyConstant_iff {X : Type} [TopologicalSpace X] (c : X → M) :
    IsLocallyConstant c ↔ Continuous (postEquiv e X c) := by
  rw [← IsLocallyConstant.iff_continuous]
  exact ⟨fun h => h.comp e, fun h => by
    simpa [postEquiv, Function.comp_def] using h.comp e.symm⟩
variable (he : ∀ g x, e (π g x) = ρ g (e x))
include he
theorem mem_Z2_iff (c : G × G → M) :
    c ∈ ReciprocityTheory.Def.Z2 π ⊤ ↔ postEquiv e (G × G) c ∈ ReciprocityTheory.Gal.Z2 ρ := by
  rw [ReciprocityTheory.Gal.mem_cocycles2, ← locallyConstant_iff]
  have key : ∀ g h k, ρ g (postEquiv e (G × G) c (h, k)) - postEquiv e (G × G) c (g * h, k) +
      postEquiv e (G × G) c (g, h * k) - postEquiv e (G × G) c (g, h) =
      e (ReciprocityTheory.Def.d2 π c (g, h, k)) := by
    intro g h k
    simp [postEquiv, ReciprocityTheory.Def.d2, he]
  simp only [key, e.map_eq_zero_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, fun g h k => congrFun (LinearMap.mem_ker.1 h2) (g, h, k)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun _ => trivial⟩, LinearMap.mem_ker.2 (funext fun x => h2 x.1 x.2.1 x.2.2)⟩
omit [TopologicalSpace G] [TopologicalSpace M'] [DiscreteTopology M'] [IsTopologicalAddGroup M']
  [ContinuousConstSMul O' M'] in
theorem post_equiv_coboundary_one (c : G → M) :
    postEquiv e (G × G) (ReciprocityTheory.Def.d1 π c) = ReciprocityTheory.Gal.d1 ρ (postEquiv e G c) := by
  funext x
  simp [postEquiv, ReciprocityTheory.Def.d1, ReciprocityTheory.Gal.d1, he]
theorem mem_B2_iff (c : G × G → M) :
    c ∈ ReciprocityTheory.Def.B2 π ⊤ ↔ postEquiv e (G × G) c ∈ ReciprocityTheory.Gal.B2 ρ := by
  rw [ReciprocityTheory.Gal.separated_dvr_second_cohomology_mem]
  constructor
  · rintro ⟨f, ⟨hf, -⟩, rfl⟩
    exact ⟨postEquiv e G f, (locallyConstant_iff e f).1 hf, (post_equiv_coboundary_one π ρ e he f).symm⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨f, rfl⟩ := (postEquiv e G).surjective f
    refine ⟨f, ⟨(locallyConstant_iff e f).2 hf, fun _ => trivial⟩, ?_⟩
    rw [← post_equiv_coboundary_one π ρ e he] at h
    exact (postEquiv e (G × G)).injective h
def twoCocycleMap : ↥(ReciprocityTheory.Def.Z2 π ⊤) →ₛₗ[σ] ↥(ReciprocityTheory.Gal.Z2 ρ) where
  toFun c := ⟨postEquiv e (G × G) c.1, (mem_Z2_iff π ρ e he c.1).1 c.2⟩
  map_add' a b := Subtype.ext (map_add (postEquiv e (G × G)) a.1 b.1)
  map_smul' a c := Subtype.ext ((postEquiv e (G × G)).map_smulₛₗ a c.1)
def h2CohomologyMap : ReciprocityTheory.Def.H2 π ⊤ →ₛₗ[σ] ReciprocityTheory.Gal.H2 ρ :=
  Submodule.mapQ _ _ (twoCocycleMap π ρ e he) fun c hc => (mem_B2_iff π ρ e he c.1).1 hc
theorem h2CohomologyMap_bijective : Function.Bijective (h2CohomologyMap π ρ e he) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 : (Submodule.Quotient.mk (twoCocycleMap π ρ e he c) : ReciprocityTheory.Gal.H2 ρ) = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact (mem_B2_iff π ρ e he c.1).2 h1
  · intro y
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, rfl⟩ := (postEquiv e (G × G)).surjective c
    exact ⟨Submodule.Quotient.mk ⟨c, (mem_Z2_iff π ρ e he c).2 hc⟩, rfl⟩
def h2EquivOfOrderTwo : ReciprocityTheory.Def.H2 π ⊤ ≃ₛₗ[σ] ReciprocityTheory.Gal.H2 ρ :=
  LinearEquiv.ofBijective (h2CohomologyMap π ρ e he) (h2CohomologyMap_bijective π ρ e he)
end Transport
section Integers
variable {l : ℕ} [Fact l.Prime] {LL O : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  [CommRing O] [Algebra O LL]
end Integers
section Quotients
variable {G LL O LL' O' M' : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [Field LL'] [CommRing O'] [Algebra O' LL'] [AddCommGroup M'] [Module O' M']
  [TopologicalSpace M'] [DiscreteTopology M'] [IsTopologicalAddGroup M']
  [ContinuousConstSMul O' M']
omit [TopologicalSpace G] in

def rangeLattice (hinj : Function.Injective (algebraMap O LL)) (χ : G →* LLˣ)
    (hχ : ∀ g, ((χ g : LLˣ) : LL) ∈ Set.range (algebraMap O LL)) :
    Lattice (O := O) (charRep χ) where
  T := LinearMap.range (Algebra.linearMap O LL)
  stable := by
    rintro g x ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := hχ g
    exact ⟨a * y, by simp [charRep, ha]⟩
  fg := by
    rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  free := Module.Free.of_equiv (LinearEquiv.ofInjective (Algebra.linearMap O LL) hinj)
  span := by
    rw [eq_top_iff]
    intro x _
    have : (1 : LL) ∈ Submodule.span LL ((LinearMap.range (Algebra.linearMap O LL) :
        Submodule O LL) : Set LL) := Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ x this
end Quotients
section Compare
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)
def Clause (LL O : Type) [Field LL] [Algebra ℚ_[l] LL] [CommRing O] [Algebra O LL] : Prop :=
  ∀ L1 : Lattice (O := O) (charRep (cycLL (P.PD K) LL)),
    L1.T = LinearMap.range (Algebra.linearMap O LL) →
      Nonempty (ReciprocityTheory.Def.H2 (repD L1) ⊤ ≃ₗ[O] (LL ⧸ L1.T))
def CoreClause (LL : FinExt l) : Prop := Clause P K ↥LL.1 ↥(OL LL)
def intLattice (LL : FinExt l) :=
  rangeLattice (O := ↥(OL LL)) Subtype.val_injective (cycLL (P.PD K) ↥LL.1)
    fun g => ⟨algebraMap ℤ_[l] ↥(OL LL) (chiInt P K g), rfl⟩
end Compare
end GlobalTheory.TateTopCompare


