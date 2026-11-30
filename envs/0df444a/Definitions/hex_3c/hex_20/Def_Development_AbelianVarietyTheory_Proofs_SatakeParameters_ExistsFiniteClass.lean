-- Prove2me | Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:45.057059+00:00
-- url     : https://prove2.me/theorems/3c20a293-184e-5320-9a90-3df13c704597
-- title:
--   Exists Finite Class
-- statement:
--   Definitions and structural lemmas for Exists Finite Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.IsotOrth
section Fin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def intF (F : Type) [Field F] [NumberField F] : Subring (FiniteAdeleRing (𝓞 F) F) where
  carrier := {a | ∀ v, a v ∈ v.adicCompletionIntegers F}
  mul_mem' := fun {a b} ha hb v => mul_mem (ha v) (hb v)
  one_mem' := fun v => one_mem _
  add_mem' := fun {a b} ha hb v => add_mem (ha v) (hb v)
  zero_mem' := fun v => zero_mem _
  neg_mem' := fun {a} ha v => neg_mem (ha v)
def intT (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    Subring (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  Subring.closure ({x | ∃ y : 𝓞 E, x = (y : E) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)} ∪
    {x | ∃ a : FiniteAdeleRing (𝓞 F) F, (∀ v, a v ∈ v.adicCompletionIntegers F) ∧ x = (1 : E) ⊗ₜ[F] a})
def jT : intF F →+* intT F E where
  toFun a := ⟨(1 : E) ⊗ₜ[F] (a : FiniteAdeleRing (𝓞 F) F), Subring.subset_closure (Or.inr ⟨a, a.2, rfl⟩)⟩
  map_one' := rfl
  map_mul' a b := Subtype.ext (by simp [Algebra.TensorProduct.tmul_mul_tmul])
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp [TensorProduct.tmul_add])
def gT : 𝓞 E →+* intT F E where
  toFun y := ⟨(y : E) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F), Subring.subset_closure (Or.inl ⟨y, rfl⟩)⟩
  map_one' := rfl
  map_mul' a b := Subtype.ext (by simp [Algebra.TensorProduct.tmul_mul_tmul])
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp [TensorProduct.add_tmul])
end Fin
section Grp
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open ReciprocityTheory.Aut
theorem cong_inv_mul {N : ℕ} {a b : GAf L n} (ha : a ∈ Umax L n) (hb : b ∈ Umax L n)
    (h : ∀ i j, ∃ y ∈ ALint L, (b.1 : Matrix (Fin n) (Fin n) (AL L)) i j - (a.1 : Matrix (Fin n) (Fin n) (AL L)) i j =
      (N : AL L) * y) : Cong L n N (a⁻¹ * b) := by
  refine ⟨mul_mem (inv_mem ha) hb, fun i j => ?_⟩
  choose y hy e using h
  have hai : a⁻¹ ∈ Umax L n := inv_mem ha
  refine ⟨∑ k, ((a⁻¹).1 : Matrix (Fin n) (Fin n) (AL L)) i k * y k j,
    Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hai i k) (hy k j), ?_⟩
  have h0 : ((a⁻¹).1 : Matrix (Fin n) (Fin n) (AL L)) * (a.1 : Matrix (Fin n) (Fin n) (AL L)) = 1 := by
    have : (((a⁻¹ * a).1 : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) = 1 := by simp
    simpa using this
  have h1 : (((a⁻¹ * b).1 : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) - 1 =
      ((a⁻¹).1 : Matrix (Fin n) (Fin n) (AL L)) *
        ((b.1 : Matrix (Fin n) (Fin n) (AL L)) - (a.1 : Matrix (Fin n) (Fin n) (AL L))) := by
    rw [mul_sub, h0]
    rfl
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.sub_apply, Matrix.mul_apply] at h2
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sub_apply, e k j]
  ring
theorem cong_inv {N : ℕ} {a : GAf L n} (ha : Cong L n N a) : Cong L n N a⁻¹ := by
  have := cong_inv_mul (N := N) (b := 1) ha.1 (one_mem _) (fun i j => by
    obtain ⟨y, hy, e⟩ := ha.2 i j
    refine ⟨-y, neg_mem hy, ?_⟩
    have e' : (((1 : GAf L n)).1 : Matrix (Fin n) (Fin n) (AL L)) i j = (1 : Matrix (Fin n) (Fin n) (AL L)) i j := by simp
    rw [e', mul_neg, ← e]; ring)
  simpa using this
theorem cong_mul {N : ℕ} {a b : GAf L n} (ha : Cong L n N a) (hb : Cong L n N b) : Cong L n N (a * b) := by
  have hi := cong_inv ha
  have := cong_inv_mul (N := N) hi.1 hb.1 (fun i j => by
    obtain ⟨y, hy, e⟩ := hb.2 i j
    obtain ⟨y', hy', e'⟩ := hi.2 i j
    refine ⟨y - y', sub_mem hy hy', ?_⟩
    rw [mul_sub, ← e, ← e']; ring)
  simpa using this
def congSub (L : Type) [Field L] [NumberField L] [IsCMField L] (n N : ℕ) : Subgroup (GAf L n) where
  carrier := {κ | Cong L n N κ}
  mul_mem' := cong_mul
  one_mem' := ⟨one_mem _, fun i j => ⟨0, zero_mem _, by simp⟩⟩
  inv_mem' := cong_inv
end Grp
section Abs
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
end Abs
section Main
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
def coreOf {A : Type} [AddCommGroup A] [Module ℂ A] (C : Submodule ℂ A) (B : A → A → ℂ)
    (h1 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z)
    (h2 : ∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x))
    (h3 : ∀ x ∈ C, x ≠ 0 → 0 < (B x x).re) : InnerProductSpace.Core ℂ C :=
  have hz : ∀ x ∈ C, B x 0 = 0 := fun x hx => by
    have := h1 x hx 0 C.zero_mem 0 C.zero_mem 1
    simp only [smul_zero, add_zero, one_mul] at this
    simpa using this
  have hadd : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, B x (y + z) = B x y + B x z := fun x hx y hy z hz' => by
    simpa using h1 x hx y hy z hz' 1
  have hsm : ∀ x ∈ C, ∀ y ∈ C, ∀ c : ℂ, B x (c • y) = c * B x y := fun x hx y hy c => by
    have := h1 x hx 0 C.zero_mem y hy c
    simpa [hz x hx] using this
  { inner := fun x y => B x y
    conj_inner_symm := fun x y => (h2 x x.2 y y.2).symm
    re_inner_nonneg := fun x => by
      by_cases hx : (x : A) = 0
      · have : B (x : A) x = 0 := by rw [hx]; exact hz 0 C.zero_mem
        simp [this]
      · exact (h3 x x.2 hx).le
    add_left := fun x y z => by
      show B ((x + y : C) : A) z = B x z + B y z
      rw [h2 _ (x + y).2 _ z.2]
      show starRingEnd ℂ (B z ((x : A) + y)) = _
      rw [hadd z z.2 x x.2 y y.2, map_add, ← h2 _ x.2 _ z.2, ← h2 _ y.2 _ z.2]
    smul_left := fun x y r => by
      show B ((r • x : C) : A) y = starRingEnd ℂ r * B x y
      rw [h2 _ (r • x).2 _ y.2]
      show starRingEnd ℂ (B y (r • (x : A))) = _
      rw [hsm y y.2 x x.2, map_mul, ← h2 _ x.2 _ y.2]
    definite := fun x h => by
      by_contra hx
      have h4 := h3 x x.2 (fun h0 => hx (Subtype.ext h0))
      have h5 : B (x : A) x = 0 := h
      simp [h5] at h4 }
def rhoC {G : Type} [Group G] {A : Type} [AddCommGroup A] [Module ℂ A] (ρ : G →* Module.End ℂ A) (C : Submodule ℂ A)
    (hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C) : G →* Module.End ℂ C where
  toFun g := (ρ g).restrict (hC g)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
def sg (π : FinTyp L n) (g : GAf L n) : Module.End ℂ π.S := (rt L n g).restrict (π.stable g)
def leftZ {A : Type} [AddCommGroup A] [Module ℂ A] (C : Submodule ℂ A) (B : A → A → ℂ)
    (h1 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z)
    (x : A) (hx : x ∈ C) : Submodule ℂ A where
  carrier := {y | y ∈ C ∧ B x y = 0}
  zero_mem' := ⟨C.zero_mem, by
    have := h1 x hx 0 C.zero_mem 0 C.zero_mem 1
    simp only [smul_zero, add_zero, one_mul] at this
    simpa using this⟩
  add_mem' := fun {a b} ha hb => ⟨C.add_mem ha.1 hb.1, by
    have := h1 x hx a ha.1 b hb.1 1
    rw [one_smul] at this
    rw [this, ha.2, hb.2]; simp⟩
  smul_mem' := fun c a ha => ⟨C.smul_mem c ha.1, by
    have h0 : B x 0 = 0 := by
      have := h1 x hx 0 C.zero_mem 0 C.zero_mem 1
      simp only [smul_zero, add_zero, one_mul] at this
      simpa using this
    have := h1 x hx 0 C.zero_mem a ha.1 c
    rw [zero_add] at this
    rw [this, h0, ha.2]; simp⟩
end Main
end GlobalTheory.IsotOrth


