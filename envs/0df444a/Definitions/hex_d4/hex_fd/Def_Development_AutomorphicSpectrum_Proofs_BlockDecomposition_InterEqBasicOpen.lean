-- Prove2me | Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:23.899746+00:00
-- url     : https://prove2.me/theorems/d4fd2f0e-303d-50d6-b8e9-bb462f888a3e
-- title:
--   Inter Eq Basic Open
-- statement:
--   Definitions and structural lemmas for Inter Eq Basic Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_1e.hex_81.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_omMap_comp
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
def incl {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) (U : ObjectProperty C)
    {Q : ObjectProperty C} (hQ : Cosieve Q) : Cx.Hom (RC F U hQ) (CH.cx (U.ι ⋙ F)) (RingHom.id R) :=
  ⟨fun n => Submodule.subtype _, fun n x => rfl⟩
section Forms
variable {K : Type} [CommRing K] {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
theorem map_id_apply (v : Ω[A⁄K]) :
    letI : Algebra A A := (AlgHom.id K A).toRingHom.toAlgebra
    haveI : IsScalarTower K A A := IsScalarTower.of_algHom (AlgHom.id K A)
    KaehlerDifferential.map K K A A v = v := by
  have hv : v ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    rfl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx =>
    exact ((KaehlerDifferential.map K K A A).map_smul c x).trans (congrArg (c • ·) hx)
theorem omMap_id (a : ℕ) (ω : Om K A a) : omMap (AlgHom.id K A) a ω = ω := by
  have hω : (ω : ⋀[A]^a Ω[A⁄K]) ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A a)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_ιMulti]
    congr 1
    funext k
    exact map_id_apply (g k)
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_smul, hx, AlgHom.id_apply]
theorem mem_of_map_eq (β : A ≃ₐ[K] B) {I : Ideal A} {J : Ideal B} (h : I.map β = J) (x : A) (hx : x ∈ I) : β x ∈ J := by
  rw [← h]
  exact Ideal.mem_map_of_mem β hx
theorem symm_mem_of_map_eq (β : A ≃ₐ[K] B) {I : Ideal A} {J : Ideal B} (h : I.map β = J) (x : B) (hx : x ∈ J) : β.symm x ∈ I := by
  rw [← h] at hx
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective β β.surjective).1 hx
  rwa [AlgEquiv.symm_apply_apply]
def relEquiv (β : A ≃ₐ[K] B) {I : Ideal A} {J : Ideal B} (h : I.map β = J) (a : ℕ) : relOm K I a ≃ₗ[K] relOm K J a :=
  LinearEquiv.ofLinear (GlobalTheory.CompanionTheory.SurjectionOntoH4.relMap (β : A →ₐ[K] B) (mem_of_map_eq β h) a)
    (GlobalTheory.CompanionTheory.SurjectionOntoH4.relMap (β.symm : B →ₐ[K] A) (symm_mem_of_map_eq β h) a)
    (LinearMap.ext fun ω => Subtype.ext (by
      change omMap (β : A →ₐ[K] B) a (omMap (β.symm : B →ₐ[K] A) a ω.1) = ω.1
      rw [GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, show (β : A →ₐ[K] B).comp (β.symm : B →ₐ[K] A) = AlgHom.id K B from AlgHom.ext fun x => by simp,
        omMap_id]))
    (LinearMap.ext fun ω => Subtype.ext (by
      change omMap (β.symm : B →ₐ[K] A) a (omMap (β : A →ₐ[K] B) a ω.1) = ω.1
      rw [GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, show (β.symm : B →ₐ[K] A).comp (β : A →ₐ[K] B) = AlgHom.id K A from AlgHom.ext fun x => by simp,
        omMap_id]))
end Forms
section Abstract
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)
def castH {U₀ U₁ : ObjectProperty C} (e : U₀ = U₁) (n : ℕ) : (RC F U₀ hQ).H n ≃ₗ[R] (RC F U₁ hQ).H n := by
  subst e; exact LinearEquiv.refl R _
end Abstract
section Geo
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}
theorem inf_le_pre (c : BChart q i π d V) {S : Finset (Fin d)} (hS : S.Nonempty) : S.inf c.C ≤ π ⁻¹ᵁ V := by
  obtain ⟨k, hk⟩ := hS
  exact (Finset.inf_le hk).trans (c.C_le k)
end Geo
section Main
end Main
end GlobalTheory.CompanionTheory.ChartBijOf


