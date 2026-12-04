-- Prove2me | Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:37.151979+00:00
-- url     : https://prove2.me/theorems/ddd830cb-b37c-5266-9176-215466cf4edb
-- title:
--   Etale Map Right
-- statement:
--   Definitions and structural lemmas for Etale Map Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
namespace GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
section Lin
variable {K : Type} [Field K]
end Lin
section Om
variable {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
theorem omMap_comp (hL : FormLaws) (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) (a : ℕ) (ω : Om K A a) :
    omMap χ a (omMap φ a ω) = omMap (χ.comp φ) a ω := by
  have h : (omMap χ a).comp (omMap φ a) = omMap (χ.comp φ) a := by
    refine LinearMap.ext_on (hL K A B a).1 ?_
    rintro _ ⟨g₀, g, rfl⟩
    rw [LinearMap.comp_apply, ((hL K A B a).2 φ).1, ((hL K B C a).2 χ).1, ((hL K A C a).2 (χ.comp φ)).1]
    rfl
  exact LinearMap.congr_fun h ω
theorem omMap_id (hL : FormLaws) (a : ℕ) (ω : Om K A a) : omMap (AlgHom.id K A) a ω = ω := by
  have h : omMap (AlgHom.id K A) a = LinearMap.id := by
    refine LinearMap.ext_on (hL K A A a).1 ?_
    rintro _ ⟨g₀, g, rfl⟩
    rw [((hL K A A a).2 _).1]
    rfl
  exact LinearMap.congr_fun h ω
def omEquiv (hL : FormLaws) (ψ : A ≃ₐ[K] B) (a : ℕ) : Om K A a ≃ₗ[K] Om K B a :=
  LinearEquiv.ofLinear (omMap ψ.toAlgHom a) (omMap ψ.symm.toAlgHom a)
    (LinearMap.ext fun ω => by
      rw [LinearMap.comp_apply, omMap_comp hL]
      have : ψ.toAlgHom.comp ψ.symm.toAlgHom = AlgHom.id K B := by ext; simp
      rw [this, omMap_id hL]; rfl)
    (LinearMap.ext fun ω => by
      rw [LinearMap.comp_apply, omMap_comp hL]
      have : ψ.symm.toAlgHom.comp ψ.toAlgHom = AlgHom.id K A := by ext; simp
      rw [this, omMap_id hL]; rfl)
end Om
section Et
variable {K : Type} [CommRing K]
def polyEquiv (d d' : ℕ) : MvPolynomial (Fin (d + d')) K ≃ₐ[K] TensorProduct K (MvPolynomial (Fin d) K) (MvPolynomial (Fin d') K) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.append (fun i => MvPolynomial.X i ⊗ₜ 1) (fun i => 1 ⊗ₜ MvPolynomial.X i)))
    (Algebra.TensorProduct.productMap (MvPolynomial.rename (Fin.castAdd d')) (MvPolynomial.rename (Fin.natAdd d)))
    (by
      ext i <;> simp [Fin.append_left, Fin.append_right])
    (by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right])
end Et
section Et2
variable {K : Type} [CommRing K]
end Et2
section Sch
variable {K : Type} [Field K] {X X' P : Scheme.{0}}
def secMap {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)} (u : Y ⟶ Z) (hu : u ≫ p = q)
    (V : Z.Opens) (V' : Y.Opens) (hV : V' ≤ u ⁻¹ᵁ V) : Sec p V →ₐ[K] Sec q V' :=
  { (show Sec p V →+* Sec q V' from (u.appLE V V' hV).hom) with
    commutes' := fun r => by
      subst hu
      change (u.appLE V V' hV).hom (strV p V r) = strV (u ≫ p) V' r
      have e := Scheme.Hom.appLE_comp_appLE u p ⊤ V V' le_top hV
      simp only [strV]
      rw [← e]
      rfl }
def pairU {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (U : ObjectProperty (Thick (smFun Z q))) {a a' c : ℕ} (ha : a + a' = c) :
    CH.Pairing (U.ι ⋙ G q a) (U.ι ⋙ G q a') (U.ι ⋙ G q c) :=
  ⟨fun T => (grOk (smFun Z q) ha).pair.μ T.obj, fun φ => (grOk (smFun Z q) ha).pair.nat φ.hom⟩
end Sch
section Aff
variable {K : Type} [Field K] {X X' P : Scheme.{0}}
end Aff
section Ft
end Ft
section Main
end Main
end GlobalTheory.CompanionTheory.KunAffP


