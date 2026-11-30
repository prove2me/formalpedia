-- Prove2me | Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:41.638476+00:00
-- url     : https://prove2.me/theorems/59a4812d-b1b6-5db4-9d6b-2acaec80c8b7
-- title:
--   Exists Add Equiv
-- statement:
--   Definitions and structural lemmas for Exists Add Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAddEquiv.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_98.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheoremStatement
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.GR.Av
section Zp
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
def zmodTo (n : ℕ) : ZMod (p ^ n) →+* R ⧸ (Ideal.span {(p : R)}) ^ n :=
  (Ideal.Quotient.lift (Ideal.span {((p ^ n : ℕ) : ℤ)})
    (Int.castRingHom (R ⧸ (Ideal.span {(p : R)}) ^ n)) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      have h0 : ((p : R) ^ n) ∈ (Ideal.span {(p : R)}) ^ n :=
        Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
      have h1 : (Ideal.Quotient.mk ((Ideal.span {(p : R)}) ^ n)) ((p : R) ^ n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 h0
      have h2 : (((p ^ n : ℕ) : ℤ) : R ⧸ (Ideal.span {(p : R)}) ^ n) = 0 := by
        rw [← h1]; simp
      simp only [Int.coe_castRingHom, Int.cast_mul, h2, zero_mul])).comp (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom
def zpLift (hc : IsAdicComplete (Ideal.span {(p : R)}) R) : ℤ_[p] →+* R :=
  IsAdicComplete.liftRingHom (Ideal.span {(p : R)})
    (fun n => (zmodTo p R n).comp (PadicInt.toZModPow n)) (by
      intro m n hle
      rw [← RingHom.comp_assoc, ← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc]
      congr 1
      exact RingHom.ext_zmod _ _)
end Zp
section Tr
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {X N : Type} [AddCommGroup X] [AddCommGroup N] (e : N ≃+ X)
abbrev trL (R C : Type) [Field C] [CommRing R] [Algebra R C] {X N : Type} [AddCommGroup X]
    [AddCommGroup N] (e : N ≃+ X) : (X → C) ≃ₗ[R] (N → C) :=
  LinearEquiv.funCongrLeft R C e.toEquiv
include e in
theorem comp_symm (f : N → C) : (f ∘ e.symm) ∘ e = f := by
  ext x; simp
theorem map_trL {A : Submodule R (X → C)} {B : Submodule R (N → C)}
    (h : ∀ f, f ∈ A ↔ f ∘ e ∈ B) : A.map (trL R C e : (X → C) →ₗ[R] (N → C)) = B := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (h f).1 hf
  · intro hg
    exact ⟨g ∘ e.symm, (h _).2 (by rwa [comp_symm]), comp_symm e g⟩
variable {M : Submodule R (X → C)} {M' : Submodule R (N → C)}
def quotTr {A A₁ : Submodule R (X → C)} {B B₁ : Submodule R (N → C)}
    (hA : ∀ f, f ∈ A ↔ f ∘ e ∈ B) (hA₁ : ∀ f, f ∈ A₁ ↔ f ∘ e ∈ B₁) :
    (A ⧸ A₁.comap A.subtype) ≃ₗ[R] (B ⧸ B₁.comap B.subtype) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules (trL R C e) A B (map_trL e hA)) (by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hx⟩, hxP, hxy⟩
      have h1 : x ∘ e = y := congrArg Subtype.val hxy
      show y ∈ B₁
      rw [← h1]
      exact (hA₁ x).1 hxP
    · intro hy1
      have hy1' : y ∈ B₁ := hy1
      refine ⟨⟨y ∘ e.symm, (hA _).2 (by rwa [comp_symm])⟩, ?_, Subtype.ext (comp_symm e y)⟩
      show y ∘ e.symm ∈ A₁
      exact (hA₁ _).2 (by rwa [comp_symm]))
def trA (R C : Type) [Field C] [CommRing R] [Algebra R C] {X N : Type} [AddCommGroup X]
    [AddCommGroup N] (e : N ≃+ X) : (X → C) →ₐ[R] (N → C) where
  toFun f := f ∘ e
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
end Tr
section Pts
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {p : ℕ}
end Pts
end GlobalTheory.CompanionTheory.Ar.GR.Av
namespace GlobalTheory.CompanionTheory.Ar.GR
end GlobalTheory.CompanionTheory.Ar.GR


