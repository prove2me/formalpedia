-- Prove2me | solution 1 for GlobalTheory.FiniteKilled.exists_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:15.476654+00:00
-- url     : https://prove2.me/submissions/e8efd3dc-cb7f-4c19-ac79-b7e8f289ae24

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
import Theorems.hex_41.hex_8d.Thm_GlobalTheory_FiniteKilled_tmap_pt
import Theorems.hex_47.hex_39.Thm_GlobalTheory_FiniteKilled_pt_inj
import Theorems.hex_0f.hex_eb.Thm_GlobalTheory_FiniteKilled_pt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} {jU : Spec A ⟶ S'} {Z : Over S'}
  {jW : Spec B ⟶ Z.left} {φ : A ⟶ B}
namespace GlobalTheory.FiniteKilled
theorem _root_.solution [Algebra A B] (hφ : φ = CommRingCat.ofHom (algebraMap A B))
    (hc : Spec.map φ ≫ jU = jW ≫ Z.hom) [IsOpenImmersion jW] {G : Over S'} [GrpObj G] (i : Z ⟶ G) [Mono i]
    (hone : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R), ∃ z : tst jU χ ⟶ Z, z ≫ i = 1)
    (hmul : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R) (a b : tst jU χ ⟶ Z), ∃ c : tst jU χ ⟶ Z,
      c ≫ i = (a ≫ i) * (b ≫ i))
    (hfac : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R) (z : tst jU χ ⟶ Z), ∃ (ψ : B ⟶ R) (h : φ ≫ ψ = χ),
      z = pt hc ψ h) :
    ∃ (ε : B →ₐ[A] A) (Δ : B →ₐ[A] B ⊗[A] B),
      (Algebra.TensorProduct.lift ((Algebra.ofId A B).comp ε) (AlgHom.id A B)
        (fun _ _ => Commute.all _ _)).comp Δ = AlgHom.id A B ∧
      (Algebra.TensorProduct.lift (AlgHom.id A B) ((Algebra.ofId A B).comp ε)
        (fun _ _ => Commute.all _ _)).comp Δ = AlgHom.id A B ∧
      ∀ n (h : φ ≫ CommRingCat.ofHom (powAlg ε Δ n).toRingHom = φ),
        pt hc (CommRingCat.ofHom (powAlg ε Δ n).toRingHom) h ≫ i =
          (pt hc (𝟙 B) (Category.comp_id φ) ≫ i) ^ n := by
  subst hφ

  have und : ∀ {R : Type} [CommRing R] [Algebra A R] (f : B →ₐ[A] R),
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom f.toRingHom =
        CommRingCat.ofHom (algebraMap A R) := by
    intro R _ _ f; ext a; simp

  obtain ⟨e0, he0⟩ := hone A (𝟙 A)
  obtain ⟨εc, hε, rfl⟩ := hfac A (𝟙 A) e0
  let ε : B →ₐ[A] A :=
    { εc.hom with commutes' := fun a => congrArg (fun f => f.hom a) hε }
  have hεc : CommRingCat.ofHom ε.toRingHom = εc := rfl
  have hunit : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R) (σ : A ⟶ R) (h : CommRingCat.ofHom (algebraMap A B) ≫ εc ≫ σ = χ),
      pt hc (εc ≫ σ) h ≫ i = 1 := by
    intro R χ σ h
    have h1 : 𝟙 A ≫ σ = χ := by rw [← h, ← Category.assoc, hε]
    rw [← tmap_pt hc σ h1 εc hε, Category.assoc, he0, comp_one]

  let R2 := CommRingCat.of (B ⊗[A] B)
  let χ2 : A ⟶ R2 := CommRingCat.ofHom (algebraMap A (B ⊗[A] B))
  let inl : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let inr : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  obtain ⟨c, hcm⟩ := hmul R2 χ2 (pt hc (CommRingCat.ofHom inl.toRingHom) (und inl))
    (pt hc (CommRingCat.ofHom inr.toRingHom) (und inr))
  obtain ⟨Δc, hΔ, rfl⟩ := hfac R2 χ2 c
  let Δ : B →ₐ[A] B ⊗[A] B :=
    { Δc.hom with commutes' := fun a => congrArg (fun f => f.hom a) hΔ }

  have key : ∀ {R : Type} [CommRing R] [Algebra A R] (f g : B →ₐ[A] R),
      pt hc (CommRingCat.ofHom ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp Δ).toRingHom)
          (und _) ≫ i =
        (pt hc (CommRingCat.ofHom f.toRingHom) (und f) ≫ i) *
          (pt hc (CommRingCat.ofHom g.toRingHom) (und g) ≫ i) := by
    intro R _ _ f g
    let L : R2 ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom
    have hL : χ2 ≫ L = CommRingCat.ofHom (algebraMap A R) := by
      ext a; exact (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).commutes a
    have e1 : Δc ≫ L = CommRingCat.ofHom
        ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp Δ).toRingHom := rfl
    have e2 : CommRingCat.ofHom inl.toRingHom ≫ L = CommRingCat.ofHom f.toRingHom := by
      ext b; simp [L, inl]
    have e3 : CommRingCat.ofHom inr.toRingHom ≫ L = CommRingCat.ofHom g.toRingHom := by
      ext b; simp [L, inr]
    rw [pt_congr hc _ e1.symm, ← tmap_pt hc L hL Δc hΔ, Category.assoc, hcm, comp_mul,
      ← Category.assoc, ← Category.assoc, tmap_pt, tmap_pt, pt_congr hc _ e2, pt_congr hc _ e3]
  have hηε : ∀ (h : CommRingCat.ofHom (algebraMap A B) ≫
      CommRingCat.ofHom ((Algebra.ofId A B).comp ε).toRingHom = CommRingCat.ofHom (algebraMap A B)),
      pt hc (CommRingCat.ofHom ((Algebra.ofId A B).comp ε).toRingHom) h ≫ i = 1 := by
    intro h
    have e : CommRingCat.ofHom ((Algebra.ofId A B).comp ε).toRingHom = εc ≫ CommRingCat.ofHom (algebraMap A B) := by
      ext b; rfl
    rw [pt_congr hc h e]
    exact hunit _ _ _ _
  have hid : CommRingCat.ofHom (AlgHom.id A B).toRingHom = 𝟙 B := by ext b; rfl
  have hu : ∀ h, pt hc (CommRingCat.ofHom (AlgHom.id A B).toRingHom) h = pt hc (𝟙 B) (Category.comp_id _) :=
    fun h => pt_congr hc h hid
  refine ⟨ε, Δ, ?_, ?_, ?_⟩
  · have k := key ((Algebra.ofId A B).comp ε) (AlgHom.id A B)
    rw [hηε, _root_.one_mul] at k
    have := pt_inj hc i _ _ (und _) (und _) k
    ext b
    exact congrArg (fun f => f.hom b) this
  · have k := key (AlgHom.id A B) ((Algebra.ofId A B).comp ε)
    rw [hηε, _root_.mul_one] at k
    have := pt_inj hc i _ _ (und _) (und _) k
    ext b
    exact congrArg (fun f => f.hom b) this
  · intro n
    induction n with
    | zero => intro h; rw [pow_zero]; exact hηε h
    | succ n ih =>
      intro h
      have k := key (powAlg ε Δ n) (AlgHom.id A B)
      rw [ih (und _), hu (und _), ← pow_succ] at k
      exact k
end GlobalTheory.FiniteKilled
