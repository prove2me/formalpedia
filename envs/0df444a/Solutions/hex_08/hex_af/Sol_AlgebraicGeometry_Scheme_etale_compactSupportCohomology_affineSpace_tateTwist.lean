-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.etale_compactSupportCohomology_affineSpace_tateTwist
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-28T00:23:44.411089+00:00
-- url     : https://prove2.me/submissions/a7412250-8ee3-423c-8fba-b3d5c8c7a8b5

import Mathlib
import Definitions.hex_5f.hex_ae.Def_RPLib_FX_EtPBCC3_006
import Definitions.hex_3c.hex_aa.Def_RPLib_FX_EtPBCC3_044

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory Limits

theorem solution_aux
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (ρ : Spec (.of (Polynomial K)) ⟶ Spec (.of K))
    (hρ : ρ = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))
    (φ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) K)
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) →+* Polynomial K)
    (hφ : ∀ (d : ℕ) (a : MvPolynomial (Fin 2) K)
      (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K (d • 1)),
      φ (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) K)
        (MvPolynomial.isHomogeneous_X K 0) d a ha) = MvPolynomial.aeval ![1, Polynomial.X] a)
    (c : Spec (.of (Polynomial K)) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (hc : c = Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X 0)
        (MvPolynomial.isHomogeneous_X K 0) one_pos)
    (D : ℕ → Σ X : Scheme.{0}, Σ Z : Scheme.{0}, Σ P : Scheme.{0},
      (X ⟶ Spec (.of K)) × (X ⟶ Z) × (Z ⟶ P) × (P ⟶ Spec (.of K)))
    (hD0 : D 0 = ⟨Spec (.of K), Spec (.of K), Spec (.of K), 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _⟩)
    (hDs : ∀ (k : ℕ) (h0 : c ≫ π = ρ)
      (hk : (D k).2.2.2.2.1 ≫ (D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2 = (D k).2.2.2.1),
      D (k + 1) = ⟨pullback ρ (D k).2.2.2.1,
        pullback (𝟙 _ ≫ π) ((D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2),
        pullback π (D k).2.2.2.2.2.2,
        pullback.snd ρ (D k).2.2.2.1 ≫ (D k).2.2.2.1,
        pullback.map ρ (D k).2.2.2.1 (𝟙 _ ≫ π) ((D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2)
          c (D k).2.2.2.2.1 (𝟙 _)
          ((Category.comp_id ρ).trans (h0.symm.trans (congrArg (c ≫ ·) (Category.id_comp π).symm)))
          ((Category.comp_id _).trans hk.symm),
        pullback.map (𝟙 _ ≫ π) ((D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2) π (D k).2.2.2.2.2.2
          (𝟙 _) (D k).2.2.2.2.2.1 (𝟙 _) (Category.comp_id _) (Category.comp_id _),
        pullback.snd π (D k).2.2.2.2.2.2 ≫ (D k).2.2.2.2.2.2⟩)
    (tw : ℤ → ModuleCat.{0} Λ)
    (htw : ∀ k : ℕ, tw k = ModuleCat.of Λ
      (TensorPower Λ k (TensorProduct ℤ Λ (Additive (rootsOfUnity (l ^ m) K)))))
    (htw' : ∀ k : ℕ, tw (Int.negSucc k) = ModuleCat.of Λ
      (Module.Dual Λ (TensorPower Λ (k + 1) (TensorProduct ℤ Λ (Additive (rootsOfUnity (l ^ m) K))))))
    (n : ℕ) {X Z P : Scheme.{0}} (f : X ⟶ Spec (.of K)) (j : X ⟶ Z) [IsOpenImmersion j]
    (i : Z ⟶ P) (fb : P ⟶ Spec (.of K)) (hn : D (n + 1) = ⟨X, Z, P, f, j, i, fb⟩)
    (Ei : P.Etale ⥤ Z.Etale)
    (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous P.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : X.Etale ⥤ Z.Etale)
    (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous X.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) X.smallEtaleTopology
      Z.smallEtaleTopology).IsRightAdjoint] :
    (∀ (k : ℤ) (q : ℕ), q ≠ 2 * n + 2 →
      ∀ e : (Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology).obj
            ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (tw k)))) q : Type), e = 0) ∧
    Nonempty ((Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology).obj
            ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (tw (n + 1))))) (2 * n + 2) : Type) ≃ₗ[Λ] Λ) := by
  open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C3
    RamanujanPetersson.EtLin in
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have := hΛfin
  have : Fact l.Prime := ⟨hl⟩
  have hΛ' : ∀ x : Λ, (l ^ m) • x = 0 := fun x => by rw [nsmul_eq_mul, hΛ, zero_mul]
  subst hπ hρ
  have hφe : φ = awayDehom (K := K) := by
    ext x
    obtain ⟨d, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (MvPolynomial.isHomogeneous_X K 0) x
    rw [hφ, awayDehom_mk]
  subst hφe hc
  have h0 : chartA1 K ≫ P1.toSpecK K = A1.toSpecK K := chartA1_toSpecK K
  have hD : D = fun k => ⟨An K k, (An.cpt K k).Z, (An.cpt K k).P, An.toSpecK K k, (An.cpt K k).j,
      (An.cpt K k).i, (An.cpt K k).fbar⟩ := by
    funext k
    induction k with
    | zero => exact hD0
    | succ k ih =>
      have hk : (D k).2.2.2.2.1 ≫ (D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2 = (D k).2.2.2.1 := by
        rw [ih]; exact (An.cpt K k).comm
      have hs := hDs k h0 hk
      revert hk hs
      rw [ih]
      intro hk hs
      exact hs
  subst hD
  cases hn
  subst hEi hEj
  have htwe : tw = twM K Λ (l ^ m) := by
    funext k
    cases k with
    | ofNat k => exact htw k
    | negSucc k => exact htw' k
  subst htwe
  refine ⟨fun k q hq e => ?_, ?_⟩
  · have h := An.hc_tw_eq_zero K Λ p l hlK m hΛ' n k q hq
      ((Hiso Λ (((An.cpt K (n + 1)).ext Λ).mapIso (cutUnivIso _)) q).symm e)
    exact (Hiso Λ (((An.cpt K (n + 1)).ext Λ).mapIso (cutUnivIso _)) q).symm.injective
      (h.trans (map_zero _).symm)
  · obtain ⟨e⟩ := An.nonempty_hcEquivL K Λ p l hlK m hΛ' n
    exact ⟨(HisoL Λ (((An.cpt K (n + 1)).ext Λ).mapIso (cutUnivIso _)) (2 * n + 2)).symm.trans e⟩

-- The Definitions chain declares the global instances EtMV.etsh_enoughInjectives and GalTrE.hasExtEt; erase them so the
-- statement below elaborates exactly as the Mathlib-only formal statement does (Mathlib's own instances).
attribute [-instance] RamanujanPetersson.EtPBC.EtMV.etsh_enoughInjectives
attribute [-instance] RamanujanPetersson.EtCompact.GalTrE.hasExtEt

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (ρ : Spec (.of (Polynomial K)) ⟶ Spec (.of K))
    (hρ : ρ = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))
    (φ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) K)
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) →+* Polynomial K)
    (hφ : ∀ (d : ℕ) (a : MvPolynomial (Fin 2) K)
      (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K (d • 1)),
      φ (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) K)
        (MvPolynomial.isHomogeneous_X K 0) d a ha) = MvPolynomial.aeval ![1, Polynomial.X] a)
    (c : Spec (.of (Polynomial K)) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (hc : c = Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X 0)
        (MvPolynomial.isHomogeneous_X K 0) one_pos)
    (D : ℕ → Σ X : Scheme.{0}, Σ Z : Scheme.{0}, Σ P : Scheme.{0},
      (X ⟶ Spec (.of K)) × (X ⟶ Z) × (Z ⟶ P) × (P ⟶ Spec (.of K)))
    (hD0 : D 0 = ⟨Spec (.of K), Spec (.of K), Spec (.of K), 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _⟩)
    (hDs : ∀ (k : ℕ) (h0 : c ≫ π = ρ)
      (hk : (D k).2.2.2.2.1 ≫ (D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2 = (D k).2.2.2.1),
      D (k + 1) = ⟨pullback ρ (D k).2.2.2.1,
        pullback (𝟙 _ ≫ π) ((D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2),
        pullback π (D k).2.2.2.2.2.2,
        pullback.snd ρ (D k).2.2.2.1 ≫ (D k).2.2.2.1,
        pullback.map ρ (D k).2.2.2.1 (𝟙 _ ≫ π) ((D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2)
          c (D k).2.2.2.2.1 (𝟙 _)
          ((Category.comp_id ρ).trans (h0.symm.trans (congrArg (c ≫ ·) (Category.id_comp π).symm)))
          ((Category.comp_id _).trans hk.symm),
        pullback.map (𝟙 _ ≫ π) ((D k).2.2.2.2.2.1 ≫ (D k).2.2.2.2.2.2) π (D k).2.2.2.2.2.2
          (𝟙 _) (D k).2.2.2.2.2.1 (𝟙 _) (Category.comp_id _) (Category.comp_id _),
        pullback.snd π (D k).2.2.2.2.2.2 ≫ (D k).2.2.2.2.2.2⟩)
    (tw : ℤ → ModuleCat.{0} Λ)
    (htw : ∀ k : ℕ, tw k = ModuleCat.of Λ
      (TensorPower Λ k (TensorProduct ℤ Λ (Additive (rootsOfUnity (l ^ m) K)))))
    (htw' : ∀ k : ℕ, tw (Int.negSucc k) = ModuleCat.of Λ
      (Module.Dual Λ (TensorPower Λ (k + 1) (TensorProduct ℤ Λ (Additive (rootsOfUnity (l ^ m) K))))))
    (n : ℕ) {X Z P : Scheme.{0}} (f : X ⟶ Spec (.of K)) (j : X ⟶ Z) [IsOpenImmersion j]
    (i : Z ⟶ P) (fb : P ⟶ Spec (.of K)) (hn : D (n + 1) = ⟨X, Z, P, f, j, i, fb⟩)
    (Ei : P.Etale ⥤ Z.Etale)
    (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous P.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : X.Etale ⥤ Z.Etale)
    (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous X.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) X.smallEtaleTopology
      Z.smallEtaleTopology).IsRightAdjoint] :
    (∀ (k : ℤ) (q : ℕ), q ≠ 2 * n + 2 →
      ∀ e : (Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology).obj
            ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (tw k)))) q : Type), e = 0) ∧
    Nonempty ((Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology).obj
            ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (tw (n + 1))))) (2 * n + 2) : Type) ≃ₗ[Λ] Λ) := by
  exact solution_aux K Λ hΛfin l hl hlK m hΛ π hπ ρ hρ φ hφ c hc D hD0 hDs tw htw htw' n f j i fb hn Ei hEi Ej hEj
