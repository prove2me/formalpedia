-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.nonempty_etale_compactSupport_projectionFormula_natIso_projectiveLineTower
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-28T11:49:27.952043+00:00
-- url     : https://prove2.me/submissions/2b214939-7c51-48fe-a102-f5471ea476c1

import Mathlib
import Definitions.hex_e7.hex_6b.Def_RPLib_FX_EtPBCC4_007

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra CategoryTheory.Sheaf.monoidalCategory

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

theorem solution_aux
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (.of K)) [LocallyOfFiniteType gS]
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (T : ℕ → Σ Y : Scheme.{0}, Y ⟶ S)
    (hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩)
    (hTs : ∀ k, T (k + 1) =
      ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩)
    (n : ℕ) {X Z : Scheme.{0}} (j : X ⟶ Z) [IsOpenImmersion j] (i : Z ⟶ (T n).1) [IsClosedImmersion i]
    (E : S.Etale ⥤ (T n).1.Etale)
    (hE : E = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (T n).2)
    [E.IsContinuous S.smallEtaleTopology (T n).1.smallEtaleTopology]
    [(E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
      (T n).1.smallEtaleTopology).Additive]
    (Ei : (T n).1.Etale ⥤ Z.Etale)
    (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous (T n).1.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : X.Etale ⥤ Z.Etale)
    (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous X.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) X.smallEtaleTopology
      Z.smallEtaleTopology).IsRightAdjoint]
    (Ef : S.Etale ⥤ X.Etale)
    (hEf : Ef = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (j ≫ i ≫ (T n).2))
    [Ef.IsContinuous S.smallEtaleTopology X.smallEtaleTopology]
    [(Ef.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
      X.smallEtaleTopology).IsRightAdjoint]
    (L : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ))
    (hL : ∀ y : S, IsClosed ({y} : Set S) →
      Module.Free Λ (((Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField y)) S).2
          ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩)).sheafFiber
            (A := ModuleCat.{0} Λ)).obj L) ∧
      Module.Finite Λ (((Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField y)) S).2
          ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩)).sheafFiber
            (A := ModuleCat.{0} Λ)).obj L))
    (q : ℕ) :
    Nonempty
      ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology ⋙
          Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) (T n).1.smallEtaleTopology
            Z.smallEtaleTopology ⋙
          (E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
            (T n).1.smallEtaleTopology).rightDerived q) ⋙ tensorRight L ≅
        tensorRight ((Ef.sheafPullback (ModuleCat.{0} Λ) S.smallEtaleTopology
            X.smallEtaleTopology).obj L) ⋙
          Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology ⋙
          Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) (T n).1.smallEtaleTopology
            Z.smallEtaleTopology ⋙
          (E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
            (T n).1.smallEtaleTopology).rightDerived q) := by
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have := hΛfin
  have : Fact l.Prime := ⟨hl⟩
  subst hπ
  have hT : T = fun k => RamanujanPetersson.EtPBC.towerP K gS k := by
    funext k
    induction k with
    | zero => exact hT0
    | succ k ih => rw [hTs k, ih]; rfl
  subst hT hE hEi hEj hEf
  have hΛ' : ∀ x : Λ, (l ^ m) • x = 0 := fun x => by
    rw [nsmul_eq_mul, hΛ, zero_mul]
  have key : ∀ k, RamanujanPetersson.EtPBC.C2.IsTower K gS (RamanujanPetersson.EtPBC.towerP K gS k).2 := by
    intro k
    induction k with
    | zero => exact RamanujanPetersson.EtPBC.C2.IsTower.base
    | succ k ih => exact RamanujanPetersson.EtPBC.C2.IsTower.step (RamanujanPetersson.EtPBC.towerP K gS k).2 ih
  let c : RamanujanPetersson.EtCompact.Cpt (j ≫ i ≫ (RamanujanPetersson.EtPBC.towerP K gS n).2) :=
    { P := (RamanujanPetersson.EtPBC.towerP K gS n).1, Z := Z, j := j, i := i,
      fbar := (RamanujanPetersson.EtPBC.towerP K gS n).2,
      isOpenImmersion_j := inferInstance, isClosedImmersion_i := inferInstance,
      isProper_fbar := inferInstance, comm := rfl }
  have hL' : RamanujanPetersson.EtPBC.C4.FreeClosedStalks Λ L := hL
  have hP : IsProper c.fbar := inferInstance
  have := RamanujanPetersson.EtPBC.C4.tensorRight_preservesHomology gS
    (RamanujanPetersson.EtPBC.C4.flatClosedStalks_of_free hL')
  have := RamanujanPetersson.EtPBC.C4.tensorRight_preservesHomology (c.fbar ≫ gS)
    (RamanujanPetersson.EtPBC.C4.flatClosedStalks_pull Λ gS c.fbar
      (RamanujanPetersson.EtPBC.C4.flatClosedStalks_of_free hL'))
  have := RamanujanPetersson.EtPBC.C4.tensorRight_preservesMono (c.fbar ≫ gS)
    (RamanujanPetersson.EtPBC.C4.flatClosedStalks_pull Λ gS c.fbar
      (RamanujanPetersson.EtPBC.C4.flatClosedStalks_of_free hL'))
  exact ⟨NatIso.ofComponents
    (fun F => RamanujanPetersson.EtPBC.C4.projIso K Λ p l hlK m hΛ' gS c (key n) L hL' q F)
    (fun φ => RamanujanPetersson.EtPBC.C4.projMor_natural c (c.fbar ≫ gS) L q φ)⟩

-- The Definitions chain declares global instances (EtMV.etsh_enoughInjectives, EtSheaves.instMonoidalCategoryEtSh,
-- EtSheaves.etW_isMonoidal, ...); erase them so the statement below elaborates exactly as the Mathlib-only formal
-- statement does (Mathlib's own instances and the preamble's local Sheaf.monoidalCategory).
attribute [-instance] RamanujanPetersson.EtPBC.EtMV.etsh_enoughInjectives
attribute [-instance] RamanujanPetersson.EtSheaves.instMonoidalCategoryEtSh
attribute [-instance] RamanujanPetersson.EtSheaves.etW_isMonoidal

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (.of K)) [LocallyOfFiniteType gS]
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (T : ℕ → Σ Y : Scheme.{0}, Y ⟶ S)
    (hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩)
    (hTs : ∀ k, T (k + 1) =
      ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩)
    (n : ℕ) {X Z : Scheme.{0}} (j : X ⟶ Z) [IsOpenImmersion j] (i : Z ⟶ (T n).1) [IsClosedImmersion i]
    (E : S.Etale ⥤ (T n).1.Etale)
    (hE : E = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (T n).2)
    [E.IsContinuous S.smallEtaleTopology (T n).1.smallEtaleTopology]
    [(E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
      (T n).1.smallEtaleTopology).Additive]
    (Ei : (T n).1.Etale ⥤ Z.Etale)
    (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous (T n).1.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : X.Etale ⥤ Z.Etale)
    (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous X.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) X.smallEtaleTopology
      Z.smallEtaleTopology).IsRightAdjoint]
    (Ef : S.Etale ⥤ X.Etale)
    (hEf : Ef = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (j ≫ i ≫ (T n).2))
    [Ef.IsContinuous S.smallEtaleTopology X.smallEtaleTopology]
    [(Ef.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
      X.smallEtaleTopology).IsRightAdjoint]
    (L : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ))
    (hL : ∀ y : S, IsClosed ({y} : Set S) →
      Module.Free Λ (((Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField y)) S).2
          ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩)).sheafFiber
            (A := ModuleCat.{0} Λ)).obj L) ∧
      Module.Finite Λ (((Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField y)) S).2
          ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩)).sheafFiber
            (A := ModuleCat.{0} Λ)).obj L))
    (q : ℕ) :
    Nonempty
      ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology ⋙
          Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) (T n).1.smallEtaleTopology
            Z.smallEtaleTopology ⋙
          (E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
            (T n).1.smallEtaleTopology).rightDerived q) ⋙ tensorRight L ≅
        tensorRight ((Ef.sheafPullback (ModuleCat.{0} Λ) S.smallEtaleTopology
            X.smallEtaleTopology).obj L) ⋙
          Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology ⋙
          Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) (T n).1.smallEtaleTopology
            Z.smallEtaleTopology ⋙
          (E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
            (T n).1.smallEtaleTopology).rightDerived q) := by
  exact solution_aux K Λ hΛfin l hl hlK m hΛ S gS π hπ T hT0 hTs n j i E hE Ei hEi Ej hEj Ef hEf L hL q
