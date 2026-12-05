-- Prove2me | Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
-- name    : WeilConjectures_CurveTrace_ExtAcyclicResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:54:17.004809+00:00
-- url     : https://prove2.me/theorems/ded283b5-7507-4614-ae77-9d83e47b0d89
-- title:
--   Ext-acyclic objects, and complexes of acyclic objects computing right derived functors
-- statement:
--   All complexes are cochain complexes indexed by $\mathbb Z$ in an abelian category; "strictly $\ge n_0$" means zero in degrees $<n_0$.
--
--   - **Cycles.** For a complex $Z$ and $m=n+1$, the short complex $Z^n_{\mathrm{cyc}}\to Z^n\to Z^m_{\mathrm{cyc}}$ (inclusion of cycles, then the differential, landing in the cycles); it is short exact when $Z$ is exact at $m$. A map of complexes is a quasi-isomorphism if and only if its mapping cone is acyclic.
--   - **Acyclic classes.** Let $\mathcal P$ be a class of objects containing the zero objects and such that, in every short exact sequence $0\to X_1\to X_2\to X_3\to0$, $X_1,X_2\in\mathcal P$ implies $X_3\in\mathcal P$. If $Z$ is acyclic, strictly $\ge n_0$, with all terms in $\mathcal P$, then all its cycles lie in $\mathcal P$. If moreover $\Phi$ is an additive functor that sends every short exact sequence with $X_1\in\mathcal P$ to a short exact sequence, then $\Phi(Z)$ is acyclic. If $\mathcal P$ is also stable under isomorphism and binary biproducts, $\Phi$ sends quasi-isomorphisms between complexes strictly $\ge n_0$ with terms in $\mathcal P$ to quasi-isomorphisms.
--   - **Ext-acyclicity.** $G$ is *Ext-acyclic for $P$* if $\mathrm{Ext}^{q}(P,G)=0$ for all $q\ge1$ (a hypothesis, `def … : Prop`). It holds for injective $G$ and for zero $G$, is stable under isomorphism and biproducts, and in a short exact sequence it passes from $X_1,X_2$ to $X_3$ and from $X_1,X_3$ to $X_2$. If $X_1$ is Ext-acyclic for $P$, every map $P\to X_3$ lifts to $X_2$ and $\mathrm{Hom}(P,-)$ keeps the sequence short exact. Hence $\mathrm{Hom}(P,-)$ sends quasi-isomorphisms between complexes strictly $\ge n_0$ of Ext-acyclic objects to quasi-isomorphisms.
--   - **Computing $R^+F$.** With enough injectives and derived categories: if $f:X\to Y$ is a quasi-isomorphism of bounded-below complexes, $Y$ has injective terms and $F(f)$ is a quasi-isomorphism, then the unit $F(X)\to R^+F(X)$ is an isomorphism. In particular, for a bounded-below complex $X$ strictly $\ge n_0$ of objects Ext-acyclic for $P$, the unit of $R^+\mathrm{Hom}(P,-)$ at $X$ is an isomorphism ($X$ computes $R^+\mathrm{Hom}(P,-)$).
--
--   **Formalization Note.** The declarations are placed in Mathlib's namespaces (`CochainComplex`, `HomotopyCategory.Plus`, `CategoryTheory.Abelian`, `CategoryTheory.Functor`), not under `WeilConjectures`. Universes: the category in `Type u` with morphisms in `Type v`, Ext groups in `Type w`; $\mathrm{Hom}(P,-)$ is `preadditiveCoyoneda.obj (op P)` with values in `AddCommGrpCat.{v}`, whose derived category is assumed to exist. The unit is Mathlib's `Functor.rightDerivedFunctorPlusUnit`.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 15.6 (tag 05T8), p. 56, and Lemma 16.7 (Leray's acyclicity lemma, tag 015E), p. 59. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext-acyclic objects, and complexes of acyclic objects computing right derived functors -/

universe w v u

open CategoryTheory Limits Opposite Abelian

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (Z : CochainComplex C ℤ)

/-- The short complex `Z.cycles n ⟶ Z.X n ⟶ Z.cycles m` formed by the inclusion of cycles and the differential. -/
noncomputable abbrev cyclesShortComplex (n m : ℤ) : ShortComplex C :=
  ShortComplex.mk (Z.iCycles n) (Z.toCycles n m) (by
    rw [← cancel_mono (Z.iCycles m), Category.assoc, HomologicalComplex.toCycles_i,
      HomologicalComplex.iCycles_d, zero_comp])

lemma cyclesShortComplex_shortExact (n m : ℤ) (hnm : n + 1 = m) (h : Z.ExactAt m) :
    (Z.cyclesShortComplex n m).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (KernelFork.isLimitOfIsLimitOfIff' (Z.cyclesIsKernel n m (by simp [← hnm])) _
      fun _ φ ↦ by
        change _ ↔ φ ≫ Z.toCycles n m = 0
        rw [← Z.toCycles_i n m]
        exact ⟨fun h ↦ (cancel_mono (Z.iCycles m)).1 (by simpa using h),
          fun h ↦ by rw [← Category.assoc, h, zero_comp]⟩)
  mono_f := by change Mono (Z.iCycles n); infer_instance
  epi_g := Preadditive.epi_of_isZero_cokernel' _ (Z.homologyIsCokernel n m (by simp [← hnm]))
    h.isZero_homology

lemma quasiIso_iff_acyclic_mappingCone {K L : CochainComplex C ℤ}
    (f : K ⟶ L) : QuasiIso f ↔ (mappingCone f).Acyclic := by
  have h := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact h

end CochainComplex

namespace HomotopyCategory.Plus

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

lemma quotient_map_mem_quasiIso {K L : CochainComplex.Plus C} (φ : K ⟶ L) [QuasiIso φ.hom] :
    quasiIso C ((quotient C).map φ) :=
  (HomotopyCategory.quotient_map_mem_quasiIso_iff φ.hom).2
    ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)

variable (F : C ⥤ D) [F.Additive]

lemma mapHomotopyCategoryPlus_map_quotient_map_mem_quasiIso {K L : CochainComplex.Plus C}
    (φ : K ⟶ L) [QuasiIso ((F.mapHomologicalComplex _).map φ.hom)] :
    quasiIso D (F.mapHomotopyCategoryPlus.map ((quotient C).map φ)) :=
  (HomotopyCategory.quotient_map_mem_quasiIso_iff ((F.mapHomologicalComplex _).map φ.hom)).2
    ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)

end HomotopyCategory.Plus

namespace CochainComplex

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (𝒞 : ObjectProperty A) (h0 : ∀ X, IsZero X → 𝒞 X)
  (h3 : ∀ T : ShortComplex A, T.ShortExact → 𝒞 T.X₁ → 𝒞 T.X₂ → 𝒞 T.X₃)

include h0 h3 in

lemma prop_cycles_of_acyclic (Z : CochainComplex A ℤ) (n₀ : ℤ) [Z.IsStrictlyGE n₀]
    (hZ : Z.Acyclic) (hX : ∀ n, 𝒞 (Z.X n)) (n : ℤ) : 𝒞 (Z.cycles n) := by
  have base : ∀ m < n₀, 𝒞 (Z.cycles m) := fun m hm ↦
    h0 _ ((Z.isZero_of_isStrictlyGE n₀ m hm).of_mono (Z.iCycles m))
  by_cases hn : n < n₀
  · exact base n hn
  · refine Int.leInduction (base (n₀ - 1) (by lia)) (fun m _ hm ↦ ?_) n (by lia)
    exact h3 _ (Z.cyclesShortComplex_shortExact m (m + 1) rfl (hZ _)) hm (hX m)

variable (Φ : A ⥤ B) [Φ.Additive]
  (hΦ : ∀ T : ShortComplex A, T.ShortExact → 𝒞 T.X₁ → (T.map Φ).ShortExact)

include h0 h3 hΦ in

lemma acyclic_map_of_shortExact (Z : CochainComplex A ℤ) (n₀ : ℤ) [Z.IsStrictlyGE n₀]
    (hZ : Z.Acyclic) (hX : ∀ n, 𝒞 (Z.X n)) :
    ((Φ.mapHomologicalComplex _).obj Z).Acyclic := by
  intro n
  have hc := prop_cycles_of_acyclic 𝒞 h0 h3 Z n₀ hZ hX
  have e₀ := hΦ _ (Z.cyclesShortComplex_shortExact (n - 1) n (by lia) (hZ n)) (hc (n - 1))
  have e₁ := hΦ _ (Z.cyclesShortComplex_shortExact n (n + 1) rfl (hZ (n + 1))) (hc n)
  have e₂ := hΦ _ (Z.cyclesShortComplex_shortExact (n + 1) (n + 1 + 1) rfl (hZ _))
    (hc (n + 1))
  have hd : Z.d (n - 1) n ≫ Z.toCycles n (n + 1) = 0 := by
    rw [← cancel_mono (Z.iCycles (n + 1))]
    simp
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  let Sa : ShortComplex B := ShortComplex.mk (Φ.map (Z.d (n - 1) n))
    (Φ.map (Z.toCycles n (n + 1))) (by rw [← Φ.map_comp, hd, Φ.map_zero])
  let φ₁ : Sa ⟶ ((Φ.mapHomologicalComplex _).obj Z).sc' (n - 1) n (n + 1) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := Φ.map (Z.iCycles (n + 1))
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := by
        change 𝟙 _ ≫ Φ.map (Z.d n (n + 1)) = Φ.map _ ≫ Φ.map _
        rw [Category.id_comp, ← Φ.map_comp, HomologicalComplex.toCycles_i] }
  let φ₂ : Sa ⟶ (Z.cyclesShortComplex n (n + 1)).map Φ :=
    { τ₁ := Φ.map (Z.toCycles (n - 1) n)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change Φ.map _ ≫ Φ.map _ = Φ.map (Z.d (n - 1) n) ≫ 𝟙 _
        rw [Category.comp_id, ← Φ.map_comp, HomologicalComplex.toCycles_i]
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  have : Epi φ₂.τ₁ := e₀.epi_g
  have : Mono φ₁.τ₃ := e₂.mono_f
  have : Epi φ₁.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ₂.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).2 e₁.exact)

include h0 h3 hΦ in

lemma quasiIso_map_of_shortExact
    (hiso : ∀ X Y : A, (X ≅ Y) → 𝒞 X → 𝒞 Y) (hbiprod : ∀ X Y : A, 𝒞 X → 𝒞 Y → 𝒞 (X ⊞ Y))
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [QuasiIso f]
    (n₀ : ℤ) [X.IsStrictlyGE n₀] [Y.IsStrictlyGE n₀]
    (hX : ∀ n, 𝒞 (X.X n)) (hY : ∀ n, 𝒞 (Y.X n)) :
    QuasiIso ((Φ.mapHomologicalComplex _).map f) := by
  have hC := (quasiIso_iff_acyclic_mappingCone f).1 inferInstance
  have : (mappingCone f).IsStrictlyGE (n₀ - 1) := isStrictlyGE_mappingCone f n₀ n₀ (n₀ - 1)
  have hCX : ∀ n, 𝒞 ((mappingCone f).X n) := fun n ↦
    hiso _ _ (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm
      (hbiprod _ _ (hX (n + 1)) (hY n))
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ (acyclic_map_of_shortExact 𝒞 h0 h3 Φ hΦ _ (n₀ - 1) hC hCX n).of_iso
    (mappingCone.mapHomologicalComplexIso f _)

end CochainComplex

namespace CategoryTheory.Abelian

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]

/-- `G` is Ext-acyclic for `P`: `Ext P G (q + 1)` is trivial for every `q`. -/
def IsExtAcyclic (P G : A) : Prop := ∀ q : ℕ, Subsingleton (Ext P G (q + 1))

namespace IsExtAcyclic

variable {P : A}

lemma of_injective (G : A) [Injective G] : IsExtAcyclic P G :=
  fun _ ↦ subsingleton_of_forall_eq 0 fun ξ ↦ Ext.eq_zero_of_injective ξ

lemma of_isZero {G : A} (hG : IsZero G) : IsExtAcyclic P G :=
  fun _ ↦ subsingleton_of_forall_eq 0 fun ξ ↦ by
    rw [← Ext.comp_mk₀_id ξ, hG.eq_of_src (𝟙 G) 0, Ext.mk₀_zero, Ext.comp_zero]

lemma of_iso {G G' : A} (e : G ≅ G') (h : IsExtAcyclic P G) : IsExtAcyclic P G' :=
  fun q ↦ subsingleton_of_forall_eq 0 fun ξ ↦ by
    have : ξ = (ξ.comp (Ext.mk₀ e.inv) (add_zero _)).comp (Ext.mk₀ e.hom) (add_zero _) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
    rw [this, (h q).elim (ξ.comp _ _) 0, Ext.zero_comp]

variable {T : ShortComplex A} (hT : T.ShortExact)
include hT

lemma X₃ (h₁ : IsExtAcyclic P T.X₁) (h₂ : IsExtAcyclic P T.X₂) : IsExtAcyclic P T.X₃ := by
  intro q
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₃ _ hT ξ rfl ((h₁ (q + 1)).elim _ _)
  rw [← hη, (h₂ q).elim η 0, Ext.zero_comp]

lemma X₂ (h₁ : IsExtAcyclic P T.X₁) (h₃ : IsExtAcyclic P T.X₃) : IsExtAcyclic P T.X₂ := by
  intro q
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₂ _ hT ξ ((h₃ q).elim _ _)
  rw [← hη, (h₁ q).elim η 0, Ext.zero_comp]

lemma exists_comp_g (h₁ : IsExtAcyclic P T.X₁) (x : P ⟶ T.X₃) : ∃ y, y ≫ T.g = x := by
  obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₃ _ hT (Ext.mk₀ x) (zero_add 1)
    ((h₁ 0).elim _ _)
  obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 η
  exact ⟨y, (Ext.mk₀_bijective _ _).1 (by rw [← hη, Ext.mk₀_comp_mk₀])⟩

lemma shortExact_map_preadditiveCoyoneda (h₁ : IsExtAcyclic P T.X₁) :
    (T.map (preadditiveCoyoneda.obj (op P))).ShortExact := by
  have := hT.mono_f
  refine
    { exact := ?_
      mono_f := (AddCommGrpCat.mono_iff_injective _).2 fun a b h ↦
        (cancel_mono T.f).1 h
      epi_g := (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ exists_comp_g hT h₁ x }
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  exact hT.exact.lift' x hx

end IsExtAcyclic

lemma IsExtAcyclic.biprod {P G G' : A} (h : IsExtAcyclic P G) (h' : IsExtAcyclic P G') :
    IsExtAcyclic P (G ⊞ G') :=
  IsExtAcyclic.X₂ (ShortComplex.Splitting.ofHasBinaryBiproduct G G').shortExact h h'

lemma quasiIso_map_preadditiveCoyoneda (P : A) {X Y : CochainComplex A ℤ} (f : X ⟶ Y)
    [QuasiIso f] (n₀ : ℤ) [X.IsStrictlyGE n₀] [Y.IsStrictlyGE n₀]
    (hX : ∀ n, IsExtAcyclic P (X.X n)) (hY : ∀ n, IsExtAcyclic P (Y.X n)) :
    QuasiIso (((preadditiveCoyoneda.obj (op P)).mapHomologicalComplex _).map f) :=
  CochainComplex.quasiIso_map_of_shortExact (IsExtAcyclic P) (fun _ h ↦ .of_isZero h)
    (fun _ hT h₁ h₂ ↦ .X₃ hT h₁ h₂) _ (fun _ hT h₁ ↦ h₁.shortExact_map_preadditiveCoyoneda hT)
    (fun _ _ e h ↦ h.of_iso e) (fun _ _ h h' ↦ h.biprod h') f n₀ hX hY

end CategoryTheory.Abelian

namespace CategoryTheory.Functor

open HomotopyCategory.Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

lemma isIso_rightDerivedFunctorPlusUnit_app_quotient_obj {X Y : CochainComplex.Plus A}
    (f : X ⟶ Y) [QuasiIso f.hom] [∀ n, Injective (Y.obj.X n)]
    [QuasiIso ((F.mapHomologicalComplex _).map f.hom)] :
    IsIso (F.rightDerivedFunctorPlusUnit.app ((quotient _).obj X)) := by
  have w := F.rightDerivedFunctorPlusUnit.naturality ((quotient _).map f)
  have h₁ : IsIso (DerivedCategory.Plus.Qh.map
      (F.mapHomotopyCategoryPlus.map ((quotient _).map f))) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _
      (mapHomotopyCategoryPlus_map_quotient_map_mem_quasiIso _ f)
  have h₂ : IsIso (DerivedCategory.Plus.Qh.map ((quotient _).map f)) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _ (quotient_map_mem_quasiIso f)
  have h₃ : IsIso (F.rightDerivedFunctorPlusUnit.app ((quotient _).obj Y)) := inferInstance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app ((quotient _).obj X) ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map ((quotient _).map f))) := by
    rw [← Functor.comp_map, ← w]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₃
  exact IsIso.of_isIso_comp_right _
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map ((quotient _).map f)))

end CategoryTheory.Functor

namespace CategoryTheory.Abelian

open HomotopyCategory.Plus

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  [HasDerivedCategory A] [HasDerivedCategory AddCommGrpCat.{v}]

lemma isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (P : A)
    (X : CochainComplex.Plus A) (n₀ : ℤ) [X.obj.IsStrictlyGE n₀]
    (hX : ∀ n, IsExtAcyclic P (X.obj.X n)) :
    IsIso ((preadditiveCoyoneda.obj (op P)).rightDerivedFunctorPlusUnit.app
      ((quotient _).obj X)) := by
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective X n₀
  have : QuasiIso i.hom := (HomologicalComplex.mem_quasiIso_iff _).1 hi
  have : (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).IsStrictlyGE n₀ := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι _).mapHomologicalComplex _).obj L.obj) n₀
    infer_instance
  have : ∀ n, Injective (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj.X n) :=
    fun n ↦ (L.obj.X n).2
  have : QuasiIso (((preadditiveCoyoneda.obj (op P)).mapHomologicalComplex _).map i.hom) :=
    quasiIso_map_preadditiveCoyoneda P i.hom n₀ hX
      (fun n ↦ by exact IsExtAcyclic.of_injective (L.obj.X n).obj)
  exact (preadditiveCoyoneda.obj (op P)).isIso_rightDerivedFunctorPlusUnit_app_quotient_obj i

end CategoryTheory.Abelian


