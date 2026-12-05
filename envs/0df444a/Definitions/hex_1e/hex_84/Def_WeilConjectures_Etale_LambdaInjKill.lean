-- Prove2me | Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
-- name    : WeilConjectures_Etale_LambdaInjKill
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:13.938114+00:00
-- url     : https://prove2.me/theorems/1e84c216-ee15-53f3-9851-ccae03919d49
-- title:
--   Torsion étale sheaves as unions of their $n!$-torsion, and torsion embeddings
-- statement:
--   Let $X$ be a scheme (universe $u$).
--   - Elementwise facts on abelian sheaves on a site (sections of kernels, additivity of sections maps); $n$ kills the $n$-torsion $\operatorname{tors}(I,n)=\ker(n:I\to I)$.
--   - `LocTors F U s`: the section $s$ is locally killed by positive integers; stable under addition and maps; a sheaf is torsion iff all its sections are; direct sums and sheaves killed by some $n>0$ are torsion.
--   - `torsDiag F`, `torsCocone F`: the diagram $k\mapsto\operatorname{tors}(F,k!)$ and its cocone to $F$, a colimit when $F$ is torsion (`isColimit_torsCocone`).
--   - `torsEmb G N hG`: for $G$ killed by $N$, the monomorphism (instance `mono_torsEmb`) of $G$ into the $N$-torsion of a chosen injective hull of $G$.
--   - The map from a biproduct onto a pushout is an epimorphism (instance).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_59.Def_WeilConjectures_Etale_CohColimEtale
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion étale sheaves as unions of their $n!$-torsion, and torsion embeddings -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Sections

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}]

lemma homFreeSheafEquiv_zero (U : C) (F : Sheaf J Ab.{u + 1}) :
    homFreeSheafEquiv J U F 0 = 0 := by
  have h := homFreeSheafEquiv_comp (J := J) (0 : freeSheaf J U ⟶ F) (0 : F ⟶ F)
  rw [comp_zero] at h
  rw [h]
  rfl

lemma eq_zero_of_mono_app {F G : Sheaf J Ab.{u + 1}} (ι : F ⟶ G) [Mono ι] {U : C}
    (y : ToType (F.obj.obj (op U))) (h : ι.hom.app (op U) y = 0) : y = 0 := by
  obtain ⟨β, rfl⟩ := (homFreeSheafEquiv J U F).surjective y
  have hβ : β ≫ ι = 0 := (homFreeSheafEquiv J U G).injective (by
    rw [homFreeSheafEquiv_comp, h, homFreeSheafEquiv_zero])
  rw [(cancel_mono ι).1 (hβ.trans zero_comp.symm), homFreeSheafEquiv_zero]

lemma exists_kernel_section {F G : Sheaf J Ab.{u + 1}} (φ : F ⟶ G) {U : C}
    (t : ToType (F.obj.obj (op U))) (ht : φ.hom.app (op U) t = 0) :
    ∃ y : ToType ((kernel φ).obj.obj (op U)), (kernel.ι φ).hom.app (op U) y = t := by
  let α := (homFreeSheafEquiv J U F).symm t
  have hα : α ≫ φ = 0 := (homFreeSheafEquiv J U G).injective (by
    rw [homFreeSheafEquiv_comp, Equiv.apply_symm_apply, ht, homFreeSheafEquiv_zero])
  refine ⟨homFreeSheafEquiv J U _ (kernel.lift φ α hα), ?_⟩
  rw [← homFreeSheafEquiv_comp, kernel.lift_ι, Equiv.apply_symm_apply]

lemma nsmul_app {F G : Sheaf J Ab.{u + 1}} (f : F ⟶ G) (n : ℕ) (U : Cᵒᵖ)
    (x : ToType (F.obj.obj U)) : (n • f).hom.app U x = n • f.hom.app U x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Sheaf.Hom.add_app, AddCommGrpCat.hom_add_apply, ih, succ_nsmul]

lemma add_app {F G : Sheaf J Ab.{u + 1}} (f g : F ⟶ G) (U : Cᵒᵖ) (x : ToType (F.obj.obj U)) :
    (f + g).hom.app U x = f.hom.app U x + g.hom.app U x := by
  rw [Sheaf.Hom.add_app, AddCommGrpCat.hom_add_apply]

lemma comp_app {F G H : Sheaf J Ab.{u + 1}} (f : F ⟶ G) (g : G ⟶ H) (U : Cᵒᵖ)
    (x : ToType (F.obj.obj U)) : (f ≫ g).hom.app U x = g.hom.app U (f.hom.app U x) := rfl

end Sections

section Tors

universe v w

variable {C : Type w} [Category.{v} C] [Abelian C]

lemma nsmul_id_tors (I : C) (n : ℕ) : n • 𝟙 (tors I n) = 0 := by
  refine (cancel_mono (kernel.ι (n • 𝟙 I))).1 ?_
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ← Category.comp_id (kernel.ι _),
    ← Preadditive.comp_nsmul, kernel.condition]

lemma ι_comp_nsmul_of_dvd (I : C) {a b : ℕ} (h : a ∣ b) : kernel.ι (a • 𝟙 I) ≫ (b • 𝟙 I) = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [Preadditive.comp_nsmul, Category.comp_id, mul_nsmul,
    show a • kernel.ι (a • 𝟙 I) = kernel.ι (a • 𝟙 I) ≫ (a • 𝟙 I) by
      rw [Preadditive.comp_nsmul, Category.comp_id], kernel.condition, smul_zero]

end Tors

variable {X : Scheme.{u}}

/-- A section is locally killed by a positive integer. -/
def LocTors (F : SmallEtaleAbelianSheaf X) (U : X.Etale) (s : ToType (F.obj.obj (op U))) : Prop :=
  ∃ R ∈ Scheme.smallEtaleTopology X U, ∀ (V : X.Etale) (f : V ⟶ U), R f →
    ∃ n : ℕ, 0 < n ∧ n • F.obj.map f.op s = 0

lemma LocTors.add {F : SmallEtaleAbelianSheaf X} {U : X.Etale} {s t : ToType (F.obj.obj (op U))}
    (hs : LocTors F U s) (ht : LocTors F U t) : LocTors F U (s + t) := by
  obtain ⟨R, hR, hRs⟩ := hs
  obtain ⟨R', hR', hRt⟩ := ht
  refine ⟨R ⊓ R', (Scheme.smallEtaleTopology X).intersection_covering hR hR', fun V f hf ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := hRs V f hf.1
  obtain ⟨m, hm, hm'⟩ := hRt V f hf.2
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [map_add, smul_add, mul_nsmul, hn', smul_zero, mul_comm, mul_nsmul, hm', smul_zero,
    add_zero]

lemma LocTors.map {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) {U : X.Etale}
    {s : ToType (F.obj.obj (op U))} (hs : LocTors F U s) : LocTors G U (φ.hom.app (op U) s) := by
  obtain ⟨R, hR, hRs⟩ := hs
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := hRs V f hf
  refine ⟨n, hn, ?_⟩
  rw [← NatTrans.naturality_apply φ.hom f.op s, ← map_nsmul, hn', map_zero]

lemma LocTors.of_nsmul {F : SmallEtaleAbelianSheaf X} {U : X.Etale}
    {s : ToType (F.obj.obj (op U))} {n : ℕ} (hn : 0 < n) (hs : n • s = 0) : LocTors F U s :=
  ⟨⊤, (Scheme.smallEtaleTopology X).top_mem U, fun _ f _ ↦ ⟨n, hn, by rw [← map_nsmul, hs,
    map_zero]⟩⟩

lemma isTorsionSheaf_biprod {F G : SmallEtaleAbelianSheaf X} (hF : HenselPair.IsTorsionSheaf F)
    (hG : HenselPair.IsTorsionSheaf G) : HenselPair.IsTorsionSheaf (F ⊞ G) := by
  intro U s
  have e : s = (biprod.fst ≫ biprod.inl : F ⊞ G ⟶ F ⊞ G).hom.app (op U) s +
      (biprod.snd ≫ biprod.inr : F ⊞ G ⟶ F ⊞ G).hom.app (op U) s := by
    rw [← add_app, biprod.total]
    rfl
  rw [e, comp_app, comp_app]
  exact (LocTors.map _ (hF U _)).add (LocTors.map _ (hG U _))

lemma isTorsionSheaf_of_nsmul_id {F : SmallEtaleAbelianSheaf X} {n : ℕ} (hn : 0 < n)
    (h : n • 𝟙 F = 0) : HenselPair.IsTorsionSheaf F := by
  intro U s
  refine LocTors.of_nsmul hn ?_
  have := nsmul_app (𝟙 F) n (op U) s
  rw [h] at this
  exact this.symm

/-- The canonical map from the biproduct onto the pushout is an epimorphism. Registered as an instance. -/
instance epi_biprod_desc_pushout {A B D : SmallEtaleAbelianSheaf X} (f : A ⟶ B) (g : A ⟶ D) :
    Epi (biprod.desc (pushout.inl f g) (pushout.inr f g)) :=
  ⟨fun h₁ h₂ e ↦ pushout.hom_ext (by simpa using biprod.inl ≫= e)
    (by simpa using biprod.inr ≫= e)⟩

variable (F : SmallEtaleAbelianSheaf X)

/-- The diagram of `k!`-torsion subsheaves of `F`. -/
def torsDiag : ULift.{u + 1} ℕ ⥤ SmallEtaleAbelianSheaf X where
  obj k := tors F k.down.factorial
  map {k k'} h := kernel.lift _ (kernel.ι _)
    (ι_comp_nsmul_of_dvd F (Nat.factorial_dvd_factorial (by have h' : k ≤ k' := leOfHom h; exact h')))
  map_id k := (cancel_mono (kernel.ι _)).1 (by simp)
  map_comp f g := (cancel_mono (kernel.ι _)).1 (by simp)

/-- The cocone of `k!`-torsion subsheaves over `F`. -/
def torsCocone : Cocone (torsDiag F) where
  pt := F
  ι :=
    { app k := kernel.ι (k.down.factorial • 𝟙 F)
      naturality k k' h := by
        change kernel.lift _ (kernel.ι _) _ ≫ kernel.ι _ = kernel.ι _ ≫ 𝟙 F
        rw [kernel.lift_ι, Category.comp_id] }

variable {F}

theorem isColimit_torsCocone (hF : HenselPair.IsTorsionSheaf F) :
    Nonempty (IsColimit (torsCocone F)) := by
  refine TorsionColim.isColimit_of_local ?_ ?_
  · intro U s
    obtain ⟨R, hR, hRs⟩ := hF U s
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨n, hn, hns⟩ := hRs V f hf
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hn le_rfl
    refine ⟨ULift.up n, exists_kernel_section (n.factorial • 𝟙 F) (F.obj.map f.op s) ?_⟩
    rw [nsmul_app]
    change n.factorial • F.obj.map f.op s = 0
    rw [hc, mul_nsmul]
    exact (congrArg (c • ·) hns).trans (smul_zero c)
  · intro k U _ y hy
    have hy0 : y = 0 := eq_zero_of_mono_app (kernel.ι (k.down.factorial • 𝟙 F)) y hy
    refine ⟨⊤, (Scheme.smallEtaleTopology X).top_mem U, fun V f _ ↦ ⟨k, 𝟙 k, ?_⟩⟩
    rw [hy0, map_zero, map_zero]

/-- The embedding of a sheaf killed by `N` into the `N`-torsion of an injective hull. -/
def torsEmb (G : SmallEtaleAbelianSheaf X) (N : ℕ) (hG : N • 𝟙 G = 0) :
    G ⟶ tors (Injective.under G) N :=
  kernel.lift _ (Injective.ι G) (by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp (Injective.ι G),
      ← Preadditive.nsmul_comp, hG, zero_comp])

/-- The torsion embedding is a monomorphism. Registered as an instance. -/
instance mono_torsEmb (G : SmallEtaleAbelianSheaf X) (N : ℕ) (hG : N • 𝟙 G = 0) :
    Mono (torsEmb G N hG) :=
  have : Mono (torsEmb G N hG ≫ kernel.ι _) := by rw [torsEmb, kernel.lift_ι]; infer_instance
  mono_of_mono _ (kernel.ι _)

end WeilConjectures.Etale.LambdaInj


