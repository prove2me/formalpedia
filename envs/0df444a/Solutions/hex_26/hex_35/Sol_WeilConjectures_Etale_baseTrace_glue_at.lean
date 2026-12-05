-- Prove2me | solution 1 for WeilConjectures.Etale.baseTrace_glue_at
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:38:49.781343+00:00
-- url     : https://prove2.me/submissions/c7a90b45-7654-4adf-8bc8-e67879998658

import Mathlib
import Definitions.hex_cd.hex_e9.Def_WeilConjectures_Etale_ExtraordinaryCech_IsColimitGenCoverSigmaCoforkDefs
import Theorems.hex_9a.hex_a9.Thm_WeilConjectures_PoincareDuality_TraceFK_existsUnique_generatorTraceGlue
import Definitions.hex_e1.hex_97.Def_WeilConjectures_Etale_ExtraordinaryCech_IsColimit_genCoverSigmaCofork
import Theorems.hex_d9.hex_4d.Thm_WeilConjectures_Etale_baseTrace_coherent
import Theorems.hex_ee.hex_43.Thm_WeilConjectures_Etale_genArrow_comp
import Theorems.hex_77.hex_4d.Thm_WeilConjectures_Etale_genArrow_eSec
import Theorems.hex_3c.hex_c0.Thm_WeilConjectures_Etale_shriek_constZN_uniform_torsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.baseTrace_glue_at`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

local instance beSheafColimits {X : Scheme.{0}} : HasColimitsOfSize.{0, 0} (SmallEtaleAbelianSheaf X) :=
  letI : HasColimitsOfSize.{1, 1} (SmallEtaleAbelianSheaf X) :=
    IsGrothendieckAbelian.hasColimits.{1} (SmallEtaleAbelianSheaf X)
  hasColimitsOfSizeShrink.{0, 0, 1, 1} (SmallEtaleAbelianSheaf X)

local instance beCoprod {X : Scheme.{0}} (I : Type) : HasColimitsOfShape (Discrete I) (SmallEtaleAbelianSheaf X) :=
  @HasColimitsOfSize.has_colimits_of_shape _ _ (beSheafColimits (X := X)) (Discrete I) _

local instance beEtaleHom {X : Scheme.{0}} (R : X.Etale) : Etale R.hom := R.prop

section Cover

variable {U : Scheme.{0}} (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
  (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base)

private def cW (x : U) : Scheme.{0} := (hBc x).choose

private def cι (x : U) : cW B hBc x ⟶ U := (hBc x).choose_spec.choose

private theorem cι_open (x : U) : IsOpenImmersion (cι B hBc x) := (hBc x).choose_spec.choose_spec.1

private theorem cι_B (x : U) : B (cι B hBc x) := (hBc x).choose_spec.choose_spec.2.1

private theorem cι_mem (x : U) : x ∈ Set.range (cι B hBc x).base := (hBc x).choose_spec.choose_spec.2.2

attribute [local instance] cι_open

private abbrev pc (R : U.Etale) (x : U) : U.Etale :=
  Scheme.Etale.mk (pullback.fst R.hom (cι B hBc x) ≫ R.hom)

private abbrev pπ (R : U.Etale) (x : U) : pc B hBc R x ⟶ R :=
  MorphismProperty.Over.homMk (pullback.fst R.hom (cι B hBc x)) rfl trivial

private abbrev pg (R : U.Etale) (x : U) : pc B hBc R x ⟶ Scheme.Etale.mk (cι B hBc x) :=
  MorphismProperty.Over.homMk (pullback.snd R.hom (cι B hBc x)) pullback.condition.symm trivial

private theorem pc_cover (R : U.Etale) :
    Sieve.ofArrows (pc B hBc R) (pπ B hBc R) ∈ Scheme.smallEtaleTopology U R := by
  refine mem_smallEtaleTopology_of_jointly_surjective _ (pc B hBc R) (pπ B hBc R)
    (fun x => Sieve.ofArrows_mk _ _ x) ?_
  refine Set.eq_univ_of_forall fun r => Set.mem_iUnion.2 ⟨R.hom.base r, ?_⟩
  change r ∈ Set.range (pullback.fst R.hom (cι B hBc (R.hom.base r)))
  rw [IsOpenImmersion.range_pullbackFst (cι B hBc (R.hom.base r)) R.hom]
  exact cι_mem B hBc (R.hom.base r)

end Cover

section Glue

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
  {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
  (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
  (ν : ℕ) (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
  (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base)

attribute [local instance] cι_open

include hℓ hproj in
set_option backward.isDefEq.respectTransparency.types false in

private theorem pc_glue (R : U.Etale) {A : Ab.{1}}
    (u : ∀ x : U, (compactH j (2 * d)).obj (genSheaf (pc B hBc R x) (ℓ ^ (ν + 1))) ⟶ A)
    (hu : ∀ q : U × U, (compactH j (2 * d)).map
        (genArrow (pullback.fst (pπ B hBc R q.1) (pπ B hBc R q.2)) (ℓ ^ (ν + 1))) ≫ u q.1 =
      (compactH j (2 * d)).map
        (genArrow (pullback.snd (pπ B hBc R q.1) (pπ B hBc R q.2)) (ℓ ^ (ν + 1))) ≫ u q.2) :
    ∃! τ : (compactH j (2 * d)).obj (genSheaf R (ℓ ^ (ν + 1))) ⟶ A,
      ∀ x, (compactH j (2 * d)).map (genArrow (pπ B hBc R x) (ℓ ^ (ν + 1))) ≫ τ = u x := by
  let N := ℓ ^ (ν + 1)
  have : HasCoproduct (fun x : U => genSheaf (pc B hBc R x) N) :=
    HasColimitsOfShape.has_colimit (C := SmallEtaleAbelianSheaf U) _
  have : HasCoproduct (fun q : U × U => genSheaf (pullback (pπ B hBc R q.1) (pπ B hBc R q.2)) N) :=
    HasColimitsOfShape.has_colimit (C := SmallEtaleAbelianSheaf U) _
  let v := fun x : U => genArrow (pπ B hBc R x) N
  let l := fun q : U × U => genArrow (pullback.fst (pπ B hBc R q.1) (pπ B hBc R q.2)) N
  let r := fun q : U × U => genArrow (pullback.snd (pπ B hBc R q.1) (pπ B hBc R q.2)) N
  have hcond : Sigma.desc (fun q : U × U => l q ≫ Sigma.ι (fun x => genSheaf (pc B hBc R x) N) q.1) ≫
        Sigma.desc v =
      Sigma.desc (fun q : U × U => r q ≫ Sigma.ι (fun x => genSheaf (pc B hBc R x) N) q.2) ≫
        Sigma.desc v := by
    refine Sigma.hom_ext _ _ fun q => ?_
    simp only [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, l, r, v]
    rw [← genArrow_comp, ← genArrow_comp, pullback.condition]
  have hc := WeilConjectures.Etale.ExtraordinaryCech.isColimit_genCoverSigmaCofork (pπ B hBc R)
    (pc_cover B hBc R) N v l r (fun x => genArrow_eSec _ _) (fun q => genArrow_eSec _ _)
    (fun q => genArrow_eSec _ _) hcond
  have hF : ℓ ^ (ν + 1) • 𝟙 (∐ fun q : U × U =>
      genSheaf (pullback (pπ B hBc R q.1) (pπ B hBc R q.2)) N) = 0 :=
    shriek_constZN_uniform_torsion U (fun q : U × U => (pullback (pπ B hBc R q.1) (pπ B hBc R q.2)).left)
      (fun q => (pullback (pπ B hBc R q.1) (pπ B hBc R q.2)).hom) ℓ (ν + 1) (fun _ => ν) (fun _ => le_rfl)
  have hG : ℓ ^ (ν + 1) • 𝟙 (∐ fun x : U => genSheaf (pc B hBc R x) N) = 0 :=
    shriek_constZN_uniform_torsion U (fun x : U => (pc B hBc R x).left) (fun x => (pc B hBc R x).hom) ℓ (ν + 1)
      (fun _ => ν) (fun _ => le_rfl)
  exact existsUnique_generatorTraceGlue ℓ hℓ j p hproj d
    (G := fun x : U => genSheaf (pc B hBc R x) N)
    (F := fun q : U × U => genSheaf (pullback (pπ B hBc R q.1) (pπ B hBc R q.2)) N)
    (V := genSheaf R N) Prod.fst Prod.snd l r v hcond hc (ν + 1) hF hG u hu

end Glue

private abbrev pmap {U : Scheme.{0}} (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
    (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base)
    {R V : U.Etale} (f : R ⟶ V) (hf : f.left ≫ V.hom = R.hom) (x : U) :
    pc B hBc R x ⟶ pc B hBc V x :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst R.hom (cι B hBc x) ≫ f.left) (pullback.snd R.hom (cι B hBc x))
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst R.hom (cι B hBc x) ≫ ·) hf).trans
        pullback.condition)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst R.hom (cι B hBc x) ≫ ·) hf)))) trivial

private theorem be_w {U : Scheme.{0}} {R V : U.Etale} (f : R ⟶ V) : f.left ≫ V.hom = R.hom := by
  have h := f.w
  simp only [Functor.id_map, Functor.const_obj_obj, Functor.id_obj] at h
  exact h.trans (Category.comp_id _)

section Main

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
  {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
  (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
  (ν : ℕ)

attribute [local instance] cι_open

include hℓ hproj in
set_option backward.isDefEq.respectTransparency.types false in

/-- Gluing base traces at one étale object -/
theorem _root_.solution {A : Ab.{1}} (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
    (T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], B ι →
      ((compactH j (2 * d)).obj (genSheaf (Scheme.Etale.mk ι) (ℓ ^ (ν + 1))) ⟶ A))
    (hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι))
    (hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W) [IsOpenImmersion b],
      (compactH j (2 * d)).map (genArrow (genTransitionSiteArrow ι b) (ℓ ^ (ν + 1))) ≫ T ι hι =
        T (b ≫ ι) (hBs ι b hι))
    (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base)
    (V : U.Etale) :
    ∃! τ : (compactH j (2 * d)).obj (genSheaf V (ℓ ^ (ν + 1))) ⟶ A,
      ∀ (Q : U.Etale) ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (f : Q ⟶ V)
        (g : Q ⟶ Scheme.Etale.mk ι),
        (compactH j (2 * d)).map (genArrow f (ℓ ^ (ν + 1))) ≫ τ =
          (compactH j (2 * d)).map (genArrow g (ℓ ^ (ν + 1))) ≫ T ι hι := by
  let H := compactH j (2 * d)
  let N := ℓ ^ (ν + 1)
  have hcoh := baseTrace_coherent H N B T hBs hT

  let u : ∀ x : U, H.obj (genSheaf (pc B hBc V x) N) ⟶ A := fun x =>
    H.map (genArrow (pg B hBc V x) N) ≫ T (cι B hBc x) (cι_B B hBc x)
  have hu : ∀ q : U × U, H.map (genArrow (pullback.fst (pπ B hBc V q.1) (pπ B hBc V q.2)) N) ≫ u q.1 =
      H.map (genArrow (pullback.snd (pπ B hBc V q.1) (pπ B hBc V q.2)) N) ≫ u q.2 := by
    intro q
    simp only [u]
    rw [← Category.assoc, ← H.map_comp, ← genArrow_comp, ← Category.assoc, ← H.map_comp, ← genArrow_comp]
    exact hcoh _ _ (cι_B B hBc q.1) _ (cι_B B hBc q.2) _ _
  obtain ⟨τ, hτ, -⟩ := pc_glue ℓ hℓ j p hproj d ν B hBc V u hu

  have key : ∀ (Q : U.Etale) ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (f : Q ⟶ V)
      (g : Q ⟶ Scheme.Etale.mk ι), H.map (genArrow f N) ≫ τ = H.map (genArrow g N) ≫ T ι hι := by
    intro Q W ι _ hι f g
    let u' : ∀ x : U, H.obj (genSheaf (pc B hBc Q x) N) ⟶ A := fun x =>
      H.map (genArrow (pπ B hBc Q x) N) ≫ H.map (genArrow g N) ≫ T ι hι
    have hu' : ∀ q : U × U, H.map (genArrow (pullback.fst (pπ B hBc Q q.1) (pπ B hBc Q q.2)) N) ≫ u' q.1 =
        H.map (genArrow (pullback.snd (pπ B hBc Q q.1) (pπ B hBc Q q.2)) N) ≫ u' q.2 := by
      intro q
      simp only [u']
      rw [← Category.assoc, ← H.map_comp, ← genArrow_comp, ← Category.assoc, ← H.map_comp, ← genArrow_comp,
        pullback.condition]
      simp only [genArrow_comp, H.map_comp, Category.assoc]
    refine (pc_glue ℓ hℓ j p hproj d ν B hBc Q u' hu').unique (fun x => ?_) (fun x => rfl)

    let c := pmap B hBc f (be_w f) x
    have hc1 : c ≫ pπ B hBc V x = pπ B hBc Q x ≫ f :=
      MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
    have hc2 : c ≫ pg B hBc V x = pg B hBc Q x :=
      MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
    simp only [u']
    rw [← Category.assoc, ← H.map_comp, ← genArrow_comp, ← hc1, genArrow_comp, H.map_comp, Category.assoc,
      hτ x]
    simp only [u]
    rw [← Category.assoc, ← H.map_comp, ← genArrow_comp, hc2, ← Category.assoc, ← H.map_comp, ← genArrow_comp]
    exact hcoh _ _ (cι_B B hBc x) _ hι _ _
  refine ⟨τ, key, fun τ' hτ' => ?_⟩
  refine (pc_glue ℓ hℓ j p hproj d ν B hBc V u hu).unique (fun x => ?_) hτ
  exact hτ' _ _ (cι_B B hBc x) _ _

end Main

end WeilConjectures.Etale
end

end
