-- Prove2me | Definitions.hex_e1.hex_97.Def_WeilConjectures_Etale_ExtraordinaryCech_IsColimit_genCoverSigmaCofork
-- name    : WeilConjectures_Etale_ExtraordinaryCech_IsColimit_genCoverSigmaCofork
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:00:41.292617+00:00
-- url     : https://prove2.me/theorems/e197a25f-8466-5cb3-91f6-3a0e8be1c958
-- title:
--   The Čech coequalizer of an arbitrary étale generator cover
-- statement:
--   Same setting as `isColimit_finiteGeneratorCoverCofork`, for an arbitrary (possibly infinite) étale covering $(a_i:W_i\to V)_{i\in I}$ and with the biproducts replaced by coproducts: `isColimit_genCoverSigmaCofork` is the colimit structure on the cofork $\coprod_{i,i'}G(W_i\times_VW_{i'})\rightrightarrows\coprod_iG(W_i)\to G(V)$. The coproducts exist because the category of abelian étale sheaves is a Grothendieck abelian category.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8–6.2.9 and (6.2.9.1), pp. 266–267 (which "keeps a meaning for infinite $I$"). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_41.Def_WeilConjectures_Etale_ExtraordinaryCech_IsColimitGenCoverSigmaCoforkDefs3

attribute [local instance] WeilConjectures.Etale.ExtraordinaryCech.genCoverSheafColimits WeilConjectures.Etale.ExtraordinaryCech.genCoverCoproducts

/-! # Definition of `WeilConjectures.Etale.ExtraordinaryCech.isColimit_genCoverSigmaCofork` (published as a definition, D328) -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.ExtraordinaryCech

section GeneratorSections

variable {X : Scheme.{u}}

private lemma source_presheaf_map_comp_apply
    {C : Type (u + 1)} [categoryC : Category.{u} C]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (x : ToType (P.obj (op D))) :
    P.map (a ≫ b).op x = P.map a.op (P.map b.op x) := by
  rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

private lemma source_isSheaf_forget (F : SmallEtaleAbelianSheaf X) :
    Presieve.IsSheaf (Scheme.smallEtaleTopology X) (F.obj ⋙ forget Ab) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F.obj (forget Ab)).mp F.property)

private lemma source_zmodHom_one (N : ℕ) {M : Ab.{u + 1}} (t : ToType M) (ht : N • t = 0) :
    zmodHom N t ht (ULift.up 1) = t := by
  simp only [zmodHom, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply]
  have e : (AddEquiv.ulift.toAddMonoidHom (ULift.up.{u + 1} (1 : ZMod N)) : ZMod N) =
      ((1 : ℤ) : ZMod N) := by simp; rfl
  rw [e, ZMod.lift_coe]
  simp

private lemma source_zmodAb_hom_ext {N : ℕ} {M : Ab.{u + 1}} {f g : zmodAb N ⟶ M}
    (h : f (ULift.up 1) = g (ULift.up 1)) : f = g := by
  ext ⟨x⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have e : (ULift.up (k : ZMod N) : ULift.{u + 1} (ZMod N)) = k • ULift.up 1 := by
    ext; simp
  change f (ULift.up (k : ZMod N)) = g (ULift.up (k : ZMod N))
  rw [e, map_zsmul, map_zsmul, h]

variable {G : SmallEtaleAbelianSheaf X} {V : X.Etale} {N : ℕ}

private lemma source_app_eSec_terminal (α : genSheaf V N ⟶ G) :
    α.hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) =
      ((cAdj V).homEquiv _ _ ((shriekAdj V.hom).homEquiv _ _ α)) (ULift.up 1) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  rfl

private lemma source_gen_app_eSec_terminal (t : ToType (G.obj.obj (op V))) (ht : N • t = 0) :
    (gen t ht).hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) = tTop t := by
  rw [source_app_eSec_terminal, gen, Equiv.apply_symm_apply, Equiv.apply_symm_apply, source_zmodHom_one]

private lemma source_eSec_terminal_eq : eSec' V N = (genSheaf V N).obj.map (isoTop V).hom.op (eSec V N) := by
  rw [eSec, ← source_presheaf_map_comp_apply, Iso.hom_inv_id, op_id,
    CategoryTheory.Functor.map_id]
  rfl

private lemma source_app_eSec_terminal_eq (α : genSheaf V N ⟶ G) :
    α.hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) =
      tTop (α.hom.app (op V) (eSec V N)) := by
  rw [source_eSec_terminal_eq, tTop]
  exact NatTrans.naturality_apply α.hom _ _

private lemma source_gen_app_eSec (t : ToType (G.obj.obj (op V))) (ht : N • t = 0) :
    (gen t ht).hom.app (op V) (eSec V N) = t := by
  have h := (source_app_eSec_terminal_eq (gen t ht)).symm.trans (source_gen_app_eSec_terminal t ht)
  have hinj : Function.Injective (G.obj.map (isoTop V).hom.op) := by
    intro a b hab
    have hback := congrArg (G.obj.map (isoTop V).inv.op) hab
    rwa [← source_presheaf_map_comp_apply, ← source_presheaf_map_comp_apply,
      Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id] at hback
  exact hinj h

private lemma source_hom_ext_eSec {α β : genSheaf V N ⟶ G}
    (h : α.hom.app (op V) (eSec V N) = β.hom.app (op V) (eSec V N)) : α = β := by
  apply ((shriekAdj V.hom).homEquiv _ _).injective
  apply ((cAdj V).homEquiv _ _).injective
  apply source_zmodAb_hom_ext
  rw [← source_app_eSec_terminal, ← source_app_eSec_terminal, source_app_eSec_terminal_eq, source_app_eSec_terminal_eq, h]

private lemma source_nsmul_eSec : N • eSec V N = 0 := by
  have h1 : N • (ULift.up.{u + 1} (1 : ZMod N)) = 0 := by ext; simp
  have h2 : N • eSec' V N = 0 := by
    have a := map_nsmul (ConcreteCategory.hom ((cAdj V).unit.app (zmodAb N))) N (ULift.up 1)
    have b := map_nsmul (ConcreteCategory.hom
      (((shriekAdj V.hom).unit.app (const V.left (zmodAb N))).hom.app (op (termObj V.left)))) N
      ((cAdj V).unit.app (zmodAb N) (ULift.up 1))
    rw [h1, map_zero] at a
    exact b.symm.trans ((congrArg _ a).symm.trans (map_zero _))
  have c := map_nsmul (ConcreteCategory.hom ((genSheaf V N).obj.map (isoTop V).inv.op)) N
    (eSec' V N)
  rw [h2, map_zero] at c
  exact c.symm

end GeneratorSections

set_option backward.isDefEq.respectTransparency.types false in

private theorem source_existsUnique_genCoverDesc {U : Scheme.{u}} {V : U.Etale}
    {I : Type u} {W : I → U.Etale} (a : ∀ i, W i ⟶ V)
    (ha : Sieve.ofArrows W a ∈ Scheme.smallEtaleTopology U V)
    {G : SmallEtaleAbelianSheaf U} (N : ℕ) (u : ∀ i, genSheaf (W i) N ⟶ G)
    (hu : ∀ ⦃T : U.Etale⦄ ⦃i j : I⦄ (p : T ⟶ W i) (q : T ⟶ W j),
      p ≫ a i = q ≫ a j →
      G.obj.map p.op ((u i).hom.app (op (W i)) (eSec (W i) N)) =
        G.obj.map q.op ((u j).hom.app (op (W j)) (eSec (W j) N))) :
    ∃! v : genSheaf V N ⟶ G, ∀ i,
      G.obj.map (a i).op (v.hom.app (op V) (eSec V N)) =
        (u i).hom.app (op (W i)) (eSec (W i) N) := by
  let t (i : I) := (u i).hom.app (op (W i)) (eSec (W i) N)
  have hsh := (Presieve.isSheafFor_iff_generate (Presieve.ofArrows W a)).2
    (source_isSheaf_forget G _ ha)
  have ht : Presieve.Arrows.Compatible (G.obj ⋙ forget Ab) a t :=
    fun _ _ _ p q h ↦ hu p q h
  obtain ⟨s, hs, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hsh t ht
  have hN : N • s = 0 := by
    apply hsh.isSeparatedFor.ext
    rintro _ _ ⟨i⟩
    change G.obj.map (a i).op (N • s) = G.obj.map (a i).op 0
    have hi : N • t i = 0 := by
      simp only [t, ← map_nsmul, source_nsmul_eSec, map_zero]
    have hsi : G.obj.map (a i).op s = t i := hs i
    have hm := map_nsmul (G.obj.map (a i).op).hom N
      (show ToType (G.obj.obj (op V)) from s)
    change G.obj.map (a i).op (N • s) = N • G.obj.map (a i).op s at hm
    exact hm.trans ((congrArg (N • ·) hsi).trans (hi.trans (map_zero _).symm))
  refine ⟨gen s hN, ?_, ?_⟩
  · intro i
    rw [source_gen_app_eSec]
    exact hs i
  · intro v hv
    apply source_hom_ext_eSec
    rw [source_gen_app_eSec]
    exact huniq _ hv

section GeneratorCover

variable {U : Scheme.{u}} {V : U.Etale} {I : Type u}
  {W : I → U.Etale} (a : ∀ i, W i ⟶ V)
  (ha : Sieve.ofArrows W a ∈ Scheme.smallEtaleTopology U V)
  [coverPullbacks : HasPullbacks U.Etale] (N : ℕ)

local notation "G(" T ")" => genSheaf T N
local notation "G₀" => (fun i ↦ G(W i))
set_option quotPrecheck false
local notation "G₁" => (fun p : I × I ↦ G(pullback (a p.1) (a p.2)))

set_option backward.isDefEq.respectTransparency.types false in

def isColimit_genCoverSigmaCofork
    (v : ∀ i, G(W i) ⟶ G(V))
    (l : ∀ p : I × I, G₁ p ⟶ G(W p.1))
    (r : ∀ p : I × I, G₁ p ⟶ G(W p.2))
    (hv : ∀ i, (v i).hom.app (op (W i)) (eSec (W i) N) =
      (G(V)).obj.map (a i).op (eSec V N))
    (hl : ∀ p : I × I, (l p).hom.app _ (eSec _ N) =
      (G(W p.1)).obj.map (pullback.fst (a p.1) (a p.2)).op (eSec (W p.1) N))
    (hr : ∀ p : I × I, (r p).hom.app _ (eSec _ N) =
      (G(W p.2)).obj.map (pullback.snd (a p.1) (a p.2)).op (eSec (W p.2) N))
    (h : Limits.Sigma.desc (fun p : I × I ↦ l p ≫ Limits.Sigma.ι G₀ p.1) ≫ Limits.Sigma.desc v =
      Limits.Sigma.desc (fun p : I × I ↦ r p ≫ Limits.Sigma.ι G₀ p.2) ≫ Limits.Sigma.desc v) :
    IsColimit (Cofork.ofπ (Limits.Sigma.desc v) h) := by
  apply Cofork.IsColimit.ofExistsUnique
  intro s
  let u (i : I) := Limits.Sigma.ι G₀ i ≫ s.π
  have hface (p : I × I) : l p ≫ u p.1 = r p ≫ u p.2 := by
    have h := congrArg (fun f ↦ Limits.Sigma.ι G₁ p ≫ f) s.condition
    simpa only [u, Sigma.ι_desc_assoc, Category.assoc] using h
  have he (p : I × I) :
      s.pt.obj.map (pullback.fst (a p.1) (a p.2)).op
          ((u p.1).hom.app (op (W p.1)) (eSec (W p.1) N)) =
        s.pt.obj.map (pullback.snd (a p.1) (a p.2)).op
          ((u p.2).hom.app (op (W p.2)) (eSec (W p.2) N)) := by
    have h := congrArg (fun (m : G₁ p ⟶ s.pt) ↦ m.hom.app _ (eSec _ N)) (hface p)
    change (u p.1).hom.app _ ((l p).hom.app _ (eSec _ N)) =
      (u p.2).hom.app _ ((r p).hom.app _ (eSec _ N)) at h
    rw [hl p, hr p, NatTrans.naturality_apply (u p.1).hom,
      NatTrans.naturality_apply (u p.2).hom] at h
    exact h
  obtain ⟨g, hg, huniq⟩ := source_existsUnique_genCoverDesc a ha N u (by
    intro T i j f k h
    let m := pullback.lift f k h
    have hf : m ≫ pullback.fst (a i) (a j) = f := pullback.lift_fst _ _ _
    have hk : m ≫ pullback.snd (a i) (a j) = k := pullback.lift_snd _ _ _
    rw [← hf, ← hk]
    simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg (s.pt.obj.map m.op) (he (i, j)))
  have hg' (t : G(V) ⟶ s.pt) (i : I) :
      v i ≫ t = u i ↔ s.pt.obj.map (a i).op (t.hom.app (op V) (eSec V N)) =
        (u i).hom.app (op (W i)) (eSec (W i) N) := by
    have h : (v i ≫ t).hom.app (op (W i)) (eSec (W i) N) =
        s.pt.obj.map (a i).op (t.hom.app (op V) (eSec V N)) := by
      change t.hom.app (op (W i)) ((v i).hom.app (op (W i)) (eSec (W i) N)) = _
      rw [hv i, NatTrans.naturality_apply t.hom]
    exact ⟨fun h' ↦ h.symm.trans (congrArg
      (fun (m : G(W i) ⟶ s.pt) ↦ m.hom.app (op (W i)) (eSec (W i) N)) h'),
      fun h' ↦ source_hom_ext_eSec (h.trans h')⟩
  refine ⟨g, ?_, ?_⟩
  · change Limits.Sigma.desc v ≫ g = s.π
    exact Sigma.hom_ext _ _ (fun i ↦ by
      rw [Sigma.ι_desc_assoc]
      exact (hg' g i).2 (hg i))
  · intro t ht
    change Limits.Sigma.desc v ≫ t = s.π at ht
    exact huniq t (fun i ↦ (hg' t i).1 (by
      have e := congrArg (fun f ↦ Limits.Sigma.ι G₀ i ≫ f) ht
      simpa only [Sigma.ι_desc_assoc, u] using e))

end GeneratorCover

end WeilConjectures.Etale.ExtraordinaryCech
end

end


