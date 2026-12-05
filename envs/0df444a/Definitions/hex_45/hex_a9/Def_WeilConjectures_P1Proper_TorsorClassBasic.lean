-- Prove2me | Definitions.hex_45.hex_a9.Def_WeilConjectures_P1Proper_TorsorClassBasic
-- name    : WeilConjectures_P1Proper_TorsorClassBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:47.118837+00:00
-- url     : https://prove2.me/theorems/45a9da14-7a0b-5383-b6c7-9e0b6b276585
-- title:
--   Pointwise torsors under a finite group
-- statement:
--   A `PtTorsor B M` is a finite étale $p:E\to B$ with an action of the abelian group $M$ by $B$-endomorphisms that is simply transitive on geometric fibres; every finite étale $M$-torsor gives one (`toPt`). Basic rules: $a_ma_n=a_{m+n}$ and $a_ma_{-m}=\mathrm{id}$.
-- source:
--   Stacks Project, Tags 03AJ and 03RV; formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_6b.hex_40.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCoversComplement
import Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pointwise torsors under a finite group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u v

structure PtTorsor (B : Scheme.{u}) (M : Type v) [AddCommGroup M] where

  E : Scheme.{u}

  p : E ⟶ B
  isFinite_p : IsFinite p
  etale_p : AlgebraicGeometry.Etale p

  act : M → (E ⟶ E)
  act_p : ∀ m, act m ≫ p = p
  act_zero : act 0 = 𝟙 E
  act_add : ∀ m n, act (m + n) = act m ≫ act n

  free_pt : ∀ (Y : Scheme.{u}) (y : Y) (x : Spec (Y.residueField y) ⟶ E) (m : M),
    x ≫ act m = x → m = 0

  trans_pt : ∀ (Y : Scheme.{u}) (y : Y) (x x' : Spec (Y.residueField y) ⟶ E),
    x ≫ p = x' ≫ p → ∃ m, x' = x ≫ act m

attribute [instance] PtTorsor.isFinite_p PtTorsor.etale_p
attribute [reassoc (attr := simp)] PtTorsor.act_p

variable {B : Scheme.{u}} {M : Type v} [AddCommGroup M]

def toPt (P : FEtTorsor B M) : PtTorsor B M where
  E := P.E
  p := P.p
  isFinite_p := P.isFinite_p
  etale_p := P.etale_p
  act := P.act
  act_p := P.act_p
  act_zero := P.act_zero
  act_add := P.act_add
  free_pt _ _ x m hx := P.free _ inferInstance x m hx
  trans_pt _ _ x x' h := P.trans _ inferInstance x x' h

namespace PtTorsor

variable (P : PtTorsor B M)

lemma act_comp_act (m n : M) : P.act m ≫ P.act n = P.act (m + n) := (P.act_add m n).symm

lemma act_neg_comp (m : M) : P.act m ≫ P.act (-m) = 𝟙 _ := by
  rw [act_comp_act, add_neg_cancel, P.act_zero]

lemma act_comp_neg (m : M) : P.act (-m) ≫ P.act m = 𝟙 _ := by
  rw [act_comp_act, neg_add_cancel, P.act_zero]

instance isIso_act (m : M) : IsIso (P.act m) := ⟨⟨P.act (-m), act_neg_comp P m, act_comp_neg P m⟩⟩

lemma eq_of_pt {Y : Scheme.{u}} {y : Y} (x : Spec (Y.residueField y) ⟶ P.E) {m n : M}
    (h : x ≫ P.act m = x ≫ P.act n) : m = n := by
  have h' : x ≫ P.act (m - n) = x := by
    rw [sub_eq_add_neg, P.act_add, ← Category.assoc, h, Category.assoc, act_neg_comp,
      Category.comp_id]
  exact sub_eq_zero.1 (P.free_pt Y y x _ h')

abbrev graph (m : M) : P.E ⟶ pullback P.p P.p :=
  pullback.lift (𝟙 _) (P.act m) (by simp)

instance isOpenImmersion_graph (m : M) : IsOpenImmersion (P.graph m) :=
  (isOpenImmersion_and_isClosedImmersion_of_comp_eq_id (pullback.fst P.p P.p) _ (by simp)).1

variable {W : Scheme.{u}} (a b : W ⟶ P.E) (h : a ≫ P.p = b ≫ P.p)

abbrev pair : W ⟶ pullback P.p P.p := pullback.lift a b h

def piece (m : M) : W.Opens := (P.pair a b h) ⁻¹ᵁ (P.graph m).opensRange

lemma mem_piece_iff (m : M) (w : W) :
    w ∈ P.piece a b h m ↔ (P.pair a b h).base w ∈ Set.range (P.graph m).base := Iff.rfl

lemma pair_comp {T : Scheme.{u}} (x : T ⟶ W) (m : M) (hx : x ≫ b = x ≫ a ≫ P.act m) :
    x ≫ P.pair a b h = (x ≫ a) ≫ P.graph m := by
  apply pullback.hom_ext <;> simp [hx]

lemma mem_piece_of_comp {T : Scheme.{u}} (x : T ⟶ W) (m : M) (hx : x ≫ b = x ≫ a ≫ P.act m)
    (t : T) : x.base t ∈ P.piece a b h m := by
  rw [mem_piece_iff]
  refine ⟨(x ≫ a).base t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← pair_comp P a b h x m hx, Scheme.Hom.comp_apply]

lemma comp_of_range_subset {T : Scheme.{u}} (x : T ⟶ W) (m : M)
    (hx : Set.range x.base ⊆ (P.piece a b h m : Set W)) : x ≫ b = x ≫ a ≫ P.act m := by
  have hr : Set.range (x ≫ P.pair a b h).base ⊆ Set.range (P.graph m).base := by
    rintro _ ⟨t, rfl⟩
    exact hx ⟨t, rfl⟩
  have hℓ := IsOpenImmersion.lift_fac (P.graph m) (x ≫ P.pair a b h) hr
  have h1 : x ≫ a = IsOpenImmersion.lift (P.graph m) (x ≫ P.pair a b h) hr := by
    have := congrArg (· ≫ pullback.fst P.p P.p) hℓ
    simp only [Category.assoc, pullback.lift_fst, Category.comp_id] at this
    exact this.symm
  have h2 : x ≫ b = IsOpenImmersion.lift (P.graph m) (x ≫ P.pair a b h) hr ≫ P.act m := by
    have := congrArg (· ≫ pullback.snd P.p P.p) hℓ
    simp only [Category.assoc, pullback.lift_snd] at this
    exact this.symm
  rw [h2, ← h1, Category.assoc]

lemma piece_spec (m : M) :
    (P.piece a b h m).ι ≫ b = (P.piece a b h m).ι ≫ a ≫ P.act m :=
  P.comp_of_range_subset a b h _ m (by rw [Scheme.Opens.range_ι])

lemma exists_mem_piece (w : W) : ∃ m, w ∈ P.piece a b h m := by
  obtain ⟨m, hm⟩ := P.trans_pt W w (ptOf w ≫ a) (ptOf w ≫ b) (by simp [h])
  refine ⟨m, ?_⟩
  have := P.mem_piece_of_comp a b h (ptOf w) m (by rw [hm, Category.assoc])
    (IsLocalRing.closedPoint _)
  rwa [ptOf_base] at this

lemma eq_of_mem_piece {w : W} {m n : M} (hm : w ∈ P.piece a b h m)
    (hn : w ∈ P.piece a b h n) : m = n := by
  have hsub : ∀ k, w ∈ P.piece a b h k →
      Set.range (ptOf w).base ⊆ (P.piece a b h k : Set W) := by
    rintro k hk _ ⟨t, rfl⟩
    rwa [ptOf_base]
  have e1 := P.comp_of_range_subset a b h (ptOf w) m (hsub m hm)
  have e2 := P.comp_of_range_subset a b h (ptOf w) n (hsub n hn)
  exact P.eq_of_pt (ptOf w ≫ a) (by rw [Category.assoc, Category.assoc, ← e1, ← e2])

def diffFun : LocallyConstant W M where
  toFun w := (P.exists_mem_piece a b h w).choose
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro m
    convert (P.piece a b h m).isOpen using 1
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro rfl
      exact (P.exists_mem_piece a b h w).choose_spec
    · intro hw
      exact P.eq_of_mem_piece a b h (P.exists_mem_piece a b h w).choose_spec hw

lemma diffFun_eq_iff (w : W) (m : M) : P.diffFun a b h w = m ↔ w ∈ P.piece a b h m := by
  constructor
  · rintro rfl
    exact (P.exists_mem_piece a b h w).choose_spec
  · intro hw
    exact P.eq_of_mem_piece a b h (P.exists_mem_piece a b h w).choose_spec hw

lemma diffFun_eq_of_comp {T : Scheme.{u}} (x : T ⟶ W) (m : M) (hx : x ≫ b = x ≫ a ≫ P.act m)
    (t : T) : P.diffFun a b h (x.base t) = m :=
  (P.diffFun_eq_iff a b h _ m).2 (P.mem_piece_of_comp a b h x m hx t)

lemma comp_of_diffFun {T : Scheme.{u}} (x : T ⟶ W) (m : M)
    (hx : ∀ t, P.diffFun a b h (x.base t) = m) : x ≫ b = x ≫ a ≫ P.act m :=
  P.comp_of_range_subset a b h x m (by
    rintro _ ⟨t, rfl⟩
    exact (P.diffFun_eq_iff a b h _ m).1 (hx t))

lemma ptOf_comp_diffFun (w : W) :
    ptOf w ≫ b = ptOf w ≫ a ≫ P.act (P.diffFun a b h w) :=
  P.comp_of_diffFun a b h (ptOf w) _ (fun t ↦ by rw [ptOf_base])

lemma diffFun_comp {W' : Scheme.{u}} (g : W' ⟶ W) :
    P.diffFun (g ≫ a) (g ≫ b) (by simp [h]) = (P.diffFun a b h).comap g.base.hom := by
  ext w'
  rw [LocallyConstant.coe_comap_apply]
  have hx := P.comp_of_diffFun a b h (ptOf w' ≫ g) (P.diffFun a b h (g.base w')) (fun t ↦ by
    rw [Scheme.Hom.comp_apply, ptOf_base])
  have := P.diffFun_eq_of_comp (g ≫ a) (g ≫ b) (by simp [h]) (ptOf w') _
    (by simpa only [Category.assoc] using hx) (IsLocalRing.closedPoint _)
  rwa [ptOf_base] at this

lemma diffFun_act (m : M) :
    P.diffFun a (a ≫ P.act m) (by simp) = LocallyConstant.const W m := by
  ext w
  exact P.diffFun_eq_of_comp a (a ≫ P.act m) _ (𝟙 W) m (by simp) w

lemma diffFun_self : P.diffFun a a rfl = 0 := by
  ext w
  exact P.diffFun_eq_of_comp a a _ (𝟙 W) 0 (by simp [P.act_zero]) w

lemma diffFun_add (c : W ⟶ P.E) (h' : b ≫ P.p = c ≫ P.p) :
    P.diffFun a c (h.trans h') = P.diffFun a b h + P.diffFun b c h' := by
  ext w
  rw [LocallyConstant.add_apply]
  have hx : ptOf w ≫ c = ptOf w ≫ a ≫ P.act (P.diffFun a b h w + P.diffFun b c h' w) := by
    rw [P.ptOf_comp_diffFun b c h' w, ← Category.assoc, P.ptOf_comp_diffFun a b h w,
      Category.assoc, Category.assoc, act_comp_act]
  have := P.diffFun_eq_of_comp a c (h.trans h') (ptOf w) _ hx (IsLocalRing.closedPoint _)
  rwa [ptOf_base] at this

variable {a b}

def fiberOpen (δ : LocallyConstant W M) (m : M) : W.Opens :=
  ⟨δ ⁻¹' {m}, δ.isLocallyConstant.isOpen_fiber m⟩

lemma isOpenCover_fiberOpen (δ : LocallyConstant W M) :
    TopologicalSpace.IsOpenCover (fiberOpen δ) := by
  apply TopologicalSpace.IsOpenCover.mk
  ext w
  simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe,
    TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  exact ⟨δ w, rfl⟩

lemma fiberOpen_compat (t : W ⟶ P.E) (δ : LocallyConstant W M) (m n : M) :
    pullback.fst (fiberOpen δ m).ι (fiberOpen δ n).ι ≫ (fiberOpen δ m).ι ≫ t ≫ P.act m =
      pullback.snd (fiberOpen δ m).ι (fiberOpen δ n).ι ≫ (fiberOpen δ n).ι ≫ t ≫ P.act n := by
  by_cases hmn : m = n
  · subst hmn
    rw [pullback.condition_assoc]
  · apply Scheme.hom_ext_of_forall
    intro z
    exfalso
    have h1 : ((pullback.fst (fiberOpen δ m).ι (fiberOpen δ n).ι ≫ (fiberOpen δ m).ι).base z) ∈
        fiberOpen δ m := by
      rw [Scheme.Hom.comp_apply]
      exact ((pullback.fst (fiberOpen δ m).ι (fiberOpen δ n).ι).base z).2
    have h2 : ((pullback.snd (fiberOpen δ m).ι (fiberOpen δ n).ι ≫ (fiberOpen δ n).ι).base z) ∈
        fiberOpen δ n := by
      rw [Scheme.Hom.comp_apply]
      exact ((pullback.snd (fiberOpen δ m).ι (fiberOpen δ n).ι).base z).2
    rw [pullback.condition] at h1
    exact hmn ((show δ _ = m from h1).symm.trans h2)

def actBy (t : W ⟶ P.E) (δ : LocallyConstant W M) : W ⟶ P.E :=
  (W.openCoverOfIsOpenCover (fiberOpen δ) (isOpenCover_fiberOpen δ)).glueMorphisms
    (fun m ↦ (fiberOpen δ m).ι ≫ t ≫ P.act m) (fun m n ↦ P.fiberOpen_compat t δ m n)

lemma actBy_restrict (t : W ⟶ P.E) (δ : LocallyConstant W M) (m : M) :
    (fiberOpen δ m).ι ≫ P.actBy t δ = (fiberOpen δ m).ι ≫ t ≫ P.act m :=
  Scheme.Cover.ι_glueMorphisms (W.openCoverOfIsOpenCover (fiberOpen δ) (isOpenCover_fiberOpen δ))
    _ _ m

lemma comp_actBy {T : Scheme.{u}} (x : T ⟶ W) (t : W ⟶ P.E) (δ : LocallyConstant W M) (m : M)
    (hx : ∀ s, δ (x.base s) = m) : x ≫ P.actBy t δ = x ≫ t ≫ P.act m := by
  have hr : Set.range x.base ⊆ Set.range (fiberOpen δ m).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    exact hx s
  have hℓ := IsOpenImmersion.lift_fac (fiberOpen δ m).ι x hr
  rw [← hℓ, Category.assoc, actBy_restrict, Category.assoc]

lemma actBy_p (t : W ⟶ P.E) (δ : LocallyConstant W M) : P.actBy t δ ≫ P.p = t ≫ P.p := by
  refine Scheme.Cover.hom_ext (W.openCoverOfIsOpenCover (fiberOpen δ) (isOpenCover_fiberOpen δ))
    _ _ fun m ↦ ?_
  change (fiberOpen δ m).ι ≫ _ = (fiberOpen δ m).ι ≫ _
  rw [← Category.assoc, actBy_restrict]
  simp

lemma diffFun_actBy (t : W ⟶ P.E) (δ : LocallyConstant W M) :
    P.diffFun t (P.actBy t δ) (P.actBy_p t δ).symm = δ := by
  ext w
  have := P.diffFun_eq_of_comp t _ (P.actBy_p t δ).symm (ptOf w) (δ w)
    (P.comp_actBy (ptOf w) t δ (δ w) (fun s ↦ by rw [ptOf_base])) (IsLocalRing.closedPoint _)
  rwa [ptOf_base] at this

def toFEt (hsurj : Function.Surjective P.p.base) : FEtTorsor B M where
  E := P.E
  p := P.p
  isFinite_p := P.isFinite_p
  etale_p := P.etale_p
  act := P.act
  act_p := P.act_p
  act_zero := P.act_zero
  act_add := P.act_add
  surj := hsurj
  free T hT x m hx := by
    obtain ⟨t⟩ := hT
    exact P.free_pt T t (ptOf t ≫ x) m (by rw [Category.assoc, hx])
  trans T hT x y hxy := by
    by_cases hne : Nonempty T
    · obtain ⟨t₀⟩ := hne
      obtain ⟨m, hm⟩ := P.exists_mem_piece x y hxy t₀
      have hclopen : IsClopen (P.piece x y hxy m : Set T) := by
        refine ⟨?_, (P.piece x y hxy m).isOpen⟩
        have : (P.piece x y hxy m : Set T)ᶜ = ⋃ n ∈ {n | n ≠ m}, (P.piece x y hxy n : Set T) := by
          ext t
          simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_iUnion,
            exists_prop]
          constructor
          · intro ht
            obtain ⟨n, hn⟩ := P.exists_mem_piece x y hxy t
            exact ⟨n, fun e ↦ ht (e ▸ hn), hn⟩
          · rintro ⟨n, hn, ht⟩ ht'
            exact hn (P.eq_of_mem_piece x y hxy ht ht')
        rw [← isOpen_compl_iff, this]
        exact isOpen_biUnion fun n _ ↦ (P.piece x y hxy n).isOpen
      have huniv : (P.piece x y hxy m : Set T) = Set.univ :=
        (isClopen_iff.1 hclopen).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨t₀, hm⟩)
      refine ⟨m, ?_⟩
      have := P.comp_of_range_subset x y hxy (𝟙 T) m (by rw [huniv]; exact Set.subset_univ _)
      simpa using this
    · refine ⟨0, ?_⟩
      have : IsEmpty T := not_nonempty_iff.1 hne
      rw [P.act_zero, Category.comp_id]
      exact Scheme.hom_ext_of_forall _ _ fun t ↦ (IsEmpty.false t).elim

end PtTorsor

end WeilConjectures.P1Proper.TorsorClass


