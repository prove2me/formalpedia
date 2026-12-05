-- Prove2me | Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
-- name    : WeilConjectures_TraceFormula_FinitenessCoverFrame
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:22.398162+00:00
-- url     : https://prove2.me/theorems/a773f5fa-7b01-5d8d-bdf1-7c42a7d01ac5
-- title:
--   Frames of abelian étale sheaves
-- statement:
--   A *frame* of an abelian étale sheaf $L$ over an étale $W\to X$ is a group map $f:M_0\to L(W)$ from a finite abelian group such that, for every étale $V\to W$, the induced map from locally constant functions $V\to M_0$ to $L(V)$ is bijective (`IsFrame`): a trivialization $L|_W\cong\underline{M_0}$.
--   - `Γs L W`: sections of $L$ over $W$; `Phi f a c` the section over $V$ (via $a:V\to W$) determined by a frame $f$ and a locally constant $c:V\to M_0$, and `PhiHom` its additive version.
--   - `frRes f h`: restriction of $f$ along $h$; `frSmul f g`: twist of $f$ by a locally constant $g:W\to\mathrm{Aut}(M_0)$, with `lcEval`, `twist`; `dlt hf hf'`: the twist relating two frames.
--   - `pcOpen`, `pcObj`, `pcHom`, `liftPc`, `lcPair`, `lcComap`: the partition of $V$ by the fibres of a locally constant function, and operations on locally constant functions.
--   - Sheaf lemmas: sections agree if they agree on a covering family (`eq_of_fam`), compatible families glue (`exists_glue_fam`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_e4.hex_e2.Def_WeilConjectures_Etale_TorsorSpec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frames of abelian étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}}

section Glue

variable (G : SmallEtaleAbelianSheaf X)

lemma map_map (G : SmallEtaleAbelianSheaf X) {W W' W'' : X.Etale} (f : W' ⟶ W)
    (g : W'' ⟶ W') (x : ToType (G.obj.obj (op W))) :
    G.obj.map g.op (G.obj.map f.op x) = G.obj.map (g ≫ f).op x := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

lemma eq_of_fam {W : X.Etale} {ι : Type*} {Z : ι → X.Etale}
    (g : ∀ i, Z i ⟶ W) (hcov : ∀ w : W.left, ∃ i, w ∈ Set.range (g i).left)
    {σ₁ σ₂ : ToType (G.obj.obj (op W))}
    (h : ∀ i, G.obj.map (g i).op σ₁ = G.obj.map (g i).op σ₂) : σ₁ = σ₂ := by
  have hcov' : ⋃ i, Set.range (g i).left = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 (hcov w)
  refine eq_of_locally G _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).2 hcov') σ₁ σ₂ ?_
  rintro Y f ⟨Z', a, _, ⟨i⟩, rfl⟩
  rw [← map_map, ← map_map, h i]

lemma exists_glue_fam {W : X.Etale} {ι : Type*}
    {Z : ι → X.Etale} (g : ∀ i, Z i ⟶ W) (hcov : ∀ w : W.left, ∃ i, w ∈ Set.range (g i).left)
    (t : ∀ i, ToType (G.obj.obj (op (Z i))))
    (ht : ∀ i i' (Y : X.Etale) (a : Y ⟶ Z i) (b : Y ⟶ Z i'), a ≫ g i = b ≫ g i' →
      G.obj.map a.op (t i) = G.obj.map b.op (t i')) :
    ∃ σ : ToType (G.obj.obj (op W)), ∀ i, G.obj.map (g i).op σ = t i := by
  have hcov' : ⋃ i, Set.range (g i).left = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 (hcov w)
  have hG := (isSheaf_forget_ab G) _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).2 hcov')
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG
  obtain ⟨σ, hσ, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hG t
    (fun i i' Y a b hab ↦ ht i i' Y a b hab)
  exact ⟨σ, hσ⟩

lemma subsingleton_of_isEmpty {W : X.Etale} (hW : IsEmpty W.left) :
    Subsingleton (ToType (G.obj.obj (op W))) :=
  ⟨fun _ _ ↦ eq_of_fam G (Z := fun i : PEmpty.{1} ↦ i.elim) (fun i ↦ i.elim)
    (fun w ↦ (hW.false w).elim) (fun i ↦ i.elim)⟩

end Glue

section Pieces

variable {V : X.Etale} {κ : Type*}

lemma mem_range_ι' {Y : Scheme.{u}} (U : Y.Opens) (y : Y) : y ∈ Set.range U.ι ↔ y ∈ U := by
  rw [Scheme.Opens.range_ι]
  rfl

/-- The open `d⁻¹(k)` of `V` for a locally constant `d`. -/
def pcOpen (d : LocallyConstant V.left κ) (k : κ) : V.left.Opens :=
  ⟨d ⁻¹' {k}, d.isLocallyConstant.isOpen_fiber k⟩

/-- `d⁻¹(k)` as an étale object over `X`. -/
abbrev pcObj (d : LocallyConstant V.left κ) (k : κ) : X.Etale := openObj (pcOpen d k)

/-- The inclusion `pcObj d k ⟶ V`. -/
abbrev pcHom (d : LocallyConstant V.left κ) (k : κ) : pcObj d k ⟶ V := openHom (pcOpen d k)

lemma pcHom_left (d : LocallyConstant V.left κ) (k : κ) : (pcHom d k).left = (pcOpen d k).ι :=
  rfl

lemma apply_pcHom (d : LocallyConstant V.left κ) (k : κ) (y : (pcObj d k).left) :
    d ((pcHom d k).left y) = k := by
  rw [pcHom_left]
  exact (mem_range_ι' (pcOpen d k) _).1 ⟨y, rfl⟩

lemma pc_cover (d : LocallyConstant V.left κ) (v : V.left) :
    ∃ k, v ∈ Set.range (pcHom d k).left := by
  refine ⟨d v, ?_⟩
  rw [pcHom_left]
  exact (mem_range_ι' (pcOpen d (d v)) v).2 rfl

/-- Lift of a map `Y ⟶ V` landing in `d⁻¹(k)` to `pcObj d k`. -/
def liftPc (d : LocallyConstant V.left κ) (k : κ) {Y : X.Etale} (b : Y ⟶ V)
    (hb : ∀ y, d (b.left y) = k) : Y ⟶ pcObj d k :=
  MorphismProperty.Over.homMk
    (IsOpenImmersion.lift (pcOpen d k).ι b.left (by
      rintro _ ⟨y, rfl⟩
      exact (mem_range_ι' (pcOpen d k) _).2 (hb y))) (by
      change IsOpenImmersion.lift (pcOpen d k).ι b.left _ ≫ (pcOpen d k).ι ≫ V.hom = Y.hom
      rw [IsOpenImmersion.lift_fac_assoc]
      exact MorphismProperty.Over.w b) trivial

@[reassoc (attr := simp)]
lemma liftPc_pcHom (d : LocallyConstant V.left κ) (k : κ) {Y : X.Etale} (b : Y ⟶ V)
    (hb : ∀ y, d (b.left y) = k) : liftPc d k b hb ≫ pcHom d k = b := by
  apply MorphismProperty.Over.Hom.ext
  exact IsOpenImmersion.lift_fac _ _ _

variable (G : SmallEtaleAbelianSheaf X)

lemma eq_of_pc (d : LocallyConstant V.left κ) {σ₁ σ₂ : ToType (G.obj.obj (op V))}
    (h : ∀ k, G.obj.map (pcHom d k).op σ₁ = G.obj.map (pcHom d k).op σ₂) : σ₁ = σ₂ :=
  eq_of_fam G (fun k ↦ pcHom d k) (pc_cover d) h

end Pieces

section Phi

variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀]

/-- The group of sections of `L` over `W`. -/
abbrev Γs (W : X.Etale) : Type (u + 1) := ToType (L.obj.obj (op W))

variable {L} {W : X.Etale}

lemma exists_Phi (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (c : LocallyConstant V.left M₀) :
    ∃ σ : Γs L V, ∀ m, L.obj.map (pcHom c m).op σ = L.obj.map (pcHom c m ≫ a).op (f m) := by
  refine exists_glue_fam L (fun m ↦ pcHom c m) (pc_cover c) _ ?_
  intro m m' Y b b' hbb'
  by_cases hY : IsEmpty Y.left
  · exact (subsingleton_of_isEmpty L hY).elim _ _
  obtain ⟨y⟩ := not_isEmpty_iff.1 hY
  have hm : m = m' := by
    have h1 := apply_pcHom c m (b.left y)
    have h2 := apply_pcHom c m' (b'.left y)
    have : (pcHom c m).left (b.left y) = (pcHom c m').left (b'.left y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun k : Y ⟶ V ↦ k.left y) hbb'
    rw [← h1, ← h2, this]
  subst hm
  rw [map_map, map_map, ← Category.assoc, ← Category.assoc, hbb']

/-- The section over `V` with locally constant coordinates `c` in the frame `f`. -/
def Phi (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (c : LocallyConstant V.left M₀) : Γs L V :=
  (exists_Phi f a c).choose

lemma Phi_spec (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (c : LocallyConstant V.left M₀)
    (m : M₀) : L.obj.map (pcHom c m).op (Phi f a c) = L.obj.map (pcHom c m ≫ a).op (f m) :=
  (exists_Phi f a c).choose_spec m

lemma map_Phi (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (c : LocallyConstant V.left M₀)
    {Y : X.Etale} (b : Y ⟶ V) (m : M₀) (hb : ∀ y, c (b.left y) = m) :
    L.obj.map b.op (Phi f a c) = L.obj.map (b ≫ a).op (f m) := by
  rw [← liftPc_pcHom c m b hb, ← map_map, Phi_spec, map_map, Category.assoc]

lemma eq_Phi (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (c : LocallyConstant V.left M₀)
    (σ : Γs L V) (hσ : ∀ m, L.obj.map (pcHom c m).op σ = L.obj.map (pcHom c m ≫ a).op (f m)) :
    σ = Phi f a c :=
  eq_of_pc L c fun m ↦ by rw [hσ, Phi_spec]

lemma Phi_const (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (m : M₀) :
    Phi f a (LocallyConstant.const V.left m) = L.obj.map a.op (f m) := by
  have := map_Phi f a (LocallyConstant.const V.left m) (𝟙 V) m (fun _ ↦ rfl)
  rw [Category.id_comp] at this
  rw [← this, op_id, L.obj.map_id]
  rfl

/-- The pair of two locally constant functions. -/
def lcPair {V : X.Etale} {α β : Type*} (c : LocallyConstant V.left α)
    (c' : LocallyConstant V.left β) : LocallyConstant V.left (α × β) :=
  ⟨fun v ↦ (c v, c' v), c.isLocallyConstant.prodMk c'.isLocallyConstant⟩

lemma Phi_add (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) (c c' : LocallyConstant V.left M₀) :
    Phi f a (c + c') = Phi f a c + Phi f a c' := by
  refine eq_of_pc L (lcPair c c') fun k ↦ ?_
  have h1 : ∀ y, c ((pcHom (lcPair c c') k).left y) = k.1 := fun y ↦
    congrArg Prod.fst (apply_pcHom (lcPair c c') k y)
  have h2 : ∀ y, c' ((pcHom (lcPair c c') k).left y) = k.2 := fun y ↦
    congrArg Prod.snd (apply_pcHom (lcPair c c') k y)
  rw [map_add, map_Phi f a _ _ (k.1 + k.2) (fun y ↦ by
      change c _ + c' _ = _
      rw [h1, h2]), map_Phi f a c _ k.1 h1, map_Phi f a c' _ k.2 h2, map_add, map_add]

lemma Phi_zero (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) :
    Phi f a 0 = 0 := by
  have h := Phi_add f a 0 0
  rw [add_zero] at h
  exact (add_eq_left.1 h.symm)

/-- `Phi f a` as an additive map. -/
def PhiHom (f : M₀ →+ Γs L W) {V : X.Etale} (a : V ⟶ W) :
    LocallyConstant V.left M₀ →+ Γs L V where
  toFun := Phi f a
  map_zero' := Phi_zero f a
  map_add' := Phi_add f a

/-- Pullback of a locally constant function along a map of étale objects. -/
abbrev lcComap {V V' : X.Etale} (b : V' ⟶ V) {α : Type*} (c : LocallyConstant V.left α) :
    LocallyConstant V'.left α :=
  c.comap b.left.base.hom

lemma Phi_natural (f : M₀ →+ Γs L W) {V V' : X.Etale} (a : V ⟶ W) (b : V' ⟶ V)
    (c : LocallyConstant V.left M₀) :
    Phi f (b ≫ a) (lcComap b c) = L.obj.map b.op (Phi f a c) := by
  refine eq_of_pc L (lcComap b c) fun k ↦ ?_
  have hk : ∀ y, c ((pcHom (lcComap b c) k ≫ b).left y) = k := fun y ↦
    apply_pcHom (lcComap b c) k y
  rw [map_Phi f (b ≫ a) _ _ k (apply_pcHom _ k), map_map, map_Phi f a c _ k hk,
    Category.assoc]

/-- Restriction of a frame `f` along `h : W' ⟶ W`. -/
abbrev frRes (f : M₀ →+ Γs L W) {W' : X.Etale} (h : W' ⟶ W) : M₀ →+ Γs L W' :=
  (L.obj.map h.op).hom.comp f

lemma frRes_apply (f : M₀ →+ Γs L W) {W' : X.Etale} (h : W' ⟶ W) (m : M₀) :
    frRes f h m = L.obj.map h.op (f m) := rfl

lemma Phi_frRes (f : M₀ →+ Γs L W) {W' V : X.Etale} (h : W' ⟶ W) (a : V ⟶ W')
    (c : LocallyConstant V.left M₀) : Phi (frRes f h) a c = Phi f (a ≫ h) c := by
  refine eq_of_pc L c fun k ↦ ?_
  rw [map_Phi _ a c _ k (apply_pcHom c k), map_Phi f (a ≫ h) c _ k (apply_pcHom c k),
    frRes_apply, map_map, Category.assoc]

lemma frRes_frRes (f : M₀ →+ Γs L W) {W' W'' : X.Etale} (h : W' ⟶ W) (h' : W'' ⟶ W') :
    frRes (frRes f h) h' = frRes f (h' ≫ h) := by
  ext m
  exact map_map L h h' (f m)

lemma frRes_id (f : M₀ →+ Γs L W) : frRes f (𝟙 W) = f := by
  ext m
  rw [frRes_apply, op_id, L.obj.map_id]
  rfl

/-- `f : M₀ →+ L(W)` trivializes `L` over `W`: `Phi f a` is bijective for every `a : V ⟶ W`. -/
def IsFrame (f : M₀ →+ Γs L W) : Prop :=
  ∀ (V : X.Etale) (a : V ⟶ W), Function.Bijective (Phi f a)

lemma IsFrame.restrict {f : M₀ →+ Γs L W} (hf : IsFrame f) {W' : X.Etale} (h : W' ⟶ W) :
    IsFrame (frRes f h) := by
  intro V a
  have : Phi (frRes f h) a = Phi f (a ≫ h) := funext (Phi_frRes f h a)
  rw [this]
  exact hf V (a ≫ h)

/-- Pointwise evaluation of an `Aut(M₀)`-valued locally constant function at `m`. -/
def lcEval (g : LocallyConstant W.left (AddAut M₀)) (m : M₀) : LocallyConstant W.left M₀ :=
  g.map fun σ ↦ σ m

lemma lcEval_apply (g : LocallyConstant W.left (AddAut M₀)) (m : M₀) (w : W.left) :
    lcEval g m w = g w m := rfl

/-- The frame `f` twisted by a locally constant `g : W → Aut(M₀)`. -/
def frSmul (f : M₀ →+ Γs L W) (g : LocallyConstant W.left (AddAut M₀)) : M₀ →+ Γs L W where
  toFun m := Phi f (𝟙 W) (lcEval g m)
  map_zero' := by
    rw [show lcEval g 0 = 0 by ext; simp [lcEval_apply]]
    exact Phi_zero f _
  map_add' m m' := by
    rw [show lcEval g (m + m') = lcEval g m + lcEval g m' by ext; simp [lcEval_apply]]
    exact Phi_add f _ _ _

lemma frSmul_apply (f : M₀ →+ Γs L W) (g : LocallyConstant W.left (AddAut M₀)) (m : M₀) :
    frSmul f g m = Phi f (𝟙 W) (lcEval g m) := rfl

/-- Pointwise action of `g` (pulled back along `a`) on a locally constant `c`. -/
def twist {V : X.Etale} (a : V ⟶ W) (g : LocallyConstant W.left (AddAut M₀))
    (c : LocallyConstant V.left M₀) : LocallyConstant V.left M₀ :=
  (lcPair (lcComap a g) c).map fun p ↦ p.1 p.2

lemma twist_apply {V : X.Etale} (a : V ⟶ W) (g : LocallyConstant W.left (AddAut M₀))
    (c : LocallyConstant V.left M₀) (v : V.left) : twist a g c v = g (a.left v) (c v) := rfl

lemma twist_neg_twist {V : X.Etale} (a : V ⟶ W) (g : LocallyConstant W.left (AddAut M₀))
    (c : LocallyConstant V.left M₀) : twist a (-g) (twist a g c) = c := by
  ext v
  simp [twist_apply]

lemma twist_twist_neg {V : X.Etale} (a : V ⟶ W) (g : LocallyConstant W.left (AddAut M₀))
    (c : LocallyConstant V.left M₀) : twist a g (twist a (-g) c) = c := by
  ext v
  simp [twist_apply]

lemma bijective_twist {V : X.Etale} (a : V ⟶ W) (g : LocallyConstant W.left (AddAut M₀)) :
    Function.Bijective (twist a g) :=
  ⟨Function.LeftInverse.injective (g := twist a (-g)) (twist_neg_twist a g),
    Function.RightInverse.surjective (g := twist a (-g)) (twist_twist_neg a g)⟩

lemma Phi_frSmul (f : M₀ →+ Γs L W) (g : LocallyConstant W.left (AddAut M₀)) {V : X.Etale}
    (a : V ⟶ W) (c : LocallyConstant V.left M₀) :
    Phi (frSmul f g) a c = Phi f a (twist a g c) := by
  refine eq_of_pc L (lcPair (lcComap a g) c) fun k ↦ ?_
  have hk := apply_pcHom (lcPair (lcComap a g) c) k
  have h1 : ∀ y, c ((pcHom _ k).left y) = k.2 := fun y ↦ congrArg Prod.snd (hk y)
  have h2 : ∀ y, g (a.left ((pcHom _ k).left y)) = k.1 := fun y ↦ congrArg Prod.fst (hk y)
  have h12 : ∀ y, twist a g c ((pcHom _ k).left y) = k.1 k.2 := fun y ↦ by
    rw [twist_apply, h1, h2]
  have h0 : ∀ y, lcEval g k.2 ((pcHom _ k ≫ a).left y) = k.1 k.2 := fun y ↦ by
    rw [lcEval_apply]
    change g (a.left ((pcHom _ k).left y)) k.2 = _
    rw [h2]
  rw [map_Phi (frSmul f g) a c _ k.2 h1, map_Phi f a (twist a g c) _ (k.1 k.2) h12,
    frSmul_apply, map_Phi f (𝟙 W) _ _ (k.1 k.2) h0, Category.comp_id]

lemma IsFrame.smul {f : M₀ →+ Γs L W} (hf : IsFrame f) (g : LocallyConstant W.left (AddAut M₀)) :
    IsFrame (frSmul f g) := by
  intro V a
  have : Phi (frSmul f g) a = Phi f a ∘ twist a g := funext (Phi_frSmul f g a)
  rw [this]
  exact (hf V a).comp (bijective_twist a g)

lemma frSmul_add (f : M₀ →+ Γs L W) (g g' : LocallyConstant W.left (AddAut M₀)) :
    frSmul (frSmul f g) g' = frSmul f (g + g') := by
  ext m
  rw [frSmul_apply, Phi_frSmul, frSmul_apply]
  congr 1

lemma frSmul_zero (f : M₀ →+ Γs L W) : frSmul f 0 = f := by
  ext m
  rw [frSmul_apply, show lcEval (0 : LocallyConstant W.left (AddAut M₀)) m =
    LocallyConstant.const W.left m from rfl, Phi_const, op_id, L.obj.map_id]
  rfl

lemma frRes_frSmul (f : M₀ →+ Γs L W) (g : LocallyConstant W.left (AddAut M₀)) {W' : X.Etale}
    (h : W' ⟶ W) : frRes (frSmul f g) h = frSmul (frRes f h) (lcComap h g) := by
  ext m
  rw [frRes_apply, frSmul_apply, frSmul_apply, Phi_frRes, ← Phi_natural, Category.id_comp,
    Category.comp_id]
  rfl

variable [Finite M₀]

lemma injective_frSmul {f : M₀ →+ Γs L W} (hf : IsFrame f)
    {g g' : LocallyConstant W.left (AddAut M₀)} (h : frSmul f g = frSmul f g') : g = g' := by
  ext w m
  have := (hf W (𝟙 W)).1 (DFunLike.congr_fun h m)
  exact DFunLike.congr_fun this w

theorem exists_frSmul_eq {f f' : M₀ →+ Γs L W} (hf : IsFrame f) (hf' : IsFrame f') :
    ∃ g, frSmul f g = f' := by
  let c : M₀ → LocallyConstant W.left M₀ := fun m ↦ Function.surjInv (hf W (𝟙 W)).2 (f' m)
  have hc : ∀ m, Phi f (𝟙 W) (c m) = f' m := fun m ↦ Function.surjInv_eq (hf W (𝟙 W)).2 _
  have hadd : ∀ m m', c (m + m') = c m + c m' := fun m m' ↦ (hf W (𝟙 W)).1 (by
    rw [Phi_add, hc, hc, hc, map_add])
  have hzero : c 0 = 0 := (hf W (𝟙 W)).1 (by rw [Phi_zero, hc, map_zero])
  let φ : W.left → M₀ →+ M₀ := fun w ↦
    { toFun m := c m w
      map_zero' := by rw [hzero]; rfl
      map_add' m m' := by rw [hadd]; rfl }
  have hinj : ∀ w, Function.Injective (φ w) := by
    intro w
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hw : ∃ y, (pcHom (c m) 0).left y = w := by
      obtain ⟨k, y, hy⟩ := pc_cover (c m) w
      have : k = 0 := by rw [← apply_pcHom (c m) k y, hy]; exact hm
      subst this
      exact ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hw
    have h1 : L.obj.map (pcHom (c m) 0).op (f' m) = 0 := by
      rw [← hc, map_Phi f (𝟙 W) (c m) _ 0 (apply_pcHom (c m) 0), map_zero, map_zero]
    have h2 : Phi f' (pcHom (c m) 0) (LocallyConstant.const _ m) =
        Phi f' (pcHom (c m) 0) 0 := by
      rw [Phi_const, Phi_zero, h1]
    have h3 := (hf' _ (pcHom (c m) 0)).1 h2
    exact DFunLike.congr_fun h3 y
  let g0 : W.left → AddAut M₀ := fun w ↦ AddEquiv.ofBijective (φ w) (hinj w).bijective_of_finite
  have hg0 : IsLocallyConstant g0 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    have : ∀ᶠ v in nhds w, ∀ m, c m v = c m w :=
      Filter.eventually_all.2 fun m ↦
        (IsLocallyConstant.iff_eventually_eq _).1 (c m).isLocallyConstant w
    filter_upwards [this] with v hv
    ext m
    exact hv m
  refine ⟨⟨g0, hg0⟩, ?_⟩
  ext m
  rw [frSmul_apply, ← hc]
  rfl

/-- The locally constant `Aut(M₀)`-valued function relating two frames over the same `W`. -/
def dlt {f f' : M₀ →+ Γs L W} (hf : IsFrame f) (hf' : IsFrame f') :
    LocallyConstant W.left (AddAut M₀) :=
  (exists_frSmul_eq hf hf').choose

lemma frSmul_dlt {f f' : M₀ →+ Γs L W} (hf : IsFrame f) (hf' : IsFrame f') :
    frSmul f (dlt hf hf') = f' :=
  (exists_frSmul_eq hf hf').choose_spec

lemma dlt_eq {f f' : M₀ →+ Γs L W} (hf : IsFrame f) (hf' : IsFrame f')
    {g : LocallyConstant W.left (AddAut M₀)} (hg : frSmul f g = f') : dlt hf hf' = g :=
  injective_frSmul hf ((frSmul_dlt hf hf').trans hg.symm)

lemma dlt_self {f : M₀ →+ Γs L W} (hf : IsFrame f) : dlt hf hf = 0 :=
  dlt_eq hf hf (frSmul_zero f)

lemma dlt_add {f f' f'' : M₀ →+ Γs L W} (hf : IsFrame f) (hf' : IsFrame f')
    (hf'' : IsFrame f'') : dlt hf hf'' = dlt hf hf' + dlt hf' hf'' :=
  dlt_eq hf hf'' (by rw [← frSmul_add, frSmul_dlt, frSmul_dlt])

lemma dlt_frRes {f f' : M₀ →+ Γs L W} (hf : IsFrame f) (hf' : IsFrame f') {W' : X.Etale}
    (h : W' ⟶ W) : dlt (hf.restrict h) (hf'.restrict h) = lcComap h (dlt hf hf') :=
  dlt_eq _ _ (by rw [← frRes_frSmul, frSmul_dlt])

end Phi

section Local

variable {M₀ : Type u} [AddCommGroup M₀]

lemma exists_lc_glue {V : X.Etale} {ι : Type*} {Z : ι → X.Etale} (g : ∀ i, Z i ⟶ V)
    (hcov : ∀ v : V.left, ∃ i, v ∈ Set.range (g i).left)
    (c : ∀ i, LocallyConstant (Z i).left M₀)
    (hc : ∀ i i' (Y : X.Etale) (b : Y ⟶ Z i) (b' : Y ⟶ Z i'), b ≫ g i = b' ≫ g i' →
      lcComap b (c i) = lcComap b' (c i')) :
    ∃ c₀ : LocallyConstant V.left M₀, ∀ i, lcComap (g i) c₀ = c i := by
  let A : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} M₀)
  obtain ⟨σ, hσ⟩ := exists_glue_fam (LC (X := X) A) g hcov
    (fun i ↦ ((c i).map ULift.up : LocallyConstant (Z i).left (ULift.{u + 1} M₀))) (by
      intro i i' Y b b' hbb'
      have := hc i i' Y b b' hbb'
      change ((c i).map ULift.up).comap b.left.base.hom = ((c i').map ULift.up).comap b'.left.base.hom
      ext y
      exact DFunLike.congr_fun this y)
  refine ⟨(σ : LocallyConstant V.left (ULift.{u + 1} M₀)).map ULift.down, fun i ↦ ?_⟩
  ext z
  have h := hσ i
  change (σ : LocallyConstant V.left (ULift.{u + 1} M₀)).comap (g i).left.base.hom =
    (c i).map ULift.up at h
  exact congrArg ULift.down (DFunLike.congr_fun h z)

variable {L : SmallEtaleAbelianSheaf X} {W : X.Etale}

end Local

end WeilConjectures.TraceFormula.Finiteness


