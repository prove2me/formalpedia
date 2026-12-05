-- Prove2me | Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
-- name    : WeilConjectures_Etale_GeneratorSheaves
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:01.686437+00:00
-- url     : https://prove2.me/theorems/ae34b82b-efc9-5b1f-b523-821655fdb16e
-- title:
--   Generator sheaves $j_!\mathbb Z/N$ and their universal sections
-- statement:
--   For an étale object $V$ of $X$ and $N\in\mathbb N$:
--   - `zmodAb N`: $\mathbb Z/N$ as an abelian group in universe $u+1$ (finite for $N\ne0$, instance); `zmodHom N t ht`: the map $\mathbb Z/N\to M$ sending $1$ to an $N$-torsion element $t$.
--   - `isoTop V`: $V$ as the image of the final object of $V_{ét}$; `genSheaf V N` $=j_{V!}\mathbb Z/N$; `cAdj V` the constant-sheaf adjunction on $V$.
--   - `eSec' V N`, `eSec V N`: the universal section of $j_{V!}\mathbb Z/N$ over $V$, killed by $N$; `tTop t` a section over $V$ seen on the final object of $V_{ét}$.
--   - `gen t ht`: for $t\in G(V)$ with $Nt=0$, the morphism $j_{V!}\mathbb Z/N\to G$ sending the universal section to $t$; morphisms out of $j_{V!}\mathbb Z/N$ are determined by the image of the universal section, and $N$ kills $j_{V!}\mathbb Z/N$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves $j_!\mathbb Z/N$ and their universal sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- `ℤ/N` as an abelian group in universe `u + 1`. -/
abbrev zmodAb (N : ℕ) : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} (ZMod N))

/-- `ℤ/N` is finite for `N ≠ 0`. Registered as an instance. -/
instance instFiniteToTypeAbAddMonoidHomCarrierZmodAbOfNeZeroNat (N : ℕ) [NeZero N] : Finite (ToType (zmodAb.{u} N)) :=
  inferInstanceAs (Finite (ULift (ZMod N)))

/-- An étale object as the image of the final object of its own small étale site. -/
def isoTop (V : X.Etale) : (etaleMap V.hom).obj (termObj V.left) ≅ V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by simp [termObj]; exact (Category.id_comp _).symm)

/-- The generator sheaf `j_! ℤ/N` of an étale object. -/
abbrev genSheaf (V : X.Etale) (N : ℕ) : SmallEtaleAbelianSheaf X :=
  (shriek V.hom).obj (const V.left (zmodAb N))

/-- The constant-sheaf adjunction on the small étale site of `V`. -/
abbrev cAdj (V : X.Etale) :=
  constantSheafAdj (smallEtaleSiteTopology V.left) Ab.{u + 1} (termIsTerminal V.left)

/-- The universal section of `j_! ℤ/N` over the image of the final object. -/
def eSec' (V : X.Etale) (N : ℕ) :
    ToType ((genSheaf V N).obj.obj (op ((etaleMap V.hom).obj (termObj V.left)))) :=
  ((shriekAdj V.hom).unit.app (const V.left (zmodAb N))).hom.app (op (termObj V.left))
    ((cAdj V).unit.app (zmodAb N) (ULift.up 1))

/-- The universal section of `j_! ℤ/N` over `V`. -/
def eSec (V : X.Etale) (N : ℕ) : ToType ((genSheaf V N).obj.obj (op V)) :=
  (genSheaf V N).obj.map (isoTop V).inv.op (eSec' V N)

/-- The map `ℤ/N → M` sending `1` to an `N`-torsion element. -/
def zmodHom (N : ℕ) {M : Ab.{u + 1}} (t : ToType M) (ht : N • t = 0) : zmodAb N ⟶ M :=
  AddCommGrpCat.ofHom ((ZMod.lift N ⟨zmultiplesHom (ToType M) t, by simpa using ht⟩).comp
    AddEquiv.ulift.toAddMonoidHom)

@[simp]
lemma zmodHom_one (N : ℕ) {M : Ab.{u + 1}} (t : ToType M) (ht : N • t = 0) :
    zmodHom N t ht (ULift.up 1) = t := by
  simp only [zmodHom, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply]
  have e : (AddEquiv.ulift.toAddMonoidHom (ULift.up.{u + 1} (1 : ZMod N)) : ZMod N) =
      ((1 : ℤ) : ZMod N) := by simp; rfl
  rw [e, ZMod.lift_coe]
  simp

lemma zmodAb_hom_ext {N : ℕ} {M : Ab.{u + 1}} {f g : zmodAb N ⟶ M}
    (h : f (ULift.up 1) = g (ULift.up 1)) : f = g := by
  ext ⟨x⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have e : (ULift.up (k : ZMod N) : ULift.{u + 1} (ZMod N)) = k • ULift.up 1 := by
    ext; simp
  change f (ULift.up (k : ZMod N)) = g (ULift.up (k : ZMod N))
  rw [e, map_zsmul, map_zsmul, h]

variable {G : SmallEtaleAbelianSheaf X} {V : X.Etale} {N : ℕ}

lemma app_eSec' (α : genSheaf V N ⟶ G) :
    α.hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) =
      ((cAdj V).homEquiv _ _ ((shriekAdj V.hom).homEquiv _ _ α)) (ULift.up 1) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  rfl

/-- A section over `V` seen over the final object of the small étale site of `V`. -/
abbrev tTop (t : ToType (G.obj.obj (op V))) :
    ToType (((restr V.hom).obj G).obj.obj (op (termObj V.left))) :=
  G.obj.map (isoTop V).hom.op t

lemma nsmul_tTop {t : ToType (G.obj.obj (op V))} (ht : N • t = 0) : N • tTop t = 0 := by
  have h := map_nsmul (ConcreteCategory.hom (G.obj.map (isoTop V).hom.op)) N t
  rw [ht, map_zero] at h
  exact h.symm

/-- The morphism `j_! ℤ/N → G` sending the universal section to an `N`-torsion section. -/
def gen (t : ToType (G.obj.obj (op V))) (ht : N • t = 0) : genSheaf V N ⟶ G :=
  ((shriekAdj V.hom).homEquiv _ _).symm (((cAdj V).homEquiv _ _).symm
    (zmodHom N (tTop t) (nsmul_tTop ht)))

lemma gen_app_eSec' (t : ToType (G.obj.obj (op V))) (ht : N • t = 0) :
    (gen t ht).hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) = tTop t := by
  rw [app_eSec', gen, Equiv.apply_symm_apply, Equiv.apply_symm_apply, zmodHom_one]

lemma eSec'_eq : eSec' V N = (genSheaf V N).obj.map (isoTop V).hom.op (eSec V N) := by
  rw [eSec, ← FilteredColim.presheaf_map_comp_apply, Iso.hom_inv_id, op_id,
    CategoryTheory.Functor.map_id]
  rfl

lemma app_eSec'_eq (α : genSheaf V N ⟶ G) :
    α.hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) =
      tTop (α.hom.app (op V) (eSec V N)) := by
  rw [eSec'_eq, tTop]
  exact NatTrans.naturality_apply α.hom _ _

@[simp]
lemma gen_app_eSec (t : ToType (G.obj.obj (op V))) (ht : N • t = 0) :
    (gen t ht).hom.app (op V) (eSec V N) = t := by
  have h := (app_eSec'_eq (gen t ht)).symm.trans (gen_app_eSec' t ht)
  have hinj : Function.Injective (G.obj.map (isoTop V).hom.op) := by
    intro a b hab
    have := congrArg (G.obj.map (isoTop V).inv.op) hab
    rwa [← FilteredColim.presheaf_map_comp_apply, ← FilteredColim.presheaf_map_comp_apply,
      Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id] at this
  exact hinj h

lemma hom_ext_eSec {α β : genSheaf V N ⟶ G}
    (h : α.hom.app (op V) (eSec V N) = β.hom.app (op V) (eSec V N)) : α = β := by
  apply ((shriekAdj V.hom).homEquiv _ _).injective
  apply ((cAdj V).homEquiv _ _).injective
  apply zmodAb_hom_ext
  rw [← app_eSec', ← app_eSec', app_eSec'_eq, app_eSec'_eq, h]

lemma gen_comp {G' : SmallEtaleAbelianSheaf X} (φ : G ⟶ G') (t : ToType (G.obj.obj (op V)))
    (ht : N • t = 0) :
    gen t ht ≫ φ = gen (φ.hom.app (op V) t) (by rw [← map_nsmul, ht, map_zero]) := by
  apply hom_ext_eSec
  rw [gen_app_eSec]
  change φ.hom.app (op V) ((gen t ht).hom.app (op V) (eSec V N)) = _
  rw [gen_app_eSec]

lemma gen_zero : gen (0 : ToType (G.obj.obj (op V))) (by rw [smul_zero]) = (0 : genSheaf V N ⟶ G) := by
  apply hom_ext_eSec
  rw [gen_app_eSec]
  rfl

lemma nsmul_hom_apply {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G) (n : ℕ) (U : X.Etaleᵒᵖ)
    (x : ToType (F.obj.obj U)) : (n • f).hom.app U x = n • f.hom.app U x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Sheaf.Hom.add_app, AddCommGrpCat.hom_add_apply, ih, succ_nsmul]

lemma zero_hom_apply {F G : SmallEtaleAbelianSheaf X} (U : X.Etaleᵒᵖ)
    (x : ToType (F.obj.obj U)) : (0 : F ⟶ G).hom.app U x = 0 := by
  simp

lemma nsmul_eSec : N • eSec V N = 0 := by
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

lemma nsmul_id_genSheaf : N • 𝟙 (genSheaf V N) = 0 := by
  apply hom_ext_eSec
  rw [nsmul_hom_apply, zero_hom_apply]
  exact nsmul_eSec

end WeilConjectures.Etale.TorsionColim


