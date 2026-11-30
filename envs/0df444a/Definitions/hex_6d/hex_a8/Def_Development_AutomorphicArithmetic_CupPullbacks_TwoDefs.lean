-- Prove2me | Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- name    : Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:58.146221+00:00
-- url     : https://prove2.me/theorems/6da8d5a6-62a2-5adf-aa94-8a3d96b397fd
-- title:
--   Two Defs
-- statement:
--   Definitions and structural lemmas for Two Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
namespace UpperTheory.P2
def TU (N : ℕ) (A : Type) [CommRing A] : Type := Um N A
instance (N : ℕ) (A : Type) [CommRing A] : SmallCategory (TU N A) where
  Hom v w := {u : Aˣ // v.1 = (u : A) • w.1}
  id v := ⟨1, by simp⟩
  comp f g := ⟨g.1 * f.1, by rw [Units.val_mul, mul_comm, ← smul_smul, ← g.2, ← f.2]⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm
theorem TU.hom_subsingleton {N : ℕ} {A : Type} [CommRing A] (v w : TU N A) : Subsingleton (v ⟶ w) := by
  refine ⟨fun f g => Subtype.ext (Units.ext ?_)⟩
  have hf := f.2
  have hg := g.2
  have h0 : ∀ i, (((f.1 : Aˣ) : A) - ((g.1 : Aˣ) : A)) * w.1 i = 0 := by
    intro i
    have := congrFun (hf.symm.trans hg) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [sub_mul, this, sub_self]
  have h1 : (1 : A) ∈ Ideal.span (Set.range w.1) := by rw [w.2]; trivial
  have h2 : ∀ x ∈ Ideal.span (Set.range w.1), (((f.1 : Aˣ) : A) - ((g.1 : Aˣ) : A)) * x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨i, rfl⟩ := h; exact h0 i
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have := h2 1 h1
  rw [mul_one] at this
  exact sub_eq_zero.1 this
instance {N : ℕ} {A : Type} [CommRing A] (v w : TU N A) : Subsingleton (v ⟶ w) := TU.hom_subsingleton v w
def TU.map (N : ℕ) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : TU N A ⥤ TU N B where
  obj v := (Um.map N f).obj v
  map {v w} p := ⟨Units.map (f : A →* B) p.1, by
    funext i
    have h := congrArg f (congrFun p.2 i)
    change f (v.1 i) = f p.1 * f (w.1 i)
    simpa using h⟩
  map_id v := (TU.hom_subsingleton _ _).elim _ _
  map_comp p q := (TU.hom_subsingleton _ _).elim _ _
def tuCat (N : ℕ) : CommRingCat.{0} ⥤ Cat.{0,0} where
  obj A := Cat.of (TU N A)
  map f := (TU.map N f.hom).toCatHom
  map_id A := rfl
  map_comp f g := rfl
def TU.toUm (N : ℕ) (A : Type) [CommRing A] : TU N A ⥤ Um N A where
  obj v := v
  map {v w} p := ⟨(1, p.1), by simpa using p.2⟩
  map_id v := Subtype.ext (Prod.ext rfl rfl)
  map_comp p q := Subtype.ext (Prod.ext (one_mul _).symm rfl)
def tuι (N : ℕ) : tuCat N ⟶ pglCat N where
  app A := (TU.toUm N A).toCatHom
  naturality A B f := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => heq_of_eq ?_)
    exact Subtype.ext (Prod.ext (map_one (Matrix.GeneralLinearGroup.map f.hom)).symm rfl)
def Dv (N : ℕ) : Spc := ofCat (tuCat N)
def Dv.toPGL (N : ℕ) : Dv N ⟶ PGL N := ofCatMap (tuι N)
def Dv.line (N : ℕ) : Dv N ⟶ ofCat (glCat 1) := Dv.toPGL N ≫ PGL.line N
def vx {N p : ℕ} {T : Scheme.{0}} (x : Sx (Dv N) p T) (k : Fin (p + 1)) : Um N Γ(T, ⊤) :=
  (show ComposableArrows (TU N Γ(T, ⊤)) p from x).obj k
theorem vx_ext {N p : ℕ} {T : Scheme.{0}} {x y : Sx (Dv N) p T} (h : ∀ k, vx x k = vx y k) : x = y :=
  CategoryTheory.Functor.ext (F := (show ComposableArrows (TU N Γ(T, ⊤)) p from x))
    (G := (show ComposableArrows (TU N Γ(T, ⊤)) p from y)) h (fun _ _ _ => (TU.hom_subsingleton _ _).elim _ _)
def Dv.mk {N p : ℕ} {T : Scheme.{0}} (v : Fin (p + 1) → Um N Γ(T, ⊤))
    (h : ∀ i j, ∃ u : Γ(T, ⊤)ˣ, (v i).1 = (u : Γ(T, ⊤)) • (v j).1) : Sx (Dv N) p T :=
  (show ComposableArrows (TU N Γ(T, ⊤)) p from
    { obj := v
      map := fun {i j} _ => (⟨(h i j).choose, (h i j).choose_spec⟩ : (show TU N Γ(T, ⊤) from v i) ⟶ (show TU N Γ(T, ⊤) from v j))
      map_id := fun _ => (TU.hom_subsingleton _ _).elim _ _
      map_comp := fun _ _ => (TU.hom_subsingleton _ _).elim _ _ })
section Api
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}
theorem along_along {s : ℕ} (x : Sx E r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk s)
    (η : SimplexCategory.mk s ⟶ SimplexCategory.mk r) : (x.along η).along θ = x.along (θ ≫ η) := by
  simp only [Sx.along, op_comp, Functor.map_comp]
  rfl
theorem along_res (g : V ⟶ T) (x : Sx E r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) :
    (x.res g).along θ = (x.along θ).res g :=
  (ConcreteCategory.congr_hom ((E.map θ.op).naturality g.op) x)
def vtx (y : Sx E p T) (k : Fin (p + 1)) : Sx E 0 T := y.along (SimplexCategory.const _ _ k)
theorem vtx_along (y : Sx E r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) (k : Fin (p + 1)) :
    vtx (y.along θ) k = vtx y (θ.toOrderHom k) := by
  unfold vtx
  rw [along_along, SimplexCategory.const_comp]
theorem vtx_res (g : V ⟶ T) (y : Sx E p T) (k) : vtx (y.res g) k = (vtx y k).res g := along_res g y _
theorem face_along {N : ℕ} (y : Sx E (N + 1) T) (i) : y.face i = y.along (SimplexCategory.δ i) := rfl
end Api
theorem d1mk {p : ℕ} (i j : Fin (p + 1)) (h : i ≤ j) :
    SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.mkOfLe i j h = SimplexCategory.const _ _ i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl
theorem d0mk {p : ℕ} (i j : Fin (p + 1)) (h : i ≤ j) :
    SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.mkOfLe i j h = SimplexCategory.const _ _ j := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl
theorem prop_of_edges {Y : Spc} {M : ℕ} (φ : ∀ T : Scheme.{0}, Sx Y 0 T → Um M Γ(T, ⊤))
    (hrel : ∀ (T : Scheme.{0}) (y : Sx Y 1 T), ∃ u : Γ(T, ⊤)ˣ, (φ T (y.face 1)).1 = (u : Γ(T, ⊤)) • (φ T (y.face 0)).1)
    {p : ℕ} {T : Scheme.{0}} (y : Sx Y p T) (i j : Fin (p + 1)) :
    ∃ u : Γ(T, ⊤)ˣ, (φ T (vtx y i)).1 = (u : Γ(T, ⊤)) • (φ T (vtx y j)).1 := by
  have key : ∀ i j : Fin (p + 1), i ≤ j → ∃ u : Γ(T, ⊤)ˣ, (φ T (vtx y i)).1 = (u : Γ(T, ⊤)) • (φ T (vtx y j)).1 := by
    intro i j h
    obtain ⟨u, hu⟩ := hrel T (y.along (SimplexCategory.mkOfLe i j h))
    rw [face_along, face_along, along_along, along_along, d1mk, d0mk] at hu
    exact ⟨u, hu⟩
  rcases le_total i j with h | h
  · exact key i j h
  · obtain ⟨u, hu⟩ := key j i h
    refine ⟨u⁻¹, ?_⟩
    rw [hu, smul_smul, Units.inv_mul, one_smul]
def Dv.lift {Y : Spc} {M : ℕ} (φ : ∀ T : Scheme.{0}, Sx Y 0 T → Um M Γ(T, ⊤))
    (hnat : ∀ {V T : Scheme.{0}} (g : V ⟶ T) (y : Sx Y 0 T), φ V (y.res g) = (Um.map M g.appTop.hom).obj (φ T y))
    (hrel : ∀ (T : Scheme.{0}) (y : Sx Y 1 T), ∃ u : Γ(T, ⊤)ˣ, (φ T (y.face 1)).1 = (u : Γ(T, ⊤)) • (φ T (y.face 0)).1) :
    Y ⟶ Dv M where
  app n :=
    { app := fun T => TypeCat.ofHom fun y =>
        Dv.mk (p := n.unop.len) (T := T.unop) (fun k => φ T.unop (vtx (p := n.unop.len) (T := T.unop) y k)) (prop_of_edges φ hrel y)
      naturality := fun T T' f => by
        ext y
        refine vx_ext (p := n.unop.len) (T := T'.unop) fun k => ?_
        exact ((congrArg (φ T'.unop) (vtx_res (p := n.unop.len) f.unop y k)).trans (hnat f.unop _)) }
  naturality n m f := by
    ext T y
    refine vx_ext (p := m.unop.len) (T := T.unop) fun k => ?_
    exact congrArg (φ T.unop) (vtx_along (p := m.unop.len) (r := n.unop.len) (T := T.unop) y f.unop k)
section Limits
end Limits
section Triv
variable {N p : ℕ} {T : Scheme.{0}}
def vxP (x : Sx (PGL N) p T) (k : Fin (p + 1)) : Um N Γ(T, ⊤) := (show ComposableArrows (Um N Γ(T, ⊤)) p from x).obj k
end Triv
end UpperTheory.P2
end


