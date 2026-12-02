-- Prove2me | Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
-- name    : MarshallHall_GrushkoGraph
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:13:40.638582+00:00
-- url     : https://prove2.me/theorems/987c4b14-d115-5f61-bfde-7df5bb8acbe9
-- title:
--   Grushko Graph
-- statement:
--   Definitions and structural lemmas for Grushko Graph, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_e5.hex_01.Thm_MarshallHall_GeneralGrushko_factorWordProd_append
import Theorems.hex_54.hex_1d.Thm_MarshallHall_GeneralGrushko_factorWordProd_reverse_inv
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
structure BinaryLabelling where
  label : ∀ {a b : V}, (a ⟶ b) → Sum G H
  reverse_label : ∀ {a b : V} (e : a ⟶ b),
    label (Quiver.reverse e) = factorWordInv (G := G) (H := H) (label e)
namespace BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
def pathLabels {a : V} : ∀ {b : V}, Path a b → List (Sum G H)
  | _, Path.nil => []
  | _, Path.cons p e => pathLabels p ++ [L.label e]
def pathRead {a : V} {b : V} (p : Path a b) : G ∗ H :=
  factorWordProd (G := G) (H := H) (pathLabels L p)
def IsMonochromatic {a b : V} (p : Path a b) (color : Bool) : Prop :=
  ∀ z ∈ L.pathLabels p,
    binarySumIndex (G := G) (H := H) z = color
@[simp] theorem pathLabels_nil {a : V} :
    L.pathLabels (Path.nil : Path a a) = [] :=
  rfl
@[simp] theorem pathLabels_toPath {a b : V} (e : a ⟶ b) :
    L.pathLabels e.toPath = [L.label e] := by
  rfl
@[simp] theorem pathRead_nil {a : V} :
    L.pathRead (Path.nil : Path a a) = 1 := by
  simp [pathRead, pathLabels, factorWordProd]
@[simp] theorem pathRead_toPath {a b : V} (e : a ⟶ b) :
    L.pathRead e.toPath = separatedMap (L.label e) := by
  simp [pathRead, pathLabels, factorWordProd, separatedMap]
theorem pathLabels_comp {a b : V} (p : Path a b) :
    ∀ {c : V} (q : Path b c), L.pathLabels (p.comp q) =
      L.pathLabels p ++ L.pathLabels q
  | _, Path.nil => by simp
  | _, Path.cons q e => by
      simp only [Path.comp_cons, pathLabels]
      rw [pathLabels_comp p q, List.append_assoc]
theorem pathRead_comp {a b : V} (p : Path a b) :
    ∀ {c : V} (q : Path b c), L.pathRead (p.comp q) =
      L.pathRead p * L.pathRead q
  | _, q => by
      simp only [pathRead, pathLabels_comp, factorWordProd_append]
def symmLabel {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    Sum G H :=
  match e with
  | Sum.inl f => L.label f
  | Sum.inr f => factorWordInv (L.label f)
def symmPathLabels {a : Symmetrify V} :
    ∀ {b : Symmetrify V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b →
        List (Sum G H)
  | _, Path.nil => []
  | _, Path.cons p e => symmPathLabels p ++ [L.symmLabel e]
def symmPathRead {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
  G ∗ H :=
  factorWordProd (G := G) (H := H) (L.symmPathLabels p)
@[simp] theorem symmPathLabels_nil {a : Symmetrify V} :
    L.symmPathLabels
      (@Quiver.Path.nil (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a) = [] :=
  rfl
@[simp] theorem symmPathLabels_toPath {a b : Symmetrify V}
  (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmPathLabels e.toPath = [L.symmLabel e] := by
  rfl
@[simp] theorem symmPathRead_nil {a : Symmetrify V} :
    L.symmPathRead
      (@Quiver.Path.nil (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a) = 1 := by
  simp [symmPathRead, symmPathLabels, factorWordProd]
@[simp] theorem symmPathRead_toPath {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmPathRead e.toPath = separatedMap (L.symmLabel e) := by
  change factorWordProd [L.symmLabel e] = separatedMap (L.symmLabel e)
  simp [factorWordProd]
theorem symmPathLabels_comp {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    ∀ {c : Symmetrify V}
      (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) b c),
      L.symmPathLabels (p.comp q) =
        L.symmPathLabels p ++ L.symmPathLabels q
  | _, Path.nil => by
      change L.symmPathLabels p = L.symmPathLabels p ++ []
      simp
  | _, Path.cons q e => by
      simp only [Path.comp_cons, symmPathLabels]
      rw [symmPathLabels_comp p q, List.append_assoc]
def symmIsMonochromatic {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b)
    (color : Bool) : Prop :=
  ∀ z ∈ L.symmPathLabels p,
    binarySumIndex (G := G) (H := H) z = color
@[simp] theorem symmIsMonochromatic_nil {a : Symmetrify V} (color : Bool) :
    L.symmIsMonochromatic
      (@Quiver.Path.nil (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a) color := by
  simp [symmIsMonochromatic]
theorem symmIsMonochromatic_toPath {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmIsMonochromatic e.toPath
      (binarySumIndex (G := G) (H := H) (L.symmLabel e)) := by
  intro z hz
  have hz' : z = L.symmLabel e := by
    simpa only [symmPathLabels_toPath, List.mem_singleton] using hz
  exact congrArg (binarySumIndex (G := G) (H := H)) hz'
theorem symmIsMonochromatic_comp {a b c : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) b c)
    {color : Bool} (hp : L.symmIsMonochromatic p color)
    (hq : L.symmIsMonochromatic q color) :
    L.symmIsMonochromatic (p.comp q) color := by
  intro z hz
  rw [symmPathLabels_comp] at hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hp z hz
  · exact hq z hz
structure SymmRunPiece where
  source : Symmetrify V
  target : Symmetrify V
  path : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) source target
  color : Bool
  monochromatic : L.symmIsMonochromatic path color
  nonempty : path.length ≠ 0
namespace SymmRunPiece
@[reducible] def single {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    SymmRunPiece L :=
  { source := a
    target := b
    path := e.toPath
    color := binarySumIndex (G := G) (H := H) (L.symmLabel e)
    monochromatic := L.symmIsMonochromatic_toPath e
    nonempty := by simp }
@[reducible] def extend {c : Symmetrify V} (r : SymmRunPiece L)
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _)
      r.target c)
    (hcolor : binarySumIndex (G := G) (H := H) (L.symmLabel e) = r.color) :
    SymmRunPiece L :=
  { source := r.source
    target := c
    path := r.path.comp e.toPath
    color := r.color
    monochromatic := by
      apply L.symmIsMonochromatic_comp r.path e.toPath
        r.monochromatic
      intro z hz
      have hz' : z = L.symmLabel e := by
        simpa only [symmPathLabels_toPath, List.mem_singleton] using hz
      rw [hz', hcolor]
    nonempty := by
      rw [Quiver.Path.length_comp]
      simp }
end SymmRunPiece
def symmRunTag (r : SymmRunPiece L) : Sum G H :=
  match r.color with
  | false => Sum.inl (Monoid.Coprod.fst (L.symmPathRead r.path))
  | true => Sum.inr (Monoid.Coprod.snd (L.symmPathRead r.path))
inductive SymmRunChain (L : BinaryLabelling (G := G) (H := H) (V := V)) :
    Symmetrify V → Symmetrify V → Type (max v 1)
  | nil (a : Symmetrify V) : SymmRunChain L a a
  | cons {a : Symmetrify V} (r : SymmRunPiece L)
      (rest : SymmRunChain L a r.source) : SymmRunChain L a r.target
def SymmRunChain.path : ∀ {a b : Symmetrify V},
    SymmRunChain L a b →
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b
  | _, _, .nil _ => Path.nil
  | _, _, .cons r rest => (SymmRunChain.path rest).comp r.path
def SymmRunChain.colors : ∀ {a b : Symmetrify V},
    SymmRunChain L a b → List Bool
  | _, _, .nil _ => []
  | _, _, .cons r rest => r.color :: SymmRunChain.colors rest
def SymmRunChain.pieces : ∀ {a b : Symmetrify V},
    SymmRunChain L a b → List (SymmRunPiece L)
  | _, _, .nil _ => []
  | _, _, .cons r rest => SymmRunChain.pieces rest ++ [r]
def SymmRunChain.pieceColors : ∀ {a b : Symmetrify V},
    SymmRunChain L a b → List Bool
  | _, _, .nil _ => []
  | _, _, .cons r rest =>
      SymmRunChain.pieceColors rest ++ [r.color]
structure SymmRunDecomposition {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) where
  chain : SymmRunChain L a b
  path_eq : chain.path = p
  alternating : (chain.colors).IsChain (fun x y => x ≠ y)
def symmRunDecomposition {a b : Symmetrify V} :
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) →
      SymmRunDecomposition (L := L) p
  | Path.nil =>
      { chain := SymmRunChain.nil a
        path_eq := by simp [SymmRunChain.path]
        alternating := by simp [SymmRunChain.colors] }
  | Path.cons p e => by
      let d : SymmRunDecomposition (L := L) p := symmRunDecomposition p
      obtain ⟨chain, hpath, halt⟩ := d
      cases chain with
      | nil =>
          let r := SymmRunPiece.single (L := L) e
          have hp : p = Path.nil := by
            simpa [SymmRunChain.path] using hpath.symm
          subst p
          exact
            { chain := SymmRunChain.cons r (SymmRunChain.nil a)
              path_eq := by
                simp [SymmRunChain.path, r, SymmRunPiece.single]
              alternating := by
                simpa only [SymmRunChain.colors] using
                  (List.isChain_singleton (R := fun x y : Bool => x ≠ y)
                    r.color) }
      | cons r rest =>
          by_cases hcolor :
              binarySumIndex (G := G) (H := H) (L.symmLabel e) = r.color
          · let r' := SymmRunPiece.extend L r e hcolor
            exact
              { chain := SymmRunChain.cons r' rest
                path_eq := by
                  simpa [SymmRunChain.path, r', SymmRunPiece.extend] using
                    congrArg (fun q => q.cons e) hpath
                alternating := by
                  simpa [SymmRunChain.colors, r', SymmRunPiece.extend]
                    using halt }
          · let s := SymmRunPiece.single L e
            exact
              { chain := SymmRunChain.cons s (SymmRunChain.cons r rest)
                path_eq := by
                  simpa [SymmRunChain.path, s, SymmRunPiece.single] using
                    congrArg (fun q => q.cons e) hpath
                alternating := by
                  simp only [SymmRunChain.colors]
                  exact List.isChain_cons_cons.mpr
                    ⟨hcolor, by simpa only [SymmRunChain.colors] using halt⟩ }
  termination_by p => p.length
  decreasing_by
    simp_wf
theorem pathLabels_reverse {a b : V} (p : Path a b) :
    L.pathLabels p.reverse =
      (L.pathLabels p).reverse.map (factorWordInv (G := G) (H := H)) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      rw [Path.reverse, pathLabels_comp]
      rw [pathLabels_toPath, L.reverse_label]
      simp [pathLabels, ih]
theorem pathRead_reverse {a b : V} (p : Path a b) :
    L.pathRead p.reverse = (L.pathRead p)⁻¹ := by
  simp only [pathRead, pathLabels_reverse, factorWordProd_reverse_inv]
inductive LoopNielsenStep {b : V} {n : ℕ}
    (x y : Fin n → Path b b) : Prop
  | perm (e : Fin n ≃ Fin n) (h : y = x ∘ e) : LoopNielsenStep x y
  | invert (i : Fin n) (h : y = Function.update x i (x i).reverse) :
      LoopNielsenStep x y
  | mulRight (i j : Fin n) (hij : i ≠ j)
      (h : y = Function.update x i ((x i).comp (x j))) :
      LoopNielsenStep x y
def LoopNielsenEquivalent {b : V} {n : ℕ}
    (x y : Fin n → Path b b) : Prop :=
  Relation.ReflTransGen (fun u v : Fin n → Path b b => LoopNielsenStep u v) x y
def loopRead {b : V} {n : ℕ} (x : Fin n → Path b b) : Fin n → G ∗ H :=
  fun i => L.pathRead (x i)
end BinaryLabelling
structure MarkedBinaryGraph (n : ℕ) where
  base : V
  labeling : BinaryLabelling (G := G) (H := H) (V := V)
  loops : Fin n → Path base base
namespace MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
def read : Fin n → G ∗ H :=
  M.labeling.loopRead M.loops
def IsGenerating : Prop :=
  Subgroup.closure (Set.range M.read) = ⊤
def WeaklyConnected : Prop :=
  ∀ v : V, Nonempty (@Path (Symmetrify V) _ M.base v)
def loopReadSubgroup : Subgroup (G ∗ H) where
  carrier := {g | ∃ p : Path M.base M.base, M.labeling.pathRead p = g}
  one_mem' := by
    exact ⟨Path.nil, by simp⟩
  mul_mem' := by
    rintro g h ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p.comp q, ?_⟩
    rw [M.labeling.pathRead_comp, hp, hq]
  inv_mem' := by
    rintro g ⟨p, hp⟩
    refine ⟨p.reverse, ?_⟩
    rw [M.labeling.pathRead_reverse, hp]
end MarkedBinaryGraph
end GeneralGrushko
end MarshallHall


