-- Prove2me | Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
-- name    : Scott1980_Neighborhood_Definition63
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:37:08.208319+00:00
-- url     : https://prove2.me/theorems/5c68706a-94dc-41ab-881e-f8f4b73b86ac
-- title:
--   Definition63
-- statement:
--   Definitions and structural lemmas for Definition63, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition63.lean

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Theorems.hex_43.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_assoc
import Theorems.hex_ea.hex_3f.Thm_Scott1980_Neighborhood_ApproximableMap_comp_idMap
import Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp

set_option autoImplicit true
namespace Scott1980.Neighborhood
universe u v w
class Category (Obj : Type u) where
  /-- The morphisms from `X` to `Y`. -/
  Hom : Obj → Obj → Type v
  /-- The identity morphism on each object. -/
  id : (X : Obj) → Hom X X
  /-- Composition: `comp g f` is "`g` after `f`". -/
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  /-- Left identity law `I ∘ f = f`. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  /-- Right identity law `f ∘ I = f`. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  /-- Associativity `(h ∘ g) ∘ f = h ∘ (g ∘ f)`. -/
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
@[inherit_doc] infixr:80 " ⊚ " => Category.comp
structure DomainObj : Type (w + 1) where
  /-- The token type. -/
  carrier : Type w
  /-- The neighbourhood system (the "domain"). -/
  sys : NeighborhoodSystem carrier
instance : Category DomainObj where
  Hom D E := ApproximableMap D.sys E.sys
  id D := ApproximableMap.idMap D.sys
  comp g f := g.comp f
  id_comp f := ApproximableMap.idMap_comp f
  comp_id f := ApproximableMap.comp_idMap f
  assoc h g f := ApproximableMap.comp_assoc h g f
variable {Obj : Type u} [Category Obj]
structure Endofunctor (Obj : Type u) [Category Obj] where
  /-- The action on objects. -/
  obj : Obj → Obj
  /-- The action on morphisms. -/
  map : {X Y : Obj} → Category.Hom X Y → Category.Hom (obj X) (obj Y)
  /-- `T(I_X) = I_{T(X)}`. -/
  map_id : ∀ (X : Obj), map (Category.id X) = Category.id (obj X)
  /-- `T(g ∘ f) = T(g) ∘ T(f)`. -/
  map_comp : ∀ {X Y Z : Obj} (g : Category.Hom Y Z) (f : Category.Hom X Y),
    map (g ⊚ f) = (map g) ⊚ (map f)
structure TAlgebra (T : Endofunctor Obj) where
  /-- The underlying object `E`. -/
  carrier : Obj
  /-- The structure map `k : T(E) → E`. -/
  str : Category.Hom (T.obj carrier) carrier
variable {T : Endofunctor Obj}
structure AlgHom (A B : TAlgebra T) where
  /-- The underlying morphism `h : E → F`. -/
  hom : Category.Hom A.carrier B.carrier
  /-- The homomorphism square `h ∘ k = m ∘ T(h)`. -/
  comm : hom ⊚ A.str = B.str ⊚ T.map hom
namespace AlgHom
def id (A : TAlgebra T) : AlgHom A A where
  hom := Category.id A.carrier
  comm := by rw [Category.id_comp, T.map_id, Category.comp_id]
def comp {A B C : TAlgebra T} (β : AlgHom B C) (α : AlgHom A B) : AlgHom A C where
  hom := β.hom ⊚ α.hom
  comm := by
    rw [Category.assoc, α.comm, ← Category.assoc, β.comm, Category.assoc, ← T.map_comp]
end AlgHom
structure IsInitial (A : TAlgebra T) where
  /-- The chosen homomorphism into any algebra `B`. -/
  desc : (B : TAlgebra T) → AlgHom A B
  /-- It is the only homomorphism `A → B`. -/
  uniq : ∀ (B : TAlgebra T) (h : AlgHom A B), h = desc B
structure Iso (X Y : Obj) where
  /-- The forward morphism. -/
  hom : Category.Hom X Y
  /-- The inverse morphism. -/
  inv : Category.Hom Y X
  /-- `inv ∘ hom = I_X`. -/
  hom_inv_id : inv ⊚ hom = Category.id X
  /-- `hom ∘ inv = I_Y`. -/
  inv_hom_id : hom ⊚ inv = Category.id Y
end Scott1980.Neighborhood


