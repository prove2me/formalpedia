-- Prove2me | Definitions.hex_0d.hex_4c.Def_SYZ
-- name    : SYZ
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T16:39:46.572885+00:00
-- url     : https://prove2.me/theorems/0d4c3659-4212-4b7a-8221-b2953bcbdd04
-- title:
--   The semi-flat SYZ dictionary: the character lattice of a torus fibre and its Jacobian duality, the mirror dictionary on objects, and the rank bookkeeping
-- statement:
--   The semi-flat SYZ dictionary as concrete bookkeeping on integral lattices and dictionary objects.  A semi-flat torus fibre of dimension r is modelled by its integral 1-cycle lattice Fibre r = Z^r (H_1 of the standard torus (R/Z)^r).  The dual torus T^ = Jac(T) enters through its discrete data: the character lattice CharLattice r = Hom(Z^r, Z) - 'the moduli space of line bundles on T' - and its double DoubleDual r = Hom(Hom(Z^r, Z), Z), the character lattice of the dual torus.  The Jacobian duality at the lattice level is a constructed, machine-checked equivalence charEquiv r : CharLattice r =ll= Fibre r via the dual basis of the standard basis - 'This is again a torus of the same dimension'.  The object level is an inductive type DictionaryObj with the four players the article names: lagrangianSection k ('a union of k Lagrangian sections'), torusFibre, vectorBundle k, skyscraperSheaf ('torsion sheaves supported on points'); mirrorObj pairs them (sections <-> bundles, fibres <-> skyscraper sheaves) and objRank carries the degree/rank bookkeeping (0 for the rank-free objects).
-- source:
--   Wikipedia, SYZ conjecture, https://en.wikipedia.org/wiki/SYZ_conjecture (source of the quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
The Strominger–Yau–Zaslow (SYZ) conjecture — the semi-flat limit and its torus-duality
dictionary, formalized as concrete bookkeeping on integral lattices and mirror objects.

Source: Wikipedia, *SYZ conjecture*, https://en.wikipedia.org/wiki/SYZ_conjecture .
Exact source statements:

"The Strominger–Yau–Zaslow (SYZ) conjecture is an attempt to understand the mirror
symmetry conjecture, an issue in theoretical physics and mathematics.  The original
conjecture was proposed by Andrew Strominger, Shing-Tung Yau, and Eric Zaslow in 1996."
"While the homological mirror symmetry is based on homological algebra, the SYZ
conjecture is a geometrical realization of mirror symmetry."

T-duality: "Therefore, mirror symmetry will map 0-branes of type IIA theories into a
subset of 3-branes of type IIB theories."  "On the other hand, T-duality does the same
transformation in this case, thus 'mirror symmetry is T-duality'."

Semi-flat limit: "The situation in which Breg=B so that there is no singular locus is
called the semi-flat limit of the SYZ conjecture, and is often used as a model situation
to describe torus fibrations."  "The SYZ conjecture can be shown to hold in some simple
cases of semi-flat limits, for example given by Abelian varieties and K3 surfaces which
are fibred by elliptic curves."

The dual torus: "Given a Lagrangian torus T⊂X, the dual torus is given by the Jacobian
variety of T, denoted T̂=Jac(T).  This is again a torus of the same dimension, and the
duality is encoded in the fact that Jac(Jac(T))=T so T and T̂ are indeed dual under this
construction."  "The Jacobian variety T̂ has the important interpretation as the moduli
space of line bundles on T."

The mirror dictionary: "torus fibres of the SYZ fibration get sent to skyscraper sheaves
supported on points in the mirror torus fibre"; "a Lagrangian multisection (a union of k
Lagrangian sections) should be mirror dual to a rank k vector bundle on the mirror
manifold"; "These two examples produce the most extreme kinds of coherent sheaf, locally
free sheaves (of rank 1) and torsion sheaves supported on points"; "it is possible to use
the geometry of the fibration to build the isomorphism of categories from the Lagrangian
submanifolds of X to the coherent sheaves of X̂, the map Fuk(X)→DbCoh(X̂)".

Scope (disclosed): the article notes "There is no agreed upon precise statement of the
conjecture within the mathematical literature"; this framework formalizes the semi-flat
duality bookkeeping — the integral lattice of a torus fibre, its character lattice (the
moduli data of line bundles, T̂ = Jac(T)), the Jacobian double duality Jac(Jac(T)) = T,
and the object-level mirror dictionary with its rank bookkeeping.  Out of scope: the
special-Lagrangian geometry and supersymmetry conditions, the affine and symplectic
structure of the base B, the singular set B∖Breg, degenerating families of Calabi–Yau
manifolds, instanton corrections by counting holomorphic discs (Gromov–Witten theory),
the moduli spaces of sheaves beyond rank bookkeeping, and the category equivalence
Fuk(X)→DbCoh(X̂) itself.
-/

namespace SYZ

/-- A semi-flat torus fibre of dimension r, modelled by its integral lattice of
1-cycles: the free abelian group ℤ^r (the homology H_1 of the standard torus
(ℝ/ℤ)^r underlying the semi-flat picture). -/
abbrev Fibre (r : ℕ) := Fin r → ℤ

/-- The character lattice of a semi-flat torus fibre: the integral homomorphisms
ℤ^r → ℤ.  This is the discrete data of "the moduli space of line bundles on T" —
the dual torus "T̂=Jac(T)". -/
abbrev CharLattice (r : ℕ) := Module.Dual ℤ (Fibre r)

/-- The character lattice of the dual torus — the Jacobian of the Jacobian,
"Jac(Jac(T))=T". -/
abbrev DoubleDual (r : ℕ) := Module.Dual ℤ (CharLattice r)

/-- The Jacobian duality at the lattice level: the character lattice of a torus
fibre is isomorphic to the fibre lattice itself — "This is again a torus of the same
dimension".  Given by the dual basis of the standard basis of ℤ^r. -/
noncomputable def charEquiv (r : ℕ) : CharLattice r ≃ₗ[ℤ] Fibre r :=
  (Pi.basisFun ℤ (Fin r)).dualBasis.equiv (Pi.basisFun ℤ (Fin r)) (Equiv.refl (Fin r))

/-- The objects of the semi-flat SYZ mirror dictionary, as the source describes them:
on the Lagrangian side, a Lagrangian multisection of degree k ("a union of k
Lagrangian sections") and a torus fibre; on the mirror side, the dual locally free
sheaf of rank k and the skyscraper sheaf supported on a point of the mirror torus
fibre. -/
inductive DictionaryObj where
  | lagrangianSection : ℕ → DictionaryObj
  | torusFibre : DictionaryObj
  | vectorBundle : ℕ → DictionaryObj
  | skyscraperSheaf : DictionaryObj

/-- The semi-flat mirror dictionary: "mirror symmetry will map 0-branes of type IIA
theories into a subset of 3-branes of type IIB theories" — sections to bundles,
fibres (with their flat line-bundle data) to skyscraper sheaves. -/
def mirrorObj : DictionaryObj → DictionaryObj
  | .lagrangianSection k => .vectorBundle k
  | .torusFibre => .skyscraperSheaf
  | .vectorBundle k => .lagrangianSection k
  | .skyscraperSheaf => .torusFibre

/-- The rank bookkeeping of a dictionary object: the degree of a multisection / the
rank of the dual bundle; fibres and skyscraper sheaves carry no rank (torsion sheaves
"supported on points"). -/
def objRank : DictionaryObj → ℕ
  | .lagrangianSection k => k
  | .torusFibre => 0
  | .vectorBundle k => k
  | .skyscraperSheaf => 0

end SYZ


