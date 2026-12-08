-- Prove2me | Definitions.hex_52.hex_08.Def_MittenQLDPC_GroupAlgebra
-- name    : MittenQLDPC_GroupAlgebra
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:37:55.338731+00:00
-- url     : https://prove2.me/theorems/5208022e-1721-5e4d-9942-13060316093b
-- title:
--   Binary group algebra $\mathbb F_2[G]$: binary expansion $b$, regular representations $L$, $R$, involution and conjugate transpose
-- statement:
--   For a finite group $G$ and $\mathcal R=\mathbb F_2[G]$ (the published `ZSZLPCodes.GA G`): $b(a)$ is the coefficient vector of $a$; the left regular representation $L(a)_{y,x}=\alpha_{yx^{-1}}$ (`Lrep`, the published `leftReg`) and the right regular representation $R(a)_{y,x}=\alpha_{y^{-1}x}$ (`Rrep`), so that $L(g)b(h)=b(gh)$ and $R(g)b(h)=b(hg^{-1})$ (A12)-(A13); the involution $a^*=\sum_g\alpha_g g^{-1}$ (`star`) and the conjugate transpose $(M^*)_{ij}=(M_{ji})^*$ (`conjT`) (A15)-(A16). `matL M`, `matR M` replace every entry of a matrix over $\mathcal R$ by its $|G|\times|G|$ block $L(\cdot)$, $R(\cdot)$ (row index (block, coordinate)); `bvec u` is the entrywise binary expansion of a vector over $\mathcal R$ and `vecM V` the row-major flattening $\operatorname{vec}(V)$ of (A27). `gOf g` is $g\in\mathcal R$, `ofBin f` the ring element with coefficient vector $f$, `oneAt g` $=1_g$, and `lmulBin`, `rmulBin` are $b(gx)$, $b(xg)$.
-- source:
--   arXiv:2607.28795v2, Definitions 8-9, (A10)-(A18), pp. 23-24; (A27), p. 25

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# Group algebra `F₂[G]`, binary expansion and the regular representations (Definitions 8, 9)

Bhardwaj et al., *High-rate qLDPC processors*, arXiv:2607.28795v2, Appendix A.2, (A10)-(A18),
pp. 23-24, and the conventions of p. 25 ((A27) and the paragraph before it).

* `R = F₂[G]` is the published `ZSZLPCodes.GA G = MonoidAlgebra (ZMod 2) G`; the coefficient of
  `g` in `a` is `a.coeff g`, so `b(a) = (g ↦ a.coeff g)` (A11).
* `Lrep a` is the left regular representation, `L(a)_{y,x} = α_{y x⁻¹}` (A13); it is the published
  `ZSZLPCodes.leftReg` (same formula).
* `Rrep a` is the right regular representation of THIS paper, `R(a)_{y,x} = α_{y⁻¹ x}` (A13), so that
  `R(g) b(h) = b(h g⁻¹)` (A12). (The published `ZSZLPCodes.rightReg` is `α_{x⁻¹ y}`, i.e. `R(a*)`
  here; it is not used.)
* `star a = a* = Σ α_g g⁻¹` (A15) is the published `ZSZLPCodes.antipode`; `conjT M = M*` with
  `(M*)_{ij} = (M_{ji})*` (A16).
* `matL M`, `matR M` replace every entry of a matrix over `R` by its `|G| × |G|` block; the row index
  `(i, y)` is block `i`, coordinate `y` (p. 24).
* `bvec u` is the entrywise binary expansion `b(u)` of a vector over `R` (block `i`, coordinate `g`);
  `vecM V` is the flattening of a matrix over `R` indexed by pairs `(i, j)`, i.e. the row-major `vec`
  of (A27) (lexicographic order of `Fin m × Fin m'`).
* `gOf g` is the group element `g ∈ R`; `ofBin f` is the ring element with coefficient vector `f`.
* `lmulBin g f` and `rmulBin g f` are the binary vectors `b(g·x)` and `b(x·g)` of `x = Σ f_h h`.
-/

namespace MittenQLDPC

open ZSZLPCodes

variable {G : Type*} [Group G]

/-- The group element `g` as an element of `R = F₂[G]`. -/
abbrev gOf (g : G) : GA G := MonoidAlgebra.of (ZMod 2) G g

/-- The ring element `Σ_h f(h) h` with binary coefficient vector `f` (inverse of `b`). -/
def ofBin [Fintype G] (f : G → ZMod 2) : GA G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)

/-- The involution `a* = Σ_g α_g g⁻¹` (A15) (the published `ZSZLPCodes.antipode`). -/
abbrev star (a : GA G) : GA G := antipode a

/-- Left regular representation `L(a)_{y,x} = α_{y x⁻¹}` (A13) (the published `ZSZLPCodes.leftReg`). -/
abbrev Lrep (a : GA G) : Matrix G G (ZMod 2) := leftReg a

/-- Right regular representation `R(a)_{y,x} = α_{y⁻¹ x}` (A13), so `R(g) b(h) = b(h g⁻¹)` (A12). -/
def Rrep (a : GA G) : Matrix G G (ZMod 2) := fun y x => a.coeff (y⁻¹ * x)

variable {l m n : Type*}

/-- Conjugate transpose over `R`: `(M*)_{ij} = (M_{ji})*` (A16). -/
def conjT (M : Matrix m n (GA G)) : Matrix n m (GA G) := fun i j => star (M j i)

/-- `L(M)`: every entry of `M` replaced by its left regular representation (p. 24). -/
def matL (M : Matrix m n (GA G)) : Matrix (m × G) (n × G) (ZMod 2) :=
  fun p q => (M p.1 q.1).coeff (p.2 * q.2⁻¹)

/-- `R(M)`: every entry of `M` replaced by its right regular representation (p. 24). -/
def matR (M : Matrix m n (GA G)) : Matrix (m × G) (n × G) (ZMod 2) :=
  fun p q => (M p.1 q.1).coeff (p.2⁻¹ * q.2)

/-- Entrywise binary expansion `b(u)` of a vector over `R` (A11): block `i`, coordinate `g`. -/
def bvec (u : n → GA G) : n × G → ZMod 2 := fun p => (u p.1).coeff p.2

/-- Row-major flattening `vec(V)` (A27): the entry of index `(i, j)` is `V_{ij}`. -/
def vecM (V : Matrix m n (GA G)) : m × n → GA G := fun p => V p.1 p.2

/-- The binary vector `b(g x)` of `x = Σ_h f(h) h`: `(g · f)(h) = f(g⁻¹ h)`. -/
def lmulBin (g : G) (f : G → ZMod 2) : G → ZMod 2 := fun h => f (g⁻¹ * h)

/-- The binary vector `b(x g)` of `x = Σ_h f(h) h`: `(f · g)(h) = f(h g⁻¹)`. -/
def rmulBin (g : G) (f : G → ZMod 2) : G → ZMod 2 := fun h => f (h * g⁻¹)

/-- The standard basis vector `1_g ∈ F₂^{|G|}` (the binary vector of `g`). -/
def oneAt [DecidableEq G] (g : G) : G → ZMod 2 := fun h => if h = g then 1 else 0

end MittenQLDPC


