-- Prove2me | Definitions.hex_89.hex_c2.Def_ChainMapHierarchy_RingComplexes
-- name    : ChainMapHierarchy_RingComplexes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:09.157531+00:00
-- url     : https://prove2.me/theorems/89c2336e-d30a-5b41-b893-502d5374c4ad
-- title:
--   The chain map complex, tensor product and dual $C^\vee=[C,R_0]$ over a commutative ring (Appendix B)
-- statement:
--   Over a commutative ring $R$ (Appendix B): the unit complex $R_0$ (Eq. (B10)); the **chain map complex** $[X,Y]_j=\bigoplus_i\mathrm{Hom}(X_i,Y_{i+j})$ in the elementary-map basis with $\partial f=\partial_Yf-(-1)^{|f|}f\partial_X$ (Definition B.2, Eqs. (B4)-(B6)); the **tensor product** with the Koszul sign $\partial(x\otimes y)=\partial x\otimes y+(-1)^{|x|}x\otimes\partial y$ (Eq. (B16a)); and the **dual** $C^\vee=[C,R_0]$ (Eqs. (B11)-(B12)).
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Appendix B 1-2, Definition B.2, Eqs. (B4)-(B16), pp. 61-62

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Chain map complex, tensor product and dual over a commutative ring (Appendix B)

arXiv:2609.02999v1, Appendix B 1-2, Definitions B.1-B.2, Eqs. (B4)-(B6), (B10)-(B12), (B16),
pp. 61-62.

* `ihomR X Y` is `[X, Y]_•` of Definition B.2: `[X, Y]_j = ⊕_i Hom(X_i, Y_{i+j})` in the
  elementary-map basis, with `∂f = ∂_Y ∘ f - (-1)^{|f|} f ∘ ∂_X` (Eq. (B6)).
* `tensorR X Y` is `X ⊗ Y` with the Koszul sign `∂(x ⊗ y) = ∂x ⊗ y + (-1)^{|x|} x ⊗ ∂y`
  (Eq. (B16a)).
* `unitR R` is the unit complex `R_0` (Eq. (B10)) and `dualR C = [C, R_0]` is `C^∨` (Eq. (B11)).
-/

/-- `(-1)^j ∈ R` for an integer `j`. -/
def sgnZ (R : Type) [CommRing R] (j : ℤ) : R := if Even j then 1 else -1

/-- The unit chain complex `R_0` (Eq. (B10)): one basis element in degree `0`, zero boundary. -/
def unitR (R : Type) [CommRing R] : BasedComplex R where
  ι := Unit
  deg := fun _ => 0
  bd := 0

/-- The boundary of the chain map complex over `R` on a homogeneous map `f` of degree `j`:
`∂f = ∂_Y ∘ f - (-1)^j f ∘ ∂_X` (Eqs. (B5)-(B6)). -/
def homBdR {R : Type} [CommRing R] (X Y : BasedComplex R) (j : ℤ) (f : Matrix Y.ι X.ι R) :
    Matrix Y.ι X.ι R :=
  Y.bd * f - sgnZ R j • (f * X.bd)

/-- The chain map complex `[X, Y]_•` over a commutative ring `R` (Definition B.2), in the
elementary-map basis: the basis element `(x, y)` is `E_{(x,y)} : x ↦ y`, of degree
`deg y - deg x`, and the boundary matrix is the matrix of Eq. (B6) in this basis. -/
def ihomR {R : Type} [CommRing R] (X Y : BasedComplex R) : BasedComplex R where
  ι := X.ι × Y.ι
  deg := fun p => Y.deg p.2 - X.deg p.1
  bd := fun q p => homBdR X Y (Y.deg p.2 - X.deg p.1) (elemMap X Y p) q.2 q.1

/-- The tensor product over `R` with the Koszul sign (Eqs. (B14a), (B16a)):
`∂(x ⊗ y) = ∂x ⊗ y + (-1)^{|x|} x ⊗ ∂y`. -/
def tensorR {R : Type} [CommRing R] (X Y : BasedComplex R) : BasedComplex R where
  ι := X.ι × Y.ι
  deg := fun p => X.deg p.1 + Y.deg p.2
  bd := fun q p =>
    (if q.2 = p.2 then X.bd q.1 p.1 else 0) + sgnZ R (X.deg p.1) * (if q.1 = p.1 then Y.bd q.2 p.2 else 0)

/-- The dual complex `C^∨ = [C, R_0]` (Eq. (B11)). -/
abbrev dualR {R : Type} [CommRing R] (C : BasedComplex R) : BasedComplex R := ihomR C (unitR R)

end ChainMapHierarchy


