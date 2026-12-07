-- Prove2me | Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
-- name    : WeilConjectures_Etale_PairingMatrix
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:35.883239+00:00
-- url     : https://prove2.me/theorems/3cca57fa-79a2-5757-b01e-1725aeea7910
-- title:
--   The $\ell$-adic matrix of a compatible system of pairings on the torsion of an $\ell$-divisible group, in a compatible system of bases
-- statement:
--   Let $\ell$ be a prime, $r$ a natural number and $A$ an abelian group such that multiplication by $\ell$ is surjective on $A$ and $\#A[\ell^{\nu+1}]=\ell^{r(\nu+1)}$ for all $\nu\ge0$. Another bundle provides a compatible system of bases of the groups $A[\ell^{\nu+1}]$ over $\mathbb Z/\ell^{\nu+1}$ (`tateBasis`).
--
--   - `Etale.tb`: the $i$-th vector of the basis of $A[\ell^{\nu+1}]$ (an abbreviation).
--   - `Etale.mulL_tb`: multiplication by $\ell$ sends the $i$-th basis vector at level $\nu+1$ to the $i$-th basis vector at level $\nu$.
--   - `Etale.pairMatrix`: let $\beta_\nu\colon A[\ell^{\nu+1}]\times A[\ell^{\nu+1}]\to\mathbb Z/\ell^{\nu+1}$ be biadditive maps with $\beta_\nu(\ell x,\ell y)=\beta_{\nu+1}(x,y)\bmod\ell^{\nu+1}$. The $r\times r$ matrix with entries in $\mathbb Z_\ell$ whose $(i,j)$ entry is the $\ell$-adic limit of the values of $\beta_\nu$ on the $i$-th and $j$-th basis vectors.
--   - `Etale.tateLinEquiv`: the coordinate isomorphism $A[\ell^{\nu+1}]\cong(\mathbb Z/\ell^{\nu+1})^r$ of the basis, as a $\mathbb Z/\ell^{\nu+1}$-linear isomorphism.
--
--   **Formalization Note.** The pairings are only assumed biadditive and compatible; no symmetry or nondegeneracy is assumed here. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))` is not a hypothesis of `tateLinEquiv`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))


abbrev _root_.WeilConjectures.Etale.tb (ν : ℕ) (i : Fin r) : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) := (WeilConjectures.Etale.tateBasis hdiv hcard ν).1 i

lemma _root_.WeilConjectures.Etale.mulL_tb (ν : ℕ) (i : Fin r) : WeilConjectures.Etale.mulL ℓ ν (WeilConjectures.Etale.tb hdiv hcard (ν + 1) i) = WeilConjectures.Etale.tb hdiv hcard ν i :=
  Subtype.ext (by rw [WeilConjectures.Etale.coe_mulL, WeilConjectures.Etale.tateBasis_succ])

variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))


def _root_.WeilConjectures.Etale.pairMatrix : Matrix (Fin r) (Fin r) ℤ_[ℓ] :=
  fun i j ↦ WeilConjectures.Etale.padicLimit (fun ν ↦ β ν (WeilConjectures.Etale.tb hdiv hcard ν i) (WeilConjectures.Etale.tb hdiv hcard ν j)) fun ν ↦ by
    rw [← hβ, WeilConjectures.Etale.mulL_tb, WeilConjectures.Etale.mulL_tb]


def _root_.WeilConjectures.Etale.tateLinEquiv (ν : ℕ) :
    WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) ≃ₗ[ZMod (ℓ ^ (ν + 1))] (Fin r → ZMod (ℓ ^ (ν + 1))) :=
  { WeilConjectures.Etale.tateEquiv hdiv hcard ν with
    map_smul' := ((WeilConjectures.Etale.tateEquiv hdiv hcard ν).toAddMonoidHom.toZModLinearMap _).map_smul }

end WeilConjectures.Etale

end


