-- Prove2me | Definitions.hex_0e.hex_11.Def_RPLib_FX_EtArithA_005
-- name    : RPLib_FX_EtArithA_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:12:29.098166+00:00
-- url     : https://prove2.me/theorems/0e11250a-b322-553c-b2d3-2b6f2af9b64c
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 005
-- statement:
--   File 005 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_ArithN`: S4-EtArith-A, part 11d (row P15-FROB): naturality of the transport `trE`
--   * `S4.Def_RP_EtArith_A_ArithE`: S4-EtArith-A, part 11b (row P15-FROB): `arith` on `H^n(P, c.ext A)`
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
import Definitions.hex_7a.hex_d1.Def_RPLib_FX_EtArithA_002

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 005

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_ArithN`: S4-EtArith-A, part 11d (row P15-FROB): naturality of the transport `trE`
* `S4.Def_RP_EtArith_A_ArithE`: S4-EtArith-A, part 11b (row P15-FROB): `arith` on `H^n(P, c.ext A)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_ArithN =====
section

/-!
# S4-EtArith-A, part 11d (row P15-FROB): naturality of the transport `trE`

* `trE_natural`: the transport `trE d` (part 11a) on `H^n(P, c.ext G)` is natural in the sheaf `G`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Arith

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- `trE d` is natural in the sheaf. -/
theorem trE_natural {G G' : EtSh Λ X} (a : G ⟶ G') (n : ℕ) (x : H Λ ((c.ext Λ).obj G) n) :
    trE d G' n (Hmap Λ ((c.ext Λ).map a) n x) =
      Hmap Λ ((c.ext Λ).map ((pull d.eX.hom Λ).map a)) n (trE d G n x) := by
  simp only [trE, AddEquiv.trans_apply, Hiso, extIsoRight_apply, Hmap_apply]
  rw [extPullEquiv_natural, ext_comp_mk₀_comp_mk₀, ext_comp_mk₀_comp_mk₀, extTrApp_natural]

end Arith

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArithE =====
section

/-!
# S4-EtArith-A, part 11b (row P15-FROB): `arith` on `H^n(P, c.ext A)`

For a self-`CptIso` `d : CptIso c c` (the Frobenius setting) and a Weil sheaf `A` on `(X, d.eX)`:
* **`arithE d A n`** on `H^n(P, c.ext A)` (`trE`, part 11a, then `A.φ`), **natural in Weil maps**
  (`arithE_natural`, from `trE_natural`, part 11d, and `Hiso_Hmap`, part 11c).

`frobE`, presentation independence as a Weil map and `arith` on `H^n_c(S, -)`: part 12 (`ArithF`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Arith

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- **The arithmetic Frobenius on `H^n(P, c.ext A)`** of a Weil sheaf `A` on `(X, d.eX)`. -/
def arithE (A : WeilSh Λ d.eX) (n : ℕ) : H Λ ((c.ext Λ).obj A.G) n ≃+ H Λ ((c.ext Λ).obj A.G) n :=
  (trE d A.G n).trans (Hiso Λ ((c.ext Λ).mapIso A.φ) n)

end Arith

end RamanujanPetersson.EtArithA

end

end


