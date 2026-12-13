-- Prove2me | Definitions.hex_4f.hex_0e.Def_RPLib_FX_EtCupA_008
-- name    : RPLib_FX_EtCupA_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:35.569436+00:00
-- url     : https://prove2.me/theorems/4f0ecd9b-949e-579c-ae20-23d811550294
-- title:
--   The relative cup pairing of an open curve over a base, library file 008
-- statement:
--   File 008 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Nb`: S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
--   * `S4.Def_RP_EtCupA_DResA`: S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_bf.hex_26.Def_RPLib_FX_EtArithA_012

/-!
# The relative cup pairing of an open curve over a base, library file 008

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupA_Nb`: S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
* `S4.Def_RP_EtCupA_DResA`: S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Nb =====
section

/-!
# S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))

theorem keyP_nat {F F' : EtSh Λ (pullback f0 g)} (ψ : F ⟶ F') :
   ((push (prodPr c0 d) Λ).rightDerived 1).map (((c0.prod d).ext Λ).map ψ) ≫ (keyIso c0 d gZ hP 1 F').hom =
    (keyIso c0 d gZ hP 1 F).hom ≫ (d.ext Λ).map (((c0.baseChange g).Rshriek Λ 1).map ψ) := (keyIso_natural c0 d gZ hP 1 ψ).symm

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DResA =====
section

/-!
# S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`

* `diagRes_eq` (rfl): `diagRes c q E = R^q(diagP) ≫ R^q(extPA.hom) ≫ ambCore.hom`, with `R^q` carrying the
  instance terms of statements (the body of `diagRes` carries abstracted `_proof_` instances; comparing the two
  costs the kernel a deep unfolding, paid once here);
* `rshriek_map'` (rfl): `R^n c_!` on morphisms;
* `dAlgL`, `dAlgR`: the algebra of the two sides of D on variables.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

section Gen

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `R^n c_!` on morphisms (rfl). -/
theorem rshriek_map' (n : ℕ) {F G : EtSh Λ X} (φ : F ⟶ G) :
    (c.Rshriek Λ n).map φ = ((push c.fbar Λ).rightDerived n).map ((c.ext Λ).map φ) := rfl

end Gen

end RamanujanPetersson.EtCupA

end

end


