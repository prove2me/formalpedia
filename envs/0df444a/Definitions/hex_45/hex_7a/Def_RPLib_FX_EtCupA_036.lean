-- Prove2me | Definitions.hex_45.hex_7a.Def_RPLib_FX_EtCupA_036
-- name    : RPLib_FX_EtCupA_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:39:36.379266+00:00
-- url     : https://prove2.me/theorems/457a8b05-857b-54cb-96eb-d6f0d2db2a4d
-- title:
--   The relative cup pairing of an open curve over a base, library file 036
-- statement:
--   File 036 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Nb3`: S4-EtCup-A, STALK (N): **`relLerayIso` is natural in the sheaf**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_34.hex_3c.Def_RPLib_FX_EtCupA_023

/-!
# The relative cup pairing of an open curve over a base, library file 036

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

* `S4.Def_RP_EtCupA_Nb3`: S4-EtCup-A, STALK (N): **`relLerayIso` is natural in the sheaf**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Nb3 =====
section

/-!
# S4-EtCup-A, STALK (N): **`relLerayIso` is natural in the sheaf**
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

/-- **`relLerayIso` is natural** (degree one in the first factor). -/
theorem relLerayIso_nat {F F' : EtSh Λ (pullback f0 g)} (ψ : F ⟶ F')
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))
    (hF' : ∀ q : ℕ, q ≠ 1 → IsZero (((c0.baseChange g).Rshriek Λ q).obj F')) (m : ℕ) :
    ((c0.prod d).Rshriek Λ (m + 1 + 1)).map ψ ≫ (relLerayIso c0 d gZ hP F' 1 hF' (m + 1)).hom =
      (relLerayIso c0 d gZ hP F 1 hF (m + 1)).hom ≫
        (d.Rshriek Λ (m + 1)).map (((c0.baseChange g).Rshriek Λ 1).map ψ) := by
  have : PreservesFiniteLimits (push (prodPr c0 d) Λ) :=
    have := (pullAdj (prodPr c0 d) Λ).rightAdjoint_preservesLimits; inferInstance
  have : PreservesFiniteLimits (push d.fbar Λ) :=
    have := (pullAdj d.fbar Λ).rightAdjoint_preservesLimits; inferInstance
  have : (push (prodPr c0 d) Λ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pullAdj (prodPr c0 d) Λ)
  exact relLerayP_nat c0 d gZ hP ψ hF hF' m

end RamanujanPetersson.EtCupA

end

end


