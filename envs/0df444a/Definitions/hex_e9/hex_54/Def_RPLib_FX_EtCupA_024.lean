-- Prove2me | Definitions.hex_e9.hex_54.Def_RPLib_FX_EtCupA_024
-- name    : RPLib_FX_EtCupA_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:34:34.91055+00:00
-- url     : https://prove2.me/theorems/e9542817-4012-5356-8c3d-552bc080751e
-- title:
--   The relative cup pairing of an open curve over a base, library file 024
-- statement:
--   File 024 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MB`: S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003

/-!
# The relative cup pairing of an open curve over a base, library file 024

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

* `S4.Def_RP_EtCupA_MB`: S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MB =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism

* `phiC_chi`: `ι^*(phiC) ≫ ε_ι = bcCell(𝟙, ι) ≫ iP_*(pullIdIso)`;
* **`closedGen_chi`**: `i^*(closedGen) ≫ ε_i = bcMorSq ≫ R^q(bcCell(𝟙, ι) ≫ iP_*(pullIdIso))`;
* **`lshSq_id`**: `pullLshSq` of the square `(𝟙, j, j, 𝟙)` is the identity constraint.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

section Phi

end Phi

section Gen

variable {N A A' Z P : Scheme.{0}} (iP : N ⟶ A) (ι : A ⟶ A') [IsClosedImmersion ι] (pi : N ⟶ A')
  (hc : iP ≫ ι = pi) (g' : A' ⟶ P) (g : A ⟶ Z) (i : Z ⟶ P) [IsClosedImmersion i] (w : ι ≫ g' = g ≫ i)

/-- **The closed part of `keyIso`, restricted along `i`.** -/
theorem closedGen_chi (w2 : iP ≫ ι = 𝟙 N ≫ pi) (q : ℕ) (M : EtSh Λ N) :
    (pull i Λ).map (closedGen iP ι pi hc g' g i w q M).hom ≫
        (pullAdj i Λ).counit.app (((push g Λ).rightDerived q).obj ((push iP Λ).obj M)) =
      bcMorSq Λ ι i g' g w.symm q ((push pi Λ).obj M) ≫
        ((push g Λ).rightDerived q).map
          ((bcCell Λ (𝟙 N) ι pi iP w2).app M ≫ (push iP Λ).map ((pullIdIso Λ N).hom.app M)) := by
  have h1 := bcMorSq_natural Λ ι i g' g w.symm q (phiC iP ι pi hc M).hom
  rw [closedGen_hom, Functor.map_comp, Category.assoc, core2_chi, reassoc_of% h1, ← Functor.map_comp,
    phiC_chi iP ι pi hc M w2]

end Gen

section Lsh

end Lsh

end RamanujanPetersson.EtCupA

end

end


