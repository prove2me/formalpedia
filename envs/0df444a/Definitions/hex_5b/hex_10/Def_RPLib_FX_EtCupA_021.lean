-- Prove2me | Definitions.hex_5b.hex_10.Def_RPLib_FX_EtCupA_021
-- name    : RPLib_FX_EtCupA_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:44:21.171787+00:00
-- url     : https://prove2.me/theorems/5b102201-4b26-55a9-8366-53342aa363e5
-- title:
--   The relative cup pairing of an open curve over a base, library file 021
-- statement:
--   File 021 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Tf2`: S4-EtCup-A, STALK (T, part 2): the trace of `A^1 × S ⟶ S` at a rational point (`trA1_sec`), and `trOpen` unfolded
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_95.hex_9e.Def_RPLib_FX_EtCupA_065

/-!
# The relative cup pairing of an open curve over a base, library file 021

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

* `S4.Def_RP_EtCupA_Tf2`: S4-EtCup-A, STALK (T, part 2): the trace of `A^1 × S ⟶ S` at a rational point (`trA1_sec`), and `trOpen` unfolded
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Tf2 =====
section

/-!
# S4-EtCup-A, STALK (T, part 2): the trace of `A^1 × S ⟶ S` at a rational point (`trA1_sec`), and `trOpen` unfolded
(`trOpen_eq2`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))
  (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS]

variable {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]

theorem trOpen_eq2 : trOpen K Λ p l hl m hΛ gS ι =
    ((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv ≫
    (rForget (A1.cptOver K gS) ι Λ 2).app (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1) ≫
      (A1.rTr K Λ p l hl m hΛ gS).hom := rfl

end RamanujanPetersson.EtCupA

end

end


