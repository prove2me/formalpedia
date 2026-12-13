-- Prove2me | Definitions.hex_95.hex_9e.Def_RPLib_FX_EtCupA_065
-- name    : RPLib_FX_EtCupA_065
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:42:34.555047+00:00
-- url     : https://prove2.me/theorems/959ef7a3-fc52-5435-a5c5-74ad31366e4e
-- title:
--   The relative cup pairing of an open curve over a base, library file 065
-- statement:
--   File 065 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_TrOp`: S4-EtPD2-A (T): the relative trace `R^2 f_! Λ(1) ⟶ Λ` for opens of `A^1_S`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_f0.hex_10.Def_RPLib_FX_EtCupA_012

/-!
# The relative cup pairing of an open curve over a base, library file 065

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

* `S4.Def_RP_EtPD2_A_TrOp`: S4-EtPD2-A (T): the relative trace `R^2 f_! Λ(1) ⟶ Λ` for opens of `A^1_S`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_TrOp =====
section

/-!
# S4-EtPD2-A (T): the relative trace `R^2 f_! Λ(1) ⟶ Λ` for opens of `A^1_S`

For `ι : U ⟶ A^1_S` an open immersion (a smooth relative curve over `S` whose fibres are opens of `A^1`), with the
compactification `openCpt (A1.cptOver K gS) ι` of `f = ι ≫ pr`:
`trOpen : R^2 f_! Λ(1) ⟶ Λ_S` is `R^2 f_!(twPull ι 1)⁻¹`, then extension by zero (`rForget`) to `R^2 pr_! Λ(1)`,
then S4-EtPBC-C3's `A1.rTr : R^2 pr_! Λ(1) ≅ Λ_S`. Λ(1) is S4-EtPBC-C3's `tw K Λ (l ^ m) _ 1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C3

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]

/-- **The relative trace `R^2 f_! Λ(1) ⟶ Λ_S`** for `f : U ⟶ S`, `U ⊆ A^1_S` open. -/
def trOpen : ((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).obj (tw K Λ (l ^ m) U 1) ⟶ unitSh Λ S :=
  ((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv ≫
    (rForget (A1.cptOver K gS) ι Λ 2).app (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1) ≫
      (A1.rTr K Λ p l hl m hΛ gS).hom

theorem trOpen_eq : trOpen K Λ p l hl m hΛ gS ι =
    ((openCpt (A1.cptOver K gS) ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv ≫
      ((push (A1.cptOver K gS).fbar Λ).rightDerived 2).map
        ((extForget (A1.cptOver K gS) ι Λ).app (tw K Λ (l ^ m) (pullback (A1.toSpecK K) gS) 1)) ≫
        (A1.rTr K Λ p l hl m hΛ gS).hom := rfl

end RamanujanPetersson.EtPD2A

end

end


