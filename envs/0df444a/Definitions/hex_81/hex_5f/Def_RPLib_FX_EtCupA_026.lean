-- Prove2me | Definitions.hex_81.hex_5f.Def_RPLib_FX_EtCupA_026
-- name    : RPLib_FX_EtCupA_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:46:41.175272+00:00
-- url     : https://prove2.me/theorems/815f41db-7127-57fd-a12b-2fc2a0184c62
-- title:
--   The relative cup pairing of an open curve over a base, library file 026
-- statement:
--   File 026 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Rel`: S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_f0.hex_a6.Def_RPLib_FX_EtCupA_017
import Definitions.hex_9a.hex_a5.Def_RPLib_FX_EtCupA_022

/-!
# The relative cup pairing of an open curve over a base, library file 026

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

* `S4.Def_RP_EtCupA_Rel`: S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Rel =====
section

/-!
# S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`

Setting of S4-EtPD2-A: `f := ι ≫ pr : U ⟶ S` for an open `ι : U ⟶ A^1 ×_K S`, compactified by
`cU K gS ι := openCpt (A1.cptOver K gS) ι` (a tower compactification, `hcU`).
* `trTw : R^2 f_! Λ ⟶ Λ(-1)`: `R^2 f_!(Λ ≅ Λ(1))`, the trace `trOpen : R^2 f_! Λ(1) ⟶ Λ` and `Λ ≅ Λ(-1)`
  (both trivialisations at `zetaL`; the composite does not depend on the root of unity);
* **`cupRel F … : R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ Λ(-1)`** `:= trTw ∘ R^2 f_!(evU ∘ diagTens) ∘ diagRes ∘ ext11`
  (`cupG` of part 3 with `tr := trTw`);
* **`a4map : R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, Λ(-1))`**, its adjoint, with `a4map_spec`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPD2A RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]

variable [IsNoetherian U] [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]

/-- **The relative cup pairing** `R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ Λ(-1)`. -/
def cupRel (F : EtSh Λ U) (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    ((cU K gS ι).Rshriek Λ 1).obj F ⊗ ((cU K gS ι).Rshriek Λ 1).obj (dualSh F) ⟶ tw K Λ (l ^ m) S (-1) :=
  cupG K Λ p l hl m hΛ gS (cU K gS ι) (hcU K gS ι) (trTw K Λ p l hl m hΛ gS ι) F hF hM hD

/-- **The adjoint (A4) map** `R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, Λ(-1))`. -/
def a4map (F : EtSh Λ U) (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    ((cU K gS ι).Rshriek Λ 1).obj (dualSh F) ⟶
      homSh (((cU K gS ι).Rshriek Λ 1).obj F) (tw K Λ (l ^ m) S (-1)) :=
  a4G K Λ p l hl m hΛ gS (cU K gS ι) (hcU K gS ι) (trTw K Λ p l hl m hΛ gS ι) F hF hM hD

/-- `ev ∘ (a4map ⊗ 1) = cupRel ∘ swap` at the presheaf level. -/
theorem a4map_spec (F : EtSh Λ U) (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    (a4map K Λ p l hl m hΛ gS ι F hF hM hD).hom ▷ (((cU K gS ι).Rshriek Λ 1).obj F).obj ≫
        evPre (((cU K gS ι).Rshriek Λ 1).obj F) (tw K Λ (l ^ m) S (-1)) =
      tensPre Λ _ _ ≫ ((tensSwap _ _).hom ≫ cupRel K Λ p l hl m hΛ gS ι F hF hM hD).hom :=
  a4G_spec K Λ p l hl m hΛ gS (cU K gS ι) (hcU K gS ι) (trTw K Λ p l hl m hΛ gS ι) F hF hM hD

end RamanujanPetersson.EtCupA

end

end


