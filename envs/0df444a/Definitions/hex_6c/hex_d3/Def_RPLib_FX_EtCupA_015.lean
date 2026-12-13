-- Prove2me | Definitions.hex_6c.hex_d3.Def_RPLib_FX_EtCupA_015
-- name    : RPLib_FX_EtCupA_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:32:03.34196+00:00
-- url     : https://prove2.me/theorems/6cd3d1cf-71e3-5bf7-8926-1b75b6eb0987
-- title:
--   The relative cup pairing of an open curve over a base, library file 015
-- statement:
--   File 015 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_PairPullA`: S4-EtCup-A, STALK (P3) part A: `pullCongr` absorbed into `pullCompIso'`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002

/-!
# The relative cup pairing of an open curve over a base, library file 015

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

* `S4.Def_RP_EtCupA_PairPullA`: S4-EtCup-A, STALK (P3) part A: `pullCongr` absorbed into `pullCompIso'`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_PairPullA =====
section

/-!
# S4-EtCup-A, STALK (P3) part A: `pullCongr` absorbed into `pullCompIso'`

* `pullCongr_refl_comp`, `pullCongr_refl_map` (term proofs);
* `pci'_congr_left` (its kernel check costs ~13 s on the laptop: the middle objects `(pull f ⋙ pull g).obj F` and
  `(pull g).obj ((pull f).obj F)` are reconciled by unfolding `pull`; it sits alone here to keep files under 60 s).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

section Coh

variable {Λ : Type} [CommRing Λ]

theorem pci'_congr_left {A B C : Scheme.{0}} {g g' : A ⟶ B} (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f)
    (e' : gf = g' ≫ f) (hg : g = g') (F : EtSh Λ C) :
    (pullCompIso' Λ g f gf e).hom.app F ≫ (pullCongr Λ hg).hom.app ((pull f Λ).obj F) =
      (pullCompIso' Λ g' f gf e').hom.app F := by
  subst hg
  -- cheap kernel check (no `simp [pullCongr]` here: it made the kernel unfold `pullCompIso'` for 13 s); the two
  -- `pullCompIso'` differ only in their proofs and are compared through `congrArg` (regular def: arguments first)
  exact (pullCongr_refl_comp _ _ _).trans
    (congrArg (fun x => x.hom.app F) (rfl : pullCompIso' Λ _ f gf e = pullCompIso' Λ _ f gf e'))

end Coh

end RamanujanPetersson.EtCupA

end

end


