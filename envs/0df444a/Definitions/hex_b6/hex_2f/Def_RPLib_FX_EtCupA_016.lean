-- Prove2me | Definitions.hex_b6.hex_2f.Def_RPLib_FX_EtCupA_016
-- name    : RPLib_FX_EtCupA_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:32:00.709465+00:00
-- url     : https://prove2.me/theorems/b62fd6cd-5f76-55bb-bbee-ef01c644bd89
-- title:
--   The relative cup pairing of an open curve over a base, library file 016
-- statement:
--   File 016 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002

/-!
# The relative cup pairing of an open curve over a base, library file 016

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

* `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_PairPull =====
section

/-!
# S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change

For `gX : X' ⟶ X` over `gB : B' ⟶ B` (`hX : f' ≫ gB = gX ≫ f`), with `gXX : X' ×_{B'} X' ⟶ X ×_B X`:
* `pci'_congr_right` (`pci'_congr_left` and the `pullCongr_refl_*` lemmas are in `PairPullA`);
* `diagCoh`: the generic coherence for `Δ^* pr^*` (sections `d ≫ p = 𝟙`) under a base change square;
* `diagCoh'`: the same in the exact shape of the unfolded `fstCoh` goal (proofs implicit, plain objects);
* `pairPullGen`: generic P3 with all isos as variables (the instance abstracts `pullCompIso`/`pullCongr`);
* for any `γ` over `gX` (square proofs as arguments): `fstPull`, `sndPull`, `boxPull γ h1 h2 F G : γ^*(F ⊠ G) ⟶
  gX^*F ⊠ gX^*G`, `diagPull γ h E : gX^*Δ^*E ⟶ Δ'^*γ^*E` (plain components), `fstCoh`, `sndCoh`;
* **`pairPull`**: `gX^*(diagTens F G) ≫ pullTensMap = diagPull ≫ Δ'^*(boxPull) ≫ diagTens (gX^*F) (gX^*G)`;
* `pullPair e`: the pulled-back pairing `gX^*F ⊗ gX^*G ⟶ Λ`, and `pairPull_e` (the form STALK uses).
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

theorem pci'_congr_right {A B C : Scheme.{0}} (g : A ⟶ B) {f f' : B ⟶ C} (gf : A ⟶ C) (e : gf = g ≫ f)
    (e' : gf = g ≫ f') (hf : f = f') (F : EtSh Λ C) :
    (pullCompIso' Λ g f gf e).hom.app F ≫ (pull g Λ).map ((pullCongr Λ hf).hom.app F) =
      (pullCompIso' Λ g f' gf e').hom.app F := by
  subst hf
  exact (pullCongr_refl_map _ _ _ _).trans
    (congrArg (fun x => x.hom.app F) (rfl : pullCompIso' Λ g _ gf e = pullCompIso' Λ g _ gf e'))

end Coh

section PairGen

end PairGen

section Gen

end Gen

section Par

/-! The pulled-back structure for any `γ : X' ×_{B'} X' ⟶ X ×_B X` over `gX` (e.g. `gXX` or `(q.prod q).gX`);
the square proofs are arguments, so that they stay syntactic (no abstracted nested proofs). -/

end Par

end RamanujanPetersson.EtCupA

end

end


