-- Prove2me | Definitions.hex_40.hex_12.Def_RPLib_FX_EtCupA_009
-- name    : RPLib_FX_EtCupA_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:02.249235+00:00
-- url     : https://prove2.me/theorems/40129eda-82f7-5b9a-ab94-b2b11c0d9f29
-- title:
--   The relative cup pairing of an open curve over a base, library file 009
-- statement:
--   File 009 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_ProjNatL`: S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_43.hex_c8.Def_RPLib_FX_EtPBCC4_001

/-!
# The relative cup pairing of an open curve over a base, library file 009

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

* `S4.Def_RP_EtPBC_C4_ProjNatL`: S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C4_ProjNatL =====
section

/-!
# S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`

`lam_natural_N`, `kappaE_natural`, `kappaIso_natural_L`, and
`projMor_natural_L`: `(R^q f_! F ◁ ψ) ≫ projMor L' F = projMor L F ≫ R^q f_!(F ◁ f^*ψ)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ]

section Open

end Open

section Comp

end Comp

variable {K : Type u} [Field K] [IsAlgClosed K] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem kappaE_natural {L L' : EtSh Λ B} (ψ : L ⟶ L') :
    (pull c.j Λ).map ((pull c.i Λ).map ((pull c.fbar Λ).map ψ)) ≫ (kappaE Λ c L').hom =
      (kappaE Λ c L).hom ≫ (pull f Λ).map ψ := by
  have hh : (c.j ≫ c.i) ≫ c.fbar = f := by rw [Category.assoc, c.comm]
  have h1 := (pullCompIso Λ c.j c.i).inv.naturality ((pull c.fbar Λ).map ψ)
  have h2 := (pullCompIso Λ (c.j ≫ c.i) c.fbar).inv.naturality ψ
  have h3 := (pullCongr Λ hh).hom.naturality ψ
  rw [Functor.comp_map] at h1 h2
  simp only [kappaE, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3]

end RamanujanPetersson.EtPBC.C4

end

end


