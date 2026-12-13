-- Prove2me | Definitions.hex_f0.hex_10.Def_RPLib_FX_EtCupA_012
-- name    : RPLib_FX_EtCupA_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:38:53.919394+00:00
-- url     : https://prove2.me/theorems/f010e8bf-6a77-5755-9d33-de018a3544b2
-- title:
--   The relative cup pairing of an open curve over a base, library file 012
-- statement:
--   File 012 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_2b.hex_69.Def_RPLib_FX_Degen_001

/-!
# The relative cup pairing of an open curve over a base, library file 012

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

* `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_A_OpCpt =====
section

/-!
# S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀`, `openCpt c₀ ι : Cpt (ι ≫ f₀)` keeps `P`, `Z`, `i`, `fbar`
and uses `ι ≫ c₀.j`. The counit `ι_! ι^* ⟶ 𝟭` gives the natural map (extension by zero)
`extForget : ι^* ⋙ ext_U ⟶ ext` and `rForget q : ι^* ⋙ R^q (ι ≫ f₀)_! ⟶ R^q f₀_!`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι]

variable (Λ : Type u) [CommRing Λ]

/-- **The forget map `R^q (ι ≫ f₀)_! ι^* ⟶ R^q f₀_!`** (natural in the sheaf). -/
def rForget (q : ℕ) : pull ι Λ ⋙ (openCpt c₀ ι).Rshriek Λ q ⟶ c₀.Rshriek Λ q :=
  Functor.whiskerRight (extForget c₀ ι Λ) ((push c₀.fbar Λ).rightDerived q)

theorem rForget_app (q : ℕ) (F : EtSh Λ X₀) : (rForget c₀ ι Λ q).app F =
    ((push c₀.fbar Λ).rightDerived q).map ((extForget c₀ ι Λ).app F) := rfl

end RamanujanPetersson.EtPD2A

end

end

-- ===== S4.Def_RP_EtArith_B2T_Unit =====
section

/-!
# S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf

* `constUnit_res`: the constant sections `constUnit` restrict to constant sections;
* `pullConst_constUnit`: `pullConst g M` sends the pulled-back constant section `m` to the constant section `m`;
* **`pullConst_unit`**: `(pullConst g Λ).hom = (pullUnit g).inv` (so `pullUnit_comp_inv` gives its coherence);
* **`fixWUnit`**: `pullConst c Λ` is a Weil map `fixW c Λ_B ⟶ unitW`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `pullConst` on the pulled-back constant section over the terminal object. -/
theorem pullConst_constUnit_top {X Y : Scheme.{u}} (g : X ⟶ Y) (M : ModuleCat.{u} Λ) (m : M) :
    ((pullConst Λ g M).hom.hom.app (op ((etPull g).obj (⊤_ Y.Etale)))).hom
      (pbSec g ((constUnit M (⊤_ Y.Etale)).hom m)) = (constUnit M ((etPull g).obj (⊤_ Y.Etale))).hom m := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} Λ)
      (terminalIsTerminal (C := Y.Etale))).comp (pullAdj g Λ))
    ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
      ((terminalIsTerminal (C := Y.Etale)).isTerminalObj (etPull g))).ofNatIsoRight (Iso.refl _)) M
  rw [Adjunction.comp_unit_app, Category.assoc] at h1
  have h2 := congrArg (fun q => q.hom m) h1
  first
    | exact h2
    | (refine Eq.trans ?_ (h2.trans ?_) <;> rfl)

end RamanujanPetersson.EtArithB2T

end

end


