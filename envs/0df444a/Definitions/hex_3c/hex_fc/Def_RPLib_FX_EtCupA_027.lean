-- Prove2me | Definitions.hex_3c.hex_fc.Def_RPLib_FX_EtCupA_027
-- name    : RPLib_FX_EtCupA_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:40:45.805737+00:00
-- url     : https://prove2.me/theorems/3cfc9aab-8280-5ee6-8da8-3cb3d4182fd4
-- title:
--   The relative cup pairing of an open curve over a base, library file 027
-- statement:
--   File 027 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
--   * `S4.Def_RP_EtCupA_Tb`: S4-EtCup-A, STALK (T): the forget map `(ι ≫ j)_! ι^* ⟶ j_!` under base change
--   * `S4.Def_RP_EtCupA_Tc`: S4-EtCup-A, STALK (T): the forget map of an open compactification under base change
--   * `S4.Def_RP_EtCupA_Tc2`: S4-EtCup-A, STALK (T): **`openSq_bc`**: the forget map of `R^q f_!` commutes with `bcS`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007
import Definitions.hex_f0.hex_10.Def_RPLib_FX_EtCupA_012
import Definitions.hex_48.hex_6b.Def_RPLib_FX_EtCupA_013

/-!
# The relative cup pairing of an open curve over a base, library file 027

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

* `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
* `S4.Def_RP_EtCupA_Tb`: S4-EtCup-A, STALK (T): the forget map `(ι ≫ j)_! ι^* ⟶ j_!` under base change
* `S4.Def_RP_EtCupA_Tc`: S4-EtCup-A, STALK (T): the forget map of an open compactification under base change
* `S4.Def_RP_EtCupA_Tc2`: S4-EtCup-A, STALK (T): **`openSq_bc`**: the forget map of `R^q f_!` commutes with `bcS`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Assoc =====
section

/-!
# S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`

For `g : A ⟶ B`, `f : B ⟶ C`, `e : C ⟶ D` and flexible composites `gf`, `fe`, `gfe`:
* **`etPullCompHom'_assoc`**: the site identity (maps into the triple pullback `g⁻¹ f⁻¹ e⁻¹ V`);
* **`pullCompIso'_assoc`**: `gfe^* Q ⟶ g^* fe^* Q ⟶ g^* f^* e^* Q` equals `gfe^* Q ⟶ gf^* e^* Q ⟶ g^* f^* e^* Q`
  (germ chase on the sections `pbSec`, `pull_hom_ext`); **`pullCompIso'_assoc_inv`**: the same for the inverses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (e : C ⟶ D)
  (gf : A ⟶ C) (fe : B ⟶ D) (gfe : A ⟶ D) (h1 : gfe = g ≫ fe) (h2 : fe = f ≫ e) (h3 : gfe = gf ≫ e)
  (h4 : gf = g ≫ f)

/-- Associativity of `pullCompIso'`, inverse form. -/
theorem pullCompIso'_assoc_inv (Q : EtSh Λ D) :
    (pull g Λ).map ((pullCompIso' Λ f e fe h2).inv.app Q) ≫ (pullCompIso' Λ g fe gfe h1).inv.app Q =
      (pullCompIso' Λ g f gf h4).inv.app ((pull e Λ).obj Q) ≫ (pullCompIso' Λ gf e gfe h3).inv.app Q := by
  have h : (pullCompIso' Λ g fe gfe h1).app Q ≪≫ (pull g Λ).mapIso ((pullCompIso' Λ f e fe h2).app Q) =
      (pullCompIso' Λ gf e gfe h3).app Q ≪≫ (pullCompIso' Λ g f gf h4).app ((pull e Λ).obj Q) :=
    Iso.ext (pullCompIso'_assoc g f e gf fe gfe h1 h2 h3 h4 Q)
  exact congrArg Iso.inv h

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtCupA_Tb =====
section

/-!
# S4-EtCup-A, STALK (T): the forget map `(ι ≫ j)_! ι^* ⟶ j_!` under base change

* `forget_unit`: the transpose of the forget map is the unit of `j`;
* **`forget_cell`**: the forget map commutes with the extension-by-zero base change cells.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

variable {Λ : Type} [CommRing Λ]

/-! `lshCell` and `openCpt` use the etale instance of an open immersion, also for `ι ≫ j` (KERNEL RULE s18). -/
attribute [local instance 2000] Etale.instOfIsOpenImmersion

section Forget

variable {U X Z : Scheme.{0}} (ι : U ⟶ X) [IsOpenImmersion ι] (j : X ⟶ Z) [IsOpenImmersion j]

variable {X' Z' : Scheme.{0}} (j' : X' ⟶ Z') [IsOpenImmersion j'] (gZ : Z' ⟶ Z) (gX : X' ⟶ X) (k : X' ⟶ U)
  (hk : gX = k ≫ ι) (w1 : gX ≫ j = j' ≫ gZ) (w2 : k ≫ (ι ≫ j) = j' ≫ gZ)

/-- Coherence of the pullback squares of `k ≫ ι = gX`. -/
theorem forget_coh (N : EtSh Λ Z) :
    (pull k Λ).map ((pullCompIso Λ ι j).inv.app N) ≫ (Mate.sqQ (Λ := Λ) j' (ι ≫ j) gZ k w2).hom.app N =
      (pullCompIso' Λ k ι gX hk).inv.app ((pull j Λ).obj N) ≫ (Mate.sqQ (Λ := Λ) j' j gZ gX w1).hom.app N := by
  have h := EtArithB2T.pullCompIso'_assoc_inv (Λ := Λ) k ι j gX (ι ≫ j) (j' ≫ gZ) w2.symm rfl w1.symm hk N
  rw [sqQ_pci, sqQ_pci, EtArithB2T.pullCompIso_eq' (Λ := Λ) ι j, reassoc_of% h]

/-- **The forget map commutes with base change.** -/
theorem forget_cell (G : EtSh Λ X) :
    (lshCell Λ (ι ≫ j) gZ k j' w2).app ((pull ι Λ).obj G) ≫ (pull gZ Λ).map (forgetZ ι j G) =
      (lsh j' Λ).map ((pullCompIso' Λ k ι gX hk).inv.app G) ≫ (lshCell Λ j gZ gX j' w1).app G :=
  forget_cell_aux ι j j' gZ gX k G (lshCell Λ (ι ≫ j) gZ k j' w2) (lshCell Λ j gZ gX j' w1)
    (Mate.sqQ (Λ := Λ) j' (ι ≫ j) gZ k w2).hom (Mate.sqQ (Λ := Λ) j' j gZ gX w1).hom (pullCompIso' Λ k ι gX hk).inv
    (pullCompIso Λ ι j).inv (forgetZ ι j G) (forget_unit ι j G) (unit_lshCell (ι ≫ j) gZ k j' w2)
    (unit_lshCell j gZ gX j' w1) (forget_coh ι j j' gZ gX k hk w1 w2)

end Forget

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tc =====
section

/-!
# S4-EtCup-A, STALK (T): the forget map of an open compactification under base change

* `openSq`: a cartesian morphism into `c` factoring through an open `ι` gives one into `openCpt c ι`;
* `openSq_ext`: the forget map of `ext` commutes with `extS`;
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
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtPD2A

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable {Λ : Type} [CommRing Λ]

section Z

variable {U X Z X' Z' : Scheme.{0}} (ι : U ⟶ X) [IsOpenImmersion ι] (j : X ⟶ Z) [IsOpenImmersion j]
  (j' : X' ⟶ Z') [IsOpenImmersion j'] (gZ : Z' ⟶ Z) (gX : X' ⟶ X) (k : X' ⟶ U) (hk : gX = k ≫ ι)
  (sq1 : IsPullback gX j' j gZ) (sq2 : IsPullback k j' (ι ≫ j) gZ)

theorem forget_sq (G : EtSh Λ X) :
    (pull gZ Λ).map (forgetZ ι j G) ≫ (pullLshSq sq1 G).hom =
      (pullLshSq sq2 ((pull ι Λ).obj G)).hom ≫ (lsh j' Λ).map ((pullCompIso' Λ k ι gX hk).inv.app G) := by
  refine sqFlip_alg _ _ _ _ ?_
  rw [pullLshSq_inv_eq, pullLshSq_inv_eq]
  exact forget_cell ι j j' gZ gX k hk sq1.w sq2.w G

end Z

variable {X' B' X B U : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB) (ι : U ⟶ X) [IsOpenImmersion ι] (k : X' ⟶ U) (hk : q.gX = k ≫ ι)

theorem openSq_ext (G : EtSh Λ X) :
    (pull q.gP Λ).map ((extForget c ι Λ).app G) ≫ (q.extS Λ).hom.app G =
      ((openSq q ι k hk).extS Λ).hom.app ((pull ι Λ).obj G) ≫
        (c'.ext Λ).map ((pullCompIso' Λ k ι q.gX hk).inv.app G) := by
  rw [CptSq.extS_hom_app, CptSq.extS_hom_app, extForget_app, ext_map_eq]
  exact openExt_alg (push c.i Λ) (push c'.i Λ) (pull q.gP Λ) (pull q.gZ Λ) (forgetZ ι c.j G) _ _
    (pullPushSq_hom_nat q.pbi (forgetZ ι c.j G)) _ _ _ (forget_sq ι c.j c'.j q.gZ q.gX k hk q.pbj
      (isPb_open q.pbj ι k hk) G)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tc2 =====
section

/-!
# S4-EtCup-A, STALK (T): **`openSq_bc`**: the forget map of `R^q f_!` commutes with `bcS`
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
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtPD2A

section Gen

end Gen

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable {Λ : Type} [CommRing Λ]

variable {X' B' X B U : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB) (ι : U ⟶ X) [IsOpenImmersion ι] (k : X' ⟶ U) (hk : q.gX = k ≫ ι)

/-- **The forget map of `R^n f_!` commutes with base change.** -/
theorem openSq_bc (n : ℕ) (G : EtSh Λ X) :
    (pull gB Λ).map ((rForget c ι Λ n).app G) ≫ (q.bcS Λ n).app G =
      ((openSq q ι k hk).bcS Λ n).app ((pull ι Λ).obj G) ≫
        (c'.Rshriek Λ n).map ((pullCompIso' Λ k ι q.gX hk).inv.app G) :=
  openBc_abs (R := (push c.fbar Λ).rightDerived n) (R' := (push c'.fbar Λ).rightDerived n) (GB := pull gB Λ)
    (bcNat (push c.fbar Λ) (push c'.fbar Λ) (pull q.gP Λ) (pull gB Λ) (bcCell Λ q.gP gB c.fbar c'.fbar q.hf) n)
    (q.extS Λ).hom (extForget c ι Λ) ((openSq q ι k hk).extS Λ).hom G (pullCompIso' Λ k ι q.gX hk).inv
    (openSq_ext q ι k hk G) rfl rfl rfl rfl (q.bcS Λ n) HEq.rfl ((openSq q ι k hk).bcS Λ n) HEq.rfl (rForget c ι Λ n)
    HEq.rfl _ HEq.rfl

end RamanujanPetersson.EtCupA

end

end


