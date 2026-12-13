-- Prove2me | Definitions.hex_ea.hex_33.Def_RPLib_FX_EtCupA_018
-- name    : RPLib_FX_EtCupA_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:40:44.467047+00:00
-- url     : https://prove2.me/theorems/ea331523-88f8-5561-ba1e-347af23c9320
-- title:
--   The relative cup pairing of an open curve over a base, library file 018
-- statement:
--   File 018 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--   * `S4.Def_RP_EtPBC_C4_ProjNatL`: S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`
--   * `S4.Def_RP_EtCupA_K5c`: S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change
--   * `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
--   * `S4.Def_RP_EtCupA_Td`: S4-EtCup-A, STALK (T): coherence of the pullbacks of the twists `Λ(n)`
--   * `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
--   * `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007
import Definitions.hex_40.hex_12.Def_RPLib_FX_EtCupA_009
import Definitions.hex_af.hex_43.Def_RPLib_FX_EtCupA_011
import Definitions.hex_f0.hex_10.Def_RPLib_FX_EtCupA_012

/-!
# The relative cup pairing of an open curve over a base, library file 018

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

* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
* `S4.Def_RP_EtPBC_C4_ProjNatL`: S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`
* `S4.Def_RP_EtCupA_K5c`: S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change
* `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
* `S4.Def_RP_EtCupA_Td`: S4-EtCup-A, STALK (T): coherence of the pullbacks of the twists `Λ(n)`
* `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
* `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- If `F|_U ≅ M_U` with `M` finite projective, then `(F^∨)|_U ≅ (M^∨)_U`. -/
def dualLocalIso {F : EtSh Λ X} (U : X.Etale) (M : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [Module.Projective Λ M] (e : (pull U.hom Λ).obj F ≅ constSh Λ U.left M) :
    (pull U.hom Λ).obj (dualSh F) ≅ constSh Λ U.left (ModuleCat.of Λ (Module.Dual Λ M)) :=
  have : Etale U.hom := U.prop
  pullDualIso U.hom F ≪≫ homShCongr e (Iso.refl _) ≪≫ dualConstIso M

/-- **Stalks of the dual**: `(F^∨)_s ≅ Hom_Λ(F_s, Λ)` at every geometric point. -/
theorem IsLisseProj.stalk_dual {F : EtSh Λ X} (hF : IsLisseProj Λ F) (s : GeomPt X) :
    Nonempty ((s.stalkF Λ).obj (dualSh F) ≅
      ModuleCat.of Λ (Module.Dual Λ ((s.stalkF Λ).obj F))) := by
  obtain ⟨U, v, hv, M, hM, hP, ⟨e⟩⟩ := hF s.center
  obtain ⟨e1⟩ := nonempty_stalk_iso U v M e s hv
  obtain ⟨e2⟩ := nonempty_stalk_iso U v _ (dualLocalIso U M e) s hv
  exact ⟨e2 ≪≫ (LinearEquiv.dualMap e1.toLinearEquiv).toModuleIso⟩

end RamanujanPetersson.EtSheaves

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

/-- **`pullConst` on constant sections**: `pullConst g M` sends (a restriction of) the pullback of the
constant section `m` to the constant section `m`. -/
theorem pullConst_constUnit {X Y : Scheme.{u}} (g : X ⟶ Y) (M : ModuleCat.{u} Λ) {V : Y.Etale} {Z : X.Etale}
    (a : Z ⟶ (etPull g).obj V) (m : M) :
    ((pullConst Λ g M).hom.hom.app (op Z)).hom
      ((((pull g Λ).obj (constSh Λ Y M)).obj.map a.op).hom (pbSec g ((constUnit M V).hom m))) =
      (constUnit M Z).hom m := by
  rw [← constUnit_res M (terminal.from V) m, pbSec_restrict]
  have e : ∀ y, (((pull g Λ).obj (constSh Λ Y M)).obj.map a.op).hom
      ((((pull g Λ).obj (constSh Λ Y M)).obj.map ((etPull g).map (terminal.from V)).op).hom y) =
      (((pull g Λ).obj (constSh Λ Y M)).obj.map (a ≫ (etPull g).map (terminal.from V)).op).hom y := by
    intro y
    rw [op_comp, Functor.map_comp]
    rfl
  rw [e, sec_natural, pullConst_constUnit_top, constUnit_res]

/-- `pullUnit g` followed by `pullConst g Λ` is the identity. -/
theorem pullUnit_pullConst {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (pullUnit Λ g).hom ≫ (pullConst Λ g (ModuleCat.of Λ Λ)).hom = 𝟙 _ := by
  apply unit_hom_ext
  show ((pullConst Λ g _).hom.hom.app (op (etId X))).hom
      (((pullUnit Λ g).hom.hom.app (op (etId X))).hom (oneSec Λ X)) = oneSec Λ X
  rw [pullUnit_one]
  unfold oneSec
  rw [pullConst_constUnit]

/-- **`pullConst g Λ = (pullUnit g)⁻¹`.** -/
theorem pullConst_unit {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (pullConst Λ g (ModuleCat.of Λ Λ)).hom = (pullUnit Λ g).inv :=
  Iso.inv_ext' (pullUnit_pullConst g)

end RamanujanPetersson.EtArithB2T

end

end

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

variable (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]

theorem kappaIso_natural_L (F : EtSh Λ X) {L L' : EtSh Λ B} (ψ : L ⟶ L') :
    ((c.ext Λ).obj F ◁ (pull c.fbar Λ).map ψ) ≫ (kappaIso c gP F L').hom =
      (kappaIso c gP F L).hom ≫ (c.ext Λ).map (F ◁ (pull f Λ).map ψ) := by
  have := isIso_lam c.j (c.i ≫ gP) F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  have := isIso_lam c.j (c.i ≫ gP) F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L'))
  have hp := projCell_natural_L Λ c.i ((pull c.fbar Λ).map ψ) ((lsh c.j Λ).obj F)
  have hl := inv_lam_natural_N c.j F ((pull c.i Λ).map ((pull c.fbar Λ).map ψ))
  have he := kappaE_natural c ψ
  simp only [kappaIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv,
    whiskerLeftIso_hom]
  change ((push c.i Λ).obj ((lsh c.j Λ).obj F) ◁ (pull c.fbar Λ).map ψ) ≫ _ =
    _ ≫ (push c.i Λ).map ((lsh c.j Λ).map (F ◁ (pull f Λ).map ψ))
  rw [reassoc_of% hp, Category.assoc]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [reassoc_of% hl, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← whiskerLeft_comp,
    ← whiskerLeft_comp, he]

theorem projMor_natural_L (F : EtSh Λ X) {L L' : EtSh Λ B} (ψ : L ⟶ L') [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] [(tensorRight L').PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L')).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L')).PreservesMonomorphisms] (q : ℕ) :
    ((c.Rshriek Λ q).obj F ◁ ψ) ≫ projMor c gP L' q F =
      projMor c gP L q F ≫ (c.Rshriek Λ q).map (F ◁ (pull f Λ).map ψ) := by
  rw [projMor_eq, projMor_eq]
  exact projGen_comp_natural_L c.fbar ψ q ((c.ext Λ).obj F) (kappaIso c gP F L).hom (kappaIso c gP F L').hom
    ((c.ext Λ).map (F ◁ (pull f Λ).map ψ)) (kappaIso_natural_L c gP F ψ)

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtCupA_K5c =====
section

/-!
# S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change

* **`projInv_bc`**: `projIso⁻¹` commutes with base change, with a coefficient map `φ : g^*L ⟶ L'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X2 : Scheme.{0}} {f2 : X2 ⟶ S} {X2' : Scheme.{0}} {f2' : X2' ⟶ S'}
  {c2 : Cpt f2} {c2' : Cpt f2'} {g : S' ⟶ S} (q2 : CptSq c2' c2 g)

include hl hΛ in
/-- `projIso⁻¹` is natural in the coefficient. -/
theorem projInv_nat_L (hc : C2.IsTower K gS c2.fbar) {L L' : EtSh Λ S} (hL : FreeClosedStalks Λ L)
    (hL' : FreeClosedStalks Λ L') (φ : L ⟶ L') (n : ℕ) (F : EtSh Λ X2)
    [(tensorRight L).PreservesHomology] [(tensorRight ((pull c2.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c2.fbar Λ).obj L)).PreservesMonomorphisms]
    [(tensorRight L').PreservesHomology] [(tensorRight ((pull c2.fbar Λ).obj L')).PreservesHomology]
    [(tensorRight ((pull c2.fbar Λ).obj L')).PreservesMonomorphisms] :
    (projIso K Λ p l hl m hΛ gS c2 hc L hL n F).inv ≫ ((c2.Rshriek Λ n).obj F ◁ φ) =
      (c2.Rshriek Λ n).map (F ◁ (pull f2 Λ).map φ) ≫ (projIso K Λ p l hl m hΛ gS c2 hc L' hL' n F).inv := by
  have : IsProper c2.fbar := hc.isProper
  refine kk_inv _ _ ?_
  rw [projIso_hom, projIso_hom]
  exact projMor_natural_L c2 (c2.fbar ≫ gS) F φ n

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Nc =====
section

/-!
# S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**

* `boxMapR φ : K1 ⊠ K2 ⟶ K1 ⊠ K2'`;
* `kunRelIso_natR`, `kunIso_natR`, **`kunnethIso_natR`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable (Λ : Type) [CommRing Λ]

section Box

end Box

variable (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2]
  [LocallyOfFiniteType (f2 ≫ gS)] (c1 : Cpt f1) (hc1 : C2.IsTower K gS c1.fbar) (c2 : Cpt f2)
  (hc2 : C2.IsTower K gS c2.fbar) (K1 : EtSh Λ X1) {K2 K2' : EtSh Λ X2} (φ : K2 ⟶ K2')

/-- **The relative Künneth isomorphism is natural in the second sheaf.** -/
theorem kunRelIso_natR (hK2 : FreeClosedStalks Λ K2) (hK2' : FreeClosedStalks Λ K2') (q : ℕ) :
    ((c1.baseChange f2).Rshriek Λ q).map (boxMapR Λ K1 φ) ≫
        (kunRelIso Λ K p l hl m hΛ gS c1 hc1 K1 K2' hK2' q).hom =
      (kunRelIso Λ K p l hl m hΛ gS c1 hc1 K1 K2 hK2 q).hom ≫
        ((pull f2 Λ).obj ((c1.Rshriek Λ q).obj K1) ◁ φ) := by
  have : IsProper (c1.baseChange f2).fbar := (C2.isTower_baseChange K c1 hc1 f2).isProper
  have := tensorRight_preservesHomology (f2 ≫ gS) (flatClosedStalks_of_free hK2)
  have := tensorRight_preservesHomology ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2))
  have := tensorRight_preservesMono ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2))
  have := tensorRight_preservesHomology (f2 ≫ gS) (flatClosedStalks_of_free hK2')
  have := tensorRight_preservesHomology ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2'))
  have := tensorRight_preservesMono ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2'))
  refine kunRelNat_alg _ _ φ _ ?_ (C3.bcIsoBC K Λ p l hl m hΛ gS f2 c1 hc1 q K1).symm
  rw [projIso_hom, projIso_hom]
  exact projMor_natural_L (c1.baseChange f2) ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    ((pull (pullback.fst f1 f2) Λ).obj K1) φ q

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Td =====
section

/-!
# S4-EtCup-A, STALK (T): coherence of the pullbacks of the twists `Λ(n)`

* `pullUnit_comp'`, `pullUnit_one'`: `pullUnit` for composites and for the identity;
* **`twTrivL_pull`**: `twPull` in terms of `twTrivL` and `pullUnit`;
* `twPull_comp'`, `twPull_sec`: `twPull` for composites and for sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Unit

variable (Λ : Type) [CommRing Λ]

theorem pullUnit_sec {X P : Scheme.{0}} (a : X ⟶ P) (b : P ⟶ X) (h : 𝟙 X = a ≫ b) :
    (pull a Λ).map (pullUnit Λ b).inv ≫ (pullUnit Λ a).inv = (secId Λ a b h).hom.app (unitSh Λ X) := by
  rw [← pullUnit_comp' Λ a b (𝟙 X) h, pullUnit_one', secId_hom_app]

end Unit

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **`twPull` through the trivialisations.** -/
theorem twTrivL_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℤ) :
    (pull f Λ).map (twTrivL K Λ l hl m hΛ Y n).hom ≫ (pullUnit Λ f).inv =
      (twPull K Λ (l ^ m) f n).hom ≫ (twTrivL K Λ l hl m hΛ X n).hom := by
  rw [← EtArithB2T.pullConst_unit]
  exact EtPD2B.pullConst_natural f _

theorem twTrivL_pull_inv {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℤ) :
    (pull f Λ).map (twTrivL K Λ l hl m hΛ Y n).inv ≫ (twPull K Λ (l ^ m) f n).hom =
      (pullUnit Λ f).inv ≫ (twTrivL K Λ l hl m hΛ X n).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← twTrivL_pull, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

include hl hΛ in
theorem twPull_comp' {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f) (n : ℤ) :
    (pullCompIso' Λ g f gf e).inv.app (tw K Λ (l ^ m) C n) ≫ (twPull K Λ (l ^ m) gf n).hom =
      (pull g Λ).map (twPull K Λ (l ^ m) f n).hom ≫ (twPull K Λ (l ^ m) g n).hom :=
  twComp_alg (pull gf Λ) (pull f Λ) (pull g Λ) (pullCompIso' Λ g f gf e).inv (twTrivL K Λ l hl m hΛ C n).hom
    (twTrivL K Λ l hl m hΛ B n).hom (twTrivL K Λ l hl m hΛ A n).hom _ _ _ (pullUnit Λ f).inv (pullUnit Λ g).inv
    (pullUnit Λ gf).inv (twTrivL_pull K Λ l hl m hΛ f n) (twTrivL_pull K Λ l hl m hΛ g n)
    (twTrivL_pull K Λ l hl m hΛ gf n) (pullUnit_comp' Λ g f gf e)

include hl hΛ in
theorem twPull_sec {X P : Scheme.{0}} (a : X ⟶ P) (b : P ⟶ X) (h : 𝟙 X = a ≫ b) (n : ℤ) :
    (secId Λ a b h).hom.app (tw K Λ (l ^ m) X n) =
      (pull a Λ).map (twPull K Λ (l ^ m) b n).hom ≫ (twPull K Λ (l ^ m) a n).hom := by
  exact twSec_alg (pull b Λ) (pull a Λ) (secId Λ a b h).hom (twTrivL K Λ l hl m hΛ X n).hom
    (twTrivL K Λ l hl m hΛ P n).hom _ _ (pullUnit Λ b).inv (pullUnit Λ a).inv (twTrivL_pull K Λ l hl m hΛ b n)
    (twTrivL_pull K Λ l hl m hΛ a n) (pullUnit_sec Λ a b h)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Te =====
section

/-!
# S4-EtCup-A, STALK (T): the traces under base change along a section

`σ` a section of `gS`, `q₁` over `gS`, `q₂` over `σ`, `q` an identity square (all variables); `rO` the trace of the big
compactification obtained from `r` by base change along `q₁`:

* `trO_sec`: `σ^* rO` is `r`;
* `trU_sec`: the same for the open compactification `openCpt c' ι`;
* **`trTw_sec`**: the same for the traces into `Λ(-1)`.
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
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPD2A

section Alg

end Alg

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

variable {X P B S U : Scheme.{0}} {f : X ⟶ B} {f' : P ⟶ S} {c : Cpt f} {c' : Cpt f'} {gS : S ⟶ B} {σ : B ⟶ S}
  (q₁ : CptSq c' c gS) (q₂ : CptSq c c' σ) (q : CptSq c c (𝟙 B)) (hσ : 𝟙 B = σ ≫ gS) (h1 : q.gX = 𝟙 X)
  (h2 : q.gZ = 𝟙 c.Z) (h3 : q.gP = 𝟙 c.P) (hX : q.gX = q₂.gX ≫ q₁.gX) (hZ : q.gZ = q₂.gZ ≫ q₁.gZ)
  (hP : q.gP = q₂.gP ≫ q₁.gP)

variable (ι : U ⟶ P) [IsOpenImmersion ι] (k : X ⟶ U) (hk : q₂.gX = k ≫ ι)

/-- **`σ^*` of the trace into `Λ(-1)`**, for any morphism `qU` into a compactification `cU`. -/
theorem trTw_sec {u : U ⟶ S} {cU : Cpt u} (qU : CptSq c cU σ)
    (tr : (cU.Rshriek Λ 2).obj (tw K Λ (l ^ m) U 1) ⟶ unitSh Λ S)
    (r : (c.Rshriek Λ 2).obj (tw K Λ (l ^ m) X 1) ⟶ unitSh Λ B)
    (hT : (pull σ Λ).map tr ≫ (pullUnit Λ σ).inv =
      (qU.bcS Λ 2).app (tw K Λ (l ^ m) U 1) ≫ (c.Rshriek Λ 2).map (twPull K Λ (l ^ m) qU.gX 1).hom ≫ r) :
    (pull σ Λ).map ((cU.Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ U 1).inv ≫ tr ≫
        (twTrivL K Λ l hl m hΛ S (-1)).inv) ≫ (twPull K Λ (l ^ m) σ (-1)).hom =
      (qU.bcS Λ 2).app (unitSh Λ U) ≫ (c.Rshriek Λ 2).map (pullUnit Λ qU.gX).inv ≫
        (c.Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ X 1).inv ≫ r ≫ (twTrivL K Λ l hl m hΛ B (-1)).inv :=
  trTw_alg (pull σ Λ) (c.Rshriek Λ 2) (cU.Rshriek Λ 2) (pull qU.gX Λ) (qU.bcS Λ 2) (twTrivL K Λ l hl m hΛ U 1)
    (twPull K Λ (l ^ m) qU.gX 1).hom (twTrivL K Λ l hl m hΛ X 1) (pullUnit Λ qU.gX).inv
    (twTrivL_pull_inv K Λ l hl m hΛ qU.gX 1) r (twTrivL K Λ l hl m hΛ B (-1)) (twTrivL K Λ l hl m hΛ S (-1))
    (pullUnit Λ σ).inv (twPull K Λ (l ^ m) σ (-1)).hom (twTrivL_pull_inv K Λ l hl m hΛ σ (-1)) tr hT

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Ge =====
section

/-!
# S4-EtCup-A, STALK: the consumer form

For `F` lisse with finite projective values on `U ⊆ A^1 × S`, a section `σ : Spec K ⟶ S` of `gS` and the fibre
`k : A^1_K ⟶ U` over `σ`, with `q = stSq .. : CptSq (A1.cpt K) (cU K gS ι) σ` (its `gX` is `k`):
* `q.isoS : σ^* R^n f_! F ≅ H^n_c(A^1_K, k^*F)` and `q.dualIsoS : σ^* R^n f_!(F^∨) ≅ H^n_c(A^1_K, (k^*F)^∨)`
  (invertibility: `isIso_bcS_stSq`, `isIso_dualCmp`);
* **`cupRel_stalk_lisse`**: through these isomorphisms `σ^*(cupRel F)` is the absolute cup pairing `cupAbs (k^*F)`.

`isoS`, `dualIsoS` are stated for a general `CptSq`: a `def` at `stSq` would abstract the `HasPullback` proof inside
`cU K gS ι` into a `_proof_1` constant, and the kernel then unfolds the compositions of schemes (10 s per comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA

namespace CptSq

variable {Λ : Type} [CommRing Λ] {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f}
  {gB : B' ⟶ B} (q : CptSq c' c gB) (n : ℕ) (F : EtSh Λ X)

/-- The isomorphism `gB^* R^n f_! (F^∨) ≅ R^n f'_! ((gX^* F)^∨)`, when `gX^*` commutes with the dual of `F`. -/
def dualIsoS (h : IsIso ((q.bcS Λ n).app (dualSh F))) (hd : IsIso (dualCmp Λ q.gX F)) :
    (pull gB Λ).obj ((c.Rshriek Λ n).obj (dualSh F)) ≅ (c'.Rshriek Λ n).obj (dualSh ((pull q.gX Λ).obj F)) :=
  q.isoS n (dualSh F) h ≪≫ (c'.Rshriek Λ n).mapIso (@asIso _ _ _ _ (dualCmp Λ q.gX F) hd)

theorem dualIsoS_hom (h : IsIso ((q.bcS Λ n).app (dualSh F))) (hd : IsIso (dualCmp Λ q.gX F)) :
    (q.dualIsoS n F h hd).hom = (q.bcS Λ n).app (dualSh F) ≫ (c'.Rshriek Λ n).map (dualCmp Λ q.gX F) := rfl

end CptSq

attribute [local instance 2000] Etale.instOfIsOpenImmersion

end RamanujanPetersson.EtCupA

end

end


