-- Prove2me | Definitions.hex_38.hex_cd.Def_RPLib_FX_EtCupA_019
-- name    : RPLib_FX_EtCupA_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:32:16.079709+00:00
-- url     : https://prove2.me/theorems/38cd25a7-450a-56b1-9f2f-b1fd85b016db
-- title:
--   The relative cup pairing of an open curve over a base, library file 019
-- statement:
--   File 019 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Gb`: S4-EtCup-A, STALK (G): nondegeneracy of `Hom(F, G) ⊗ F ⟶ G` in the first variable for `F` lisse
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001

/-!
# The relative cup pairing of an open curve over a base, library file 019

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

* `S4.Def_RP_EtCupA_Gb`: S4-EtCup-A, STALK (G): nondegeneracy of `Hom(F, G) ⊗ F ⟶ G` in the first variable for `F` lisse
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Gb =====
section

/-!
# S4-EtCup-A, STALK (G): nondegeneracy of `Hom(F, G) ⊗ F ⟶ G` in the first variable for `F` lisse

* `homOver_zero`: a section of `Hom(F, G)` over `V` killing the generators of `F|_V ≅ M_V` over `T` is zero on `T`;
* **`homOver_nondeg`**: for `F` lisse and `x ∈ Hom(F, G)(W)` with `ev(x, c)_t = 0` for all sections `c` of `F` near `t`,
  `x` vanishes near `t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {F G : EtSh Λ X}

/-- **Nondegeneracy**: for `F` lisse (finite `Λ`), a section `x` of `Hom(F, G)` whose pairings with all sections of `F`
near `t` have zero germ vanishes near `t`. -/
theorem homOver_nondeg [Finite Λ] (hF : IsLisse Λ F) (t : GeomPt X) {W : X.Etale} (a : t.point.fiber.obj W)
    (x : HomOver F G W)
    (h : ∀ (V : X.Etale) (f : V ⟶ W) (b : t.point.fiber.obj V), t.point.fiber.map f b = a →
      ∀ c : F.obj.obj (op V), (t.point.toPresheafFiber V b G.obj).hom (evAt F G V (homOverMap F G f x) c) = 0) :
    ∃ (V : X.Etale) (f : V ⟶ W) (b : t.point.fiber.obj V), t.point.fiber.map f b = a ∧ homOverMap F G f x = 0 := by
  obtain ⟨U, v, hv, M, hM, ⟨e⟩⟩ := hF t.center
  have : Finite M := Module.finite_of_finite Λ
  obtain ⟨aU⟩ := t.exists_fiber U v hv
  let j : t.point.fiber.Elements := IsCofiltered.min ⟨W, a⟩ ⟨U, aU⟩
  let f1 : j ⟶ ⟨W, a⟩ := IsCofiltered.minToLeft _ _
  let p : j ⟶ ⟨U, aU⟩ := IsCofiltered.minToRight _ _
  let V1 : X.Etale := j.1
  have hp : V1.hom = p.1.left ≫ U.hom := (MorphismProperty.Over.w p.1).symm
  let e1 : (res V1.hom Λ).obj F ≅ constSh Λ V1.left M :=
    ((pullIsoRes V1.hom Λ).app F).symm ≪≫ (pullCongr Λ hp).app F ≪≫ restrictLocalIso U M e p.1.left
  let x1 : HomOver F G V1 := homOverMap F G f1.1 x
  let S0 : Over V1 := (overOf V1).obj (etId V1.left)
  obtain ⟨a0, ha0, -⟩ := exists_lift_fib' t S0.hom j.2 ((t.liftOf j.2).left (default : Spec (CommRingCat.of t.Ω))) rfl
  let c : M → F.obj.obj (op S0.left) := fun m =>
    (e1.inv.hom.app (op (etId V1.left))).hom ((constUnit M (etId V1.left)).hom m)
  obtain ⟨V2, f2, a2, ha2, hk⟩ := exists_kill t (P := G.obj) a0 (fun m => (x1.app (op S0)).hom (c m)) (fun m => by
    rw [← evAt_homOverMap, ← homOverMap_comp]
    refine h S0.left (S0.hom ≫ f1.1) a0 ?_ (c m)
    exact fib_comp t S0.hom f1.1 ha0 f1.2)
  let S1 : Over V1 := Over.mk (f2 ≫ S0.hom)
  let q : S1 ⟶ S0 := Over.homMk f2 rfl
  let T : V1.left.Etale := (overOf V1).objPreimage S1
  let u : (overOf V1).obj T ≅ S1 := (overOf V1).objObjPreimageIso S1
  let τ : T ⟶ etId V1.left := (overOf V1).preimage (u.hom ≫ q)
  have hτ : (overOf V1).map τ = u.hom ≫ q := (overOf V1).map_preimage _
  have hx : homOverMap F G ((overOf V1).obj T).hom x1 = 0 := by
    refine homOver_zero x1 e1 T fun m => ?_
    have n1 : (e1.inv.hom.app (op T)).hom ((constUnit M T).hom m) =
        (F.obj.map ((overOf V1).map τ).left.op).hom (c m) := by
      rw [← constUnit_res M τ m]
      exact ConcreteCategory.congr_hom (e1.inv.hom.naturality τ.op) ((constUnit M (etId V1.left)).hom m)
    rw [n1, homOver_nat, hτ, Over.comp_left, ← map_map_op]
    exact (congrArg (fun s => (G.obj.map u.hom.left.op).hom s) (hk m)).trans (map_zero _)
  have hb : t.point.fiber.map ((overOf V1).obj T).hom (t.point.fiber.map u.inv.left a2) = j.2 :=
    fib_over t u.inv (fib_comp t f2 S0.hom ha2 ha0)
  exact ⟨((overOf V1).obj T).left, ((overOf V1).obj T).hom ≫ f1.1, t.point.fiber.map u.inv.left a2,
    fib_comp t _ f1.1 hb f1.2, (homOverMap_comp F G f1.1 ((overOf V1).obj T).hom x).trans hx⟩

end RamanujanPetersson.EtCupA

end

end


