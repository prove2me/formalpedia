-- Prove2me | Definitions.hex_f0.hex_a6.Def_RPLib_FX_EtCupA_017
-- name    : RPLib_FX_EtCupA_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:44:23.160631+00:00
-- url     : https://prove2.me/theorems/f0a63844-686a-5f3f-996f-adce8a0ba68b
-- title:
--   The relative cup pairing of an open curve over a base, library file 017
-- statement:
--   File 017 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_KProj`: S4-EtCup-A, STALK (K1c): the projection morphism commutes with `bcS` of a `CptSq`
--   * `S4.Def_RP_EtCupA_Rel`: S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`
--   * `S4.Def_RP_EtCupA_Tf`: S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_95.hex_9e.Def_RPLib_FX_EtCupA_065

/-!
# The relative cup pairing of an open curve over a base, library file 017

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

* `S4.Def_RP_EtCupA_KProj`: S4-EtCup-A, STALK (K1c): the projection morphism commutes with `bcS` of a `CptSq`
* `S4.Def_RP_EtCupA_Rel`: S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`
* `S4.Def_RP_EtCupA_Tf`: S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_KProj =====
section

/-!
# S4-EtCup-A, STALK (K1c): the projection morphism commutes with `bcS` of a `CptSq`

**`projMor_bcS`** (the `CptSq` form of C4's `projMor_bcMor`): for `q : CptSq c' c gB`,
`pullTensMap gB ≫ (bcS q n F ▷ gB^*L) ≫ projMor c' (gB^*L) n (gX^*F) =
gB^*(projMor c L n F) ≫ bcS q n (F ⊗ f^*L) ≫ R^n_!(c')(bcTensS q F L)`.
Proof as in C4 (`projMor_bcMor_rd`): unfold `projMorR` and `bcSR` and assemble `projGen_natural`,
`projGen_bcMorSq`, `bcMorSq_natural` and `kapSq_ext` with `kc_bcAlg`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsAlgClosed K]

namespace CptSq

variable {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB) (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]
  (gP' : c'.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP']

/-- `bcS` at `F` with derived-functor types. -/
def bcSR (n : ℕ) (F : EtSh Λ X) :
    (pull gB Λ).obj (((push c.fbar Λ).rightDerived n).obj ((c.ext Λ).obj F)) ⟶
      ((push c'.fbar Λ).rightDerived n).obj ((c'.ext Λ).obj ((pull q.gX Λ).obj F)) :=
  (q.bcS Λ n).app F

end CptSq

end RamanujanPetersson.EtCupA

end

end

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

/-- **The trace into `Λ(-1)`**: `R^2 f_! Λ ⟶ Λ(-1)`. -/
def trTw : ((cU K gS ι).Rshriek Λ 2).obj (unitSh Λ U) ⟶ tw K Λ (l ^ m) S (-1) :=
  ((cU K gS ι).Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ U 1).inv ≫ trOpen K Λ p l hl m hΛ gS ι ≫
    (twTrivL K Λ l hl m hΛ S (-1)).inv

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tf =====
section

/-!
# S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point

* `stSq`: the cartesian morphism from the compactification of `A^1_K` into the one of `ι ≫ pr : U ⟶ S` over a section
  `σ : Spec K ⟶ S` of `gS` (for a factorisation `k` of the fibre through `ι`);
* `trTw_eq`, `trA_eq`: the traces unfolded once (each unfolding costs the kernel several seconds under a composition);
* **`trTw_stalk`**: `σ^*` of the relative trace `R^2 f_! Λ ⟶ Λ(-1)` is the absolute trace.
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

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS]

theorem trTw_eq : trTw K Λ p l hl m hΛ gS ι = ((cU K gS ι).Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ U 1).inv ≫
    trOpen K Λ p l hl m hΛ gS ι ≫ (twTrivL K Λ l hl m hΛ S (-1)).inv := rfl

end RamanujanPetersson.EtCupA

end

end


