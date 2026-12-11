-- Prove2me | Definitions.hex_2b.hex_69.Def_RPLib_FX_Degen_001
-- name    : RPLib_FX_Degen_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T16:41:52.72246+00:00
-- url     : https://prove2.me/theorems/2b696554-0e71-5d74-b51f-83cb2d46fc9a
-- title:
--   Katz's degeneration lemma and positivity of traces, library file 001
-- statement:
--   File 001 of the library for Katz's degeneration lemma and the positivity of traces: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtFinite_PtHc`: S4-EtFinite, part PtHc: `H^0_c(U, G) = 0` kills point sections (R27 items (2) PUNCT-CURVE, (4) LISSE-CURVE)
--   * `S4.Def_RP_Degeneration_K7a`: S4-Degeneration, K7 part 1: the degeneration sheaf `H` on the `s`-line
--   * `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
--   * `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
--   * `S4.Def_RP_EtFinite_PtHcE`: S4-EtFinite, part PtHcE: extension by zero (R27 item (2), COROLLARY)
--   * `S4.Def_RP_Degeneration_K7b`: S4-Degeneration, K7 part 2: `H` restricted to `G_m` is lisse of rank `(N-1)·rank F`
--   * `S4.Def_RP_EtFinite_SpInjF`: S4-EtFinite, part SpInjF: injective specialization maps (R27 item (5), SP-INJ)
--   * `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
--   * `S4.Def_RP_EtArith_C2_SpI`: S4-EtArith-C2 I2a: specialization into the inertia invariants
--   * `S4.Def_RP_EtArith_C2_SpIP`: S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`
--   * `S4.Def_RP_Degeneration_K7c`: S4-Degeneration, K7 part 4: `H_0 ↪ (H|_U)^{I(0)}`
--
--   **Formalization note.** One file of a library formalizing Katz's degeneration lemma for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over the algebraic closure $K$ of a finite field $\mathbb F_q$: for a lisse sheaf $F$ on $\mathbb A^1_K$ and $N \ge 1$, the sheaf $H = R^1 \mathrm{pr}_{s!}(\mathcal L_\psi(sT^N) \otimes \mathrm{pr}_T^* F)$ on the $s$-line has $H^0_c = 0$ (`hcZero_Hdeg`), is lisse on every open $U$ of the $s$-line inside $\mathbb G_m$ when its fibres over $s \ne 0$ are free of constant rank (`HdegU_isLisse`), and its specialization map at a closed point of $\mathbb P^1$ into the inertia invariants of the generic stalk is injective (`k7_spP1_injective`); together with the linear algebra of the positivity step (`k8b_lin_tower_q`: the traces of the powers of $A \otimes (A^{-1})^T$ for a matrix $A$ over a coefficient tower with self-dual reductions are nonnegative reals). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988), and N. M. Katz, On the monodromy groups attached to certain families of exponential sums, Duke Math. J. 54 (1987); P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.8; SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_de.hex_d7.Def_RPLib_FX_AuxSheaf_010

/-!
# Katz's degeneration lemma and positive traces of G tensor its dual, library file 001

Declarations of the formalization of Katz's degeneration lemma (K7) for the sheaf
H = R^1 pr_! (L_psi(s T^N) tensor pr^* F) on the s-line over the algebraic closure of a finite field:
H^0_c(A^1, H) = 0 (hcZero_Hdeg), H is lisse on the open part (HdegU_isLisse) and the specialization map
from the stalk at a closed point to the inertia invariants of the generic stalk is injective
(k7_spP1_injective), and of the linear-algebra part of the positivity step (K8b: traces of the powers
of A tensor (A^-1)^T are nonnegative reals, k8b_lin_tower_q), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Artin-Schreier
sheaf and auxiliary sheaf libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*,
RPLib_FX_EtLpsi_*, RPLib_FX_EtFinite_*, RPLib_FX_EtOrth_*, RPLib_FX_Lisse2D_* and RPLib_FX_AuxSheaf_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtFinite_PtHc`: S4-EtFinite, part PtHc: `H^0_c(U, G) = 0` kills point sections (R27 items (2) PUNCT-CURVE, (4) LISSE-CURVE)
* `S4.Def_RP_Degeneration_K7a`: S4-Degeneration, K7 part 1: the degeneration sheaf `H` on the `s`-line
* `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
* `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
* `S4.Def_RP_EtFinite_PtHcE`: S4-EtFinite, part PtHcE: extension by zero (R27 item (2), COROLLARY)
* `S4.Def_RP_Degeneration_K7b`: S4-Degeneration, K7 part 2: `H` restricted to `G_m` is lisse of rank `(N-1)·rank F`
* `S4.Def_RP_EtFinite_SpInjF`: S4-EtFinite, part SpInjF: injective specialization maps (R27 item (5), SP-INJ)
* `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
* `S4.Def_RP_EtArith_C2_SpI`: S4-EtArith-C2 I2a: specialization into the inertia invariants
* `S4.Def_RP_EtArith_C2_SpIP`: S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`
* `S4.Def_RP_Degeneration_K7c`: S4-Degeneration, K7 part 4: `H_0 ↪ (H|_U)^{I(0)}`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `H^0(X, -)` is left exact: monomorphisms give injections. -/
theorem Hmap_zero_injective {F G : EtSh Λ X} (φ : F ⟶ G) (hφ : Mono φ) :
    Function.Injective (Hmap Λ φ 0) := by
  intro a b h
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  rw [Hmap_apply, Hmap_apply, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at h
  rw [(cancel_mono φ).1 ((Ext.mk₀_bijective _ _).1 h)]

section Closed

end Closed

end General

section Point

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtFinite_PtHc =====
section

/-!
# S4-EtFinite, part PtHc: `H^0_c(U, G) = 0` kills point sections (R27 items (2) PUNCT-CURVE, (4) LISSE-CURVE)

* **`noPtSec_of_hc`**: for any compactification `c` of `f : X ⟶ B` over a Jacobson base, `HcZero c G`
  gives `NoPtSec G` (boundary sequence `0 → j_! G → j_* G → Q → 0`, `H^0_c = H^0(Z, j_! G)`);
* **`noThinSec_of_hc`** (PUNCT-CURVE): for `U` with an open immersion `j : U ⟶ P¹` over `k = k̄`,
  `HcZero c G` gives `NoThinSec G`;
* **`isLisse_of_hc`** (LISSE-CURVE): free finite closed stalks of one cardinality plus `HcZero c G` give
  `IsLisse Λ G`.

For `U ⊆ A¹` (via `ι : U ⟶ A1 k`) take `j := ι ≫ chartA1 k` and `c := EtPD2A.openCpt (A1.cpt k) ι`;
for `U = A¹` take `j := chartA1 k` and `c := A1.cpt k`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
open RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.Supp RamanujanPetersson.EtCompact.PtSec
open RamanujanPetersson.EtCompact.CurveHn

noncomputable section

namespace RamanujanPetersson.EtFinite

section General

universe u

end General

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}}

/-- **LISSE-CURVE**: on `U` open in `P¹` (via `j`), a sheaf with `H^0_c(U, G) = 0` whose closed stalks are
free and finite of one cardinality `N` is lisse. -/
theorem isLisse_of_hc [Finite Λ] (j : U ⟶ P1 k) [IsOpenImmersion j] {B : Scheme.{0}} {f : U ⟶ B}
    [JacobsonSpace B] (c : Cpt f) (G : EtSh Λ U) (h : HcZero c G) (N : ℕ)
    (hfree : ∀ y : U, IsClosed ({y} : Set U) →
      Module.Free Λ (((geomPtAt y).stalkF Λ).obj G) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : U, IsClosed ({y} : Set U) → Nat.card (((geomPtAt y).stalkF Λ).obj G) = N) :
    IsLisse Λ G :=
  isLisse_of_pure (j ≫ P1.toSpecK k) G
    (ePure_of_noThinSec G (noThinSec_of_hc j c G h) (etLocIrr_of_isOpenImmersion_P1 j)) N hfree hc

end P1

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_Degeneration_K7a =====
section

/-!
# S4-Degeneration, K7 part 1: the degeneration sheaf `H` on the `s`-line

`H = R¹ pr_s! (L_ψ(s·T^N) ⊗ pr_T^* F)` on `A¹_s` (**`Hdeg`**, the family sheaf of S4-AuxSheaf over `S = A¹_K` for
`Fn = s·T^N`, **`degFn`**).
* **`hcZero_Hdeg`**: `H⁰_c(A¹, H) = 0` (S4-EtOrth FOV-LINE (c) along the identity line).
* **`k4_basis_of_model`**: K4 for any `f` of degree `N` (`p ∤ N`): `H¹_c(A¹_K, F ⊗ L_ψ(f))` is free of rank
  `r(N-1)` for `F` with an arithmetic model with `∞`-breaks `< N` (the `k4c_of_model` argument for general `f`).
* **`Hdeg_stalk_basis`**: the stalk of `H` at a `K`-rational geometric point with coordinate `a ≠ 0` is free of rank
  `r(N-1)` (fibre `H¹_c(A¹, F ⊗ L_ψ(a·T^N))`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.ArtinSchreier

section K4

end K4

section Deg

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)

/-- The function `s·T^N` on `A¹_T × A¹_s`. -/
abbrev degFn (N : ℕ) : Γ(pullback (A1.toSpecK K) (A1.toSpecK K), ⊤) :=
  famFn K (A1.toSpecK K) 0 (X ^ N) 0 (γA K[X] X) 0

/-- **The degeneration sheaf** `H = R¹ pr_s! (L_ψ(s·T^N) ⊗ pr_T^* F)` on the `s`-line (K7). -/
abbrev Hdeg (F : EtSh Λ (A1 K)) (N : ℕ) : EtSh Λ (A1 K) :=
  (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj (famSh Fq K Λ ψ (A1.toSpecK K) (degFn K N) F)

include p hl in
/-- **K7 (a)**: `H⁰_c(A¹, H) = 0` (FOV-LINE (c) along the identity line). -/
theorem hcZero_Hdeg (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F))) (N : ℕ) :
    HcZero (A1.cpt K) (Hdeg Fq K Λ ψ F N) := by
  have h := fovLine_famFn Fq K Λ ψ p l hl m hΛ (A1.toSpecK K) (𝟙 _) (Category.id_comp _)
    (lpsiLin Fq K Λ ψ l hl m hΛ) F hFl hF 0 (X ^ N) 0 (γA K[X] X) 0 0 1 0 0
    (by simp) (by simp)
  have e := hcIsoOfIso Λ (A1.cpt K) ((EtLeray.pullIdIso Λ (A1 K)).app (Hdeg Fq K Λ ψ F N)) 0
  exact e.symm.toEquiv.subsingleton

/-- **K7 fibrewise count** on `G_m`: `H¹_c(A¹, F ⊗ L_ψ(a·T^N))` is free of rank `r` for every `a ≠ 0`. -/
def K7C (F : EtSh Λ (A1 K)) (N r : ℕ) : Prop :=
  ∀ a : K, a ≠ 0 → Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ
    (F ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X ^ N))) 1))

theorem fibSec_degFn (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)] (N : ℕ) {a : K}
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    (fibSec K (A1.toSpecK K) s).appTop.hom (degFn K N) = γA K[X] (C a * X ^ N) := by
  obtain ⟨b, hb⟩ := exists_fibSec_liftP K (A1.toSpecK K) s 0
  rw [fibSec_famFn K (A1.toSpecK K) s 0 (X ^ N) 0 (γA K[X] X) 0 a b ha hb]
  simp

variable (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

include p hl hΛ' in
/-- **Stalks of `H` over `G_m`**: free of rank `r` at a `K`-rational geometric point with coordinate `a ≠ 0`. -/
theorem Hdeg_stalk_basis (F : EtSh Λ (A1 K)) (N r : ℕ) (hK : K7C Fq K Λ ψ F N r) (s : GeomPt (A1 K))
    [IsIso (s.pt ≫ A1.toSpecK K)] {a : K}
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a))
    (ha0 : a ≠ 0) :
    Nonempty (Module.Basis (Fin r) Λ ((s.stalkF Λ).obj (Hdeg Fq K Λ ψ F N))) := by
  obtain ⟨B⟩ := hK a ha0
  exact ⟨B.map (auxStalkL Fq K Λ ψ (A1.toSpecK K) s p l hl m (smul_eq_zero_of_cast hΛ') _ _
    (fibSec_degFn K s N ha) F 1).symm⟩

end Deg

end RamanujanPetersson.Degeneration

end

end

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

/-- **The compactification of an open `ι : U ⟶ X₀`** inside that of `X₀` (same `P`, `Z`, `i`, `fbar`). -/
abbrev openCpt : Cpt (ι ≫ f₀) where
  P := c₀.P
  Z := c₀.Z
  j := ι ≫ c₀.j
  i := c₀.i
  fbar := c₀.fbar
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.assoc, c₀.comm]

theorem openCpt_fbar : (openCpt c₀ ι).fbar = c₀.fbar := rfl

variable (Λ : Type u) [CommRing Λ]

/-- **Extension by zero along `ι`**: `i_* (ι ≫ j)_! ι^* F ≅ i_* j_! ι_! ι^* F ⟶ i_* j_! F`, natural in `F`. -/
def extForget : pull ι Λ ⋙ (openCpt c₀ ι).ext Λ ⟶ c₀.ext Λ where
  app F := (push c₀.i Λ).map ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F) ≫
    (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F))
  naturality F F' φ := by
    have h : (lsh (ι ≫ c₀.j) Λ).map ((pull ι Λ).map φ) ≫ ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F') ≫
        (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F')) =
        ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F) ≫ (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F)) ≫
          (lsh c₀.j Λ).map φ := by
      rw [← Category.assoc, (lshCompIso ι c₀.j).hom.naturality, Category.assoc, Category.assoc,
        Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
      congr 2
      exact (lshPullAdj ι Λ).counit.naturality φ
    show (push c₀.i Λ).map ((lsh (ι ≫ c₀.j) Λ).map ((pull ι Λ).map φ)) ≫ _ =
      _ ≫ (push c₀.i Λ).map ((lsh c₀.j Λ).map φ)
    rw [← Functor.map_comp, ← Functor.map_comp, h]

theorem extForget_app (F : EtSh Λ X₀) : (extForget c₀ ι Λ).app F =
    (push c₀.i Λ).map ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F) ≫
      (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F)) := rfl

end RamanujanPetersson.EtPD2A

end

end

-- ===== S4.Def_RP_EtPD2_A_FrgIso =====
section

/-!
# S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀` with image `W`, `extForget` factors as the isomorphism
`extOpenIso : i_* (ι ≫ j)_! ι^* F ≅ i_* j_! F_W` followed by `i_* j_!(F_W ⟶ F)` (`extForget_app_eq`), so
`rForget q = R^q fbar_*(extOpenIso) ≫ R^q f₀_!(F_W ⟶ F)` (`rForget_app_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (Λ : Type u)
  [CommRing Λ]

/-- The counit of `ι_! ⊣ ι^*` through `ι^* ≅ res ι`. -/
theorem lshPullAdj_counit_app (F : EtSh Λ X₀) : (lshPullAdj ι Λ).counit.app F =
    (lsh ι Λ).map ((pullIsoRes ι Λ).hom.app F) ≫ (lshAdj ι Λ).counit.app F := by
  simp [lshPullAdj]

end RamanujanPetersson.EtPD2A

end

end

-- ===== S4.Def_RP_EtFinite_PtHcE =====
section

/-!
# S4-EtFinite, part PtHcE: extension by zero (R27 item (2), COROLLARY)

* `mono_extForget_app`: the forget map `i_* (ι ≫ j)_! ι^* F ⟶ i_* j_! F` is a monomorphism;
* **`hcZero_open`**: for an open immersion `ι : U ⟶ X₀` and a compactification `c₀` of `X₀`,
  `H^0_c(X₀, F) = 0` gives `H^0_c(U, ι^* F) = 0` for the compactification `EtPD2A.openCpt c₀ ι`
  (`j_! j^* F ↪ F` and `H^0` is left exact). For `X₀ = A¹` take `c₀ := A1.cpt k`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPD2A

noncomputable section

namespace RamanujanPetersson.EtFinite

variable {Λ : Type} [CommRing Λ] {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀)
  (ι : U ⟶ X₀) [IsOpenImmersion ι]

/-- The forget map `i_* (ι ≫ j)_! ι^* F ⟶ i_* j_! F` is a monomorphism. -/
theorem mono_extForget_app (F : EtSh Λ X₀) : Mono ((extForget c₀ ι Λ).app F) := by
  have : Mono ((lshPullAdj ι Λ).counit.app F) := by
    rw [lshPullAdj_counit_app]
    have := mono_lshAdj_counit ι Λ F
    infer_instance
  rw [extForget_app]
  infer_instance

/-- **Extension by zero**: `H^0_c(X₀, F) = 0` gives `H^0_c(U, ι^* F) = 0`. -/
theorem hcZero_open (F : EtSh Λ X₀) (h : HcZero c₀ F) :
    HcZero (openCpt c₀ ι) ((pull ι Λ).obj F) := by
  have : Subsingleton (c₀.Hc Λ Set.univ F 0) := h
  have := mono_extForget_app c₀ ι F
  exact (Hmap_zero_injective ((((openCpt c₀ ι).ext Λ).mapIso (cutUnivIso _)).hom ≫
      (extForget c₀ ι Λ).app F ≫ ((c₀.ext Λ).mapIso (cutUnivIso F)).inv) inferInstance).subsingleton

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_Degeneration_K7b =====
section

/-!
# S4-Degeneration, K7 part 2: `H` restricted to `G_m` is lisse of rank `(N-1)·rank F`

For an open `ι : U ⟶ A¹_s` on which the coordinate `s` is a unit (`U = G_m`), with `j : U ⟶ P¹` open:
* **`coord_ne_zero`**: a geometric point of `U` has coordinate `a ≠ 0`;
* **`HdegU_stalk_basis`**: closed stalks of `ι^* H` are free of rank `r` (given the count `K7C`);
* **`HdegU_isLisse`**: `ι^* H` is lisse (S4-EtFinite LISSE-CURVE `isLisse_of_hc`, with `H⁰_c(U, ι^* H) = 0` from
  `hcZero_Hdeg` by extension by zero `hcZero_open`);
* **`k7c_of_model`**: the count `K7C` with `r·(N-1)` from K4 (`k4_basis_of_model` for `a·T^N`);
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtPD2A

section Coord

variable (K : Type) [Field K] [IsAlgClosed K] {U : Scheme.{0}} (ι : U ⟶ A1 K)

theorem isUnit_comp_appTop {W : Scheme.{0}} (u : W ⟶ U) {z : Γ(A1 K, ⊤)} (hz : IsUnit (ι.appTop.hom z)) :
    IsUnit ((u ≫ ι).appTop.hom z) := by
  rw [Scheme.Hom.comp_appTop]
  exact hz.map u.appTop.hom

/-- **A geometric point of `U` has coordinate `a ≠ 0`** when `s` is a unit on `U`. -/
theorem coord_ne_zero (hX : IsUnit (ι.appTop.hom (γA K[X] X))) (s : GeomPt U)
    [IsIso ((s.map ι).pt ≫ A1.toSpecK K)] {a : K}
    (ha : (fibSec K (A1.toSpecK K) (s.map ι)).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    a ≠ 0 := by
  have h1 : (fibSec K (A1.toSpecK K) (s.map ι)).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) =
      (fibSec K (A1.toSpecK K) (s.map ι) ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom
        (γA K[X] X) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have h2 : fibSec K (A1.toSpecK K) (s.map ι) ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) =
      (((C2.fibA1Iso K (A1.toSpecK K) (s.map ι)).eX.inv ≫ cptfs (A1.cptOver K (A1.toSpecK K)) (s.map ι)) ≫ s.pt) ≫ ι := by
    rw [fibSec_snd]
    simp only [GeomPt.map]
    exact (Category.assoc _ _ _).symm
  have hu : IsUnit ((fibSec K (A1.toSpecK K) (s.map ι)).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X))) := by
    rw [h1, h2]
    exact isUnit_comp_appTop K ι _ hX
  rintro rfl
  rw [ha, C_0, map_zero] at hu
  have h01 := congrArg (Scheme.ΓSpecIso (CommRingCat.of K[X])).hom.hom (isUnit_zero_iff.1 hu)
  rw [map_zero, map_one] at h01
  exact zero_ne_one h01

end Coord

section Gm

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ' : ((l ^ m : ℕ) : Λ) = 0) {U : Scheme.{0}} (ι : U ⟶ A1 K) [IsOpenImmersion ι]

include p hl hΛ' in
/-- **Closed stalks of `H|_U`** are free of rank `r` (given the count `K7C`). -/
theorem HdegU_stalk_basis (hX : IsUnit (ι.appTop.hom (γA K[X] X))) (F : EtSh Λ (A1 K)) (N r : ℕ)
    (hK : K7C Fq K Λ ψ F N r) (y : U) (hy : IsClosed ({y} : Set U)) :
    Nonempty (Module.Basis (Fin r) Λ (((geomPtAt y).stalkF Λ).obj ((pull ι Λ).obj (Hdeg Fq K Λ ψ F N)))) := by
  have h0 := isIso_geomPtAt (ι ≫ A1.toSpecK K) y hy
  have : IsIso (((geomPtAt y).map ι).pt ≫ A1.toSpecK K) := by
    simp only [GeomPt.map]
    exact h0
  obtain ⟨a, ha⟩ := exists_fibSec_liftP K (A1.toSpecK K) ((geomPtAt y).map ι) (γA K[X] X)
  obtain ⟨B⟩ := Hdeg_stalk_basis Fq K Λ ψ p l hl m hΛ' F N r hK ((geomPtAt y).map ι) ha
    (coord_ne_zero K ι hX (geomPtAt y) ha)
  exact ⟨B.map ((pullStalkIso ι Λ (geomPtAt y)).app (Hdeg Fq K Λ ψ F N)).symm.toLinearEquiv⟩

include p hl hΛ' in
/-- **K7 (b)**: `H|_U` is lisse with closed stalks free of rank `r` (LISSE-CURVE). -/
theorem HdegU_isLisse (hX : IsUnit (ι.appTop.hom (γA K[X] X))) (j : U ⟶ P1 K) [IsOpenImmersion j]
    (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N r : ℕ) (hK : K7C Fq K Λ ψ F N r) :
    IsLisse Λ ((pull ι Λ).obj (Hdeg Fq K Λ ψ F N)) := by
  have hΛ := smul_eq_zero_of_cast hΛ'
  refine isLisse_of_hc j (openCpt (A1.cpt K) ι) _
    (hcZero_open (A1.cpt K) ι _ (hcZero_Hdeg Fq K Λ ψ p l hl m hΛ F hFl hF N)) (Nat.card Λ ^ r)
    (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨B⟩ := HdegU_stalk_basis Fq K Λ ψ p l hl m hΛ' ι hX F N r hK y hy
    exact ⟨Module.Free.of_basis B, Module.Finite.of_basis B⟩
  · obtain ⟨B⟩ := HdegU_stalk_basis Fq K Λ ψ p l hl m hΛ' ι hX F N r hK y hy
    rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r),
      Fintype.card_fin]

end Gm

section Model

end Model

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtFinite_SpInjF =====
section

/-!
# S4-EtFinite, part SpInjF: injective specialization maps (R27 item (5), SP-INJ)

* **`spEta_injective_of_noThinSec`**: on `Spec A` (`A` a finite type `k`-domain, `k = k̄`), a sheaf without
  thin sections has injective specialization maps `sp : F_t̄ ⟶ F_η̄` at every closed `t`
  (a germ dying at `η̄` lives on a chart with one generic point, where it dies at every generic germ;
  its support is then thin);
* **`spEta_injective_A1`** (SP-INJ): for `H` on `A¹` with `H^0_c(A¹, H) = 0`, `sp : H_x̄ ⟶ H_η̄` is
  injective at every closed `x` (no lisse-ness hypothesis is needed).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt

noncomputable section

namespace RamanujanPetersson.EtFinite

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- **Specialization is injective without thin sections.** -/
theorem spEta_injective_of_noThinSec {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (hF : NoThinSec F) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k A t ht)).app F).hom := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨W, a, y, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective
    (A := ModuleCat.{0} Λ) (geomPtAt t).point (P := F.obj) ξ
  obtain ⟨B, _, _, _, Fm, a', ha', huniq⟩ := exists_chart_lift A t W a
  have hz0 := germ_spEta_restr k A t ht F Fm a' y (by
    rw [ha']
    exact (spEta_germ k A t ht F W a y).symm.trans hξ)
  have hall := germs_zero_of_uniq A F huniq _ _ hz0
  have hthin : interior (Cech.supp F ((F.obj.map Fm.op).hom y)) = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨q, hq, hqη⟩ : ∃ q ∈ interior (Cech.supp F ((F.obj.map Fm.op).hom y)),
        (LT.specEt A B).hom q = GenBr.genPt A := by
      have hO := EssSurj.genPt_mem A _ ((LT.specEt A B).hom.isOpenMap _ isOpen_interior) ⟨_, p, hp, rfl⟩
      obtain ⟨q, hq, hqη⟩ := hO
      exact ⟨q, hq, hqη⟩
    obtain ⟨y', b, hb, hne'⟩ := interior_subset hq
    have hy' : y' = GenBr.genPt A := by
      rw [← Cech.fib_over y' b, hb, hqη]
    subst hy'
    exact hne' (hall b)
  have hz := hF _ _ hthin
  have hfin := Cech.germ_map F Fm t a' y
  rw [hz, ha'] at hfin
  exact hfin.symm.trans (map_zero _)

/-- **SP-INJ**: for `H` on `A¹` over `k = k̄` with `H^0_c(A¹, H) = 0`, the specialization map
`sp : H_x̄ ⟶ H_η̄` is injective at every closed point `x`. -/
theorem spEta_injective_A1 {Λ : Type} [CommRing Λ] (x : A1 k) (hx : IsClosed ({x} : Set (A1 k)))
    (H : EtSh Λ (A1 k)) (h : HcZero (A1.cpt k) H) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) x hx)).app H).hom :=
  spEta_injective_of_noThinSec k (Polynomial k) x hx H (noThinSec_of_hc (chartA1 k) (A1.cpt k) H h)

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtSpecial_Sp =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves

`k` algebraically closed, `A` a finitely generated `k`-domain, `t` a closed point of `X = Spec A`, `η` its generic
point and `spEta k A t ht : η̄ ⟶ t̄` the specialization morphism of points (S4-EtCompact SpGerm).

* `spMap k A t ht F : F_t̄ ⟶ F_η̄` (the stalk map of `spEta`), `spMap_germ`, **`spMap_natural`** (natural in `F`).
* **`spMap_bijective`**: bijective once `F` is locally constant at `t` (`LisseAt`, e.g. `IsLisse.lisseAt`).
* **`spIso k A t ht F hF : F_t̄ ≃ₗ[Λ] F_η̄`** (named, `LinearEquiv.ofBijective` of `spMap`), `spIso_apply`,
  **`spIso_natural`**, `spIsoM` (the `ModuleCat` iso), `cospIso` (`F_t̄ ≃ F_t̄'` for two closed points).
* `galRep_II` (the decomposition group `II A t` acts trivially on `F_η̄`), **`fibRep_spIso`** / `fibRep_II`
  (`π₁`-equivariance: `fibRep (genToPi1 σ)` fixes `F_η̄` for `σ ∈ II A t`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- **The specialization map** `F_t̄ ⟶ F_η̄` at a closed point `t`: the stalk map of `spEta`. -/
def spMap (F : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ F t ⟶ stalk Λ F (GenBr.genPt A) :=
  (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F

section Pi1

end Pi1

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_C2_SpI =====
section

/-!
# S4-EtArith-C2 I2a: specialization into the inertia invariants

For `A` a finite type domain over `k = k̄`, a closed point `t` of `Spec A` and any sheaf `F` on `Spec A`:
* **`spMap_mem_invH`**: the specialization map `sp : F_t̄ ⟶ F_η̄` lands in `(F_η̄)^{II(t)}`, the invariants of the
  inertia group `II A t ≤ Gal(η̄/η)` at `t` (`EtCompact.SpInv.galRep_spEta`);
* **`spInv`**: `sp` as a `Λ`-linear map `F_t̄ →ₗ (F_η̄)^{II(t)}`, natural in `F` (`spInv_natural`);
* **`spInv_injective_A1`** (I2, `A¹` form): for `H` on `A¹` with `H^0_c(A¹, H) = 0` (`HcZero`), `spInv` is
  injective at every closed point (`EtFinite.spEta_injective_A1`, row SP-INJ).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtSpecial

section Gen

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- **`sp` lands in the inertia invariants**: `sp(y) ∈ (F_η̄)^{II(t)}`. -/
theorem spMap_mem_invH (F : EtSh Λ (Spec (CommRingCat.of A))) (y : stalk Λ F t) :
    (spMap k A t ht F).hom y ∈ invH (galRep Λ F (GenBr.genPt A)) (II A t) :=
  (mem_invH _ _ _).2 fun σ hσ => galRep_spEta k A t ht Λ F σ hσ y

end Gen

section A1

end A1

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_SpIP =====
section

/-!
# S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`

* `dirIso j' i Λ H G e η : H_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and
  `e : i^* G ≅ j'^* H` (`resTrIso`, `e`, `resTrIso`), Galois equivariant (`dirIso_galRep`);
  `genDir`: the generic stalks `H_η̄ ≅ G_η̄` over spectra of domains, equivariant for `genGal` (`genDir_galRep`);
* on `P¹`: for `j : U = Spec A ⟶ P¹` an open immersion, `s` a closed point with chart `p1Chart k s : A¹ ⟶ P¹` and
  point `x = p1Pt k s`, a sheaf `H` on the chart `A¹` and `G` lisse on `U` with `e : G|_V ≅ H|_V` on the overlap
  `V = A¹ ×_{P¹} U`:
  **`spP1 : H_x̄ →ₗ (G_η̄)^{I_s}`** (`I_s = inertP1 K j s ≤ π₁(U)`, EtCompact's inertia group at `s`, `G_η̄` the fibre
  representation `EssSurj.fibRep`), the specialization map followed by `genDir`, and
  **`spP1_injective`** (I2): it is injective when `H^0_c(A¹, H) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

section Dir

variable {X Y U' : Scheme.{0}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type) [CommRing Λ] (H : EtSh Λ X) (G : EtSh Λ Y) (e : (res i Λ).obj G ≅ (res j' Λ).obj H) (η : U')

/-- **`H_{j' η} ≅ G_{i η}`** through `(j'^* H)_η ≅ (i^* G)_η`. -/
def dirIso : stalk Λ H (j' η) ≅ stalk Λ G (i η) :=
  (resTrIso j' η Λ H).symm ≪≫ ((geomPtAt η).stalkF Λ).mapIso e.symm ≪≫ resTrIso i η Λ G

theorem dirIso_hom : (dirIso j' i Λ H G e η).hom =
    (resTrIso j' η Λ H).inv ≫ ((geomPtAt η).stalkF Λ).map e.inv ≫ (resTrIso i η Λ G).hom := rfl

/-- **Galois equivariance of `dirIso`** for `σ`, `σ'` with the same transport to `Gal η`. -/
theorem dirIso_stalkAut (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ') :
    ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app H ≫
        (dirIso j' i Λ H G e η).hom =
      (dirIso j' i Λ H G e η).hom ≫
        ((geomPtAt (i η)).stalkAut Λ (galSpec (i η) σ') (galSpec_comp (i η) σ')).app G := by
  have e1 := stalkAut_resTr j' η Λ H σ
  have e2 := stalkAut_resTr i η Λ G σ'
  rw [h] at e1
  have e1' : ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app H ≫
      (resTrIso j' η Λ H).inv =
      (resTrIso j' η Λ H).inv ≫
        ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).app ((res j' Λ).obj H) := by
    erw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  have hN := ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).naturality e.inv
  rw [dirIso_hom, reassoc_of% e1']
  erw [← reassoc_of% hN, e2]
  rfl

theorem dirIso_galRep (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ')
    (m : stalk Λ H (j' η)) :
    (dirIso j' i Λ H G e η).hom.hom (galRep Λ H (j' η) σ m) =
      galRep Λ G (i η) σ' ((dirIso j' i Λ H G e η).hom.hom m) :=
  congrArg (fun f => ModuleCat.Hom.hom f m) (dirIso_stalkAut j' i Λ H G e η σ σ' h)

end Dir

section GenD

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]
  (H : EtSh Λ (Spec (CommRingCat.of A0))) (G : EtSh Λ (Spec (CommRingCat.of A)))
  (e : (res i Λ).obj G ≅ (res j' Λ).obj H)

/-- `dirIso` moved to arbitrary points `x0 = j' η`, `x1 = i η`. -/
def trDir (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) : stalk Λ H x0 ≅ stalk Λ G x1 := by
  subst h0 h1
  exact dirIso j' i Λ H G e η

theorem trDir_galRep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (m : stalk Λ H x0) :
    (trDir A0 A j' i Λ H G e η h0 h1).hom.hom (galRep Λ H x0 σ m) =
      galRep Λ G x1 (trGal A0 A j' i η h0 h1 σ) ((trDir A0 A j' i Λ H G e η h0 h1).hom.hom m) := by
  subst h0 h1
  exact dirIso_galRep j' i Λ H G e η σ _ (galTr_chainGal j' i η σ).symm m

/-- **The generic stalks `H_η̄ ≅ G_η̄`** through a common open `U'`. -/
def genDir [Nonempty U'] : stalk Λ H (GenBr.genPt A0) ≅ stalk Λ G (GenBr.genPt A) :=
  trDir A0 A j' i Λ H G e (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

/-- **Galois equivariance of `genDir`** (with `genGal`). -/
theorem genDir_galRep [Nonempty U'] (σ : Gal (GenBr.genPt A0)) (m : stalk Λ H (GenBr.genPt A0)) :
    (genDir A0 A j' i Λ H G e).hom.hom (galRep Λ H (GenBr.genPt A0) σ m) =
      galRep Λ G (GenBr.genPt A) (genGal A0 A j' i σ) ((genDir A0 A j' i Λ H G e).hom.hom m) :=
  trDir_galRep A0 A j' i Λ H G e _ _ _ σ m

end GenD

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`H_η̄ ≅ G_η̄`** for `H` on the chart `A¹` at `s` and `G` on `U`, glued on the overlap by `e`. -/
def genP1 : stalk Λ H (GenBr.genPt (Polynomial k)) ≅ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genDir (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ H G e

theorem genP1_galRep (σ : Gal (GenBr.genPt (Polynomial k))) (m : stalk Λ H (GenBr.genPt (Polynomial k))) :
    (genP1 j s H G e).hom.hom (galRep Λ H (GenBr.genPt (Polynomial k)) σ m) =
      galRep Λ G (GenBr.genPt A) (thetaP1 j s σ) ((genP1 j s H G e).hom.hom m) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genDir_galRep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ H G e σ m

/-- **`sp` followed by `genP1` lands in `(G_η̄)^{I_s}`.** -/
theorem spP1_mem (y : stalk Λ H (p1Pt k s)) :
    (genP1 j s H G e).hom.hom ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y) ∈
      invH (EssSurj.fibRep A K G hG) (inertP1 K j s) := by
  rw [← map_II_eq_inertP1 K j s hs, ← invH_genToPi1 K G hG]
  intro σ' hσ'
  obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hσ'
  have h1 := genP1_galRep j s H G e σ ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y)
  rw [(spMap_mem_invH k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H y) σ hσ] at h1
  exact h1.symm

/-- **I2 at a puncture**: `H_x̄ →ₗ (G_η̄)^{I_s}`, `x = p1Pt k s`. -/
def spP1 : stalk Λ H (p1Pt k s) →ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  LinearMap.codRestrict _
    ((genP1 j s H G e).hom.hom ∘ₗ (spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom)
    (spP1_mem K j s hs H G hG e)

theorem spP1_val (y : stalk Λ H (p1Pt k s)) :
    (spP1 K j s hs H G hG e y : stalk Λ G (GenBr.genPt A)) =
      (genP1 j s H G e).hom.hom ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y) := rfl

/-- **I2 (injectivity)**: `H_x̄ ↪ (G_η̄)^{I_s}` when `H^0_c(A¹, H) = 0`. -/
theorem spP1_injective (h : EtFinite.HcZero (A1.cpt k) H) : Function.Injective (spP1 K j s hs H G hG e) := by
  intro a b hab
  have h2 : (genP1 j s H G e).toLinearEquiv
        ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom a) =
      (genP1 j s H G e).toLinearEquiv ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom b) :=
    congrArg Subtype.val hab
  exact EtFinite.spEta_injective_A1 k (p1Pt k s) (isClosed_p1Pt k s hs) H h
    ((genP1 j s H G e).toLinearEquiv.injective h2)

end P1

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_Degeneration_K7c =====
section

/-!
# S4-Degeneration, K7 part 4: `H_0 ↪ (H|_U)^{I(0)}`

For `U = Spec A` with an open immersion `j : U ⟶ P¹`, a closed `s ∈ P¹`, and `ι : U ⟶ A¹ = ` the chart at `s`
(`pullback.fst = pullback.snd ≫ ι` on the overlap, **`fst_eq_snd_jA`** for `U = Spec K[T]_G`, `s = c ∈ A¹`):
* **`eDeg`**: the gluing `res_U (ι^* H) ≅ res_{A¹} H` on the overlap (the `e` of S4-EtArith-C2 `spP1`);
* **`k7_spP1_injective`** (**K7 (c)**): S4-EtArith-C2's `spP1 : H_s̄ ⟶ (H_η̄)^{I(s)}` is injective for the
  degeneration sheaf `H = Hdeg` and `G = ι^* H` lisse (K7 (a) `hcZero_Hdeg`, K7 (b) `HdegU_isLisse`).
Frobenius: `EtArithC2.spP1_arithPt` with `φH := (HdegW Fq K τ hτ Λ ψ FW N).φ` (`HdegW_G` is `rfl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf
  RamanujanPetersson.EtCompact.PushBC

section Chart

end Chart

section Glue

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (ι : Spec (CommRingCat.of A) ⟶ A1 k)
  [IsOpenImmersion ι] (hfs : pullback.fst (p1Chart k s) j = pullback.snd (p1Chart k s) j ≫ ι) (Λ : Type)
  [CommRing Λ]

/-- **The gluing** `res_U (ι^* H) ≅ res_{A¹} H` on the overlap of the chart at `s` with `U`. -/
def eDeg (H : EtSh Λ (A1 k)) :
    (res (pullback.snd (p1Chart k s) j) Λ).obj ((pull ι Λ).obj H) ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H :=
  ((pullIsoRes (pullback.snd (p1Chart k s) j) Λ).app _).symm ≪≫
    ((pullCompIso Λ (pullback.snd (p1Chart k s) j) ι).app H).symm ≪≫ (pullCongr Λ hfs.symm).app H ≪≫
    (pullIsoRes (pullback.fst (p1Chart k s) j) Λ).app H

end Glue

section Inj

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ' : ((l ^ m : ℕ) : Λ) = 0) {A : Type} [CommRing A] [IsDomain A] (FK : Type) [Field FK] [Algebra A FK]
  [IsFractionRing A FK] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 K) [IsOpenImmersion j]
  (s : P1 K) (hs : IsClosed ({s} : Set (P1 K))) (ι : Spec (CommRingCat.of A) ⟶ A1 K) [IsOpenImmersion ι]
  (hfs : pullback.fst (p1Chart K s) j = pullback.snd (p1Chart K s) j ≫ ι)
  (hX : IsUnit (ι.appTop.hom (γA K[X] X)))

include p hl hΛ' in
/-- **K7 (c)**: `H_s̄ ↪ (H_η̄)^{I(s)}` for the degeneration sheaf (`H⁰_c(A¹, H) = 0`, `H|_U` lisse). -/
theorem k7_spP1_injective (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N r : ℕ) (hK : K7C Fq K Λ ψ F N r) :
    Function.Injective (EtArithC2.spP1 FK j s hs (Hdeg Fq K Λ ψ F N) ((pull ι Λ).obj (Hdeg Fq K Λ ψ F N))
      (HdegU_isLisse Fq K Λ ψ p l hl m hΛ' ι hX j F hFl hF N r hK) (eDeg j s ι hfs Λ (Hdeg Fq K Λ ψ F N))) :=
  EtArithC2.spP1_injective FK j s hs _ _ _ _
    (hcZero_Hdeg Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') F hFl hF N)

end Inj

end RamanujanPetersson.Degeneration

end

end


