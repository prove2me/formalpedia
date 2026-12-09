-- Prove2me | Definitions.hex_20.hex_78.Def_RPLib_FX_EtFinite_003
-- name    : RPLib_FX_EtFinite_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T03:58:17.042125+00:00
-- url     : https://prove2.me/theorems/20782786-8ab2-5dc3-875a-29c9f4fe828c
-- title:
--   Lisse criteria for étale sheaves on affine space and curves, library file 003
-- statement:
--   File 003 of the library for lisse criteria of étale sheaves on affine space and curves: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
--   * `S4.Def_RP_EtFinite_LAsm`: S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)
--   * `S4.Def_RP_EtFinite_LocIrr`: S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))
--   * `S4.Def_RP_EtFinite_LocIrrA1`: S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))
--   * `S4.Def_RP_EtFinite_PtDesc`: S4-EtFinite, part PtDesc: thin sections descend to point sections (R27 item (2), descent)
--   * `S4.Def_RP_EtFinite_PtHc0`: S4-EtFinite, part PtHc0: the predicate `HcZero` and point sections in the boundary sequence
--
--   **Formalization note.** One file of a library formalizing lisse criteria for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): stalks at geometric points (`geomPtAt`, `stalkF`), the vanishing of $H^0_c$ for a compactification (`HcZero c G`, $H^0_c = \operatorname{Ext}^0(\Lambda_P, i_* j_! G)$), sheaves without nonzero sections of nowhere dense support (`NoThinSec`), purity and étale-local irreducibility of smooth schemes over a field, and the criterion `isLisse_of_lines`: on $\mathbb{A}^n_K$ ($K$ algebraically closed, $\Lambda$ finite) a sheaf with $H^0_c(\mathbb{A}^1_K, \varphi^* G) = 0$ on every parametrised line $\varphi(t) = z + t d$ ($d \neq 0$) whose closed stalks are free and finite of one cardinality is lisse (`IsLisse`). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé IX (locally constant and constructible étale sheaves), Lecture Notes in Math. 305, Springer (1973); SGA 1, Exposé X, Théorème 3.1 (purity of the branch locus); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_78.hex_8f.Def_RPLib_FX_EtFinite_002

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 003

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
* `S4.Def_RP_EtFinite_LAsm`: S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)
* `S4.Def_RP_EtFinite_LocIrr`: S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))
* `S4.Def_RP_EtFinite_LocIrrA1`: S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))
* `S4.Def_RP_EtFinite_PtDesc`: S4-EtFinite, part PtDesc: thin sections descend to point sections (R27 item (2), descent)
* `S4.Def_RP_EtFinite_PtHc0`: S4-EtFinite, part PtHc0: the predicate `HcZero` and point sections in the boundary sequence
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The boundary sheaf `Q = coker (j_! G ⟶ j_* G)`. -/
abbrev bdQ (G : EtSh Λ U) : EtSh Λ X := cokernel (cnt j G)

/-- The boundary short complex `j_! j^* j_* G ⟶ j_* G ⟶ Q`. -/
abbrev bdSC (G : EtSh Λ U) : ShortComplex (EtSh Λ X) := Cech.cokSC (cnt j G)

/-- **`0 → j_! j^* j_* G → j_* G → Q → 0` is short exact.** -/
theorem bd_shortExact (G : EtSh Λ U) : (bdSC j G).ShortExact :=
  have := mono_lshAdj_counit j Λ ((push j Λ).obj G)
  Cech.cokSC_shortExact _

/-- The comparison `H^n(X, j_! G) → H^n(X, j_* G)`. -/
def cmp (G : EtSh Λ U) (n : ℕ) : H Λ ((lsh j Λ).obj G) n →+ H Λ ((push j Λ).obj G) n :=
  (Hmap Λ (bdSC j G).f n).comp (Hiso Λ (lshIso j G) n).toAddMonoidHom

theorem cmp_apply (G : EtSh Λ U) (n : ℕ) (x : H Λ ((lsh j Λ).obj G) n) :
    cmp j G n x = Hmap Λ (bdSC j G).f n (Hiso Λ (lshIso j G) n x) :=
  rfl

/-- The map `H^n(X, j_* G) → H^n(X, Q)`. -/
abbrev toQ (G : EtSh Λ U) (n : ℕ) : H Λ ((push j Λ).obj G) n →+ H Λ (bdQ j G) n := Hmap Λ (bdSC j G).g n

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_JacDivisors_A =====
section

/-!
# S4-JacDivisors A (O1): first facts on regular local rings
For `x ∈ m \ m²` in a regular local ring `R`, `R ⧸ (x)` is regular local with one generator fewer;
regular local rings are domains; such `x` generate prime ideals.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open IsLocalRing Ideal

universe u

section Cotangent

end Cotangent

variable {R : Type u} [CommRing R]

/-- Regular local rings are domains (induction on the number of generators of `m`). -/
theorem isDomain_of_spanFinrank_eq : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    (maximalIdeal R).spanFinrank = n → IsDomain R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ h
    have hb : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp h
    let := ((isField_iff_maximalIdeal_eq).mpr hb).toField
    infer_instance
  | succ n ih =>
    intro R _ _ h
    have hm : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
      intro hle
      have hb : maximalIdeal R = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
        (maximalIdeal R).fg_of_isNoetherianRing (by rwa [pow_two] at hle)
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
      rw [hb, Submodule.spanFinrank_bot] at h
      omega
    have hmin : maximalIdeal R ∉ minimalPrimes R := by
      intro hmin
      have h0 := (Ideal.height_eq_zero_iff (I := maximalIdeal R)).mpr hmin
      have h5 : ringKrullDim R = (maximalIdeal R).spanFinrank :=
        (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h0, h] at h5
      norm_cast at h5
    obtain ⟨x, hx, hx2, hxmin⟩ := exists_mem_maximalIdeal_avoid hm hmin
    haveI : IsLocalRing (R ⧸ span {x}) := isLocalRing_quotient_span hx
    obtain ⟨hreg, hcard⟩ := isRegularLocalRing_quotient hx hx2
    haveI := hreg
    have hdom : IsDomain (R ⧸ span {x}) := ih _ (by omega)
    haveI hprime : (span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ span {x})
    have hxP : x ∉ P := hxmin P hP
    have hPsm : P ≤ maximalIdeal R • P := by
      intro p hp
      obtain ⟨r, rfl⟩ := mem_span_singleton'.mp (hPle hp)
      have hr : r ∈ P := (hP.1.1.mem_or_mem hp).resolve_right hxP
      rw [mul_comm]
      exact Submodule.smul_mem_smul hx hr
    have hP0 : P = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      P.fg_of_isNoetherianRing hPsm (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    haveI : (⊥ : Ideal R).IsPrime := hP0 ▸ hP.1.1
    exact IsDomain.of_bot_isPrime R

instance isDomain_of_isRegularLocalRing [IsRegularLocalRing R] : IsDomain R :=
  isDomain_of_spanFinrank_eq _ R rfl

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_EtFinite_LAsm =====
section

/-!
# S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)

`EPure G`: the support `Cech.supp G w` of every section `w` of `G` over every etale `V → Y` is open.
Over an algebraically closed field `K`, `Y` locally of finite type over `K` and `Λ` finite:
* `constOfSec`, `secOf_constOfSec`: the map `M_X ⟶ F` defined by a linear map `M → F(X)`;
* **`exists_iso_of_pure`**: if `G` is pure, its stalk at a point `y0` is free of finite rank, and every
  closed stalk is finite with at most as many elements, then on an etale neighbourhood `U` of `y0` the pullback of
  `G` is isomorphic to the constant sheaf with value the stalk at `y0`;
* **`isLisse_of_pure`**: pure with free finite closed stalks of one cardinality `N` ⇒ `IsLisse`;
* **`exists_isLisseOn_of_pure`**: pure with free finite closed stalks of bounded cardinality ⇒ lisse along a
  nonempty open subset.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

section Lift

end Lift

variable {K : Type u} [Field K] [IsAlgClosed K] (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]
  [Finite Λ]

include gY in
/-- **Lisse criterion (T1)**: pure with free finite closed stalks of one cardinality `N` is lisse. -/
theorem isLisse_of_pure (G : EtSh Λ Y) (hG : EPure G) (N : ℕ)
    (hfree : ∀ y : Y, IsClosed ({y} : Set Y) →
      Module.Free Λ (((geomPtAt y).stalkF Λ).obj G) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : Y, IsClosed ({y} : Set Y) → Nat.card (((geomPtAt y).stalkF Λ).obj G) = N) :
    IsLisse Λ G := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace gY
  intro x
  obtain ⟨y0, hy0, hy0c⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  have hy0c' : IsClosed ({y0} : Set Y) := hy0c
  obtain ⟨hfr, hff⟩ := hfree y0 hy0c'
  obtain ⟨U, u0, hu0, φ, hφ⟩ := exists_iso_of_pure gY G hG y0
    (fun y hy => by
      have := (hfree y hy).2
      exact Module.finite_of_finite Λ)
    (fun y hy => by rw [hc y hy, hc y0 hy0c'])
  have hop : IsOpen (Set.range U.hom) := U.hom.isOpenMap.isOpen_range
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy0 _ hop ⟨u0, hu0⟩
  rw [Set.mem_singleton_iff.1 hz2] at hz1
  obtain ⟨v, hv⟩ := hz1
  exact ⟨U, v, hv, _, hff, ⟨(asIso φ).symm⟩⟩

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LocIrr =====
section

/-!
# S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))

* `exists_preirreducible_nbhd_of_noetherian`: in a noetherian quasi-sober space, a point whose
  generalizations form an irreducible set has a preirreducible open neighbourhood;
* `exists_preirreducible_nbhd`: a point of a locally noetherian scheme with a domain as local ring has a
  preirreducible open neighbourhood;
* **`etLocIrr_of_smooth`**: `EtLocIrr Y` for every `Y` smooth over a field (so for `A^n_K` and its opens).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

/-- **R27 (1) ETLOCIRR**: a scheme smooth over a field is etale-locally irreducible. -/
theorem etLocIrr_of_smooth {K : Type u} [Field K] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of K))
    [Smooth f] : EtLocIrr Y := by
  intro V v
  have : LocallyOfFiniteType (V.hom ≫ f) := inferInstance
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (V.hom ≫ f)
  have : IsRegularLocalRing (V.left.presheaf.stalk v) :=
    JacDivisors.isRegularLocalRing_stalk_of_smooth (V.hom ≫ f) v
  exact exists_preirreducible_nbhd V.left v

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LocIrrA1 =====
section

/-!
# S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))

* `etLocIrr_of_etale`: `EtLocIrr` passes along etale maps (so to opens);
* `smooth_A1_toSpecK`, `chartA1'_toSpecK`, `smooth_P1_toSpecK`;
* **`etLocIrr_A1`, `etLocIrr_P1`, `etLocIrr_mvPolynomial`** (`A^n_K = Spec K[X_1..X_n]`, e.g. `A^2_K`),
  `etLocIrr_of_isOpenImmersion_P1`, `etLocIrr_of_isOpenImmersion_A1` (opens of `A^1_K`, `P^1_K`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtFinite

open RamanujanPetersson.EtCompact

universe u

variable {K : Type u} [Field K]

variable (K) in
/-- **R27 (1)**: `P^1_K` is etale-locally irreducible. -/
theorem etLocIrr_P1 : EtLocIrr (P1 K) := etLocIrr_of_smooth (P1.toSpecK K)

variable (K) in
/-- **R27 (1)**: `A^n_K = Spec K[X_1, ..., X_n]` (e.g. `A^2_K`) is etale-locally irreducible. -/
theorem etLocIrr_mvPolynomial (n : ℕ) : EtLocIrr (Spec (CommRingCat.of (MvPolynomial (Fin n) K))) :=
  have := smooth_mvPolynomial_toSpecK (K := K) n
  etLocIrr_of_smooth (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))))

/-- **R27 (1)**: opens of `P^1_K` (e.g. `U ⊆ A^1_K`, `G_m`) are etale-locally irreducible. -/
theorem etLocIrr_of_isOpenImmersion_P1 {U : Scheme.{u}} (j : U ⟶ P1 K) [IsOpenImmersion j] :
    EtLocIrr U :=
  etLocIrr_of_etale j (etLocIrr_P1 K)

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PtDesc =====
section

/-!
# S4-EtFinite, part PtDesc: thin sections descend to point sections (R27 item (2), descent)

* `NoPtSec G`: a global section of `G` supported at one closed point is zero;
* `germ_map`: germs of restrictions;
* **`noThinSec_of_noPtSec`**: on a locally noetherian, etale-locally irreducible base whose non-closed points
  have no proper generalization and whose closed points have trivial `Gal`, `NoPtSec G` gives
  `NoThinSec G` (a thin section is isolated at one point of its support, then glued with `0` on the
  complement of the image point, `glue2`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Descent of thin sections**: `NoPtSec G` gives `NoThinSec G`. -/
theorem noThinSec_of_noPtSec [IsLocallyNoetherian Y] (hY : EtLocIrr Y)
    (hgen : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → ∀ y' : Y, y' ⤳ y → y' = y)
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) (G : EtSh Λ Y) (h : NoPtSec G) :
    NoThinSec G := by
  intro V w hthin
  by_contra hw
  obtain ⟨v, hv⟩ : (Cech.supp G w).Nonempty := by
    by_contra he
    refine hw (Cech.eq_zero_of_germs G w fun y a => ?_)
    exact Cech.germ_eq_zero_of_not_mem_supp G w y a fun hm => he ⟨_, hm⟩
  have hcl : ∀ v' ∈ Cech.supp G w, IsClosed ({V.hom v'} : Set Y) := fun v' hv' =>
    isClosed_hom_of_mem_supp hY hgen G w hthin hv'
  have hx : IsClosed ({V.hom v} : Set Y) := hcl v hv
  obtain ⟨O, hvO, hOs, hOf⟩ := exists_nbhd_isolating G w (v := v) hcl
  let ι : Cech.opn V O ⟶ V := Cech.opnι V O
  obtain ⟨w0, hw0⟩ : ∃ w0 : G.obj.obj (op (Cech.opn V O)), w0 = (G.obj.map ι.op).hom w := ⟨_, rfl⟩
  have hcomp : ∀ p, V.hom (ι.left p) = (Cech.opn V O).hom p := fun p => by
    rw [← Scheme.Hom.comp_apply, MorphismProperty.Over.w ι]
  -- nonzero germs of `w0` sit over `V.hom v`, at a unique fibre point
  have key : ∀ (y : Y) (c : (geomPtAt y).point.fiber.obj (Cech.opn V O)),
      ((geomPtAt y).point.toPresheafFiber _ c G.obj).hom w0 ≠ 0 →
      y = V.hom v ∧ ∀ c' : (geomPtAt y).point.fiber.obj (Cech.opn V O), c' = c := by
    intro y c hc
    have hm : Cech.fpt y c ∈ Cech.supp G w0 := ⟨y, c, rfl, hc⟩
    rw [hw0] at hm
    have h1 : ι.left (Cech.fpt y c) = v := hOs _ (Cech.opnι_mem V O _) (mem_supp_of_map G ι w _ hm)
    have hy : y = V.hom v := by
      rw [← Cech.fib_over y c, ← hcomp, h1]
    refine ⟨hy, fun c' => ?_⟩
    subst hy
    refine @Cech.fiber_eq_of_pt _ (V.hom v) (hG _ hx) _ c' c (Cech.opnι_injective V O ?_)
    rw [h1]
    refine hOf _ (Cech.opnι_mem V O _) ?_
    rw [hcomp]
    exact Cech.fib_over _ c'
  let O' : Y.Opens := ⟨({V.hom v}ᶜ : Set Y), hx.isOpen_compl⟩
  let jT : Cech.opn (etId Y) O' ⟶ etId Y := Cech.opnι (etId Y) O'
  let g : Cech.opn V O ⟶ etId Y := MorphismProperty.Over.homMk (Cech.opn V O).hom (Category.comp_id _)
  let v0 : (Cech.opn V O).left := ⟨v, hvO⟩
  have hv0 : ι.left v0 = v := rfl
  obtain ⟨s, hs1, hs2⟩ := Cech.glue2 G g jT (fun p => by
      by_cases hp : p = V.hom v
      · exact Or.inl ⟨v0, by rw [hp]; exact (hcomp v0).symm⟩
      · exact Or.inr ⟨⟨p, hp⟩, rfl⟩) w0 0
    (fun Z u u' _ => by
      refine Cech.eq_of_germs G _ _ fun y a => ?_
      rw [germ_map, germ_map]
      by_cases hu : ((geomPtAt y).point.toPresheafFiber _ ((geomPtAt y).point.fiber.map u a) G.obj).hom w0 = 0
      · by_cases hu' : ((geomPtAt y).point.toPresheafFiber _ ((geomPtAt y).point.fiber.map u' a) G.obj).hom
            w0 = 0
        · rw [hu, hu']
        · rw [(key y _ hu').2 ((geomPtAt y).point.fiber.map u a)]
      · rw [(key y _ hu).2 ((geomPtAt y).point.fiber.map u' a)])
    (fun Z u v' _ => by
      rw [map_zero]
      refine Cech.eq_zero_of_germs G _ fun y a => ?_
      rw [germ_map]
      by_contra hne
      have hy := (key y _ hne).1
      have h2 := Cech.opnι_mem (etId Y) O' (Cech.fpt y ((geomPtAt y).point.fiber.map v' a))
      have h3 := Cech.fib_over y ((geomPtAt y).point.fiber.map v' a)
      rw [← MorphismProperty.Over.w jT, Scheme.Hom.comp_apply] at h3
      exact h2 (h3.trans hy))
    (fun Z u u' _ => by rw [map_zero, map_zero])
  have hsupp : Cech.supp G s ⊆ ({V.hom v} : Set Y) := by
    rintro p ⟨y, a, rfl, hne⟩
    by_contra hpx
    obtain ⟨b, hb, -⟩ := Cech.exists_lift_fib jT y a ⟨Cech.fpt y a, hpx⟩ rfl
    apply hne
    rw [← hb, ← germ_map, hs2, map_zero]
  have hs0 := h (V.hom v) hx s hsupp
  obtain ⟨y, a, hya, hne⟩ := hv
  obtain ⟨b, hb, -⟩ := Cech.exists_lift_fib ι y a v0 (hv0.trans hya.symm)
  apply hne
  rw [← hb, ← germ_map, ← hw0, ← hs1, hs0, map_zero, map_zero]

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PtHc0 =====
section

/-!
# S4-EtFinite, part PtHc0: the predicate `HcZero` and point sections in the boundary sequence

* **`HcZero c G`**: `H^0_c(X, G) = 0` for the compactification `c`, as `Subsingleton` (the form of
  `EtPD2A.P1.subsingleton_hc_zero_lisse`; a `∀ z, z = 0` form costs the kernel ~15 s per use);
* `app_ofSec_eq_zero`: `ofSec s` vanishes over every etale `W` whose image avoids the support of `s`;
* `comp_bdQ_eq_zero`: a section supported at one point `x` with `j x` closed maps to `0` in the boundary
  sheaf `Q = coker (j_! G ⟶ j_* G)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech
open RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.Supp RamanujanPetersson.EtCompact.PtSec
open RamanujanPetersson.EtCompact.StkTr

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ]

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **A section supported at `x` maps to `0` in the boundary sheaf**, provided `j x` is closed. -/
theorem comp_bdQ_eq_zero (G : EtSh Λ U) (x : U) (hjx : IsClosed ({j x} : Set X))
    (s : G.obj.obj (op (etId U))) (hs : Cech.supp G s ⊆ ({x} : Set U)) :
    (resAdj j Λ).homEquiv _ _ ((resUnitIsoOf (Λ := Λ) j).hom ≫ ofSec s) ≫ (bdSC j G).g = 0 := by
  refine hom_ext_stalk Λ fun y => ?_
  by_cases hy : y ∈ Set.range j
  · obtain ⟨t, rfl⟩ := hy
    exact (isZero_cokernel_counit j ((push j Λ).obj G) t).eq_of_tgt _ _
  have hyx : y ≠ j x := fun e => hy ⟨x, e.symm⟩
  let O : X.Opens := ⟨({j x}ᶜ : Set X), hjx.isOpen_compl⟩
  let V0 : X.Etale := Cech.opn (etId X) O
  have hW : ∀ w : ((etPull j).obj V0).left, ((etPull j).obj V0).hom w ∉ Cech.supp G s := by
    intro w hw
    have h1 : pullback.snd V0.hom j w = x := Set.mem_singleton_iff.1 (hs hw)
    have h3 := Cech.opnι_mem (etId X) O (pullback.fst V0.hom j w)
    apply h3
    have h5 : V0.hom (pullback.fst V0.hom j w) = j (pullback.snd V0.hom j w) :=
      (Scheme.Hom.comp_apply (pullback.fst V0.hom j) V0.hom w).symm.trans
        ((congrArg (fun f : pullback V0.hom j ⟶ X => f w) pullback.condition).trans
          (Scheme.Hom.comp_apply (pullback.snd V0.hom j) j w))
    exact h5.trans (congrArg j h1)
  have hV : sc ((resAdj j Λ).homEquiv _ _ ((resUnitIsoOf (Λ := Λ) j).hom ≫ ofSec s)) V0 = 0 := by
    rw [Adjunction.homEquiv_unit, sc_comp]
    exact app_ofSec_eq_zero G s hW _
  refine stalk_unitSh_hom_ext Λ y ?_
  rw [Functor.map_zero]
  refine (stalk_eq_zero_of _ (V := V0) (w := (⟨y, hyx⟩ : O)) rfl ?_).trans rfl
  rw [sc_comp, hV, map_zero]

end RamanujanPetersson.EtFinite

end

end


