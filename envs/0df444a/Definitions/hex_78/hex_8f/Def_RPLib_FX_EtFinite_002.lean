-- Prove2me | Definitions.hex_78.hex_8f.Def_RPLib_FX_EtFinite_002
-- name    : RPLib_FX_EtFinite_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T03:54:57.652081+00:00
-- url     : https://prove2.me/theorems/788f95be-7516-5c9d-9e3d-8781fa5c1640
-- title:
--   Lisse criteria for étale sheaves on affine space and curves, library file 002
-- statement:
--   File 002 of the library for lisse criteria of étale sheaves on affine space and curves: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
--   * `S4.Def_RP_JacDivisors_R`: S4-JacDivisors R (O10, algebra part): étale over a regular ring is regular
--   * `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
--   * `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
--   * `S4.Def_RP_EtFinite_LC`: S4-EtFinite, part LC: a lisse criterion from closed points and purity (D1 step T1a)
--   * `S4.Def_RP_EtFinite_LCb`: S4-EtFinite, part LCb: the lisse criterion at arbitrary geometric points (D1 step T1a, second part)
--   * `S4.Def_RP_EtFinite_LLift`: S4-EtFinite, part LLift: finitely many stalk elements are germs over one etale neighbourhood (D1 step T1b (i))
--   * `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
--   * `S4.Def_RP_EtFinite_LAsm`: S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)
--   * `S4.Def_RP_EtFinite_PurN`: S4-EtFinite, part PurN: purity from the absence of thin sections (D1 step T2, formal part)
--   * `S4.Def_RP_EtFinite_LocIrr`: S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))
--   * `S4.Def_RP_EtFinite_LocIrrA1`: S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))
--   * `S4.Def_RP_EtFinite_PtGen`: S4-EtFinite, part PtGen: thin supports lie over closed points (R27 item (2), topological part)
--   * `S4.Def_RP_EtFinite_SlLine`: S4-EtFinite, part SlLine: parametrised lines in `A^n` (R27 (3) SLICE-SURF, algebra half)
--   * `S4.Def_RP_EtFinite_SlSupp`: S4-EtFinite, part SlSupp: supports of pulled-back sections (R27 (3) SLICE-SURF, sheaf half)
--   * `S4.Def_RP_EtFinite_SlHyp`: S4-EtFinite, part SlHyp: thin supports lie over hypersurfaces (R27 (3) SLICE-SURF)
--
--   **Formalization note.** One file of a library formalizing lisse criteria for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): stalks at geometric points (`geomPtAt`, `stalkF`), the vanishing of $H^0_c$ for a compactification (`HcZero c G`, $H^0_c = \operatorname{Ext}^0(\Lambda_P, i_* j_! G)$), sheaves without nonzero sections of nowhere dense support (`NoThinSec`), purity and étale-local irreducibility of smooth schemes over a field, and the criterion `isLisse_of_lines`: on $\mathbb{A}^n_K$ ($K$ algebraically closed, $\Lambda$ finite) a sheaf with $H^0_c(\mathbb{A}^1_K, \varphi^* G) = 0$ on every parametrised line $\varphi(t) = z + t d$ ($d \neq 0$) whose closed stalks are free and finite of one cardinality is lisse (`IsLisse`). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé IX (locally constant and constructible étale sheaves), Lecture Notes in Math. 305, Springer (1973); SGA 1, Exposé X, Théorème 3.1 (purity of the branch locus); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_be.hex_c4.Def_RPLib_FX_EtFinite_001

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 002

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
* `S4.Def_RP_JacDivisors_R`: S4-JacDivisors R (O10, algebra part): étale over a regular ring is regular
* `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
* `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `S4.Def_RP_EtFinite_LC`: S4-EtFinite, part LC: a lisse criterion from closed points and purity (D1 step T1a)
* `S4.Def_RP_EtFinite_LCb`: S4-EtFinite, part LCb: the lisse criterion at arbitrary geometric points (D1 step T1a, second part)
* `S4.Def_RP_EtFinite_LLift`: S4-EtFinite, part LLift: finitely many stalk elements are germs over one etale neighbourhood (D1 step T1b (i))
* `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
* `S4.Def_RP_EtFinite_LAsm`: S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)
* `S4.Def_RP_EtFinite_PurN`: S4-EtFinite, part PurN: purity from the absence of thin sections (D1 step T2, formal part)
* `S4.Def_RP_EtFinite_LocIrr`: S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))
* `S4.Def_RP_EtFinite_LocIrrA1`: S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))
* `S4.Def_RP_EtFinite_PtGen`: S4-EtFinite, part PtGen: thin supports lie over closed points (R27 item (2), topological part)
* `S4.Def_RP_EtFinite_SlLine`: S4-EtFinite, part SlLine: parametrised lines in `A^n` (R27 (3) SLICE-SURF, algebra half)
* `S4.Def_RP_EtFinite_SlSupp`: S4-EtFinite, part SlSupp: supports of pulled-back sections (R27 (3) SLICE-SURF, sheaf half)
* `S4.Def_RP_EtFinite_SlHyp`: S4-EtFinite, part SlHyp: thin supports lie over hypersurfaces (R27 (3) SLICE-SURF)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacComplete_AJGlue =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces

`B' = Rfin (SynF K F c0)`.
* `locallyOfFiniteType_sR`; the piece index `PIdx K F c0` and the open immersions `pj c0 i : Spec LocR → Spec B'`.
* `pj_kpt` (closed points), `pj_cov` (the pieces cover the closed points), `pj_over`.
The glued map `ajChart` is in part `AJGlue2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- the instance diamonds on the nested localizations need nested synthPending (diagnostics, session 20)
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw

universe u

section Glue

open Classical
open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K]

/-- `Spec R → Spec K` is locally of finite type for a finite type `K`-algebra `R`. -/
instance locallyOfFiniteType_sR (R : Type u) [CommRing R] [Algebra K R] [Algebra.FiniteType K R] :
    LocallyOfFiniteType (sR K R) := by
  show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end Glue

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacDivisors_R =====
section

/-!
# S4-JacDivisors R (O10, algebra part): étale over a regular ring is regular
* `isRegularLocalRing_of_etale_of_liesOver`, `isRegularLocalRing_of_etale`: if `A` is a regular
  ring and `B` is an étale `A`-algebra, then `B_Q` is a regular local ring for every prime `Q`.
* `isRegularRing_of_etale`: `B` is a regular ring.
Proof: `m_{B_Q} = p B_Q` (unramified), so `m_{B_Q}` needs at most `dim A_p = ht p` generators,
and `ht p ≤ ht Q` by going-down (flat).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open IsLocalRing

universe u v

theorem isRegularLocalRing_of_etale {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [IsRegularRing A] [Algebra.Etale A B] (Q : Ideal B) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) :=
  isRegularLocalRing_of_etale_of_liesOver (Q.under A) Q

theorem isRegularRing_of_etale {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [IsRegularRing A] [Algebra.Etale A B] : IsRegularRing B := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  rw [isRegularRing_iff]
  intro Q _
  exact isRegularLocalRing_of_etale (A := A) Q

end RamanujanPetersson.JacDivisors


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

/-- `x ∈ m \ m²` is part of a minimal generating set of `m`. -/
theorem exists_span_insert_eq_maximalIdeal [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ t : Set R, t.Finite ∧ t.ncard + 1 ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span (insert x t) = maximalIdeal R := by
  have hv : (maximalIdeal R).toCotangent ⟨x, hx⟩ ≠ 0 := by
    rwa [Ne, Ideal.toCotangent_eq_zero]
  obtain ⟨t, htf, htc, hts⟩ := exists_finite_span_insert (K := ResidueField R) hv
  choose ℓ hℓ using fun w : CotangentSpace R => (maximalIdeal R).toCotangent_surjective w
  refine ⟨(fun w => (ℓ w : R)) '' t, htf.image _, ?_, ?_⟩
  · calc _ ≤ t.ncard + 1 := by gcongr; exact Set.ncard_image_le htf
      _ ≤ _ := by rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]; exact htc
  · have key : Submodule.span R (insert (⟨x, hx⟩ : maximalIdeal R) (ℓ '' t)) = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff, Set.image_insert_eq, Set.image_image]
      simpa [hℓ] using hts
    have := congrArg (Submodule.map (maximalIdeal R).subtype) key
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_insert_eq,
      Set.image_image] at this
    exact this

theorem spanFinrank_maximalIdeal_quotient_add_one_le [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ span {x})] :
    (maximalIdeal (R ⧸ span {x})).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
  obtain ⟨t, htf, htc, hts⟩ := exists_span_insert_eq_maximalIdeal hx hx2
  have hmap : maximalIdeal (R ⧸ span {x}) = Ideal.span (Ideal.Quotient.mk (span {x}) '' t) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← hts,
      Ideal.map_span, Set.image_insert_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self x), Ideal.span_insert_zero]
  calc _ ≤ ((Ideal.Quotient.mk (span {x})) '' t).ncard + 1 := by
        rw [hmap]; gcongr; exact Submodule.spanFinrank_span_le_ncard_of_finite (htf.image _)
    _ ≤ t.ncard + 1 := by gcongr; exact Set.ncard_image_le htf
    _ ≤ _ := htc

/-- `R ⧸ (x)` is regular local for `x ∈ m \ m²`, and its maximal ideal needs one generator fewer. -/
theorem isRegularLocalRing_quotient [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ span {x})] :
    IsRegularLocalRing (R ⧸ span {x}) ∧
      (maximalIdeal (R ⧸ span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have h1 := spanFinrank_maximalIdeal_quotient_add_one_le hx hx2
  have h2 : ringKrullDim R ≤ ringKrullDim (R ⧸ span {x}) + 1 := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_encard (R := R) ({x} : Set R)
      (by simpa [IsLocalRing.ringJacobson_eq_maximalIdeal] using hx)
    simpa using this
  have h3 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ span {x})
  have h4 : ringKrullDim R = (maximalIdeal R).spanFinrank :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  obtain ⟨k, hk⟩ := exists_nat_ringKrullDim_eq (R := R ⧸ span {x})
  rw [hk] at h2 h3
  rw [h4] at h2
  have h2' : (maximalIdeal R).spanFinrank ≤ k + 1 := by exact_mod_cast h2
  have h3' : k ≤ (maximalIdeal (R ⧸ span {x})).spanFinrank := by exact_mod_cast h3
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, by omega⟩
  rw [hk]
  exact_mod_cast (by omega : (maximalIdeal (R ⧸ span {x})).spanFinrank ≤ k)

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_S =====
section

/-!
# S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `isRegularLocalRing_stalk_of_smooth`: the local rings of a smooth `k`-scheme are regular
  (standard smooth charts are étale over a polynomial ring, file R).
* `uniqueFactorizationMonoid_stalk_of_smooth`: they are factorial (file G, Auslander-Buchsbaum).
* `domain_eq_top_of_smooth`, `domain_eq_top_of_smooth_of_isProper` (Milne I.3.2): for `k`
  algebraically closed, `V` smooth over `k` with `V` and `V ×_k V` integral, every rational map
  from `V` to a separated group `G` over `k` (locally of finite type, valuative existence, e.g.
  proper) is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory

universe u

/-- The local rings of a smooth scheme over a field are regular local rings. -/
theorem isRegularLocalRing_stalk_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hxV, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, g, -, het⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hs
  have hUtop : U = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have hfx : f x ∈ U := e hxV
    rwa [Subsingleton.elim y (f x)]
  subst hUtop
  have : IsRegularRing Γ(Spec (.of k), ⊤) :=
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) Γ(Spec (.of k), ⊤)) Γ(X, V) := het
  have : IsRegularRing Γ(X, V) :=
    isRegularRing_of_etale (A := MvPolynomial (Fin n) Γ(Spec (.of k), ⊤))
  exact isRegularLocalRing_stalk_of_isAffineOpen hV ⟨x, hxV⟩

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_EtFinite_LC =====
section

/-!
# S4-EtFinite, part LC: a lisse criterion from closed points and purity (D1 step T1a)

For a sheaf `G` on a scheme `Y` and a global section `z`, `gsupp G z` is the set of points `y` at which the germ of `z`
at `geomPtAt y` is nonzero. Its complement is always open (`isOpen_compl_gsupp`). `G` is **pure** (`GPure G`) if
every `gsupp G z` is open as well.

* `stalk_constMap`: the stalk of `φ : M_Y ⟶ G` at `t` sends `m` to the germ of the section `secOf φ m`;
* `injective_stalk_iff`: that stalk map is injective at `geomPtAt y` iff `y ∈ gsupp G (secOf φ m)` for `m ≠ 0`;
* `exists_open_injective`: for pure `G` and finite `M`, injectivity at one point spreads to an open neighbourhood;
* **`isIso_of_pure`**: on a connected `Y` locally of finite type over a field, if `G` is pure, `M` is finite,
  the stalk of `φ` is injective at one point and every closed stalk of `G` is finite with at most `|M|` elements,
  then `φ` is an isomorphism.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Supp

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

variable {M : ModuleCat.{u} Λ} {G : EtSh Λ Y}

/-- Injectivity of the stalk of `φ` at `geomPtAt y` in terms of supports. -/
theorem injective_stalk_iff (φ : constSh Λ Y M ⟶ G) (y : Y) :
    Function.Injective (((geomPtAt y).stalkF Λ).map φ).hom ↔
      ∀ m : M, m ≠ 0 → y ∈ gsupp G (secOf φ m) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h m hm hz
    apply hm
    have h1 := h ((constStalkIso Λ (geomPtAt y) M).inv.hom m) (by rw [stalk_constMap]; exact hz)
    exact (iso_inv_eq_zero _ m).1 h1
  · intro h a ha
    set e := constStalkIso Λ (geomPtAt y) M
    have hae : e.inv.hom (e.hom.hom a) = a := by
      rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply]
    by_contra hne
    have hm : e.hom.hom a ≠ 0 := fun h0 => hne (by rw [← hae, h0, map_zero])
    apply h _ hm
    have h2 := stalk_constMap φ (geomPtAt y) (e.hom.hom a)
    rw [hae] at h2
    exact h2.symm.trans ha

end Supp

section Closed

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] {Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

include gY in
/-- A map of sheaves on a scheme locally of finite type over a field is an isomorphism once its stalks at closed
points are bijective. -/
theorem isIso_of_closed_bijective {F G : EtSh Λ Y} (φ : F ⟶ G)
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → Function.Bijective (((geomPtAt y).stalkF Λ).map φ).hom) :
    IsIso φ := by
  have := EtPBC.C1.mono_of_closed gY φ fun y hy => (ModuleCat.mono_iff_injective _).2 (h y hy).1
  have := EtPBC.C1.epi_of_closed gY φ fun y hy => (ModuleCat.epi_iff_surjective _).2 (h y hy).2
  exact isIso_of_mono_of_epi φ

end Closed

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LCb =====
section

/-!
# S4-EtFinite, part LCb: the lisse criterion at arbitrary geometric points (D1 step T1a, second part)

* `germ_eq_zero_of_ggerm`: a global section whose germ at `geomPtAt y` vanishes has zero germ at every geometric
  point centred at `y`;
* `injective_ggerm_of_injective`: injectivity of the stalk of `φ : M_Y ⟶ G` at any geometric point `t` gives
  injectivity at `geomPtAt t.center`;
* `GPure.of_iso`: purity is invariant under isomorphism;
* `isIso_of_closed_injective`: injective stalks at all closed points plus the cardinality bound give an isomorphism
  (no connectedness needed);
* **`isIso_of_pure_pt`**: `isIso_of_pure` with the injectivity hypothesis at an arbitrary geometric point.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Pt

end Pt

section Closed

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] {Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

include gY in
/-- Injective stalks at all closed points and the cardinality bound give an isomorphism. -/
theorem isIso_of_closed_injective {M : ModuleCat.{u} Λ} {G : EtSh Λ Y} (φ : constSh Λ Y M ⟶ G)
    (hinj : ∀ y : Y, IsClosed ({y} : Set Y) → Function.Injective (((geomPtAt y).stalkF Λ).map φ).hom)
    (hfin : ∀ y : Y, IsClosed ({y} : Set Y) → Finite (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : Y, IsClosed ({y} : Set Y) → Nat.card (((geomPtAt y).stalkF Λ).obj G) ≤ Nat.card M) :
    IsIso φ := by
  refine isIso_of_closed_bijective gY φ fun y hy => ?_
  have := hfin y hy
  exact bijective_stalk_of_card φ (geomPtAt y) (hinj y hy) (hc y hy)

end Closed

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LLift =====
section

/-!
# S4-EtFinite, part LLift: finitely many stalk elements are germs over one etale neighbourhood (D1 step T1b (i))

* `exists_nbhd_germs`: for a geometric point `s` of `Y` and a finite family `x` of elements of the stalk of `G` at `s`,
  there are one etale neighbourhood `j = (V, v)` of `s` and sections `w i ∈ G(V)` with germ `x i` at `v`
  (category of elements of the fibre functor is cofiltered);
* `exists_nbhd_basis`: the same for the vectors of a finite basis of the stalk.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- The vectors of a finite basis of a stalk are germs of sections over one etale neighbourhood. -/
theorem exists_nbhd_basis (G : EtSh Λ Y) (s : GeomPt Y) {ι : Type} [Finite ι]
    (b : Module.Basis ι Λ ((s.stalkF Λ).obj G)) :
    ∃ (j : s.point.fiber.Elements) (w : ι → G.obj.obj (op j.1)),
      ∀ i, (s.point.toPresheafFiber j.1 j.2 G.obj).hom (w i) = b i :=
  exists_nbhd_germs G s b

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LGerm =====
section

/-!
# S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))

For an etale `V → Y` and a section `w ∈ G(V)`, `resSec G V w` is the corresponding global section of
`res V.hom G` on `V.left`. Over an algebraically closed field `K` (`Y` locally of finite type):
* `germ_ptHom`: morphisms of points act on germs;
* `ratIso`, `ratStalkIso`: two `K`-rational geometric points with the same centre are isomorphic, so are their stalks;
* `resStalkIsoClosed`: at a closed point `v` of `V.left`, the stalk of `res V.hom G` is the stalk of `G` at `V.hom v`;
* `mem_supp_map`: supports pull back along maps of etale `Y`-schemes;
* **`ggerm_resSec_ne_zero`**: at a closed `v ∈ supp G w`, the germ of `resSec G V w` at `geomPtAt v` is nonzero.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Pt

end Pt

section Rat

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

include gY in
theorem card_res_stalk (G : EtSh Λ Y) (V : Y.Etale) (v : V.left) (hv : IsClosed ({v} : Set V.left)) :
    Nat.card (((geomPtAt v).stalkF Λ).obj ((res V.hom Λ).obj G)) =
      Nat.card (((geomPtAt (V.hom v)).stalkF Λ).obj G) :=
  Nat.card_congr (resStalkIsoClosed gY G V v hv).toLinearEquiv.toEquiv

include gY in
theorem finite_res_stalk (G : EtSh Λ Y) (V : Y.Etale) (v : V.left) (hv : IsClosed ({v} : Set V.left))
    [Finite (((geomPtAt (V.hom v)).stalkF Λ).obj G)] :
    Finite (((geomPtAt v).stalkF Λ).obj ((res V.hom Λ).obj G)) :=
  Finite.of_equiv _ (resStalkIsoClosed gY G V v hv).toLinearEquiv.toEquiv.symm

include gY in
/-- **At a closed `v ∈ supp G w`, the germ of `resSec G V w` at `geomPtAt v` is nonzero.** -/
theorem ggerm_resSec_ne_zero (G : EtSh Λ Y) (V : Y.Etale) (w : G.obj.obj (op V)) (v : V.left)
    (hv : IsClosed ({v} : Set V.left)) (hs : v ∈ Cech.supp G w) :
    ggerm ((res V.hom Λ).obj G) v (resSec G V w) ≠ 0 := by
  obtain ⟨y, a, ha, hne⟩ := hs
  have hy : V.hom v = y := by rw [← ha, Cech.fib_over]
  have hyc : IsClosed ({y} : Set Y) := hy ▸ EtPBC.isClosed_hom_of_isClosed gY V hv
  have : IsAlgClosed (Y.residueField y) := EtPBC.isAlgClosed_residue_of_closed gY _ hyc
  have : Subsingleton (Gal y) := gal_subsingleton _
  have := isIso_map_geomPtAt gY V v hv
  have := EtPBC.isIso_geomPtAt gY y hyc
  intro h0
  apply hne
  let t' : GeomPt Y := (geomPtAt v).map V.hom
  have hct : t'.center = (geomPtAt y).center := by
    rw [center_map_geomPtAt V v, hy]
  let e := ratIso gY t' (geomPtAt y) hct
  let c' : t'.point.fiber.obj V :=
    t'.point.fiber.map (EtPBC.EtMV.etCompTop V).hom (liftX V.hom (geomPtAt v) (geomPtAt v).top)
  have h1 : (t'.point.toPresheafFiber V c' G.obj).hom w = 0 := by
    have h2 := resFib_germ V.hom (geomPtAt v) Λ G (etId V.left) (geomPtAt v).top (resSec G V w)
    have h0' : ((geomPtAt v).point.toPresheafFiber (etId V.left) (geomPtAt v).top
        ((res V.hom Λ).obj G).obj).hom (resSec G V w) = 0 := h0
    rw [h0'] at h2
    have h3 := h2.symm.trans (map_zero (resFib V.hom (geomPtAt v) Λ G).hom)
    have h4 := congrArg (fun φ => ModuleCat.Hom.hom φ w)
      (t'.point.toPresheafFiber_w (EtPBC.EtMV.etCompTop V).hom
        (liftX V.hom (geomPtAt v) (geomPtAt v).top) G.obj)
    exact h4.symm.trans h3
  let a' : (geomPtAt y).point.fiber.obj V := (GPtIso.ptIso e).inv.hom.app V c'
  have hc' : (GPtIso.ptIso e).hom.hom.app V a' = c' := by
    show e.hom ≫ e.inv ≫ c' = c'
    exact e.hom_inv_id_assoc c'
  have hfa : Cech.fpt y a' = v := by
    have h6 : Cech.fpt y a' = (geomPtAt v).pt
        ((show Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of t'.Ω) from e.inv.left) default) :=
      rfl
    rw [h6, Subsingleton.elim
      ((show Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of t'.Ω) from e.inv.left) default) default]
    exact center_geomPtAt v
  have haa : a' = a := Cech.fiber_eq_of_pt y a' a (hfa.trans ha.symm)
  have hc'' : (GPtIso.ptIso e).hom.hom.app V a = c' := haa ▸ hc'
  have h5 := germ_ptHom (GPtIso.ptIso e).hom G V a w
  rw [hc'', h1] at h5
  have hinj : Function.Injective
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) (GPtIso.ptIso e).hom).app G).hom :=
    ((ptIsoSheafFiber Λ (GPtIso.ptIso e)).app G).toLinearEquiv.injective
  exact (injective_iff_map_eq_zero _).1 hinj _ h5

end Rat

end RamanujanPetersson.EtFinite

end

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
/-- **Lisse criterion at a point (T1b)**: pure, free finite stalk at `y0`, closed stalks no bigger. -/
theorem exists_iso_of_pure (G : EtSh Λ Y) (hG : EPure G) (y0 : Y)
    [Module.Free Λ (((geomPtAt y0).stalkF Λ).obj G)] [Module.Finite Λ (((geomPtAt y0).stalkF Λ).obj G)]
    (hfin : ∀ y : Y, IsClosed ({y} : Set Y) → Finite (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : Y, IsClosed ({y} : Set Y) →
      Nat.card (((geomPtAt y).stalkF Λ).obj G) ≤ Nat.card (((geomPtAt y0).stalkF Λ).obj G)) :
    ∃ (U : Y.Etale) (u : U.left), U.hom u = y0 ∧
      ∃ φ : constSh Λ U.left (((geomPtAt y0).stalkF Λ).obj G) ⟶ (pull U.hom Λ).obj G, IsIso φ := by
  set M := ((geomPtAt y0).stalkF Λ).obj G with hM
  have : Finite M := Module.finite_of_finite Λ
  let b := (Module.Free.chooseBasis Λ M).reindex (Fintype.equivFin _)
  obtain ⟨j, w, hw⟩ := exists_nbhd_basis G (geomPtAt y0) b
  let T : Y.Etale := j.1
  let ζT : M →ₗ[Λ] G.obj.obj (op T) := b.constr Λ w
  have hgerm : ∀ m : M, ((geomPtAt y0).point.toPresheafFiber j.1 j.2 G.obj).hom (ζT m) = m := by
    have h : ((geomPtAt y0).point.toPresheafFiber j.1 j.2 G.obj).hom ∘ₗ ζT = LinearMap.id :=
      b.ext fun i => by simp [ζT, hw i]; rfl
    exact fun m => LinearMap.congr_fun h m
  let O : T.left.Opens := ⟨⋂ m : M, {t | m ≠ 0 → t ∈ Cech.supp G (ζT m)}, by
    refine isOpen_iInter_of_finite fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simpa [hm] using hG T (ζT m)⟩
  have hO : Cech.fpt y0 j.2 ∈ O :=
    Set.mem_iInter.2 fun m hm => ⟨y0, j.2, rfl, by rw [hgerm]; exact hm⟩
  let U : Y.Etale := Cech.opn T O
  let ι : U ⟶ T := Cech.opnι T O
  obtain ⟨u0, hu0⟩ : Cech.fpt y0 j.2 ∈ Set.range ι.left := by
    change _ ∈ Set.range O.ι
    rw [Scheme.Opens.range_ι]
    exact hO
  have hU0 : U.hom u0 = y0 := by
    change T.hom (ι.left u0) = y0
    rw [hu0]
    exact Cech.fib_over y0 j.2
  let ζ' : M →ₗ[Λ] ((res U.hom Λ).obj G).obj.obj (op (etId U.left)) :=
    (G.obj.map (EtPBC.EtMV.etCompTop U).hom.op).hom ∘ₗ (G.obj.map ι.op).hom ∘ₗ ζT
  let φ' : constSh Λ U.left M ⟶ (res U.hom Λ).obj G := constOfSec ζ'
  have hinj : ∀ u : U.left, IsClosed ({u} : Set U.left) →
      Function.Injective (((geomPtAt u).stalkF Λ).map φ').hom := by
    intro u hu
    refine (injective_stalk_iff φ' u).2 fun m hm => ?_
    show ggerm _ u (secOf φ' m) ≠ 0
    rw [secOf_constOfSec]
    have hmem : ι.left u ∈ O := Cech.opnι_mem T O u
    exact ggerm_resSec_ne_zero gY G U ((G.obj.map ι.op).hom (ζT m)) u hu
      (mem_supp_map G ι (ζT m) u (Set.mem_iInter.1 hmem m hm))
  have hfin' : ∀ u : U.left, IsClosed ({u} : Set U.left) →
      Finite (((geomPtAt u).stalkF Λ).obj ((res U.hom Λ).obj G)) := fun u hu => by
    have := hfin (U.hom u) (EtPBC.isClosed_hom_of_isClosed gY U hu)
    exact finite_res_stalk gY G U u hu
  have hc' : ∀ u : U.left, IsClosed ({u} : Set U.left) →
      Nat.card (((geomPtAt u).stalkF Λ).obj ((res U.hom Λ).obj G)) ≤ Nat.card M := fun u hu => by
    rw [card_res_stalk gY G U u hu]
    exact hc _ (EtPBC.isClosed_hom_of_isClosed gY U hu)
  have : IsIso φ' := isIso_of_closed_injective (U.hom ≫ gY) φ' hinj hfin' hc'
  exact ⟨U, u0, hU0, φ' ≫ (pullIsoRes U.hom Λ).inv.app G, inferInstance⟩

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PurN =====
section

/-!
# S4-EtFinite, part PurN: purity from the absence of thin sections (D1 step T2, formal part)

* `isOpen_of_subset_closure_interior`: in a space where every point has a preirreducible open neighbourhood, a
  closed set contained in the closure of its interior is open;
* `NoThinSec G`: a section of `G` over an etale `V → Y` whose support has empty interior is zero;
* `EtLocIrr Y`: every point of every etale `Y`-scheme has a preirreducible open neighbourhood;
* **`ePure_of_noThinSec`**: `NoThinSec G` and `EtLocIrr Y` give `EPure G` (so `isLisse_of_pure` and
  `exists_isLisseOn_of_pure` apply).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Purity from the absence of thin sections** on a base whose etale schemes are locally irreducible. -/
theorem ePure_of_noThinSec (G : EtSh Λ Y) (hG : NoThinSec G) (hY : EtLocIrr Y) : EPure G := by
  intro V w
  have hZ : IsClosed (Cech.supp G w) := Cech.isClosed_supp G w
  refine isOpen_of_subset_closure_interior (hY V) hZ fun v hv => ?_
  by_contra hvn
  let O : V.left.Opens := ⟨(closure (interior (Cech.supp G w)))ᶜ, isClosed_closure.isOpen_compl⟩
  let ι : Cech.opn V O ⟶ V := Cech.opnι V O
  have h0 : (G.obj.map ι.op).hom w = 0 := by
    refine hG _ _ (Set.eq_empty_of_forall_notMem fun p hp => ?_)
    obtain ⟨N, hNs, hN, hpN⟩ := mem_interior.1 hp
    have himg : IsOpen (ι.left '' N) := O.ι.isOpenEmbedding.isOpenMap N hN
    have hsub : ι.left '' N ⊆ interior (Cech.supp G w) := by
      refine interior_maximal ?_ himg
      rintro _ ⟨q, hq, rfl⟩
      exact mem_supp_of_map G ι w q (hNs hq)
    exact (Cech.opnι_mem V O p) (subset_closure (hsub ⟨p, hpN, rfl⟩))
  have hr : v ∈ Set.range ι.left := by
    change v ∈ Set.range O.ι
    have hO : Set.range O.ι = (O : Set V.left) := Scheme.Opens.range_ι O
    rw [hO]
    exact hvn
  obtain ⟨p, rfl⟩ := hr
  have h1 := mem_supp_map G ι w p hv
  rw [h0, supp_zero] at h1
  exact h1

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

/-- A point of a locally noetherian scheme whose local ring is a domain has a preirreducible open
neighbourhood. -/
theorem exists_preirreducible_nbhd (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    [IsDomain (X.presheaf.stalk x)] : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let T : Set X := (W : Set X)
  have : NoetherianSpace T := noetherianSpace_of_isAffineOpen W hW
  have hemb : IsOpenEmbedding (Subtype.val : T → X) := W.isOpen.isOpenEmbedding_subtypeVal
  have : QuasiSober T := hemb.quasiSober
  have hgen : IsIrreducible {y : X | y ⤳ x} := by
    rw [← Scheme.range_fromSpecStalk]
    have : IrreducibleSpace (PrimeSpectrum (X.presheaf.stalk x)) := inferInstance
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (X.presheaf.stalk x))).image
      (X.fromSpecStalk x) (X.fromSpecStalk x).continuous.continuousOn
  have hW' : IsIrreducible {y : T | y ⤳ ⟨x, hxW⟩} := by
    refine ⟨⟨⟨x, hxW⟩, specializes_rfl⟩, ?_⟩
    have h := hgen.isPreirreducible.preimage hemb
    convert h using 1
    ext y
    exact hemb.isInducing.specializes_iff.symm
  obtain ⟨U, hU, hxU, hirr⟩ := exists_preirreducible_nbhd_of_noetherian (⟨x, hxW⟩ : T) hW'
  exact ⟨Subtype.val '' U, hemb.isOpenMap U hU, ⟨_, hxU, rfl⟩,
    hirr.image _ continuous_subtype_val.continuousOn⟩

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

instance smooth_P1_toSpecK : Smooth (P1.toSpecK K) := by
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (fun b : Bool => cond b (chartA1 K).opensRange (chartA1' K).opensRange) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    rcases P1.cover K x with h | h
    · exact TopologicalSpace.Opens.mem_iSup.2 ⟨true, h⟩
    · exact TopologicalSpace.Opens.mem_iSup.2 ⟨false, h⟩
  · intro b
    cases b
    · show Smooth ((chartA1' K).opensRange.ι ≫ P1.toSpecK K)
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (chartA1' K) (Scheme.Opens.ι _)
        (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange]),
        Category.assoc, chartA1'_toSpecK]
      infer_instance
    · show Smooth ((chartA1 K).opensRange.ι ≫ P1.toSpecK K)
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (chartA1 K) (Scheme.Opens.ι _)
        (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange]),
        Category.assoc, chartA1_toSpecK]
      infer_instance

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PtGen =====
section

/-!
# S4-EtFinite, part PtGen: thin supports lie over closed points (R27 item (2), topological part)

* `eq_of_specializes_of_eq`: along a locally quasi-finite morphism, a specialization inside a fibre is an
  equality;
* `interior_supp_nonempty`: on an etale-locally irreducible base, a point of `supp w` over a point without
  proper generalizations forces `supp w` to have interior;
* `isClosed_hom_of_mem_supp`: so a thin support lies over closed points when every non-closed point of the
  base has no proper generalization (curves);
* `exists_nbhd_isolating`: a neighbourhood of a support point over a closed point meeting the support and
  the fibre only in that point.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Generic case**: a support point over a point with no proper generalization gives the support an
interior point. -/
theorem interior_supp_nonempty (hY : EtLocIrr Y) (G : EtSh Λ Y) {V : Y.Etale} (w : G.obj.obj (op V))
    {v : V.left} (hv : v ∈ Cech.supp G w) (hgen : ∀ y : Y, y ⤳ V.hom v → y = V.hom v) :
    (interior (Cech.supp G w)).Nonempty := by
  obtain ⟨U, hU, hvU, hirr⟩ := hY V v
  have hirr' : IsIrreducible U := ⟨⟨v, hvU⟩, hirr⟩
  have hξ : IsGenericPoint hirr'.genericPoint (closure U) := hirr'.isGenericPoint_genericPoint_closure
  have hξv : hirr'.genericPoint ⤳ v := hξ.specializes (subset_closure hvU)
  have he : V.hom hirr'.genericPoint = V.hom v := hgen _ (hξv.map V.hom.continuous)
  have hξeq : hirr'.genericPoint = v := eq_of_specializes_of_eq V.hom hξv he
  have hsub : U ⊆ Cech.supp G w := by
    intro p hp
    have hvp : v ⤳ p := hξeq ▸ hξ.specializes (subset_closure hp)
    exact hvp.mem_closed (Cech.isClosed_supp G w) hv
  exact ⟨v, interior_maximal hsub hU hvU⟩

/-- On a base whose non-closed points have no proper generalization, a thin support lies over closed
points. -/
theorem isClosed_hom_of_mem_supp (hY : EtLocIrr Y)
    (hgen : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → ∀ y' : Y, y' ⤳ y → y' = y) (G : EtSh Λ Y) {V : Y.Etale}
    (w : G.obj.obj (op V)) (hthin : interior (Cech.supp G w) = ∅) {v : V.left} (hv : v ∈ Cech.supp G w) :
    IsClosed ({V.hom v} : Set Y) := by
  by_contra hc
  obtain ⟨p, hp⟩ := interior_supp_nonempty hY G w hv (hgen _ hc)
  rw [hthin] at hp
  exact hp

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_SlLine =====
section

/-!
# S4-EtFinite, part SlLine: parametrised lines in `A^n` (R27 (3) SLICE-SURF, algebra half)

`AnP K n = Spec K[X_0, …, X_(n-1)]` with `AnP.toSpecK`; the line `t ↦ z + t • d` is
`line K n z d : A¹ ⟶ AnP K n` (`Spec` of `lineHom K n z d`).
* `eval_lineHom`: `(lineHom z d f)(c) = f(z + c • d)`; `line_toSpecK`: lines are `K`-morphisms;
* `exists_dir`: for `f ≠ 0` (`K` infinite, `n > 0`) some direction `d ≠ 0` has `f ∘ line ≠ 0`;
* points: the generic point of `A¹` goes to `ker (lineHom z d)`, the origin `A1o K` to the closed point `z`,
  and every closed point of `AnP K n` is some `z` (`K = K̄`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

variable (K : Type) [Field K] (n : ℕ)

variable {K n}

/-- **Choice of direction**: a nonzero polynomial does not vanish on some line through `z`. -/
theorem exists_dir [Infinite K] (hn : 0 < n) (z : Fin n → K) {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ d : Fin n → K, d ≠ 0 ∧ lineHom K n z d f ≠ 0 := by
  by_contra H
  push Not at H
  let i0 : Fin n := ⟨0, hn⟩
  have hprod : f * (MvPolynomial.X i0 - MvPolynomial.C (z i0)) = 0 := by
    refine MvPolynomial.funext fun y => ?_
    simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero]
    by_cases hy : y i0 = z i0
    · rw [hy, sub_self, mul_zero]
    · have hd : y - z ≠ 0 := fun h => hy (sub_eq_zero.1 (congrFun h i0))
      have h2 := eval_lineHom z (y - z) 1 f
      have hzy : z + (1 : K) • (y - z) = y := by
        ext i
        simp
      rw [H (y - z) hd, Polynomial.eval_zero, hzy] at h2
      rw [← h2, zero_mul]
  rcases mul_eq_zero.1 hprod with h | h
  · exact hf h
  · have h1 := congrArg (MvPolynomial.eval (Function.update z i0 (z i0 + 1))) h
    simp at h1

/-- The origin of `A¹` goes to the closed point `z`. -/
theorem mem_line_A1o_iff (z d : Fin n → K) (f : MvPolynomial (Fin n) K) :
    f ∈ (line K n z d (A1o K)).asIdeal ↔ MvPolynomial.eval z f = 0 := by
  rw [line, Spec.map_apply]
  show f ∈ Ideal.comap (CommRingCat.ofHom (lineHom K n z d)).hom (Ideal.span {X}) ↔ _
  rw [CommRingCat.hom_ofHom, Ideal.mem_comap, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero,
    eval_lineHom, zero_smul, add_zero]

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_SlSupp =====
section

/-!
# S4-EtFinite, part SlSupp: supports of pulled-back sections (R27 (3) SLICE-SURF, sheaf half)

For `φ : X ⟶ Y`, `G` on `Y` and `w ∈ G(V)`, `pbSec φ w` is the pulled-back section on `V ×_Y X`.
* `supp_pbSec_subset`: its support lies over the support of `w`;
* `germ_eq_zero_of_pbSec` / **`not_mem_supp_of_pbSec`**: over `K = K̄` (`X`, `Y` locally of finite type,
  `φ` over `K`), if `pbSec φ w = 0` then `w` has no support point over `φ t0` for a closed `t0` with closed
  image (the stalks of `φ^* G` at closed points are the stalks of `G`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}}

/-- The support of a pulled-back section lies over the support of the section. -/
theorem supp_pbSec_subset (φ : X ⟶ Y) (G : EtSh Λ Y) {V : Y.Etale} (w : G.obj.obj (op V))
    (q : ((etPull φ).obj V).left) (hq : q ∈ Cech.supp ((pull φ Λ).obj G) (pbSec φ w)) :
    pullback.fst V.hom φ q ∈ Cech.supp G w := by
  by_contra hn
  obtain ⟨a, ha⟩ := Cech.exists_fib_over V (pullback.fst V.hom φ q)
  have h0 := Cech.germ_eq_zero_of_not_mem_supp G w _ a (by rw [ha]; exact hn)
  obtain ⟨V', g, b, hb, hs⟩ := Cech.exists_nbhd_of_germ_eq_zero G _ a w h0
  have hgb : g.left (Cech.fpt _ b) = pullback.fst V.hom φ q := by
    rw [← Cech.fib_left_map, hb, ha]
  obtain ⟨t, ht⟩ := etPull_exists_preimage φ g _ q hgb
  have h1 := mem_supp_map ((pull φ Λ).obj G) ((etPull φ).map g) (pbSec φ w) t (by rw [ht]; exact hq)
  rw [← pbSec_restrict, hs] at h1
  have h2 : pbSec φ (0 : G.obj.obj (op V')) = 0 := map_zero _
  rw [h2, supp_zero] at h1
  exact h1

section Rat

variable {K : Type u} [Field K] [IsAlgClosed K]
  (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX]
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

/-- If `pbSec φ w = 0`, the germs of `w` over `φ t0` vanish (`t0` closed with closed image). -/
theorem germ_eq_zero_of_pbSec (φ : X ⟶ Y) (hφ : φ ≫ gY = gX) (G : EtSh Λ Y) {V : Y.Etale}
    (w : G.obj.obj (op V)) (hw : pbSec φ w = 0) (t0 : X) (ht0 : IsClosed ({t0} : Set X))
    (hx : IsClosed ({φ t0} : Set Y)) (a : (geomPtAt (φ t0)).point.fiber.obj V) :
    ((geomPtAt (φ t0)).point.toPresheafFiber V a G.obj).hom w = 0 := by
  let T : GeomPt X := geomPtAt t0
  let s : GeomPt Y := T.map φ
  have : IsIso (T.pt ≫ gX) := EtPBC.isIso_geomPtAt gX t0 ht0
  have : IsIso (s.pt ≫ gY) := by
    show IsIso ((T.pt ≫ φ) ≫ gY)
    rw [Category.assoc, hφ]
    infer_instance
  have : IsIso ((geomPtAt (φ t0)).pt ≫ gY) := EtPBC.isIso_geomPtAt gY (φ t0) hx
  have hc : (geomPtAt (φ t0)).center = s.center := by
    rw [center_geomPtAt]
    show φ t0 = φ (geomPtAt t0).center
    rw [center_geomPtAt]
  let P := GPtIso.ptIso (ratIso gY (geomPtAt (φ t0)) s hc)
  let c : s.point.fiber.obj V := P.inv.hom.app V a
  have hca : P.hom.hom.app V c = a := by
    have h := congrArg (fun f => f.hom.app V a) P.hom_inv_id
    exact h
  have hs : (s.point.toPresheafFiber V c G.obj).hom w = 0 := by
    have h := EtPBC.pullStalkIso_germ φ T G V ((fiberMapIso φ T).hom.app V c) w
    have hinv : (fiberMapIso φ T).inv.app V ((fiberMapIso φ T).hom.app V c) = c :=
      Iso.hom_inv_id_app_apply _ _ _
    rw [hinv] at h
    rw [← h]
    have hz : (((pullAdj φ Λ).unit.app G).hom.app (op V)).hom w = 0 := hw
    erw [hz, map_zero, map_zero]
    rfl
  have h := germ_ptHom P.hom G V c w
  rw [hca] at h
  rw [← h]
  erw [hs]
  exact map_zero _

/-- **If `pbSec φ w = 0`, no support point of `w` lies over `φ t0`** (`t0` closed with closed image). -/
theorem not_mem_supp_of_pbSec (φ : X ⟶ Y) (hφ : φ ≫ gY = gX) (G : EtSh Λ Y) {V : Y.Etale}
    (w : G.obj.obj (op V)) (hw : pbSec φ w = 0) (t0 : X) (ht0 : IsClosed ({t0} : Set X))
    (hx : IsClosed ({φ t0} : Set Y)) (v : V.left) (hv : V.hom v = φ t0) : v ∉ Cech.supp G w := by
  rintro ⟨y, a, ha, hne⟩
  have hy : y = φ t0 := by rw [← hv, ← ha, Cech.fib_over]
  subst hy
  exact hne (germ_eq_zero_of_pbSec gX gY φ hφ G w hw t0 ht0 hx a)

end Rat

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_SlHyp =====
section

/-!
# S4-EtFinite, part SlHyp: thin supports lie over hypersurfaces (R27 (3) SLICE-SURF)

On `Y = Spec R` (`R` a domain, `Y` etale-locally irreducible), the support of a section `w ∈ G(V)` with
empty interior (`V.left` noetherian) maps into a hypersurface `V(f)`, `f ≠ 0`:
* `exists_hyp_of_irreducible`: for one irreducible closed piece (its generic point is not over the generic
  point of `Y`, else the support has an interior point, `interior_supp_nonempty`);
* **`exists_hyp`**: for the whole support (finitely many irreducible pieces; product of the equations).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

variable {Λ : Type} [CommRing Λ] {R : Type} [CommRing R] [IsDomain R]

/-- One irreducible closed piece of a thin support lies over a hypersurface. -/
theorem exists_hyp_of_irreducible (hY : EtLocIrr (Spec (CommRingCat.of R)))
    (G : EtSh Λ (Spec (CommRingCat.of R))) {V : (Spec (CommRingCat.of R)).Etale} (w : G.obj.obj (op V))
    (hthin : interior (Cech.supp G w) = ∅) {Z : Set V.left} (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (hZS : Z ⊆ Cech.supp G w) : ∃ f : R, f ≠ 0 ∧ ∀ p ∈ Z, f ∈ (V.hom p).asIdeal := by
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZ hZc
  have hξS : ξ ∈ Cech.supp G w := hZS hξ.mem
  have hne : (V.hom ξ).asIdeal ≠ ⊥ := by
    intro hbot
    have hgen : ∀ y, y ⤳ V.hom ξ → y = V.hom ξ := fun y hy => by
      have hle : y.asIdeal ≤ (V.hom ξ).asIdeal := (PrimeSpectrum.le_iff_specializes y (V.hom ξ)).2 hy
      rw [hbot] at hle
      exact PrimeSpectrum.ext ((le_bot_iff.1 hle).trans hbot.symm)
    obtain ⟨p, hp⟩ := interior_supp_nonempty hY G w hξS hgen
    rw [hthin] at hp
    exact hp
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨f, hf0, fun p hp => ?_⟩
  have hsp : V.hom ξ ⤳ V.hom p := (hξ.specializes hp).map V.hom.continuous
  exact (PrimeSpectrum.le_iff_specializes _ _).2 hsp hf

/-- **A thin support lies over a hypersurface `V(f)`, `f ≠ 0`.** -/
theorem exists_hyp (hY : EtLocIrr (Spec (CommRingCat.of R))) (G : EtSh Λ (Spec (CommRingCat.of R)))
    {V : (Spec (CommRingCat.of R)).Etale} [NoetherianSpace V.left] (w : G.obj.obj (op V))
    (hthin : interior (Cech.supp G w) = ∅) :
    ∃ f : R, f ≠ 0 ∧ ∀ p ∈ Cech.supp G w, f ∈ (V.hom p).asIdeal := by
  classical
  obtain ⟨S, hS, hSeq⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨Cech.supp G w, Cech.isClosed_supp G w⟩ : Closeds V.left)
  have hsub : ∀ Z ∈ S, (Z : Set V.left) ⊆ Cech.supp G w := fun Z hZ => by
    have h : Z ≤ S.sup id := Finset.le_sup (f := id) hZ
    rw [← hSeq] at h
    exact h
  have hmem : ∀ p ∈ Cech.supp G w, ∃ Z ∈ S, p ∈ (Z : Set V.left) := by
    intro p hp
    have h : p ∈ ((S.sup id : Closeds V.left) : Set V.left) := by
      rw [← hSeq]
      exact hp
    rw [Closeds.coe_finset_sup, Finset.sup_eq_iSup] at h
    simpa using h
  have key : ∀ T : Finset (Closeds V.left), T ⊆ S →
      ∃ f : R, f ≠ 0 ∧ ∀ Z ∈ T, ∀ p ∈ (Z : Set V.left), f ∈ (V.hom p).asIdeal := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_ne_zero, fun Z hZ => absurd hZ (Finset.notMem_empty Z)⟩
    | insert Z T hZT ih =>
      intro hTS
      obtain ⟨f, hf0, hf⟩ := ih (fun x hx => hTS (Finset.mem_insert_of_mem hx))
      have hZS : Z ∈ S := hTS (Finset.mem_insert_self Z T)
      obtain ⟨g, hg0, hg⟩ :=
        exists_hyp_of_irreducible hY G w hthin (hS ⟨Z, hZS⟩) Z.isClosed (hsub Z hZS)
      refine ⟨f * g, mul_ne_zero hf0 hg0, fun Z' hZ' p hp => ?_⟩
      rcases Finset.mem_insert.1 hZ' with rfl | h
      · exact Ideal.mul_mem_left _ f (hg p hp)
      · exact Ideal.mul_mem_right g _ (hf Z' h p hp)
  obtain ⟨f, hf0, hf⟩ := key S (Finset.Subset.refl S)
  refine ⟨f, hf0, fun p hp => ?_⟩
  obtain ⟨Z, hZ, hpZ⟩ := hmem p hp
  exact hf Z hZ p hpZ

end RamanujanPetersson.EtFinite

end

end


