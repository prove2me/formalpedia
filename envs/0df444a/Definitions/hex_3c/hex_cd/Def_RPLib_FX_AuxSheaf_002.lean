-- Prove2me | Definitions.hex_3c.hex_cd.Def_RPLib_FX_AuxSheaf_002
-- name    : RPLib_FX_AuxSheaf_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:22:47.546089+00:00
-- url     : https://prove2.me/theorems/3ccd0824-cbca-582a-9ae6-f4bf37606ee3
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 002
-- statement:
--   File 002 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
--   * `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
--   * `S4.Def_RP_Swan_GlobVal`: S4-Swan (K2), part 16: the valuation condition for subgroups of an inertia group
--   * `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
--   * `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtH2W_Red`: S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart
--   * `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_AuxSheaf_Tw`: S4-AuxSheaf L2a: twisting a `Λ`-representation by a character
--   * `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
--   * `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
--   * `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_e8.hex_0e.Def_RPLib_FX_Lisse2D_159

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

* `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
* `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
* `S4.Def_RP_Swan_GlobVal`: S4-Swan (K2), part 16: the valuation condition for subgroups of an inertia group
* `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
* `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtH2W_Red`: S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart
* `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_AuxSheaf_Tw`: S4-AuxSheaf L2a: twisting a `Λ`-representation by a character
* `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
* `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
* `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_A_O2N1a =====
section

/-!
# S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`

For an etale `g : U ⟶ X` and `y : U` (generalizing `GalTr`, which treats open immersions):
* `eE g y`: the geometric points `ȳ ≫ g` and `(g y)‾` are isomorphic (`κ(y)/κ(g y)` is finite separable, so
  `κ(y)^sep` is a separable closure of `κ(g y)`); `sepE g y : κ(g y)^sep ≃ κ(y)^sep`;
* `galTrE g y : Gal y →* Gal (g y)` (conjugation by `sepE`, `galTrE_left`);
* `resTrIsoE g y Λ F : (g^* F)_ȳ ≅ F_(g y)‾`, natural (`resTrIsoE_natural`) and **Galois equivariant**
  (`galRep_resTrE`: `galRep (g^* F) y σ` corresponds to `galRep F (g y) (galTrE σ)`);
* `unitRes g Λ : Λ_U ⟶ g^* Λ_X` (the section `1` goes to the restriction of `1`), `resTrIsoE_unitRes`
  (`1 ↦ 1` on stalks), **`isIso_unitRes`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTrE

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) (y : U)

variable [Etale g]

/-- `galTrE` is a group homomorphism. -/
def galTrEHom : Gal y →* Gal (g y) where
  toFun := galTrE g y
  map_one' := AlgEquiv.ext fun x => (sepE g y).symm_apply_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun z => (sepE g y).symm (σ z)) ((sepE g y).apply_symm_apply (ρ (sepE g y x))).symm

/-! ### `Λ_U ⟶ g^* Λ_X` -/

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_Swan_GlobT =====
section

/-!
# S4-Swan (K2), part 11: towers of local data (independence of the level)

`LocData.Tower D D' ι r`: local data `D` on `L` (group `G`) and `D'` on `L'` (group `G'`), a field embedding
`ι : L → L'` and a surjection `r : G' → G` with `σ • ι x = ι (r σ • x)`, such that `v' ∘ ι = |ker r| · v` and
`v'` takes values in `|ker r| ℤ` on `ker r`-invariants. Then `ι ϖ` is `QData` for `ker r`, Serre's quotient formula
holds for `(D'.ramFn, D.ramFn, r)`, and the Swan conductor and the upper numbering are compatible with `r`.
This is the level-independence step of the global theory (`L ⊆ L'` two finite levels at a place over `∞`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace LocData

variable {G L G' L' : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [Group G'] [Field L'] [MulSemiringAction G' L']
  (D : LocData G L) (D' : LocData G' L') (ι : L →+* L') (r : G' →* G) [Fintype r.ker]

variable {D D' ι r}

/-- **Herbrand's theorem** along a tower: `r (G'^v) = G^v`. -/
theorem Tower.map_upper [Fintype G] [Fintype G'] [DecidableEq G] (hT : Tower D D' ι r) (v : ℚ) :
    (D'.ramFn.upper v).map r = D.ramFn.upper v :=
  RamFn.map_upper D'.ramFn D.ramFn hT.surj hT.quotFormula v

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobVal =====
section

/-!
# S4-Swan (K2), part 16: the valuation condition for subgroups of an inertia group

For `S / R` finite Dedekind with Galois group `G`, `Q` a height-one prime of `S` with finite residue field, and
`H ≤ Q.inertia G`, every nonzero `H`-fixed `x ∈ L = Frac S` has `v_Q(x) ∈ |H| ℤ`
(`exists_adicAdd_fixed_eq`): write `x = c1 / c2` with `c_i ∈ S^H` (`exists_fixed_mul_eq`), and use that
`S^H` is Dedekind (`isDedekindDomain_fixed`) with `e(Q | Q ∩ S^H) = |Q.inertia H| = |H|` (`GlobE`).
For the local data `inertiaLocData` this is the `val` condition of `QData` and of `Tower`
(`inertiaLocData_val`), and the norm of the uniformizer is quotient data (`inertiaQData`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.Swan

namespace LocData

end LocData

section Val

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)]

include R hc in
/-- The `val` condition of `QData`/`Tower` for the inertia local data and any subgroup `H` of the inertia. -/
theorem inertiaLocData_val (H : Subgroup (Q.asIdeal.inertia G)) [Fintype H] (x : L)
    (hx : ∀ h ∈ H, h • x = x) (hx0 : x ≠ 0) :
    ∃ k : ℤ, (inertiaLocData (R := R) hc Q).v x = (((Fintype.card H : ℤ) * k : ℤ) : WithTop ℤ) := by
  obtain ⟨k, hk⟩ := exists_adicAdd_fixed_eq (R := R) hc Q (H.map (Q.asIdeal.inertia G).subtype)
    (Subgroup.map_subtype_le H) x (by
      rintro _ ⟨h, hh, rfl⟩
      exact hx h hh) hx0
  refine ⟨k, ?_⟩
  rw [inertiaLocData_v, hk, Subgroup.card_map_of_injective (Subgroup.subtype_injective _),
    Nat.card_eq_fintype_card]

end Val

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_GlobS =====
section

/-!
# S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction

Let `R → S → S'` be finite extensions of Dedekind domains, `G` a Galois group of `S / R`, `G'` one of `S' / R`,
and `r : G' →* G` compatible with `S → S'`. Then

* `ker r` is a Galois group of `S' / S` (`isGaloisGroup_ker`; Galois theory of the fraction fields, as in
  Mathlib's `IsGaloisGroup.restrictHom`);
* for a height-one prime `Q'` of `S'` with finite residue field, `r` maps the inertia group of `Q'` onto the
  inertia group of `Q = Q' ∩ S` (`inertiaRes`, `inertiaRes_surjective`): orders of inertia groups are
  ramification indices (`GlobE`), which multiply in towers (`Ideal.ramificationIdx_tower`);
* the inertia local data of `Q` and `Q'` form a `LocData.Tower` along `L → L'` and `inertiaRes`
  (`inertiaTower`), so Serre's quotient formula, Herbrand's theorem and the Swan conductor are compatible with
  passing to a bigger level (`Tower.quotFormula`, `Tower.map_upper`, `Tower.swan_comp`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.Swan

section KerGalois

variable {R S S' : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
  [CommRing S'] [IsDomain S'] [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [FaithfulSMul R S] [FaithfulSMul S S'] [Algebra.IsIntegral S S']
  {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G'] [MulSemiringAction G S]
  [MulSemiringAction G' S'] [IsGaloisGroup G R S] [IsGaloisGroup G' R S']
  {r : G' →* G} (hr : ∀ (σ : G') (s : S), σ • algebraMap S S' s = algebraMap S S' (r σ • s))

omit [Finite G] in
include R hr in
attribute [local instance] FractionRing.liftAlgebra in
/-- The kernel of a compatible `r : G' →* G` is a Galois group of `S' / S`. -/
theorem isGaloisGroup_ker : IsGaloisGroup r.ker S S' := by
  have : FaithfulSMul R S' := FaithfulSMul.trans R S S'
  let : MulSemiringAction G' (FractionRing S') :=
    IsFractionRing.mulSemiringAction G' S' (FractionRing S')
  let N := fixingSubgroup G' (Set.range (algebraMap (FractionRing S) (FractionRing S')))
  have hN : IsGaloisGroup N (FractionRing S) (FractionRing S') :=
    IsGaloisGroup.of_isScalarTower G' (FractionRing R) (FractionRing S') (FractionRing S)
  have hfS : FaithfulSMul G S := IsGaloisGroup.faithful R
  have key : ∀ (σ : G') (s : S), σ • algebraMap (FractionRing S) (FractionRing S')
      (algebraMap S (FractionRing S) s) =
      algebraMap S' (FractionRing S') (algebraMap S S' (r σ • s)) := by
    intro σ s
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S S' (FractionRing S'),
      ← algebraMap.smul', hr]
  have heq : r.ker = N := by
    ext σ
    rw [MonoidHom.mem_ker]
    show r σ = 1 ↔ σ ∈ fixingSubgroup G' _
    rw [mem_fixingSubgroup_iff]
    constructor
    · rintro hσ _ ⟨x, rfl⟩
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
      have k2 : ∀ s : S, σ • algebraMap (FractionRing S) (FractionRing S')
          (algebraMap S (FractionRing S) s) =
          algebraMap (FractionRing S) (FractionRing S') (algebraMap S (FractionRing S) s) := by
        intro s
        rw [key, hσ, one_smul, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply]
      rw [map_div₀, smul_div₀', k2, k2]
    · intro h
      apply eq_of_smul_eq_smul (α := S)
      intro s
      rw [one_smul]
      apply FaithfulSMul.algebraMap_injective S S'
      apply IsFractionRing.injective S' (FractionRing S')
      rw [← key, h _ ⟨_, rfl⟩, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have : SMulDistribClass N S' (FractionRing S') :=
    ⟨fun g b x => smul_distrib_smul (g : G') b x⟩
  have : IsGaloisGroup N S S' :=
    IsGaloisGroup.of_isFractionRing N S S' (FractionRing S) (FractionRing S')
  exact IsGaloisGroup.of_mulEquiv (MulEquiv.subgroupCongr heq) (fun _ _ => rfl)

end KerGalois

section Inertia

variable {R S S' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [CommRing S'] [IsDedekindDomain S'] [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [FaithfulSMul R S] [FaithfulSMul S S'] [Module.Finite R S] [Module.Finite R S'] [Module.Finite S S']
  [Module.IsTorsionFree R S] [Module.IsTorsionFree R S'] [Module.IsTorsionFree S S']
  {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G'] [MulSemiringAction G S]
  [MulSemiringAction G' S'] [IsGaloisGroup G R S] [IsGaloisGroup G' R S']
  {r : G' →* G} (hr : ∀ (σ : G') (s : S), σ • algebraMap S S' s = algebraMap S S' (r σ • s))
  (Q' : HeightOneSpectrum S')

omit [FaithfulSMul S S'] [Module.IsTorsionFree S S'] [Finite G] [Finite G'] in
include hr in
theorem map_mem_inertia {σ : G'} (hσ : σ ∈ Q'.asIdeal.inertia G') :
    r σ ∈ (Q'.under S).asIdeal.inertia G := by
  intro s
  show algebraMap S S' (r σ • s - s) ∈ Q'.asIdeal
  rw [map_sub, ← hr]
  exact hσ (algebraMap S S' s)

variable [Finite (S' ⧸ Q'.asIdeal)] [Finite (S ⧸ (Q'.under S).asIdeal)]

variable {L L' : Type*} [Field L] [Field L'] [Algebra S L] [IsFractionRing S L] [Algebra S' L']
  [IsFractionRing S' L'] [Algebra L L'] [Algebra S L'] [IsScalarTower S L L'] [IsScalarTower S S' L']
  [MulSemiringAction G L] [MulSemiringAction G' L']
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (hc' : ∀ (σ : G') (s : S'), σ • algebraMap S' L' s = algebraMap S' L' (σ • s))

omit [IsDedekindDomain S] [IsDedekindDomain S'] [FaithfulSMul S S'] [Module.Finite S S']
  [Module.IsTorsionFree S S'] [Finite G] [Finite G'] [IsFractionRing S' L'] in
include hr hc hc' in
/-- The fields `L ⊆ L'` are compatible with `r`. -/
theorem smul_algebraMap_field (σ : G') (x : L) :
    σ • algebraMap L L' x = algebraMap L L' (r σ • x) := by
  have key : ∀ (τ : G') (s : S), τ • algebraMap L L' (algebraMap S L s) =
      algebraMap L L' (r τ • algebraMap S L s) := by
    intro τ s
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S S' L', hc', hr, hc]
    exact (IsScalarTower.algebraMap_apply S S' L' _).symm.trans (IsScalarTower.algebraMap_apply S L L' _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  rw [map_div₀, smul_div₀', key, key, smul_div₀', map_div₀]

end Inertia

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_GlobP =====
section

/-!
# S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level

For a morphism of Galois covers `f : CoverHom C C'` with function fields `L ⊆ L'` (compatible with `f`), the
infinity charts form a tower `O_∞ → infChart L → infChart L'` (`infChartAlg`), every place `Q'` of `L'` over `∞`
lies over the place `underInf Q'` of `L`, and the inertia local data at the two places form a `LocData.Tower`
along `f.grpHom` (`infTower`, from `GlobS.inertiaTower`). Hence (`swanInf_comp`, `allBrkInf_comp`):

* `Sw_{Q'}(ρ ∘ f) = Sw_{Q' ∩ L}(ρ)` for every representation `ρ` of the cover group of `C`;
* `ρ ∘ f` has all breaks `x` at `Q'` iff `ρ` has all breaks `x` at `Q' ∩ L` (Herbrand's theorem).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace Swan.LocData

end Swan.LocData

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ChartMap

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L L' : Type) [Field L] [Field L']
  [Algebra (RatFunc Fq) L] [Algebra (RatFunc Fq) L'] [Algebra L L'] [IsScalarTower (RatFunc Fq) L L']

/-- `infChart L'` as an algebra over `infChart L`. -/
abbrev infChartAlg : Algebra (infChart Fq L) (infChart Fq L') := (infChartMap Fq L L').toRingHom.toAlgebra

theorem infChart_faithfulSMul : FaithfulSMul (Places.Oinf Fq) (infChart Fq L) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro a b h
  have h2 := congrArg Subtype.val h
  change algebraMap (Places.Oinf Fq) L a = algebraMap (Places.Oinf Fq) L b at h2
  rw [IsScalarTower.algebraMap_apply (Places.Oinf Fq) (RatFunc Fq) L,
    IsScalarTower.algebraMap_apply (Places.Oinf Fq) (RatFunc Fq) L b] at h2
  exact IsFractionRing.injective (Places.Oinf Fq) (RatFunc Fq) ((algebraMap (RatFunc Fq) L).injective h2)

attribute [local instance] infChartAlg

end ChartMap

section Action

end Action

section Level

attribute [local instance] infChartAlg infChartAction infChart_isGaloisGroup infChart_faithfulSMul

end Level

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_CupDuality_KumPicDiv =====
section

/-!
# S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`

CB1 (`CoreB.divisible_Aℓ`) divides only the `l`-primary part. Here:
* `exists_pow_smul_of_torsion` (generic): in an abelian group whose `l`-primary part is `l`-divisible, a torsion element
  of a subgroup `H ⊇ G[l^∞]` is `l^n`-divisible inside `H`;
* `ofBar_mem_fixedBar`, **`torsion_PicBar0`**: `Pic⁰(X̄)` is torsion (each class lies in the finite `Pic⁰(X̄)^(π^m)`);
* **`pic0Bar_divisible`**, **`pic0K_divisible`**: every class of `Pic⁰(X̄)`, resp. of `Pic⁰(F̄ / k̄)`, is `l^n`-divisible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

end Gen

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **`Pic⁰(F̄ / k̄)` is `l^n`-divisible** (`l ∤ q`), transported along `Psi`. -/
theorem pic0K_divisible (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) :
    ∀ x ∈ Pic0K (kbar Fq Ω) (Fbar Fq F Ω), ∃ z, l ^ n • z = x := by
  intro x hx
  have h0 : (Psi Fq F Ω hk).symm x ∈ PicBar0 Ω hk := by
    rw [mem_PicBar0, degBar_Psi_symm]
    exact (mem_Pic0K _ _).1 hx
  obtain ⟨z, -, hz⟩ := pic0Bar_divisible Fq F Ω hk l hlq n _ h0
  exact ⟨Psi Fq F Ω hk z, by rw [← map_nsmul, hz, AddEquiv.apply_symm_apply]⟩

end Pic

end RamanujanPetersson.CupDuality


end

-- ===== S4.Def_RP_EtArtinVan_ClDiv =====
section

/-!
# S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is

For a function field `F / K(x)` over an algebraically closed `K`:
* `count_spanSingleton`: the `v`-adic count of the principal fractional ideal `(f)` is `ord_v f`;
* `classGroup_pow_surj`: if every class of `Pic⁰(F / K)` is `d`-divisible, so is every class of
  `ClassGroup (Rfin K F)` (the class of `I` comes from `Σ count_v(I)·v − deg·∞` in `Pic⁰`);
* `pow_surj_of_mulEquiv`, `classGroup_pow_surj_of_ringEquiv`: divisibility moves along ring isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace RamanujanPetersson.EtArtinVan.ClDiv

open RamanujanPetersson.Places (Rfin Rinf Place Divisor)
open RamanujanPetersson.JacComplete (PicK Pic0K clsK PrincK)

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- The count of a principal fractional ideal is the order. -/
theorem count_spanSingleton (v : HeightOneSpectrum (Rfin K F)) {f : F} (hf : f ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (Rfin K F)⁰ f) = Places.ord v f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rfin K F) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hB : algebraMap (Rfin K F) F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Rfin K F) F)).2 hb0
  have hA : algebraMap (Rfin K F) F a ≠ 0 := by
    intro h0; rw [h0, zero_div] at hf; exact hf rfl
  have ha0 : a ≠ 0 := by rintro rfl; exact hA (map_zero _)
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← FractionalIdeal.spanSingleton_inv,
    FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hA)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hB)),
    FractionalIdeal.count_inv, ← FractionalIdeal.coeIdeal_span_singleton,
    ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe F v (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]),
    FractionalIdeal.count_coe F v (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]),
    ← div_eq_mul_inv, PlacesK.ord_div v hA hB, PlacesK.ord_algebraMap v ha0,
    PlacesK.ord_algebraMap v hb0, sub_eq_add_neg]
  rfl

end RamanujanPetersson.EtArtinVan.ClDiv


end

-- ===== S4.Def_RP_EtArtinVan_Desc3 =====
section

/-!
# S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`

* generic: `isIntegral_of_pow_eq_self`, `exists_pow_eq_self`, `exists_algebraMap_eq_of_isIntegral`,
  `integralClosureEquiv` (integral closures along compatible ring isomorphisms);
* `kbar_eq_range`: `k̄ = alg. closure of KF in Ω` is the image of `k`; `sigmaK : k ≃+* k̄`;
* `mem_Fbar_iff`: `F̄ = Fun · k̄` and `L` have the same elements of `Ω`;
* the final `classGroup_div` is in `Desc4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

/-- An element with `z ^ N = z`, `N ≥ 2`, is integral over any field. -/
theorem isIntegral_of_pow_eq_self {K A : Type*} [Field K] [CommRing A] [Algebra K A] {z : A} {N : ℕ}
    (hN : 2 ≤ N) (h : z ^ N = z) : IsIntegral K z := by
  refine ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < N)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, h, sub_self]

/-- An element integral over a finite field satisfies `z ^ N = z` for some `N ≥ 2`. -/
theorem exists_pow_eq_self {K A : Type*} [Field K] [Fintype K] [Field A] [Algebra K A] {z : A}
    (hz : IsIntegral K z) : ∃ N, 2 ≤ N ∧ z ^ N = z := by
  haveI : FiniteDimensional K K⟮z⟯ := adjoin.finiteDimensional hz
  haveI : Finite K⟮z⟯ := Module.finite_of_finite K
  letI : Fintype K⟮z⟯ := Fintype.ofFinite _
  refine ⟨Fintype.card K⟮z⟯, Fintype.one_lt_card, ?_⟩
  have h := FiniteField.pow_card (⟨z, mem_adjoin_simple_self K z⟩ : K⟮z⟯)
  exact congrArg Subtype.val h

/-- Over an algebraically closed `k`, an integral element is in the image of `k`. -/
theorem exists_algebraMap_eq_of_isIntegral {k A : Type*} [Field k] [IsAlgClosed k] [Field A] [Algebra k A]
    {z : A} (hz : IsIntegral k z) : ∃ c, algebraMap k A c = z := by
  haveI : FiniteDimensional k k⟮z⟯ := adjoin.finiteDimensional hz
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮z⟯)).2
    ⟨z, mem_adjoin_simple_self k z⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- Integral closures along compatible ring isomorphisms. -/
noncomputable def integralClosureEquiv {R₁ R₂ S₁ S₂ : Type*} [CommRing R₁] [CommRing R₂] [CommRing S₁]
    [CommRing S₂] [Algebra R₁ S₁] [Algebra R₂ S₂] (φ : R₁ ≃+* R₂) (e : S₁ ≃+* S₂)
    (h : (algebraMap R₂ S₂).comp φ.toRingHom = e.toRingHom.comp (algebraMap R₁ S₁)) :
    integralClosure R₁ S₁ ≃+* integralClosure R₂ S₂ :=
  have h' : (algebraMap R₁ S₁).comp φ.symm.toRingHom = e.symm.toRingHom.comp (algebraMap R₂ S₂) := by
    ext r
    have := congrArg (fun f => e.symm (f (φ.symm r))) h
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at this
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact this.symm
  { toFun := fun a => ⟨e a.1, IsIntegral.map_of_comp_eq φ.toRingHom e.toRingHom h a.2⟩
    invFun := fun b => ⟨e.symm b.1, IsIntegral.map_of_comp_eq φ.symm.toRingHom e.symm.toRingHom h' b.2⟩
    left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
    right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
    map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1)
    map_add' := fun a b => Subtype.ext (map_add e a.1 b.1) }

section Main

section Fixed

end Fixed

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E] [DecidableEq (RatFunc E)]

theorem coe_algebraMap_L (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (p : k[X]) :
    ((algebraMap k[X] L p : L) : AlgebraicClosure (RatFunc k)) =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (RatFunc k) p) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtH2W_Red =====
section

/-!
# S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart

`j : U ⟶ X` an open immersion, `N` on `U`, `I = Injective.under N`, `pushπ = j_*(I ⟶ I/N)`.
* **`epi_pushπ_of_bdry`**: `j_* I ⟶ j_* (I/N)` is epi once it is epi on the stalks at the points outside `j(U)`
  (inside, `ParSuf.epi_push_stalk_range`);
* **`epi_stalk_push_of_chart`**: for an open immersion `c : V ⟶ X` and `t : V`, the stalk map of `j_* φ` at `c t` is
  epi once the stalk map of `j'_*(i^* φ)` at `t` is (`j' = fst : V ×_X U ⟶ V`, `i = snd`; `PushBC.stkBC`,
  `SpNat.stkBC_natural`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **`R¹j_* N = 0` from the boundary**: `j_* I ⟶ j_* (I/N)` is epi when its stalks at the points outside `j(U)`
are. -/
theorem epi_pushπ_of_bdry (N : EtSh Λ U)
    (hb : ∀ x : X, x ∉ Set.range j → Epi (((geomPtAt x).stalkF Λ).map (LerayG.pushπ (push j Λ) N))) :
    Epi (LerayG.pushπ (push j Λ) N) := by
  rw [epi_iff_stalk]
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx
    exact ParSuf.epi_push_stalk_range j (cokernel.π (Injective.ι N)) u inferInstance
  · exact hb x hx

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Bdry =====
section

/-!
# S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k`, `G` lisse on
`A¹`. Write `c∞ = p1Chart k ∞ : A¹ ⟶ P¹` (the chart at infinity), `t∞ = p1Pt k ∞` (its origin),
`j' = fst : A¹ ×_{P¹} A¹ ⟶ A¹` and `i = snd` (the punctured chart).
* **`hc2_eq_zero_of_chart`**: if the stalk map at `t∞` of `j'_* i^*(I ⟶ I/G)` is epi then `H²_c(A¹, G) = 0`
  (`epi_pushπ_of_bdry`: the boundary of `j` is `{∞}` (`P1.mem_range_chartA1_iff`); `epi_stalk_push_of_chart`;
  `hc2_eq_zero_of_epi`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k] [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime]

/-- The local condition at `∞` (`R¹j_* G = 0` at `∞`), on the chart at infinity. -/
def LocInf (G : EtSh Λ (A1 k)) : Prop :=
  Epi (((geomPtAt (PushBC.p1Pt k (P1.infPt k))).stalkF Λ).map
    ((push (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).map
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).map (cokernel.π (Injective.ι G)))))

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ChLift =====
section

/-!
# S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
* `pb_shortExact`: pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact;
* `spInv_natural`, `spInv_oneStalk`: the specialisation `F_t̄ → F_η̄` is natural and keeps `1`;
* `FixLift`: `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`;
* `exists_lift_of_inv`: `(j_* g)_t̄` hits `x` once an `II`-fixed generic vector maps to `sp x` (`RelFull.stalkEquiv`);
* **`exists_lift_of_fix`** (LOC-CRIT): for `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`, if every
  lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`;
  `exists_lift_of_fix'`: the same for any `c : Λ_{Spec A} ⟶ j_* Q`; `gg_eq_ofSec`: global germs are images of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull

section PB

variable {C : Type*} [Category C] [Abelian C]

/-- Pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact. -/
theorem pb_shortExact {S : ShortComplex C} (hS : S.ShortExact) {Y : C} (s : Y ⟶ S.X₃) :
    (ShortComplex.mk (pullback.lift S.f 0 (by rw [S.zero, zero_comp]) : S.X₁ ⟶ pullback S.g s)
      (pullback.snd S.g s) (pullback.lift_snd _ _ _)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hm : Mono (pullback.lift S.f 0 (by rw [S.zero, zero_comp]) : S.X₁ ⟶ pullback S.g s) :=
    mono_of_mono_fac (pullback.lift_fst _ _ _)
  have he : Epi (pullback.snd S.g s) := inferInstance
  refine ShortComplex.ShortExact.mk' ?_ hm he
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {W} k hk => hS.exact.lift (k ≫ pullback.fst _ _) ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm' => ?_))
  · show (k ≫ pullback.fst _ _) ≫ S.g = 0
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have : k ≫ pullback.snd _ _ = 0 := hk
    rw [this, zero_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact hS.exact.lift_f _ _
    · simp only [Category.assoc, pullback.lift_snd, comp_zero]
      exact hk.symm
  · rw [← cancel_mono S.f, hS.exact.lift_f, ← hm']
    simp only [Category.assoc, pullback.lift_fst]

end PB

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- The global germ of `q` is the image of `1` under `ofSec q`. -/
theorem gg_eq_ofSec {Y : Scheme.{0}} (y : Y) {F : EtSh Λ Y} (q : F.obj.obj (op (etId Y))) :
    GGerm.gg (geomPtAt y) F q = (((geomPtAt y).stalkF Λ).map (PtSec.ofSec q)).hom (oneStalk Λ y) := by
  rw [SpOne.oneStalk_gg, GGerm.map_gg]
  exact congrArg _ (PtSec.sc_ofSec q).symm

/-- The specialisation map is natural. -/
theorem spInv_natural {F F' : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ F') (x : stalk Λ F t) :
    (spInv k A t ht F' ((((geomPtAt t).stalkF Λ).map φ).hom x) : stalk Λ F' (GenBr.genPt A)) =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ).hom (spInv k A t ht F x) := by
  rw [spInv_apply, spInv_apply]
  exact congrArg (fun ψ => ModuleCat.Hom.hom ψ x)
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).naturality φ)

/-- The specialisation map keeps `1`. -/
theorem spInv_oneStalk :
    (spInv k A t ht (unitSh Λ (Spec (CommRingCat.of A))) (oneStalk Λ t) :
      stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (GenBr.genPt A)) = oneStalk Λ (GenBr.genPt A) := by
  rw [spInv_apply, SpOne.oneStalk_gg, SpOne.oneStalk_gg]
  exact GGerm.sheafFiber_gg _ _ _

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`. -/
def FixLift {P : EtSh Λ U} (g : P ⟶ unitSh Λ U) : Prop :=
  ∃ w' ∈ invII A t ((push j Λ).obj P),
    (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map g)).hom w' =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A))

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Tr =====
section

/-!
# S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs

For an etale `V ⟶ X`, a point `v` of `V` with `Gal (V.hom v)` trivial and a lift `b` of the geometric point at
`V.hom v` sitting over `v`:
* **`germ_eq_resTrIsoE`**: the germ at `b` of `z ∈ F(V)` is `resTrIsoE` of the global germ of `resSec F V z` at `v`;
* **`germ_mem_range`**: hence the germ lies in the image of `φ_{V.hom v}` once the global germ lies in the image of
  `(V.hom^* φ)_v` (`resTrIsoE_natural_apply`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- The germ at a lift `b` over `v` of a section over `V` is the transported global germ at `v`. -/
theorem germ_eq_resTrIsoE (F : EtSh Λ X) (V : X.Etale) [Etale V.hom] (v : V.left)
    [Subsingleton (Gal (V.hom v))] (b : (geomPtAt (V.hom v)).point.fiber.obj V)
    (hb : Cech.fpt (V.hom v) b = v) (z : F.obj.obj (op V)) :
    ((geomPtAt (V.hom v)).point.toPresheafFiber V b F.obj).hom z =
      (GalTrE.resTrIsoE V.hom v Λ F).hom.hom
        (GGerm.gg (geomPtAt v) ((res V.hom Λ).obj F) (EtFinite.resSec F V z)) := by
  let t' : GeomPt X := (geomPtAt v).map V.hom
  let c' : t'.point.fiber.obj V :=
    t'.point.fiber.map (EtPBC.EtMV.etCompTop V).hom (liftX V.hom (geomPtAt v) (geomPtAt v).top)
  have h1 : (resFib V.hom (geomPtAt v) Λ F).hom
      (GGerm.gg (geomPtAt v) ((res V.hom Λ).obj F) (EtFinite.resSec F V z)) =
        (t'.point.toPresheafFiber V c' F.obj).hom z := by
    have h2 := resFib_germ V.hom (geomPtAt v) Λ F (etId V.left) (geomPtAt v).top (EtFinite.resSec F V z)
    have h4 := congrArg (fun φ => ModuleCat.Hom.hom φ z)
      (t'.point.toPresheafFiber_w (EtPBC.EtMV.etCompTop V).hom
        (liftX V.hom (geomPtAt v) (geomPtAt v).top) F.obj)
    exact h2.trans h4
  have hfa : Cech.fpt (V.hom v) ((GPtIso.ptIso (GalTrE.eE V.hom v)).inv.hom.app V c') = v := by
    have h6 : Cech.fpt (V.hom v) ((GPtIso.ptIso (GalTrE.eE V.hom v)).inv.hom.app V c') = (geomPtAt v).pt
        ((show Spec (CommRingCat.of (geomPtAt (V.hom v)).Ω) ⟶ Spec (CommRingCat.of t'.Ω) from
          (GalTrE.eE V.hom v).inv.left) default) := rfl
    rw [h6, Subsingleton.elim ((show Spec (CommRingCat.of (geomPtAt (V.hom v)).Ω) ⟶
      Spec (CommRingCat.of t'.Ω) from (GalTrE.eE V.hom v).inv.left) default) default]
    exact center_geomPtAt v
  have hbb : b = (GPtIso.ptIso (GalTrE.eE V.hom v)).inv.hom.app V c' :=
    Cech.fiber_eq_of_pt _ b _ (hb.trans hfa.symm)
  rw [GalTrE.resTrIsoE_hom]
  refine Eq.trans ?_ (congrArg ((ptIsoSheafFiber Λ (GPtIso.ptIso (GalTrE.eE V.hom v))).inv.app F).hom h1).symm
  rw [hbb]
  exact (EtFinite.germ_ptHom (GPtIso.ptIso (GalTrE.eE V.hom v)).inv F V c' z).symm

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Chart =====
section

/-!
# S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains

`B` etale over `k[X]` (`k` a field):
* `algebraMap_mem_nonZeroDivisors`, `algebraMap_injective`: `B` is flat, so nonzero polynomials stay regular;
* `comap_eq_bot_of_minimal`: minimal primes of `B` lie over `0`;
* **`isDomain_of_uniq`**: if only one prime of `B` lies over `0` (`GenPt.exists_chart_lift`), `B` is a domain
  (`B` is reduced, `EtKum.isReduced_of_loc`);
* **`isDedekindDomain_of_uniq`**: then `B` is a Dedekind domain (`EtDed.isDedekindDomain_of_unramified`).
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

variable (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]

/-- A nonzero polynomial is a nonzerodivisor of the flat algebra `B`. -/
theorem algebraMap_mem_nonZeroDivisors {a : k[X]} (ha : a ≠ 0) : algebraMap k[X] B a ∈ nonZeroDivisors B := by
  have hreg : IsSMulRegular B a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  have h1 : ∀ x : B, algebraMap k[X] B a * x = 0 → x = 0 := fun x hx =>
    hreg (by show a • x = a • (0 : B); rw [Algebra.smul_def, hx, smul_zero])
  exact (mem_nonZeroDivisors_iff).2 ⟨h1, fun x hx => h1 x (by rw [mul_comm]; exact hx)⟩

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

/-- Preimages under `Φ (F₁ f)` from preimages under `Φ (F₂ f)`, along `α : F₁ ≅ F₂`. -/
theorem exists_pre_of_natIso {D C : Type*} [Category D] [Category C] {Λ : Type} [CommRing Λ]
    (Φ : C ⥤ ModuleCat.{0} Λ) {F₁ F₂ : D ⥤ C} (α : F₁ ≅ F₂) {X Y : D} (f : X ⟶ Y) (z : Φ.obj (F₁.obj Y))
    (h : ∃ y, (Φ.map (F₂.map f)).hom y = (Φ.map (α.hom.app Y)).hom z) :
    ∃ y, (Φ.map (F₁.map f)).hom y = z := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(Φ.map (α.inv.app X)).hom y, ?_⟩
  have e : α.inv.app X ≫ F₁.map f = F₂.map f ≫ α.inv.app Y := (α.inv.naturality f).symm
  have e2 := congrArg (fun φ => (Φ.map φ).hom y) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e2
  rw [e2, hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Φ.map_comp, Iso.hom_inv_id_app, Φ.map_id,
    ModuleCat.hom_id, LinearMap.id_apply]

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- The structure map `Spec B ⟶ A¹` of an etale chart (codomain stated as `A¹`). -/
def chMap (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B] : Spec (CommRingCat.of B) ⟶ A1 k :=
  (LT.specEt k[X] B).hom

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPl =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form

For `A → B` injective with `g := Spec.map (A → B)` étale, `g (genPt B) = genPt A` (`gM_genPt`). The composite
`EE : Ω_A ≃+* Ω_B` of the identifications behind `conj` (`GenPt.sepE`), `GalTrE.sepE` and the point transport
`sepCongr` is `A`-linear (`EE_algebraMap`, from the `Over`-isomorphisms of geometric points and faithfulness of
`Spec`). `phi := galCongr ∘ galTrE g (genPt B) : Gal(genPt B) →* Gal(genPt A)` satisfies
`conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE` (`conj_phi`); it is injective (`phi_injective`), and every `ρ` whose
`EE`-conjugate fixes `B` is in its range (`exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPl

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac

section Congr

universe u

variable {X : Scheme.{u}}

/-- Transport of separable closures of residue fields along an equality of points. -/
def sepCongr {y y' : X} (h : y = y') :
    SeparableClosure (X.residueField y) ≃+* SeparableClosure (X.residueField y') := by
  subst h
  exact RingEquiv.refl _

/-- Transport of Galois groups along an equality of points. -/
def galCongr {y y' : X} (h : y = y') : Gal y ≃* Gal y' := by
  subst h
  exact MulEquiv.refl _

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/-- The chart map `Spec B → Spec A`. -/
abbrev gM : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))

variable [Etale (gM A B)]

theorem conj_injective {τ τ' : Gal (GenBr.genPt A)} (h : ∀ x, GenPt.conj A τ x = GenPt.conj A τ' x) : τ = τ' := by
  refine AlgEquiv.ext fun w => ?_
  have := h (GenPt.sepE A w)
  change GenPt.sepE A (τ ((GenPt.sepE A).symm (GenPt.sepE A w))) =
    GenPt.sepE A (τ' ((GenPt.sepE A).symm (GenPt.sepE A w))) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact (GenPt.sepE A).injective this

theorem four {R1 R2 R3 R4 R5 : CommRingCat.{0}} (f1 : R1 ⟶ R2) (f2 : R2 ⟶ R3) (f3 : R3 ⟶ R4) (f4 : R4 ⟶ R5)
    {X : Scheme.{0}} (p1 : Spec R1 ⟶ X) (p2 : Spec R2 ⟶ X) (p3 : Spec R3 ⟶ X) (p4 : Spec R4 ⟶ X) (p5 : Spec R5 ⟶ X)
    (h1 : Spec.map f1 ≫ p1 = p2) (h2 : Spec.map f2 ≫ p2 = p3) (h3 : Spec.map f3 ≫ p3 = p4)
    (h4 : Spec.map f4 ≫ p4 = p5) : Spec.map (f1 ≫ f2 ≫ f3 ≫ f4) ≫ p1 = p5 := by
  simp only [Spec.map_comp, Category.assoc, h1, h2, h3, h4]

theorem inv_sq {R1 R2 : CommRingCat.{0}} (f : R2 ⟶ R1) (g : R1 ⟶ R2) (hfg : g ≫ f = 𝟙 _) {X : Scheme.{0}}
    (p : Spec R1 ⟶ X) (q : Spec R2 ⟶ X) (h : Spec.map g ≫ p = q) : Spec.map f ≫ q = p := by
  rw [← h, ← Category.assoc, ← Spec.map_comp, hfg, Spec.map_id, Category.id_comp]

/-- A ring endomorphism of `Ω_B` fixing `B` fixes `κ0 B`. -/
theorem fix_κ0 (f : SeparableClosure (κ0 B) →+* SeparableClosure (κ0 B))
    (hf : ∀ b : B, f (algebraMap B (SeparableClosure (κ0 B)) b) = algebraMap B (SeparableClosure (κ0 B)) b)
    (c : κ0 B) : f (algebraMap (κ0 B) (SeparableClosure (κ0 B)) c) = algebraMap (κ0 B) (SeparableClosure (κ0 B)) c := by
  obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective (A := B) c
  rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hf, hf]

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_IFix =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood

`T` an integrally closed domain over `A`, `R'` standard étale over `A`, `O` a local domain with `A`-algebra maps
`α : T → O` (injective) and `β : R' → O`. If `τ : T ≃ₐ[A] T` moves every element into `α⁻¹(𝔪_O)` (an inertia
element at that prime), then `τ ⊗ 1` preserves the kernel of `α ⊗ β : T ⊗[A] R' → O` (unibranch property:
both kernels are primes over `(0)` below `α⁻¹ ⊗ β⁻¹ (𝔪_O)`). Consequence `fix_of_eq`: if `α x = β r` then
`τ x = x`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtH2W.IFix

open RamanujanPetersson.EtSheaves

variable {A T R' O : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra A T]
  [CommRing R'] [Algebra A R'] [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra A O]

/-- The map `α ⊗ β : T ⊗[A] R' → O`. -/
abbrev mu (α : T →ₐ[A] O) (β : R' →ₐ[A] O) : T ⊗[A] R' →ₐ[A] O :=
  Algebra.TensorProduct.lift α β (fun _ _ => Commute.all _ _)

end RamanujanPetersson.EtH2W.IFix

end

end

-- ===== S4.Def_RP_EtH2W_IFld =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)

`B` an `A`-algebra with `A → B → Ω` (`Ω` a field algebraic over `A`), `PB` a prime of `integralClosure B Ω` and
`Q := PB ∩ integralClosure A Ω`. Assume `B_f` is standard étale over `A` for some `f ∉ PB` and that every element of
`integralClosure A Ω` is congruent modulo `PB` to an element of `A` (residue field of the base point algebraically
closed). Then every `A`-automorphism `ρ` of `Ω` stabilizing `Q` fixes `B` pointwise (`fix_of_stab`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtH2W.IFld

open RamanujanPetersson.EtCompact.SpecLift

variable {A B Ω : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [Field Ω] [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω]

/-- The inclusion `integralClosure A Ω → integralClosure B Ω`. -/
def eT : integralClosure A Ω →ₐ[A] integralClosure B Ω where
  toFun x := ⟨(x : Ω), IsIntegral.tower_top (R := A) (A := B) x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' a := Subtype.ext (by
    show algebraMap A Ω a = ((algebraMap A (integralClosure B Ω) a : integralClosure B Ω) : Ω)
    rw [IsScalarTower.algebraMap_apply A B (integralClosure B Ω)]
    exact IsScalarTower.algebraMap_apply A B Ω a)

/-- `galB ρ` as an automorphism. -/
def galE (ρ : Ω ≃ₐ[A] Ω) : integralClosure A Ω ≃ₐ[A] integralClosure A Ω :=
  AlgEquiv.ofAlgHom (galB ρ) (galB ρ.symm)
    (AlgHom.ext fun x => Subtype.ext (by simp [galB_coe]))
    (AlgHom.ext fun x => Subtype.ext (by simp [galB_coe]))

end RamanujanPetersson.EtH2W.IFld

end

end

-- ===== S4.Def_RP_EtH2W_IStab =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs

For `A → B` injective and étale, `v ∈ Spec B`, put `QA := fA⁻¹ (PP B v)`, a prime of `integralClosure A Ω_A`
over `gM v` (`QA_comap`), where `fA x = EE x`. Then `phi` maps `II B v` into the stabilizer of `QA`
(`phi_mem_stab`), and, when every element of `integralClosure B Ω_B` is congruent mod `PP B v` to an element
of `A` (trivial residue extension), every element of that stabilizer is in the range of `phi`
(`exists_phi_of_stab`, through `IFld.fix_of_stab` and `IPl.exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IStab

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/-- The `A`-algebra structure on `Ω_B` through `B`. -/
abbrev algAB : Algebra A (GenPt.genS B).Ω := ((algebraMap B (GenPt.genS B).Ω).comp (algebraMap A B)).toAlgebra

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

theorem isAlg_A : Algebra.IsAlgebraic A (GenPt.genS A).Ω := by
  have : Algebra.IsAlgebraic A (κ0 A) := IsLocalization.isAlgebraic (κ0 A) (nonZeroDivisors A)
  exact Algebra.IsAlgebraic.trans A (κ0 A) (SeparableClosure (κ0 A))

end RamanujanPetersson.EtH2W.IStab

end

end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

variable (A : Type) [CommRing A] [IsDomain A]

/-- `Ω_A` as a `κ0`-algebra. -/
instance algKS : Algebra (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω :=
  (inferInstance : Algebra (EtCompact.GenFrac.κ0 A) (SeparableClosure (EtCompact.GenFrac.κ0 A)))

end Cnj

section Pw

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AuxSheaf_Tw =====
section

/-!
# S4-AuxSheaf L2a: twisting a `Λ`-representation by a character

`twistL ρ χ : g ↦ χ g • ρ g` for a multiplicative character `χ : G →* Λ`; this is the
`Λ`-coefficient form of `Swan.twist` (`twistL_units`). It carries equivariant maps to equivariant
maps, its kernel contains `ker ρ ⊓ ker χ` (so it is open when both are), and `ρ ⊗ scalRep χ`
is identified with `twistL ρ χ` through `V ⊗ Λ ≃ V` (`isEquivariant_rid`), where `scalRep χ` is
the rank-one representation `g ↦ (χ g * ·)` (the shape of `ArtinSchreier.lpsi`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.AuxSheaf

open CurveCoh

section Tw

variable {G Λ V : Type} [Group G] [CommRing Λ] [AddCommGroup V] [Module Λ V]

/-- The twist of `ρ` by the character `χ : G →* Λ`: `g ↦ χ g • ρ g`. -/
def twistL (ρ : Representation Λ G V) (χ : G →* Λ) : Representation Λ G V where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    rw [smul_mul_smul_comm]

end Tw

section Prod

variable {G G1 G2 : Type} [Group G] [Group G1] [Group G2] (π1 : G →* G1) (π2 : G →* G2)

/-- The joint image `σ ↦ (π₁ σ, π₂ σ)` onto its range (the Galois group of a composite cover). -/
abbrev prodR : G →* (π1.prod π2).range := (π1.prod π2).rangeRestrict

/-- The first projection from the joint image. -/
abbrev prFst : (π1.prod π2).range →* G1 := (MonoidHom.fst G1 G2).comp (Subgroup.subtype _)

/-- The second projection from the joint image. -/
abbrev prSnd : (π1.prod π2).range →* G2 := (MonoidHom.snd G1 G2).comp (Subgroup.subtype _)

end Prod

end RamanujanPetersson.AuxSheaf


end

-- ===== S4.Def_RP_AuxSheaf_Cmp =====
section

/-!
# S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`

For `M₁, M₂ ≤ maxUnram` (finite Galois over `K = F_q(T)`), the joint restriction
`cmpPi : π₁ → range (res₁ × res₂)` has kernel the fixing subgroup of `M₁ ⊔ M₂`
(`cmpPi_eq_one_iff`, the `hπM` input of GOS-C's `k4_h1c` for `Mf := M₁ ⊔ M₂`), is onto and has
open kernel. `restrict_sup` is the field-theory step `restrict (M₁ ⊔ M₂) = restrict M₁ ⊔ restrict M₂`.
-/

set_option autoImplicit false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS

/-- Restriction to an intermediate field commutes with `⊔`. -/
theorem restrict_sup {K L : Type} [Field K] [Field L] [Algebra K L] {E M1 M2 : IntermediateField K L}
    (h1 : M1 ≤ E) (h2 : M2 ≤ E) (h : M1 ⊔ M2 ≤ E) :
    IntermediateField.restrict h = IntermediateField.restrict h1 ⊔ IntermediateField.restrict h2 := by
  apply IntermediateField.lift_injective E
  rw [IntermediateField.lift_sup, IntermediateField.lift_restrict, IntermediateField.lift_restrict,
    IntermediateField.lift_restrict]

section Cmp

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

theorem isOpen_ker_resPt {M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
    [FiniteDimensional (RatFunc Fq) M] [IsGalois (RatFunc Fq) M]
    (hM : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    IsOpen ((resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hM).ker :
      Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) := by
  have h : ((resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hM).ker :
      Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) = (IntermediateField.restrict hM).fixingSubgroup := by
    ext σ
    exact resPt_eq_one_iff Fq hM σ
  rw [h]
  have : FiniteDimensional (RatFunc Fq) (IntermediateField.restrict hM) :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hM).toLinearEquiv
  exact IntermediateField.fixingSubgroup_isOpen _

end Cmp

end RamanujanPetersson.AuxSheaf


end

-- ===== S4.Def_RP_JLine_Sys =====
section

/-!
# From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)

A compatible family of matrix representations `ρ n : π₁(U) →* GL_r(Λ n)` whose `n`-th member is trivial on the
subgroup fixing a finite unramified Galois extension `L n` (increasing in `n`) descends to a `LisseSys`:
`cover n = coverOf (L n)`, `ρ' n (σ|_{L n}) = ρ n σ`, transition maps by inclusion/restriction. The level Frobenius
matrices are `ρ n σ` for any `σ ∈ π₁` restricting to `frobAt Q`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Res

variable (K : Type) [Field K]

/-- Restriction `Gal(L₂/K) → Gal(L₁/K)` for subextensions `L₁ ≤ L₂` of `K̄/K`, `L₁` normal. -/
noncomputable def resLE {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂) [Normal K L₁] :
    (L₂ ≃ₐ[K] L₂) →* (L₁ ≃ₐ[K] L₁) :=
  letI : Algebra L₁ L₂ := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K L₁ L₂ := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  AlgEquiv.restrictNormalHom L₁

end Res

section Pi1

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem le_maxUnram {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) :
    L ≤ maxUnram A K := by
  rw [maxUnram_eq_sSup]
  exact le_sSup hL

end Pi1

section Cover

end Cover

section Sys

namespace GalSys

end GalSys

end Sys

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_GOS_C_K4 =====
section

/-!
# S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)

Generic part (any `ρ = τ ∘ π`, geometric group `Γ`, boundary inertia `I_s`):
* `subsingleton_h2c_of_wild`: if a subgroup `W ≤ π(Γ)` has `M_W = 0`, then `H²_c = M_Γ = 0`;
* `bdryInv_eq_bot_of_wild`, `h1cToH1_injective_of_bdryInv`: no inertia invariants at the boundary (e.g. a subgroup
  `W_s ⊆ π(I_s ∩ Γ)` with `M^{W_s} = 0`) makes `H¹_c → H¹` injective;
* `h1cToH1_surjective_of_par`, `h1cEquivH1`: with `H¹_par = H¹` (the local `H¹(I_s ∩ Γ, M)` vanish) it is an iso.
On `𝔸¹` (`K = 𝔽_q(x)`), from `gos_A1`: **`k4_h1c`**: `H²_c = 0` and `Sw_∞ = N dim M` give `h¹_c = (N - 1) dim M`;
**`k4`** bundles the three statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Gen

end Gen

theorem h1c_alg {h2 h1 dM : ℕ} {sw : ℚ} (h : (h2 : ℚ) - h1 = dM - sw) (h0 : h2 = 0) :
    (h1 : ℚ) = sw - dM := by
  subst h0
  push_cast at h
  linarith

section K4

end K4

end

end RamanujanPetersson.GOS


end


