-- Prove2me | Definitions.hex_8e.hex_9b.Def_RPLib_FX_AuxSheaf_001
-- name    : RPLib_FX_AuxSheaf_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:38:31.108266+00:00
-- url     : https://prove2.me/theorems/8e9b6396-2c83-5c2f-84d3-1ada3d39bb2c
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 001
-- statement:
--   File 001 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_Swan_Herb`: S4-Swan (K2), part 1: ramification functions, lower and upper numbering, the Herbrand function
--   * `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
--   * `S4.Def_RP_Swan_Brk`: S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations
--   * `S4.Def_RP_Swan_Slope1a`: S4-Swan (K2), part 28: slope-1 local structure (abstract part)
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
--   * `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--   * `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
--   * `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
--   * `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
--   * `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
--   * `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
--   * `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
import Definitions.hex_8e.hex_63.Def_RPLib_FX_Lisse2D_074

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 001

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_Swan_Herb`: S4-Swan (K2), part 1: ramification functions, lower and upper numbering, the Herbrand function
* `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
* `S4.Def_RP_Swan_Brk`: S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations
* `S4.Def_RP_Swan_Slope1a`: S4-Swan (K2), part 28: slope-1 local structure (abstract part)
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
* `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
* `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
* `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
* `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
* `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
* `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
* `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
-/

set_option autoImplicit false

-- ===== S4.Def_RP_GalCover =====
section

/-!
# S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

namespace GalCover

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-! ## Constants, the geometric subgroup, Frobenius on constants -/

section Constants

end Constants

/-! ## Morphisms of covers -/

/-- A morphism of covers `C' → C` over `A` (a tower `B ⊆ B'`) with the surjection of groups. -/
structure CoverHom (C C' : GalCover A) where
  ringHom : C.B →ₐ[A] C'.B
  grpHom : C'.G →* C.G
  surj : Function.Surjective grpHom
  equivariant : ∀ (g : C'.G) (b : C.B), ringHom (grpHom g • b) = g • ringHom b

/-! ## Etale Galois extensions have trivial inertia (bridge `ofEtale`) -/

section Etale

end Etale

end GalCover

/-! ## The etale fundamental group and the finite-quotient bridge -/

section Pi1

section Bridge

end Bridge

end Pi1

/-! ## Charts over other base rings: the infinity chart and boundary places (review R5) -/

namespace GalCover

section Charts

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

end CurveCharts

end GalCover

end RamanujanPetersson


end

-- ===== S4.Def_RP_EtSheaves_FV =====
section

/-!
# S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group

* `eqSh S a b`: for an etale sheaf `S` and families `a b : ι → (S ⟶ S)`, the subsheaf of sections `s` with
  `a i s = b i s` for all `i` (glued in `S`, membership by separatedness: `existsUnique_glueS`, `sep_eq`).
* For a Galois cover `C : GalCover A` (`π : Y = Spec B → X = Spec A`) and a representation `ρ` of `G` on `V`:
  `G` acts on `U ×_X Y` over `X` by `1 × σ_Y` (`tE`, natural in `U`), hence on `SV : U ↦ V_X(U ×_X Y)` (`aS`), and on
  values by `ρ(σ⁻¹)` (`th`, `bS`). `FV C Λ V ρ := eqSh (SV C Λ V) (aS C Λ V) (bS C Λ V ρ)`.
* `sec_tE`: `ι τ ≫ (1 × σ_Y) = ι (τ σ)`; `mem_FV_iff`: for `T` etale over `Y`, a section `s` of `V_X` over `T ×_X Y`
  lies in `F_V(T)` iff `s(τσ) = ρ(σ⁻¹) s(τ)` for all `σ τ`, where `s(τ)` is the restriction of `s` along `ι τ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqSh

universe u

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

variable (S : EtSh Λ Z) {ι : Type*} (a b : ι → (S ⟶ S))

/-- Its inclusion into `S`. -/
def eqι : eqSh S a b ⟶ S :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (eqSecSub S a b U.unop).subtype
      naturality := fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalSurj =====
section

/-!
# S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf

For `π₁ = Pi1 A K = Gal(K_U/K)` and a finite unramified Galois `L ⊆ K_U` with cover `C = coverOf L`:
* `resL_surjective`, `isOpen_ker_resL`: restriction `resL : π₁ ↠ Gal(L/K)` is onto with open kernel;
* `exists_resL_ker_le`: every open subgroup of `π₁` contains `ker resL` for some such `L`;
* `factorRep`: a representation `ρ'` of `π₁` with `ker resL ≤ ker ρ'` factors as `ρ ∘ resL` (`factorRep_resL`);
* `isOpen_ker_piRep`: for every `G`-module `V`, the `π₁`-representation `ρ ∘ resL` has open kernel;
* **`exists_lisse_of_rep`**: a representation of `π₁` on a finite `Λ`-module with open kernel is, up to
  isomorphism of the stalk, the Galois representation on the generic stalk `(F_V)_η̄` of the lisse sheaf `F_V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

variable {A K} (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

/-- The `π₁`-representation of `F_V` at the generic point: `ρ ∘ resL`. -/
abbrev piRep (ρ : Representation Λ (coverOf A K L hL).G V) : Representation Λ (Pi1 A K) V :=
  ρ.comp (resL A K L hL)

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_EssSurj =====
section

/-!
# S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations

`A` is a noetherian integrally closed domain with fraction field `K`, `η` the generic point of `Spec A`.
* `full`: every Galois-equivariant map of generic stalks `F_η̄ → G_η̄` (`G` lisse) is the stalk of a sheaf map;
* `fibRep`: the Galois action on the generic stalk of a lisse `F` factors through `π₁ = Pi1 A K`, with open kernel
  (`isOpen_ker_fibRep`);
* `nonempty_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic;
* **`essSurj`**: every lisse `F` is isomorphic to the sheaf `F_V` of its fibre representation `V = F_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.EssSurj

open GenBr TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Full

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on `Spec A` with equivariantly isomorphic generic stalks are isomorphic.** -/
theorem nonempty_iso_of_stalk {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v)) :
    Nonempty (F ≅ G) := by
  have hinv : ∀ (σ : Gal (genPt A)) (w : stalk Λ G (genPt A)),
      e.inv.hom (galRep Λ G (genPt A) σ w) = galRep Λ F (genPt A) σ (e.inv.hom w) := by
    intro σ w
    have h := he σ (e.inv.hom w)
    rw [iso_inv_hom_apply] at h
    rw [← h, iso_hom_inv_apply]
  obtain ⟨φ, hφ⟩ := full A hG e.hom.hom he
  obtain ⟨ψ, hψ⟩ := full A hF e.inv.hom hinv
  let s := geomPtAt (genPt A)
  have h1 : φ ≫ ψ = 𝟙 F := stalk_faithful hF hF.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show ((s.stalkF Λ).map ψ).hom (((s.stalkF Λ).map φ).hom v) = v
    rw [hφ, hψ]
    exact iso_hom_inv_apply Λ e v)
  have h2 : ψ ≫ φ = 𝟙 G := stalk_faithful hG hG.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    show ((s.stalkF Λ).map φ).hom (((s.stalkF Λ).map ψ).hom w) = w
    rw [hφ, hψ]
    exact iso_inv_hom_apply Λ e w)
  exact ⟨⟨φ, ψ, h1, h2⟩⟩

end Full

section Rep

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

end

end

-- ===== S4.Def_RP_EtCompact_LerayG2 =====
section

/-!
# S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`):
* **`H_push_one_eq_zero`**: `Ext¹(A, R F) = 0` when `Ext¹(B, F) = 0` (the edge `H¹(X, g_*F) ↪ H¹(Y, F)`);
* **`H_push_two_eq_zero'`**: `Ext²(A, R N) = 0` when `Ext²(B, -) = 0` and every `A`-section of `R¹R N` lifts to
  `R (I/N)` (no `R²R = 0` needed);
* **`H_push_three_eq_zero`**: `Ext³(A, R N) = 0` when moreover `Ext¹(A, R¹R N) = 0` and the sections of
  `R¹R (I/N)` lift.
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

end LerayG

open RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **`H¹(X, g_*F) = 0`** when `H¹(Y, F) = 0`. -/
theorem H_push_one_eq_zero (F : EtSh Λ Y) (h1 : ∀ e : H Λ F 1, e = 0) (e : H Λ ((push g Λ).obj F) 1) :
    e = 0 := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.H_push_one_eq_zero (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) F h1 e

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

variable {V X U : Scheme.{u}} (c : V ⟶ X) [IsOpenImmersion c] (j : U ⟶ X) (Λ : Type u) [CommRing Λ] (t : V)

/-- **`stkBC` is natural in the sheaf.** -/
theorem stkBC_natural {G G' : EtSh Λ U} (φ : G ⟶ G') :
    ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) ≫ (stkBC c j Λ G' t).hom =
      (stkBC c j Λ G t).hom ≫
        ((geomPtAt t).stalkF Λ).map ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ)) := by
  have e1 : ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) ≫
      (StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G') =
      (StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G) ≫
        ((geomPtAt t).stalkF Λ).map ((res c Λ).map ((push j Λ).map φ)) :=
    (StkTr.resStkIso c Λ t).inv.naturality ((push j Λ).map φ)
  have e2 : (res c Λ).map ((push j Λ).map φ) ≫ (pushResBC c j Λ).hom.app G' =
      (pushResBC c j Λ).hom.app G ≫ (push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ) :=
    (pushResBC c j Λ).hom.naturality φ
  change ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) ≫
      ((StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G') ≫
        ((geomPtAt t).stalkF Λ).map ((pushResBC c j Λ).hom.app G')) =
    ((StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G) ≫
        ((geomPtAt t).stalkF Λ).map ((pushResBC c j Λ).hom.app G)) ≫
      ((geomPtAt t).stalkF Λ).map ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ))
  rw [reassoc_of% e1, ← Functor.map_comp, e2, Functor.map_comp, Category.assoc]

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_PicDescent_E4 =====
section

/-!
# S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`

For a function field `F / Fq` with full constant field `K = constField Fq F` (`#K = q ^ d`, `d = [K : Fq]`,
`card_constField`), `F` is rebased as a function field over `K` with the same separating element `x`:
* instances `Algebra K[X] F` (`x ↦ xF Fq F`), `Algebra (RatFunc K) F`, the towers, `FunctionField K F`,
  `Algebra.IsSeparable (RatFunc K) F`; `xF_constField : xF K F = xF Fq F`;
* `constField_K : constField K F = ⊥` (`F / K` is geometrically connected),
  `exists_deg_one_K` (F. K. Schmidt over `K`), `finite_Pic0_K`;
so parts A–E apply over `K` with `q ^ d` in place of `q`; the `K`-Frobenius is `π ^ d` (`mem_Lc_K`).
Restated over `K`: `picBarEquivK`, `pic0BarEquivK`, `picBaseEquivK`, `pic0BaseEquivK`, `classNumber_barK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Rebase

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

noncomputable instance fintype_constField : Fintype (constField Fq F) :=
  @Fintype.ofFinite _ (Module.finite_of_finite Fq)

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- The generic point of `P¹` lies in every nonempty open. -/
theorem P1.genPt_mem_range {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] [Nonempty U] :
    P1.genPt k ∈ Set.range j := by
  by_contra h
  have hc : closure ({P1.genPt k} : Set (P1 k)) ⊆ (Set.range j)ᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 h) j.isOpenEmbedding.isOpen_range.isClosed_compl
  rw [P1.closure_genPt] at hc
  obtain ⟨t⟩ := (inferInstance : Nonempty U)
  exact hc (Set.mem_univ (j t)) ⟨t, rfl⟩

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_Swan_Herb =====
section

/-!
# S4-Swan (K2), part 1: ramification functions, lower and upper numbering, the Herbrand function

A *ramification function* on a group `G` (the inertia group of a totally ramified finite Galois extension of
discretely valued fields, so `G = G_0`) is `i : G → ℕ∞` with `i σ = ⊤ ↔ σ = 1`, `1 ≤ i σ`, the ultrametric
inequality `min (i σ) (i τ) ≤ i (σ τ)`, and invariance under inversion and conjugation (Serre, *Local Fields*
IV §1: `i_G(σ) = v_L(σ x - x)` for a generator `x` of the valuation ring).

* lower numbering `G_u = {σ | u + 1 ≤ i σ}` (`lower`), normal subgroups, `G_0 = G`;
* the Herbrand function, defined by Serre's sum formula (IV §3)
  `φ(m) = (1/|G|) ∑_σ min (i σ, m + 1) - 1` on `ℕ`; `φ(m+1) = φ(m) + |G_{m+1}|/|G|`, strictly monotone, unbounded;
* upper numbering `G^v = G_{ψ(v)}` with `ψ(v) = min {m | v ≤ φ m}` (`upper`), and
  `σ ∈ G^v ↔ v ≤ φ(i σ - 1)` for `σ ≠ 1` (`mem_upper`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace RamFn

variable {G : Type*} [Group G] (R : RamFn G)

/-! ## The Herbrand function -/

variable [Fintype G]

/-- `φ` is the lower-numbering sum `φ(m) = ∑_{1 ≤ u ≤ m} |G_u| / |G|`. -/
theorem phi_eq_sum (m : ℕ) :
    R.phi m = ∑ u ∈ Finset.range m, (Nat.card (R.lower (u + 1)) : ℚ) / Nat.card G := by
  induction m with
  | zero => rw [R.phi_zero, Finset.sum_range_zero]
  | succ m ih => rw [R.phi_succ, ih, Finset.sum_range_succ]

/-! ## Upper numbering -/

theorem upper_antitone : Antitone R.upper := fun v v' hv σ hσ => by
  by_cases h : σ = 1
  · rw [h]; exact Subgroup.one_mem _
  · rw [R.mem_upper h] at hσ ⊢; exact le_trans hv hσ

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_BdCmp =====
section

/-!
# S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`

* when `H^(m+1)(X, Q) = 0` for all `m`: **`cmp_surjective`** (degree `n + 1`), `cmp_injective` and **`cmpEquiv`**
  (degree `n + 2`).

(`cmp_injective_zero` and `h0Push` moved to `Def_RP_EtCompact_BdH0` in s36 to keep this file under the 150 user-s limit.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

section Acyclic

variable {j} {G : EtSh Λ U} (hQ : ∀ (m : ℕ) (e : H Λ (bdQ j G) (m + 1)), e = 0)

include hQ

/-- **`H^(n+1)(X, j_! G) → H^(n+1)(X, j_* G)` is surjective** when `Q` is acyclic. -/
theorem cmp_surjective (n : ℕ) : Function.Surjective (cmp j G (n + 1)) := by
  intro y
  obtain ⟨x, hx⟩ := bd_exact₂ j G (n + 1) y (hQ n _)
  exact ⟨(Hiso Λ (lshIso j G) (n + 1)).symm x, by rw [cmp_apply, AddEquiv.apply_symm_apply, hx]⟩

/-- `H^(n+2)(X, j_! G) → H^(n+2)(X, j_* G)` is injective when `Q` is acyclic. -/
theorem cmp_injective (n : ℕ) : Function.Injective (cmp j G (n + 2)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Hiso Λ (lshIso j G) (n + 2)).map_eq_zero_iff.1 ?_
  obtain ⟨z, hz⟩ := bd_exact₁ j G (n + 1) _ hx
  have hz' : bdδ j G (n + 1) z = Hiso Λ (lshIso j G) (n + 2) x := hz
  rw [← hz', hQ n z, map_zero]

end Acyclic

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_Swan_Brk =====
section

/-!
# S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations

Break conditions through the upper numbering (Katz, Gauss sums, Kloosterman sums and monodromy, 1.0-1.1):
* `BrkLE ρ x` : all breaks `≤ x` (`G^v` acts trivially for `v > x`);
* `BrkGT ρ x` : all breaks `> x` (`V^{G^v} = 0` for some `v > x`);
* `AllBrk ρ x` : all breaks equal `x`.
Results: every break is `≤ Sw` (`brkLE_swan`); `Sw = x dim V` when all breaks are `x > 0` (`swan_of_allBrk`);
twisting by a character `χ` with all breaks `x > Sw(ρ)` gives all breaks `x` (`allBrk_twist`, `swan_twist`,
Katz p.13), and then `V^{G_1} = 0` (totally wild) and the `G_1`-coinvariants vanish (`span_sub_eq_top`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module

namespace RamFn

variable {G : Type*} [Group G] [Fintype G] (R : RamFn G)

theorem upperIdx_phi (n : ℕ) : R.upperIdx (R.phi n) = n :=
  le_antisymm ((R.upperIdx_le_iff _ n).2 le_rfl) (R.phi_le_iff.1 ((R.upperIdx_le_iff _ _).1 le_rfl))

theorem upper_phi (n : ℕ) : R.upper (R.phi n) = R.lower n := by
  rw [upper, upperIdx_phi]

theorem one_le_upperIdx {x : ℚ} (hx : 0 < x) : 1 ≤ R.upperIdx x := by
  by_contra h
  have := (R.upperIdx_le_iff x 0).1 (by omega)
  rw [R.phi_zero] at this
  linarith

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- All breaks are `≤ x`. -/
def BrkLE (x : ℚ) : Prop := ∀ v : ℚ, x < v → fixd ρ (R.upper v) = ⊤

/-- `χ` has all breaks `x`: trivial on `G^v` for `v > x`, nontrivial on `G^x`. -/
def ChiAllBrk (χ : G →* kˣ) (x : ℚ) : Prop :=
  (∀ v : ℚ, x < v → ∀ σ ∈ R.upper v, χ σ = 1) ∧ ∃ σ ∈ R.upper x, χ σ ≠ 1

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_Slope1a =====
section

/-!
# S4-Swan (K2), part 28: slope-1 local structure (abstract part)

* `mem_of_map_eq_one`: a homomorphism `Φ : G → Fq` mapping `U` onto `Fq` and killing `W ≤ U` with `|U/W| ≤ q`
  has kernel on `U` exactly `W`; then every character of `U` trivial on `W` is `ψ' ∘ Φ` (`exists_addChar_eq`).
* `exists_eigen`: a representation on which `W` acts trivially has, for a primitive `ψ`, a common eigenvector of
  `U` with eigencharacter `ψ(a Φ(·))`, so `fixd (ρ ⊗ ψ(b Φ)) U ≠ ⊥` for some `b` (`exists_fixd_twist_ne_bot`).
* `RamFn.swan_lt_of_fixd`: all breaks `≤ 1` and `V^{G^1} ≠ 0` give `Sw(ρ) < dim V`.
* `LocData.card_lower_quot_le`: `|G_m / G_{m+1}| ≤ |T|` for a residue map `L → T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module

section Group

section Sect

end Sect

end Group

namespace RamFn

end RamFn

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L]

theorem natCast_le_toENat {n : ℕ} {w : WithTop ℤ} (h : (n : WithTop ℤ) ≤ w) : (n : ℕ∞) ≤ toENat w := by
  have := toENat_mono h
  rwa [← WithTop.coe_natCast, toENat_coe, Int.toNat_natCast] at this

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_AbsWild_Fin =====
section

/-!
# S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure

Generic setting: `A` a Dedekind domain with fraction field `K`, `Ω ⊇ K` a field with `A → K → Ω`
(later `K = κ0 A`, `Ω = SeparableClosure K = (GenPt.genS A).Ω`). For a finite Galois intermediate field
`L : FiniteGaloisIntermediateField K Ω`:

* `S_L := integralClosure A L` is a Dedekind domain, finite over `A`, with fraction field `L`, and
  `Gal(L/K)` is a Galois group of `S_L / A` (`IsGaloisGroup`);
* `iota L : S_L →ₐ[A] integralClosure A Ω` is the inclusion, `QL Q L := Q.comap (iota L)` for a prime `Q` of
  `integralClosure A Ω`: prime, over the same prime of `A`, maximal when `Q ∩ A ≠ ⊥` (`QLh`: as a
  `HeightOneSpectrum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

instance isFractionRing_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsFractionRing (integralClosure A L) L :=
  integralClosure.isFractionRing_of_finite_extension (A := A) K L

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Res =====
section

/-!
# S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`

Setting of `Fin`, plus `k` algebraically closed with `k → A`, a prime `Q` of `integralClosure A Ω` with
`p = Q ∩ A ≠ ⊥` and residue field `k` (`hk : ∀ a, ∃ c : k, a - c ∈ p`).

* `res_Q`, `res_QL`: every element of `integralClosure A Ω` (of `S_L`) is congruent mod `Q` (mod `Q_L`) to an
  element of `A` (the residue ring is integral over `A/p ≅ k`, which is algebraically closed);
* `mem_inertia_of_smul_eq`: the decomposition group of `Q_L` in `Gal(L/K)` is its inertia group
  (`smul_mem_iff_of_mem_inertia`: inertia elements preserve the ideal);
* `perfectField_of_res`: residue fields that are images of `k` are perfect (`perfectField_under`, `_QL`);
* K-model copies of `Swan.GlobE` with `[PerfectField]` in place of a finite residue field:
  `ramificationIdx'_under_eq_card'`, `intValuation_algebraMap_eq_pow'`, `adicAdd_algebraMap_eq'`
  (`|inertia Q| = e(Q | Q ∩ A)`, via Mathlib's `card_inertia_eq_ramificationIdxIn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Perfect

variable (k : Type) [Field k] [IsAlgClosed k]

/-- A residue field that is the image of `k = k̄` is perfect. -/
theorem perfectField_of_res {R : Type*} [CommRing R] (P : Ideal R) [P.IsMaximal] (f : k →+* R)
    (hf : ∀ r : R, ∃ c : k, r - f c ∈ P) : PerfectField P.ResidueField := by
  let g : k →+* P.ResidueField := (algebraMap R P.ResidueField).comp f
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨w, rfl⟩ := (Ideal.bijective_algebraMap_quotient_residueField P).2 z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨c, hc⟩ := hf r
    refine ⟨c, ?_⟩
    have e : Ideal.Quotient.mk P r = Ideal.Quotient.mk P (f c) := Ideal.Quotient.eq.2 hc
    rw [e]
    exact IsScalarTower.algebraMap_apply R (R ⧸ P) P.ResidueField (f c)
  exact PerfectField.of_ringEquiv (RingEquiv.ofBijective g ⟨g.injective, hg⟩)

end Perfect

section Fix

/-- Inertia elements preserve membership in the ideal. -/
theorem smul_mem_iff_of_mem_inertia {G R : Type*} [Group G] [Ring R] [MulSemiringAction G R] (I : Ideal R)
    {σ : G} (hσ : σ ∈ I.inertia G) (s : R) : σ • s ∈ I ↔ s ∈ I :=
  ⟨fun h => by simpa using I.sub_mem h (hσ s), fun h => by simpa using I.add_mem (hσ s) h⟩

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- `Gal(L/K)` fixes `A ⊆ S_L`. -/
theorem smul_algebraMap_SL (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L) (a : A) :
    σ • algebraMap A (integralClosure A L) a = algebraMap A (integralClosure A L) a := by
  apply Subtype.ext
  show σ (algebraMap A L a) = algebraMap A L a
  rw [IsScalarTower.algebraMap_apply A K L, AlgEquiv.commutes]

end Fix

section ResQ

end ResQ

section GlobE'

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  (H : Type*) [Group H] [Finite H] [MulSemiringAction H S] [IsGaloisGroup H A S]
  (Q : HeightOneSpectrum S) [PerfectField (Q.under A).asIdeal.ResidueField]

/-- `e(Q | Q ∩ A) = |inertia Q|` with a perfect residue field (copy of `Swan.ramificationIdx'_under_eq_card`). -/
theorem ramificationIdx'_under_eq_card' :
    (Q.under A).asIdeal.ramificationIdx' Q.asIdeal = Nat.card (Q.asIdeal.inertia H) := by
  have := Swan.liesOver_under (A := A) Q
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := H) (Q.under A).asIdeal Q.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under A).asIdeal Q.asIdeal H,
    Ideal.ramificationIdx'_eq_ramificationIdx (Q.under A).asIdeal Q.asIdeal (Q.under A).ne_bot]

end GlobE'

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Loc =====
section

/-!
# S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`

* `resLocData`: the inertia group of a height-one prime `Q` with the `Q`-adic valuation is `Swan.LocData`
  as soon as every element is congruent mod `Q` to an inertia-fixed one (no finiteness of the residue field:
  a copy of `Swan.inertiaLocData` with that hypothesis `hres`);
* `locData k h0 hk L`: the case `Q_L` of `S_L / A`, `res` from constants (`res_QL`);
* `W k h0 hk L := (G_1 of locData).map subtype ⊆ inertia Q_L ⊆ Gal(L/K)`, with `not_dvd_card_W` (`l ∤ |W|` for
  primes `l ≠ p = char K`) and `conj_mem_W` (`W` is normalised by the inertia group of `Q_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section GenLoc

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S)
  (hres : ∀ b : S, ∃ a : S, (∀ σ ∈ Q.asIdeal.inertia G, σ • a = a) ∧ b - a ∈ Q.asIdeal)

include R hc hres in
/-- The inertia group of `Q` with the `Q`-adic valuation is local data, given inertia-fixed approximants
mod `Q` (copy of `Swan.inertiaLocData` without a finite residue field). -/
def resLocData : Swan.LocData (Q.asIdeal.inertia G) L where
  v := Swan.adicAdd Q
  v_smul σ x := Swan.adicAdd_smul Q hc (σ : G)
    (MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer Q.asIdeal σ.2)) x
  faithful σ hσ := by
    have : FaithfulSMul G S := IsGaloisGroup.faithful R
    apply Subtype.ext
    show (σ : G) = 1
    apply eq_of_smul_eq_smul (α := S)
    intro s
    apply IsFractionRing.injective S L
    rw [one_smul, ← hc]
    exact hσ (algebraMap S L s)
  ϖ := Classical.choose (Swan.exists_adicAdd_eq_one L Q)
  v_ϖ := Classical.choose_spec (Swan.exists_adicAdd_eq_one L Q)
  res x hx := by
    obtain ⟨r, hr⟩ := Swan.exists_one_le_adicAdd_sub Q hx
    obtain ⟨a, ha, hra⟩ := hres r
    refine ⟨algebraMap S L a, fun σ => ?_, ?_⟩
    · show (σ : G) • algebraMap S L a = _
      rw [hc, ha σ σ.2]
    · have h2 : (1 : WithTop ℤ) ≤ Swan.adicAdd Q (algebraMap S L r - algebraMap S L a) := by
        rw [← map_sub]
        exact (Swan.one_le_adicAdd_algebraMap_iff Q (r - a)).2 hra
      have e : x - algebraMap S L a =
          (x - algebraMap S L r) + (algebraMap S L r - algebraMap S L a) := by ring
      rw [e]
      exact le_trans (le_min hr h2) ((Swan.adicAdd Q).map_add _ _)

end GenLoc

section Spec

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_PEl =====
section

/-!
# S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`

* `mem_lower_one_of_pow_eq_one` (generic `Swan.LocData G L` with `CharP L p`): if `σ ^ (p ^ a) = 1` then
  `σ ∈ G_1`. Proof: `σ ϖ = u ϖ` with `v u ≥ 0`; `σ` acts trivially on integral elements mod `𝔭` (`res`), so
  `v(σ^n ϖ - u^n ϖ) ≥ 2`; at `n = p^a` this gives `v((1 - u)^(p^a)) ≥ 1`, so `v(1 - u) ≥ 1` and
  `v(σ ϖ - ϖ) ≥ 2`.
* `mem_W_of_pow`: `σ ∈ inertia Q_L`, `σ ^ (p ^ a) = 1` ⇒ `σ ∈ W L Q`;
  `exists_pow_eq_one_of_mem_W`: every `τ ∈ W L Q` has `τ ^ (p ^ b) = 1` (`|W L Q|` is a power of `p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section GenPEl

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)

/-- `G` acts trivially on integral elements modulo `𝔭`. -/
theorem one_le_v_smul_sub (σ : G) {x : L} (hx : 0 ≤ D.v x) : 1 ≤ D.v (σ • x - x) := by
  obtain ⟨a, ha, hxa⟩ := D.res x hx
  have e : σ • x - x = σ • (x - a) - (x - a) := by rw [smul_sub, ha σ]; ring
  rw [e]
  refine le_trans (le_min ?_ hxa) (D.v.map_sub _ _)
  rw [D.v_smul]
  exact hxa

/-- `u = σ ϖ / ϖ` is integral. -/
theorem v_unit_nonneg (σ : G) : 0 ≤ D.v (σ • D.ϖ * D.ϖ⁻¹) := by
  have h := D.nonneg_shift (x := σ • D.ϖ) (n := 1) (by rw [D.v_smul, D.v_ϖ, Nat.cast_one])
  rwa [pow_one] at h

end GenPEl

section Spec

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Rst =====
section

/-!
# S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels

* `rst L : Gal(Ω/K) →* Gal(L/K)` (`restrictNormalHom`), `iota_rst_smul`: `iota (rst σ • s) = σ • iota s`;
* `inclS h : S_L1 → S_L2` for `L1 ≤ L2`, `rst_eq_of_le`: `rst L1 σ` only depends on `rst L2 σ`;
* `rst_mem_inertia_iff`: `rst L σ` is in the inertia group of `Q_L` iff `σ • y - y ∈ Q` for `y ∈ S_L`;
  `rst_mem_inertia_of_le`, and (`W` = `p`-elements of inertia, `PEl`) `rst_mem_W_of_le`: if `rst L2 σ ∈ W L2`
  then `rst L1 σ ∈ W L1`;
* `mem_inertia_of_forall`: the elementwise form of `mem_inertia_of_smul_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- Restriction `Gal(Ω/K) → Gal(L/K)`. -/
abbrev rst (L : FiniteGaloisIntermediateField K Ω) : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) :=
  AlgEquiv.restrictNormalHom L

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

/-- Transitivity on primes, phrased with fixed elements (finite `G`; Mathlib's
`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subring). -/
theorem exists_smul_of_fixed {G B : Type*} [Group G] [Finite G] [CommRing B] [MulSemiringAction G B]
    (P P' : Ideal B) [P.IsPrime] [P'.IsPrime]
    (h : ∀ b : B, (∀ g : G, g • b = b) → (b ∈ P ↔ b ∈ P')) : ∃ g : G, P' = g • P := by
  have : Algebra.IsInvariant (FixedPoints.subring B G) B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq (FixedPoints.subring B G) B G P P' (by
    ext r
    exact h r r.2)

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω] {L1 L2 : FiniteGaloisIntermediateField K Ω}

/-- `Gal(L2/L1)` inside `Gal(L2/K)`. -/
def fixH : Subgroup (L2 ≃ₐ[K] L2) where
  carrier := {g | ∀ y : L2, (y : Ω) ∈ L1.toIntermediateField → g y = y}
  mul_mem' {a b} ha hb y hy := by
    show a (b y) = y
    rw [hb y hy, ha y hy]
  one_mem' _ _ := rfl
  inv_mem' {a} ha y hy := by
    calc a⁻¹ y = a⁻¹ (a y) := by rw [ha y hy]
      _ = y := a.symm_apply_apply y

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_LocVan =====
section

/-!
# S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants

`G` a profinite group, `ρ : G → End_Λ(M)`, `I ≤ G` a subgroup and `P ≤ I` a subgroup normalised by `I` which is
*pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of `Λ`
(`ProUnit`; a pro-`p` group with `p` invertible in `Λ` is an example). Hypothesis W: `M^P = 0`.

* `exists_cobdry_on`: a cocycle vanishing on an open normal subgroup is a coboundary on `P` (averaging over the
  finite quotient `P/(P ∩ N)`, whose order is a unit of `Λ`);
* **`cobdry_of_wild`**: under W every locally constant cocycle is a coboundary on `I`
  (`c(πg) = c(g(g⁻¹πg))` puts `c(g) - (gm - m)` into `M^P = 0`);
* **`exists_fixed_lift_of_wild`**: an extension `0 → M → E → Λ → 0` of representations with open kernel on `E`
  has an `I`-fixed lift of `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable (Λ) in
/-- `P` is *pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of
`Λ`. -/
def ProUnit [TopologicalSpace G] (P : Subgroup G) : Prop :=
  ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → IsUnit (((N.subgroupOf P).index : ℕ) : Λ)

variable {ρ}

/-- A cocycle vanishing on a normal subgroup `N` with `(P : P ∩ N)` a unit of `Λ` is a coboundary on `P`. -/
theorem exists_cobdry_on (P N : Subgroup G) (hd : IsUnit (((N.subgroupOf P).index : ℕ) : Λ)) {c : G → M}
    (hc : IsCocycle ρ c) (hcN : ∀ n ∈ N, c n = 0) : ∃ m : M, ∀ π ∈ P, c π = ρ π m - m := by
  by_cases h0 : (N.subgroupOf P).index = 0
  · rw [h0, Nat.cast_zero, isUnit_zero_iff] at hd
    have : Subsingleton Λ := subsingleton_of_zero_eq_one hd
    have : Subsingleton M := Module.subsingleton Λ M
    exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  have : (N.subgroupOf P).FiniteIndex := ⟨h0⟩
  set H := N.subgroupOf P
  have : Fintype (↥P ⧸ H) := Fintype.ofFinite _
  have hwd : ∀ a b : ↥P, QuotientGroup.leftRel H a b → c a = c b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hb : (b : G) = a * ((a⁻¹ * b : ↥P) : G) := by simp
    rw [hb, hc, hcN _ (Subgroup.mem_subgroupOf.1 hab), map_zero, add_zero]
  let f : ↥P ⧸ H → M := Quotient.lift (fun a : ↥P => c a) hwd
  have hf : ∀ a : ↥P, f (QuotientGroup.mk a) = c a := fun a => rfl
  have hfs : ∀ (π : ↥P) (q : ↥P ⧸ H), f (π • q) = c π + ρ π (f q) := by
    intro π q
    induction q using QuotientGroup.induction_on with
    | H a => rw [MulAction.Quotient.smul_mk, hf, hf, smul_eq_mul, Subgroup.coe_mul, hc]
  set S : M := ∑ q, f q
  have hS : ∀ π : ↥P, (H.index : Λ) • c π = S - ρ π S := by
    intro π
    have h1 : ∑ q, f (π • q) = S := Equiv.sum_comp (MulAction.toPerm π) f
    simp only [hfs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at h1
    have hcard : Fintype.card (↥P ⧸ H) = H.index := by rw [Subgroup.index, Nat.card_eq_fintype_card]
    rw [hcard] at h1
    rw [Nat.cast_smul_eq_nsmul, eq_sub_iff_add_eq]
    exact h1
  refine ⟨-(((hd.unit⁻¹ : Λˣ) : Λ) • S), fun π hπ => ?_⟩
  have h2 := congrArg (fun x : M => ((hd.unit⁻¹ : Λˣ) : Λ) • x) (hS ⟨π, hπ⟩)
  simp only [smul_smul] at h2
  rw [IsUnit.val_inv_mul, one_smul] at h2
  rw [h2, map_neg, map_smul]
  simp only [smul_sub]
  abel

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AbsWild_Onto =====
section

/-!
# S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)

* `exists_pw0_rst`: every `τ ∈ W L` is `rst L σ` for some `σ ∈ Pw0` (finite-intersection property in the
  compact group `Gal(Ω/K)`; the closed sets `{σ | rst L' σ ∈ W L' ∧ rst L σ = τ}` are nonempty by
  `exists_rst_W` and decrease along `⊔` by `rst_mem_W_of_le`);
* `proUnit_pw0`: for `N` open normal, `N = ker (rst L)` for a finite Galois `L` (infinite Galois theory), so
  `(Pw0 : Pw0 ∩ N) = |rst L (Pw0)|` divides `|W L|`, which is prime to `l`; with `l ^ m = 0` in `Λ` it is a unit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

/-- `l ∤ n` and `l ^ m = 0` in `Λ` make `n` a unit of `Λ`. -/
theorem isUnit_natCast_of_not_dvd {Λ : Type*} [CommRing Λ] {l m n : ℕ} (hl : l.Prime)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (hn : ¬ l ∣ n) : IsUnit (n : Λ) := by
  have hc : Nat.Coprime n (l ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn))
  have h1 : IsCoprime (n : ℤ) ((l ^ m : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  have h2 := h1.map (Int.castRingHom Λ)
  simp only [eq_intCast, Int.cast_natCast] at h2
  rw [hΛ] at h2
  exact isCoprime_zero_right.1 h2

section Onto

end Onto

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_Gen =====
section

/-!
# S4-EtH2-W (c): stalks of `j_*` at points of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`.
* **`pushGenIso j u0 F : (j_* F)_{j u0} ≅ F_{u0}`** (`resTrIso`, counit of `res j ⊣ j_*`), natural in `F`
  (`pushGenIso_natural`) and Galois equivariant along `galTr` (`pushGenIso_galRep`);
* `isIso_stalk_unitPush`: `Λ_X → j_* Λ_Y` is an isomorphism on the stalk at `j u0`;
* `isOpen_ker_galRep_of_finite`: a finite stalk has an open Galois kernel.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- **`(j_* F)_{j u0} ≅ F_{u0}`** for an open immersion `j`. -/
def pushGenIso (F : EtSh Λ Y) : stalk Λ ((push j Λ).obj F) (j u0) ≅ stalk Λ F u0 :=
  (resTrIso j u0 Λ ((push j Λ).obj F)).symm ≪≫
    ((geomPtAt u0).stalkF Λ).mapIso ((asIso (resAdj j Λ).counit).app F)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Leray =====
section

/-!
# S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), a variant of `LerayG.H_push_two_eq_zero'` that needs
`Ext²(B, N) = 0` for the one object `N` only (not for all objects):
* **`LerayG.H_push_two_eq_zero_of`**: `Ext²(A, R N) = 0` when `Ext²(B, N) = 0` and every `A`-section of `R¹R N`
  lifts to `R (I/N)`;
* `LerayG.H_push_two_eq_zero_of_epi`: the same when `R I ⟶ R (I/N)` is an epimorphism (`R¹R N = 0`).
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`):
* **`H_push_two_eq_zero_of_epi`**: `H²(X, g_* N) = 0` when `H²(Y, N) = 0` and `g_* I ⟶ g_* (I/N)` is epi.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} [R.PreservesZeroMorphisms] [L.PreservesMonomorphisms] {B : D} [HasExt.{w} C] [HasExt.{w} D]

/-- `Ext¹(B, I/N) = 0` when `Ext²(B, N) = 0`. -/
theorem H_Qt_one_eq_zero_of (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0) (e : Ext.{w} B (Qt N) 1) :
    e = 0 := by
  obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ _ (injPres_shortExact N) e (show 1 + 1 = 2 from rfl)
    (h2 _)
  rw [Ext.eq_zero_of_injective x₂, Ext.zero_comp]

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtArtinVan_Ind =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`

`C` a finite Galois cover with group `G`, `ρ` a representation of `G` on `V`.

* `indRep`: `G` acting on `G → V` by `(σ f)(τ) = f(σ⁻¹ τ)` (`Ind_1^G Res V`);
* `normMap`: `f ↦ ∑ τ, ρ τ (f τ)`, `G`-equivariant (`normMap_comm`), `normMap (Pi.single 1 v) = v`;
* **`epi_FVMap_norm`**: `FVMap (normMap) : F_{Ind V} ⟶ F_V` is an epimorphism (stalks at every geometric point are
  `normMap` up to `stalkFVAt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V : Type} [AddCommGroup V] [Module Λ V]

/-- `Ind_1^G Res V`: `G` acting on `G → V` by `(σ f)(τ) = f(σ⁻¹ τ)`. -/
def indRep : Representation Λ C.G (C.G → V) where
  toFun σ := LinearMap.funLeft Λ V (fun τ => σ⁻¹ * τ)
  map_one' := by
    refine LinearMap.ext fun f => funext fun τ => ?_
    simp [LinearMap.funLeft]
  map_mul' σ μ := by
    refine LinearMap.ext fun f => funext fun τ => ?_
    simp [LinearMap.funLeft, mul_inv_rev, mul_assoc]

variable [Fintype C.G] (ρ : Representation Λ C.G V)

/-- The norm `f ↦ ∑ τ, ρ τ (f τ)`. -/
def normMap : (C.G → V) →ₗ[Λ] V where
  toFun f := ∑ τ, ρ τ (f τ)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

variable {Λ : Type} [CommRing Λ]

/-- An additive functor of `Λ`-modules takes `ι → V` to `ι → E V` (finite `ι`). -/
theorem bijective_proj (E : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ) [E.Additive] (ι : Type) [Finite ι]
    (V : Type) [AddCommGroup V] [Module Λ V] :
    Function.Bijective (fun (s : E.obj (ModuleCat.of Λ (ι → V))) (i : ι) =>
      (E.map (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => V) i))).hom s) := by
  classical
  let f : ι → ModuleCat.{0} Λ := fun _ => ModuleCat.of Λ V
  let e : E.obj (ModuleCat.of Λ (ι → V)) ≅ ModuleCat.of Λ (ι → E.obj (ModuleCat.of Λ V)) :=
    E.mapIso (ModuleCat.biproductIsoPi f).symm ≪≫ E.mapBiproduct f ≪≫
      ModuleCat.biproductIsoPi (fun i => E.obj (f i))
  have hc : ∀ i, e.hom ≫ ModuleCat.ofHom (LinearMap.proj (R := Λ)
      (φ := fun _ : ι => E.obj (ModuleCat.of Λ V)) i) =
      E.map (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => V) i)) := by
    intro i
    have h1 : (ModuleCat.biproductIsoPi (fun i => E.obj (f i))).hom ≫
        ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => E.obj (ModuleCat.of Λ V)) i) =
        biproduct.π _ i := by
      rw [← ModuleCat.biproductIsoPi_inv_comp_π, Iso.hom_inv_id_assoc]
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, h1,
      Functor.mapBiproduct_hom, biproduct.lift_π]
    rw [← E.map_comp, ModuleCat.biproductIsoPi_inv_comp_π]
  have hb : Function.Bijective e.hom.hom := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
  have heq : (fun (s : E.obj (ModuleCat.of Λ (ι → V))) (i : ι) =>
      (E.map (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => V) i))).hom s) = e.hom.hom := by
    funext s i
    rw [← hc i]
    rfl
  rw [heq]
  exact hb

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

theorem tL_mul (σ τ : C.G) (U : (SX A).Etale) : tL C σ U ≫ tL C τ U = tL C (σ * τ) U := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, tL_fst]
  · simp only [Category.assoc, tL_snd, tL_snd_assoc, act_mul]

theorem tL_one (U : (SX A).Etale) : tL C 1 U = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [tL_fst, Category.id_comp]
  · simp only [tL_snd, act_one, Category.comp_id, Category.id_comp]

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

/-- The `τ`-component on sections of `(G → V)_X`. -/
def cpt (T : (SX A).Etale) (τ : C.G) :
    (VX A Λ (C.G → V)).obj.obj (op T) → (VX A Λ V).obj.obj (op T) :=
  fun s => ((cMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) τ)).hom.app (op T)).hom s

/-- The underlying object `U ×_X Y` of `SV`. -/
abbrev pU (U : (SX A).Etale) : (SX A).Etale := (etComp (pr C)).obj ((etPull (pr C)).obj U)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover

`C` a Galois cover `π : Y = Spec B → X = Spec A` with group `G`.

* `prEt C`: `π` as an etale `X`-scheme; **`card_fiber`**: every geometric fibre of `π` has `|G|` points;
* `push_pr_preservesFiniteColimits`: `π_*` is exact;
* `svIso : SV ≅ π_* π^* V_X` (definitional), `resVX : π^* V_X ≅ V_Y`.
`finH` (`H^n(X, π_* G) ≃ H^n(Y, G)`) is in `FinH2`, `svH` (`H^n(X, SV) ≃ H^n(Y, V_Y)`) in `FinH3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- `π : Y → X` as an etale `X`-scheme. -/
def prEt : (SX A).Etale := MorphismProperty.Over.mk ⊤ (pr C) (by infer_instance)

variable (Λ : Type) [CommRing Λ]

variable (V : Type) [AddCommGroup V] [Module Λ V]

/-- `SV = π_* π^* V_X` (definitionally). -/
def svIso : SV C Λ V ≅ (push (pr C) Λ).obj ((res (pr C) Λ).obj (VX A Λ V)) := Iso.refl _

/-- `π^* V_X ≅ V_Y`. -/
def resVX : (res (pr C) Λ).obj (VX A Λ V) ≅ constSh Λ (SY C) (ModuleCat.of Λ V) :=
  ((pullIsoRes (pr C) Λ).app (VX A Λ V)).symm ≪≫ pullConst Λ (pr C) (ModuleCat.of Λ V)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FreeH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`

* **`H_pi_eq_zero`**: on any scheme `Y`, `H^n(Y, Λ) = 0` gives `H^n(Y, (ι → Λ)_Y) = 0` for finite `ι`
  (`𝟙 = ∑ᵢ pᵢ ≫ jᵢ` on the constant sheaf and `Ext` is additive).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ]

theorem sum_proj_single (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => Λ) i) ≫
      ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i)) = 𝟙 (ModuleCat.of Λ (ι → Λ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => ?_)
  simp [ModuleCat.hom_sum, Pi.single_apply]

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Lisse1 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover

`C` a Galois cover `π : Y → X` with group `G`.

* `epi_FVMap_of_surjective`: a surjective `G`-map `V ↠ W` gives an epimorphism `F_V ⟶ F_W`;
* **`H_FV_ind_eq_zero`**: `H^n(Y, Λ) = 0` gives `H^n(X, F_{Ind Λ^ι}) = 0`
  (`F_{Ind Λ^ι} ≅ π_* π^* Λ^ι_X`, `H^n(X, π_* -) = H^n(Y, -)`, `Λ^ι_Y` split).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]

/-- A surjective `G`-map `V ↠ W` gives an epimorphism `F_V ⟶ F_W`. -/
theorem epi_FVMap_of_surjective {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
    (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
    (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f) (hs : Function.Surjective f) :
    Epi (FVMap Λ ρV ρW f hf) := by
  refine (epi_iff_stalk Λ _).2 fun x => ?_
  obtain ⟨l, hl⟩ := TorSec.exists_lift (C := C) (geomPtAt x)
  refine (ModuleCat.epi_iff_surjective _).2 fun w => ?_
  obtain ⟨v, hv⟩ := hs ((stalkFVAt Λ ρW (geomPtAt x) l hl).hom.hom w)
  refine ⟨(stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v, ?_⟩
  have h1 := stalkFVAt_FVMap_hom Λ ρV ρW f hf (geomPtAt x) l hl ((stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v)
  rw [iso_inv_hom_apply, hv] at h1
  have h2 := congrArg (stalkFVAt Λ ρW (geomPtAt x) l hl).inv.hom h1
  rw [iso_hom_inv_apply, iso_hom_inv_apply] at h2
  exact h2

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_A1Ex =====
section

/-!
# S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`

* `H_eq_zero_of_epi`: `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`;
* **`A1.H_add_three_eq_zero_all`**: `H^(n+3)(A¹_k, F) = 0` for every sheaf `F` (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`A1.H_two_eq_zero_of_epi`**: an epi `P ⟶ G` on `A¹_k` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

/-- `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`. -/
theorem H_eq_zero_of_epi {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {P G : EtSh Λ X} (f : P ⟶ G) [Epi f]
    (n : ℕ) (hP : ∀ e : H Λ P n, e = 0) (hK : ∀ e : H Λ (kernel f) (n + 1), e = 0) (e : H Λ G n) : e = 0 := by
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS e rfl (hK _)
  rw [← hx₂, hP x₂, Abelian.Ext.zero_comp]

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)(A¹_k, F) = 0`** for every sheaf `F`. -/
theorem A1.H_add_three_eq_zero_all (F : EtSh Λ (Spec (CommRingCat.of k[X]))) (n : ℕ) (e : H Λ F (n + 3)) :
    e = 0 :=
  affine_H_add_three_eq_zero_all k[X] (fun y hy => gal_closed k k[X] y hy)
    (fun M e => H_genPt_eq_zero k l hl m hΛ 0 M e) (A1.isZero_R1_qt k l hl m hΛ) F n e

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_KumLoc =====
section

/-!
# S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)

* `LocGen x π`: `π ∈ x` generates `x` near `x` (`s * x ⊆ (π)` for some `s ∉ x`);
* `LocPow d y π`: near `y`, `π` is a unit times a `d`-th power (`π * s ^ n = w * t ^ d`, `s, w ∉ y`);
* `KumUnif A d`: every nonzero prime `x` has a `π` with `LocGen x π` and `LocPow d y π` at every other `y`
  (the class group of a Dedekind `A` is `d`-divisible: `div π = x + d D`);
* **`exists_mul_eq_unit_mul_pow'`**, **`exists_lf'`**: `KumEt.exists_mul_eq_unit_mul_pow` and `LFq.exists_lf` for a
  prime `x` with `LocGen x π` in place of `x = (π)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

/-- `π ∈ x` generates `x` near `x`. -/
def LocGen {A : Type*} [CommRing A] (x : Ideal A) (π : A) : Prop :=
  π ∈ x ∧ ∃ s : A, s ∉ x ∧ ∀ a ∈ x, s * a ∈ Ideal.span {π}

/-- Near `y`, `π` is a unit times a `d`-th power. -/
def LocPow {A : Type*} [CommRing A] (d : ℕ) (y : Ideal A) (π : A) : Prop :=
  ∃ (s w t : A) (n : ℕ), s ∉ y ∧ w ∉ y ∧ π * s ^ n = w * t ^ d

section LF

end LF

section LFq

end LFq

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_KumCl =====
section

/-!
# S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group

`A` a Dedekind domain whose class group is `d`-divisible.

* `exists_mem_mul_eq`: for `E ≠ 0` and a prime `y`, some `t ∈ E` has `(t) = E G` with `G ⊄ y`;
* **`kumUnif_of_classGroup`**: `KumUnif A d`. For `x ≠ 0` take `F ⊄ x` with `x F^d = (π)`
  (`[F] = [x]^(-1/d)` moved off `x` by the lemma above); at `y ≠ x`, `(t) = F G` with `G ⊄ y` and `s₁ ∈ x \ y`
  give `π g = s₁ t^d` with `g ∉ y` (cancel `F^d` in `x F^d (g) = (s₁) F^d G^d`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open nonZeroDivisors

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- Some `t ∈ E` has `(t) = E G` with `G ⊄ y`. -/
theorem exists_mem_mul_eq (E : Ideal A) (hE : E ≠ ⊥) (y : Ideal A) [y.IsPrime] :
    ∃ t ∈ E, ∃ G : Ideal A, Ideal.span {t} = E * G ∧ ¬ G ≤ y := by
  have hlt : E * y < E := by
    refine lt_of_le_of_ne (Ideal.mul_le_inf.trans inf_le_left) fun h => (‹y.IsPrime›).ne_top ?_
    have h2 : E * y = E * ⊤ := by rw [Ideal.mul_top]; exact h
    exact mul_left_cancel₀ hE h2
  obtain ⟨t, htE, hty⟩ := SetLike.exists_of_lt hlt
  obtain ⟨G, hG⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem E).2 htE)
  refine ⟨t, htE, G, hG, fun hGy => hty ?_⟩
  have h1 : t ∈ Ideal.span {t} := Ideal.subset_span rfl
  rw [hG] at h1
  exact Ideal.mul_mono_right hGy h1

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_DedA =====
section

/-!
# S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`

`k` algebraically closed, `B` a Dedekind domain over `k` whose fraction field `L` is algebraic over `k(T)`,
`ℓ ≠ char k` prime, `ℓ^m = 0` in `Λ`.

* `pow_root`: `ℓ`-divisible groups are `ℓ^m`-divisible;
* `H_genPt_eq_zero_of_alg`: `H^(n+2)` of the generic point of `Spec B` vanishes (Tsen);
* **`H_two_eq_zero_of_alg`** (DED-GLS): if `ClassGroup B` is `ℓ`-divisible, `H²(Spec B, Λ) = 0`
  (`H_two_eq_zero_of_kumUnif` with `kumUnif_of_classGroup`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

/-- `ℓ`-divisible monoids are `ℓ^m`-divisible. -/
theorem pow_root {G : Type*} [Monoid G] {l : ℕ} (h : ∀ c : G, ∃ c', c' ^ l = c) (m : ℕ) :
    ∀ c : G, ∃ c', c' ^ (l ^ m) = c := by
  induction m with
  | zero => exact fun c => ⟨c, by rw [pow_zero, pow_one]⟩
  | succ m ih =>
    intro c
    obtain ⟨c₁, hc₁⟩ := h c
    obtain ⟨c₂, hc₂⟩ := ih c₁
    exact ⟨c₂, by rw [pow_succ, pow_mul, hc₂, hc₁]⟩

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`H^(n+2)(Spec κ(η), F) = 0`** at the generic point of `Spec B` (Tsen). -/
theorem H_genPt_eq_zero_of_alg (B : Type) [CommRing B] [IsDomain B] [Algebra k B]
    (L : Type) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (n : ℕ)
    (F : EtSh Λ (Spec ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)))) (e : H Λ F (n + 2)) :
    e = 0 := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hl
  let c : k →+* GenBr.genField B :=
    (GenBr.fracIso B L).toRingHom.comp ((algebraMap B L).comp (algebraMap k B))
  have hc : Function.Injective c := c.injective
  refine H_ptOf_eq_zero_of_C1 (GenBr.genPt B) (isC1_of_ringEquiv (GenBr.fracIso B L) (tsen k L)) l ?_
    (hζ.map_of_injective hc) m hΛ n F e
  rw [← map_natCast c]
  exact (_root_.map_ne_zero c).2 hl

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc1 =====
section

/-!
# S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants

`k` is algebraic over a field `Fp`; `Ω = (k(X))^alg`, `x = X ∈ Ω`. For an intermediate field `E ⊆ k`:
* `transcendental_xO`: `x` is transcendental over `E`; `ratE E : E(X) →ₐ[E] Ω`, `X ↦ x`;
* `ratE_poly`: `ratE` agrees with `k(X) → Ω` on polynomials with coefficients in `E`;
* `exists_level`: every polynomial over `k(X)` has its image in `Ω[X]` lifted to `E(X)` for a finite `E / Fp`;
* `exists_desc`: a finite separable `L / k(X)` inside `Ω` is `k(X)⟮α⟯` with `α` a root of a monic separable
  polynomial over `E(X)`, `E / Fp` finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

/-- The coordinate `x` of `Ω = (k(X))^alg`. -/
noncomputable abbrev xO (k : Type) [Field k] : AlgebraicClosure (RatFunc k) :=
  algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X

theorem lifts_of_coeff (E : IntermediateField Fp k) {q : k[X]} (hq : ∀ n, q.coeff n ∈ E) :
    q ∈ Polynomial.lifts (algebraMap E k) :=
  (Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩

end RamanujanPetersson.EtArtinVan.Desc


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

/-- `d`-divisibility moves along a multiplicative isomorphism. -/
theorem pow_surj_of_mulEquiv {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) {d : ℕ}
    (h : ∀ c : G, ∃ c', c' ^ d = c) (c : H) : ∃ c', c' ^ d = c := by
  obtain ⟨c', hc'⟩ := h (e.symm c)
  exact ⟨e c', by rw [← map_pow, hc', e.apply_symm_apply]⟩

end RamanujanPetersson.EtArtinVan.ClDiv


end


