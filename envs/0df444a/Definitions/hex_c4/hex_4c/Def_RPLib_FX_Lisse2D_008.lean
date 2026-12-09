-- Prove2me | Definitions.hex_c4.hex_4c.Def_RPLib_FX_Lisse2D_008
-- name    : RPLib_FX_Lisse2D_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:40:08.943878+00:00
-- url     : https://prove2.me/theorems/c44cb004-2e0f-5f2d-8ac4-797b47c16627
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 008
-- statement:
--   File 008 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtPBC_B_ProjA`: S4-EtPBC-B, E2: the projection formula on stalks, rank one
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_EtArith_A_FrobNatB`: S4-EtArith-A, part 6b (row FROB-HC): naturality of `frob` on `H_c` in Weil maps
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_EtLeray_ExtV`: S4-EtLeray, part 17: vanishing below the row (`Ext` form)
--   * `S4.Def_RP_Swan_LocQa`: S4-Swan (K2), part 7: tools for the quotient formula (Serre, Local Fields IV §1 Prop 3)
--   * `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
--   * `S4.Def_RP_Swan_Rep`: S4-Swan (K2), part 3: the Swan conductor of a representation
--   * `S4.Def_RP_Swan_LocQc`: S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data
--   * `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
--   * `S4.Def_RP_EtCompact_BdLes`: S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_ParCoc`: S4-EtCompact, (c) T7c: a cocycle with a fixed lift is a coboundary on the fixing subgroup
--   * `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
--   * `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
--   * `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
--   * `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
--   * `S4.Def_RP_Swan_Slope1a`: S4-Swan (K2), part 28: slope-1 local structure (abstract part)
--   * `S4.Def_RP_GOS_C_WILD`: S4-GOS-C, part WILD: wild ramification groups are `p`-groups
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
import Definitions.hex_ef.hex_39.Def_RPLib_FX_Lisse2D_003
import Definitions.hex_55.hex_01.Def_RPLib_FX_Lisse2D_004
import Definitions.hex_29.hex_51.Def_RPLib_FX_Lisse2D_005

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 008

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtPBC_B_ProjA`: S4-EtPBC-B, E2: the projection formula on stalks, rank one
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_EtArith_A_FrobNatB`: S4-EtArith-A, part 6b (row FROB-HC): naturality of `frob` on `H_c` in Weil maps
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_EtLeray_ExtV`: S4-EtLeray, part 17: vanishing below the row (`Ext` form)
* `S4.Def_RP_Swan_LocQa`: S4-Swan (K2), part 7: tools for the quotient formula (Serre, Local Fields IV §1 Prop 3)
* `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
* `S4.Def_RP_Swan_Rep`: S4-Swan (K2), part 3: the Swan conductor of a representation
* `S4.Def_RP_Swan_LocQc`: S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data
* `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
* `S4.Def_RP_EtCompact_BdLes`: S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_ParCoc`: S4-EtCompact, (c) T7c: a cocycle with a fixed lift is a coboundary on the fixing subgroup
* `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
* `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
* `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
* `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
* `S4.Def_RP_Swan_Slope1a`: S4-Swan (K2), part 28: slope-1 local structure (abstract part)
* `S4.Def_RP_GOS_C_WILD`: S4-GOS-C, part WILD: wild ramification groups are `p`-groups
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- **Evaluation at `1`**: a degree-`0` class `α ∈ H⁰(X, G) = Hom(Λ_X, G)` goes to `α_x̄(1) ∈ G_x̄`. -/
def h0Eval (G : EtSh Λ X) (x : X) : H Λ G 0 →+ stalk Λ G x where
  toFun α := (((geomPtAt x).stalkF Λ).map (Abelian.Ext.addEquiv₀ α)).hom (oneStalk Λ x)
  map_zero' := by simp only [map_zero, Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  map_add' α β := by
    simp only [map_add, Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply]

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- The isomorphism of geometric points behind `StkTr.mapPtIso g y`. -/
abbrev eO : CategoryTheory.Over.mk ((geomPtAt y).map g).pt ≅ CategoryTheory.Over.mk (geomPtAt (g y)).pt :=
  GPtIso.overIsoGeomPtAt (g y) ((geomPtAt y).map g) _ (StkTr.pt_map g y) (StkTr.sep_map g y)

theorem mapPtIso_eq : StkTr.mapPtIso g y = GPtIso.ptIso (eO g y) := rfl

/-- `Ω_(g y) ≃ Ω_y`: the `IsSepClosure.equiv` of `eO`. -/
def sepO : SeparableClosure (X.residueField (g y)) ≃+* SeparableClosure (U.residueField y) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, StkTr.sep_map g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).toRingEquiv

variable (Λ : Type u) [CommRing Λ]

/-- **`(g^* F)_y ≅ F_(g y)`** from germs (`resFibIso`) and `mapPtIso`. -/
def resTrIso (F : EtSh Λ X) : stalk Λ ((res g Λ).obj F) y ≅ stalk Λ F (g y) :=
  resFibIso g (geomPtAt y) Λ F ≪≫ ((ptIsoSheafFiber Λ (StkTr.mapPtIso g y)).app F).symm

theorem resTrIso_hom (F : EtSh Λ X) : (resTrIso g y Λ F).hom =
    resFib g (geomPtAt y) Λ F ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F := rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- **`(j'_* i^* G)_{j' η} ≅ G_{i η}`**: `resTrIso` for `j'`, the counit of `res j' ⊣ j'_*`, `resTrIso` for `i`. -/
def chainIso : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η) ≅ stalk Λ G (i η) :=
  (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).symm ≪≫
    ((geomPtAt η).stalkF Λ).mapIso ((asIso (resAdj j' Λ).counit).app ((res i Λ).obj G)) ≪≫
    resTrIso i η Λ G

theorem chainIso_hom : (chainIso j' i Λ G η).hom =
    (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
      ((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj G)) ≫ (resTrIso i η Λ G).hom := rfl

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

/-- The generic point lies in every nonempty open subset of `Spec B` (any domain `B`). -/
theorem genPt_mem (O : Set (Spec (CommRingCat.of B))) (hO : IsOpen O) (hne : O.Nonempty) : GenBr.genPt B ∈ O := by
  rw [GenBr.genPt_eq]
  exact ((genericPoint_spec (Spec (CommRingCat.of B))).mem_open_set_iff hO).2 (by simpa using hne)

instance irr_spec : IrreducibleSpace (Spec (CommRingCat.of B)) := by
  have : IsDomain (CommRingCat.of B) := ‹IsDomain B›
  infer_instance

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

theorem mem_open_of_gen (η : U') (hη : j' η = GenBr.genPt A0) (O : Set (Spec (CommRingCat.of A))) (hO : IsOpen O)
    (hne : O.Nonempty) : i η ∈ O := by
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := nonempty_preirreducible_inter hO i.isOpenEmbedding.isOpen_range hne ⟨i η, η, rfl⟩
  have hV : IsOpen (j' '' (i ⁻¹' O)) := j'.isOpenEmbedding.isOpenMap _ (hO.preimage i.continuous)
  obtain ⟨w, hw, hwe⟩ := genPt_mem A0 _ hV ⟨j' z, z, hz, rfl⟩
  have e : w = η := j'.isOpenEmbedding.injective (hwe.trans hη.symm)
  exact e ▸ hw

/-- **Both generic points come from one point of `U'`.** -/
theorem exists_gen [Nonempty U'] : ∃ η : U', j' η = GenBr.genPt A0 ∧ i η = GenBr.genPt A := by
  obtain ⟨η, hη⟩ := genPt_mem A0 _ j'.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ⟨η, hη, ?_⟩
  have h1 : i η ⤳ GenBr.genPt A :=
    specializes_iff_forall_open.2 fun O hO hy => mem_open_of_gen A0 A j' i η hη O hO ⟨_, hy⟩
  have h2 : GenBr.genPt A ⤳ i η := by
    rw [GenBr.genPt_eq]
    exact (genericPoint_spec _).specializes trivial
  exact (h1.antisymm h2).eq

/-- The chosen common generic point. -/
def genEta [Nonempty U'] : U' := (exists_gen A0 A j' i).choose

theorem genEta_fst [Nonempty U'] : j' (genEta A0 A j' i) = GenBr.genPt A0 := (exists_gen A0 A j' i).choose_spec.1

theorem genEta_snd [Nonempty U'] : i (genEta A0 A j' i) = GenBr.genPt A := (exists_gen A0 A j' i).choose_spec.2

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- `chainIso` moved to arbitrary points `x0 = j' η`, `x1 = i η`. -/
def trIso (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1) :
    stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) x0 ≅ stalk Λ G x1 := by
  subst h0 h1
  exact chainIso j' i Λ G η

/-- **The generic stalks are isomorphic**: `(j'_* i^* G)_{η̄_{A0}} ≅ G_{η̄_A}`. -/
def genIso [Nonempty U'] :
    stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0) ≅ stalk Λ G (GenBr.genPt A) :=
  trIso A0 A j' i Λ G (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

/-- The invariants of a subgroup `H`. -/
def invH (ρ : Representation Λ Γ V) (H : Subgroup Γ) : Submodule Λ V where
  carrier := {v | ∀ σ ∈ H, ρ σ v = v}
  add_mem' {a b} ha hb σ hσ := by
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c a ha σ hσ := by
    rw [map_smul, ha σ hσ]

theorem mem_invH (ρ : Representation Λ Γ V) (H : Subgroup Γ) (v : V) : v ∈ invH ρ H ↔ ∀ σ ∈ H, ρ σ v = v :=
  Iff.rfl

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

/-- `emb` is `R0`-linear. -/
theorem emb_algebraMap (r : R0) : emb A K Ω (algebraMap R0 (maxUnram A K) r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 K (maxUnram A K), AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- `emb` as an `R0`-algebra map. -/
def embR0 : maxUnram A K →ₐ[R0] Ω := { (emb A K Ω).toRingHom with commutes' := emb_algebraMap A K Ω R0 }

theorem embR0_apply (x : maxUnram A K) : embR0 A K Ω R0 x = emb A K Ω x := rfl

theorem fix_R0 (σ : Ω ≃ₐ[κ] Ω) (r : R0) : σ (algebraMap R0 Ω r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 κ Ω, AlgEquiv.commutes]

instance smulComm_gal : SMulCommClass (Ω ≃ₐ[κ] Ω) R0 Ω where
  smul_comm σ r x := by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul, fix_R0 Ω κ R0 σ r]

section Lift

variable (h : Function.Surjective (algebraMap K κ))

/-- `emb(K_U)` as an intermediate field of `Ω/κ`. -/
def Eκ : IntermediateField κ Ω :=
  { (emb A K Ω).fieldRange.toSubfield with
    algebraMap_mem' := fun c => by
      obtain ⟨r, rfl⟩ := h c
      refine ⟨algebraMap K (maxUnram A K) r, ?_⟩
      show emb A K Ω (algebraMap K (maxUnram A K) r) = algebraMap κ Ω (algebraMap K κ r)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }

theorem mem_Eκ (x : Ω) : x ∈ Eκ A K Ω κ h ↔ ∃ e, emb A K Ω e = x := Iff.rfl

theorem fixE_R0 (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) (r : R0) : τ (algebraMap R0 Ω r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 κ Ω, IsScalarTower.algebraMap_apply κ (Eκ A K Ω κ h) Ω, AlgEquiv.commutes]

instance smulComm_E : SMulCommClass (Ω ≃ₐ[Eκ A K Ω κ h] Ω) R0 Ω where
  smul_comm σ r x := by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul, fixE_R0 A K Ω κ R0 h σ r]

end Lift

end RamanujanPetersson.EtCompact.InGal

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

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- Transport of stalks along an equality of points is natural. -/
theorem eqToHom_stalk_natural {F F' : EtSh Λ X} (φ : F ⟶ F') {x y : X} (h : x = y) :
    eqToHom (congrArg (stalk Λ F) h) ≫ ((geomPtAt y).stalkF Λ).map φ =
      ((geomPtAt x).stalkF Λ).map φ ≫ eqToHom (congrArg (stalk Λ F') h) := by
  subst h
  simp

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

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_GGerm =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 1: germs of global sections

For a geometric point `t` of `Y` and a global section `z` of `F` (a section over `etId Y`),
**`gg t F z`** is its germ at `t` (over `etId Y` at the unique fibre element `t.top`).
* `toEtId_ext` (maps to `etId Y` are unique), `germ_restrict` (the germ of a restriction of `z` is `gg z`);
* `map_gg` (sheaf maps), `sheafFiber_gg` (morphisms of points), `resFib_gg` (stalks of a restriction),
  `resTrIso_gg`, `resTrIso_inv_gg`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GGerm

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ]

section Gen

variable {Y : Scheme.{u}}

/-- Maps to the identity `etId Y` are unique. -/
theorem toEtId_ext {W : Y.Etale} (f g : W ⟶ etId Y) : f = g :=
  MorphismProperty.Over.Hom.ext (((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)).trans
    ((Category.comp_id g.left).symm.trans (MorphismProperty.Over.w g)).symm)

/-- Stalk maps of sheaf maps on global germs. -/
theorem map_gg (t : GeomPt Y) {F F' : EtSh Λ Y} (ψ : F ⟶ F') (z : F.obj.obj (op (etId Y))) :
    ((t.stalkF Λ).map ψ).hom (gg t F z) = gg t F' ((ψ.hom.app (op (etId Y))).hom z) := by
  have h := GrothendieckTopology.Point.toPresheafFiber_naturality (A := ModuleCat.{u} Λ) t.point ψ.hom
    (etId Y) t.top
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) h

end Gen

section Res

end Res

section Tr

end Tr

end RamanujanPetersson.EtCompact.GGerm

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

/-- Pasting five commutative squares. -/
theorem paste5 {C : Type*} [Category C] {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : C} {e : x0 ⟶ x1} {b : x1 ⟶ x2}
    {c : x2 ⟶ x3} {a : x3 ⟶ x4} {g : x4 ⟶ x5} {e' : y0 ⟶ y1} {b' : y1 ⟶ y2} {c' : y2 ⟶ y3} {a' : y3 ⟶ y4}
    {g' : y4 ⟶ y5} {m0 : x0 ⟶ y0} {m1 : x1 ⟶ y1} {m2 : x2 ⟶ y2} {m3 : x3 ⟶ y3} {m4 : x4 ⟶ y4} {m5 : x5 ⟶ y5}
    (h1 : m0 ≫ e' = e ≫ m1) (h2 : m1 ≫ b' = b ≫ m2) (h3 : m2 ≫ c' = c ≫ m3) (h4 : m3 ≫ a' = a ≫ m4)
    (h5 : m4 ≫ g' = g ≫ m5) :
    m0 ≫ e' ≫ b' ≫ c' ≫ a' ≫ g' = (e ≫ b ≫ c ≫ a ≫ g) ≫ m5 := by
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- Transport of global germs along an equality of points. -/
theorem eqToHom_gg (P : EtSh Λ X) {x y : X} (h : x = y) (z : P.obj.obj (op (etId X))) :
    (eqToHom (congrArg (stalk Λ P) h)).hom (gg (geomPtAt x) P z) = gg (geomPtAt y) P z := by
  subst h
  rfl

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}} (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z)))

/-- The map from an etale `Z`-scheme to `etId Z`. -/
def toId (W : Z.Etale) : W ⟶ etId Z := MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial

theorem restr_eq {W : Z.Etale} (m m' : W ⟶ etId Z) : (F.obj.map m.op).hom z = (F.obj.map m'.op).hom z := by
  rw [toEtId_ext m m']

theorem restr1 {W W' : Z.Etale} (f : W' ⟶ W) (m : W ⟶ etId Z) (m' : W' ⟶ etId Z) :
    (F.obj.map f.op).hom ((F.obj.map m.op).hom z) = (F.obj.map m'.op).hom z := by
  rw [← restr_eq F z (f ≫ m) m', op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem restr2 {W W' W'' : Z.Etale} (g : W'' ⟶ W') (f : W' ⟶ W) (m : W ⟶ etId Z) (m' : W'' ⟶ etId Z) :
    (F.obj.map g.op).hom ((F.obj.map f.op).hom ((F.obj.map m.op).hom z)) = (F.obj.map m'.op).hom z := by
  rw [restr1 F z f m (f ≫ m), restr1 F z g (f ≫ m) m']

theorem restr3 {W W' W'' W''' : Z.Etale} (h : W''' ⟶ W'') (g : W'' ⟶ W') (f : W' ⟶ W) (m : W ⟶ etId Z)
    (m' : W''' ⟶ etId Z) :
    (F.obj.map h.op).hom ((F.obj.map g.op).hom ((F.obj.map f.op).hom ((F.obj.map m.op).hom z))) =
      (F.obj.map m'.op).hom z := by
  rw [restr1 F z f m (f ≫ m), restr2 F z h g (f ≫ m) m']

end Restr

section Sec

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- `1 ∈ (Λ_X)_x̄` is the germ of the global section `1`. -/
theorem oneStalk_gg {X : Scheme.{0}} (x : X) :
    oneStalk Λ x = gg (geomPtAt x) (unitSh Λ X) ((constUnit (ModuleCat.of Λ Λ) (etId X)).hom 1) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ (1 : Λ))
    (constUnit_germ (geomPtAt x) (ModuleCat.of Λ Λ) (etId X) (geomPtAt x).top)).symm

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_EtCompact_PushStk =====
section

/-!
# S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`

* **`pushStkIso j u F : (j_* F)_{j u} ≅ F_u`** for an open immersion `j` (`resTrIso⁻¹` and the counit iso),
  `pushStkIso_hom`, **`pushStkIso_natural`**;
* `isClosed_of_not_mem_range`: for a nonempty open `j : Spec A ⟶ P¹`, every point off the image is closed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.PushStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.SpPr

/-- Pasting two commutative squares. -/
theorem paste2 {C : Type*} [Category C] {x0 x1 x2 y0 y1 y2 : C} {e : x0 ⟶ x1} {b : x1 ⟶ x2} {e' : y0 ⟶ y1}
    {b' : y1 ⟶ y2} {m0 : x0 ⟶ y0} {m1 : x1 ⟶ y1} {m2 : x2 ⟶ y2} (h1 : m0 ≫ e' = e ≫ m1)
    (h2 : m1 ≫ b' = b ≫ m2) : m0 ≫ e' ≫ b' = (e ≫ b) ≫ m2 := by
  rw [reassoc_of% h1, h2, Category.assoc]

section Gen

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u : U)

/-- **(T3) `(j_* F)_{j u} ≅ F_u`** for an open immersion `j`. -/
def pushStkIso (F : EtSh Λ U) : stalk Λ ((push j Λ).obj F) (j u) ≅ stalk Λ F u :=
  (resTrIso j u Λ ((push j Λ).obj F)).symm ≪≫ ((geomPtAt u).stalkF Λ).mapIso ((asIso (resAdj j Λ).counit).app F)

theorem pushStkIso_hom (F : EtSh Λ U) : (pushStkIso j u F).hom =
    (resTrIso j u Λ ((push j Λ).obj F)).inv ≫ ((geomPtAt u).stalkF Λ).map ((resAdj j Λ).counit.app F) := rfl

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

variable {Λ : Type u} [CommRing Λ]

theorem eq_smul_one_of_iso {M : ModuleCat.{u} Λ} (e : M ≅ ModuleCat.of Λ Λ) (y : M) :
    y = (e.hom.hom y : Λ) • e.inv.hom (1 : Λ) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ y) e.hom_inv_id).symm.trans
    ((congrArg e.inv.hom (mul_one (e.hom.hom y)).symm).trans (e.inv.hom.map_smul (e.hom.hom y) 1))

/-- Every element of `(Λ_X)_x̄` is a multiple of `1`. -/
theorem unitSh_stalk_span {X : Scheme.{u}} (x : X) (y : stalk Λ (unitSh Λ X) x) :
    ∃ r : Λ, y = r • oneStalk Λ x :=
  ⟨_, eq_smul_one_of_iso (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)) y⟩

/-- Every element of `(j^* Λ_X)_y` is a multiple of `γ = resTrIso⁻¹ (1_{j y})`. -/
theorem resUnit_stalk_span {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (x : U)
    (y : stalk Λ ((res j Λ).obj (unitSh Λ X)) x) :
    ∃ r : Λ, y = r • (resTrIso j x Λ (unitSh Λ X)).inv.hom (oneStalk Λ (j x)) := by
  obtain ⟨r, hr⟩ := unitSh_stalk_span (j x) ((resTrIso j x Λ (unitSh Λ X)).hom.hom y)
  refine ⟨r, ?_⟩
  rw [← LinearMap.map_smul, ← hr]
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ y) (resTrIso j x Λ (unitSh Λ X)).hom_inv_id).symm

end Span

section P1

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_Lefschetz_UnrTower =====
section

/-!
# S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure

`IsUnramifiedSub A K L` asks that the inertia groups of `Gal(L/K)` on the integral closure of `A` in `L` vanish.
If `R → S → K` is a tower with `S` integral over `R`, the integral closures of `R` and `S` in `L` are the same
subring of `L` (as `Gal(L/K)`-rings), so `unramSet S K = unramSet R K` and `maxUnram S K = maxUnram R K`.
Applications: `maxUnram (Rfin 𝔽_q F) F = maxUnram 𝔽_q[X] F`, and for a covering function field `E` with full
constant field `k'` (L4a) `maxUnram (Rfin k' E) E = maxUnram 𝔽_q[X] E` (`k'[X]` is integral over `𝔽_q[X]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism -/

section InertiaTransport

variable {G B B' : Type} [Group G] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G B']

theorem inertia_eq_bot_of_equiv (f : B ≃+* B') (hf : ∀ (σ : G) (b : B), f (σ • b) = σ • f b)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (Q' : Ideal B') (hQ' : Q'.IsPrime) :
    Q'.inertia G = ⊥ := by
  have hP : (Q'.comap f).IsPrime := Ideal.IsPrime.comap _
  rw [eq_bot_iff]
  intro σ hσ
  have hin : σ ∈ (Q'.comap f).inertia G := by
    intro y
    show f (σ • y - y) ∈ Q'
    rw [map_sub, hf]
    exact hσ (f y)
  rw [h _ hP] at hin
  exact hin

end InertiaTransport

/-! ### Integral towers `R → S → K` give the same `K_U` -/

section Tower

variable (R S K : Type) [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K] [Algebra.IsIntegral R S]

theorem isScalarTower_sub (L : IntermediateField K (AlgebraicClosure K)) : IsScalarTower R S L :=
  IsScalarTower.of_algebraMap_eq fun r => by
    apply Subtype.ext
    show algebraMap R (AlgebraicClosure K) r = algebraMap S (AlgebraicClosure K) (algebraMap R S r)
    rw [IsScalarTower.algebraMap_apply R K (AlgebraicClosure K),
      IsScalarTower.algebraMap_apply S K (AlgebraicClosure K), ← IsScalarTower.algebraMap_apply R S K]

theorem isIntegral_iff_tower (L : IntermediateField K (AlgebraicClosure K)) (x : L) :
    IsIntegral S x ↔ IsIntegral R x := by
  have := isScalarTower_sub R S K L
  exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

end Apps

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

variable {G G' B B' : Type} [Group G] [Group G'] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G' B']

theorem inertia_eq_bot_of_equiv₂ (f : B ≃+* B') (g : G ≃* G') (hf : ∀ (σ : G) (b : B), f (σ • b) = g σ • f b)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (Q' : Ideal B') (hQ' : Q'.IsPrime) :
    Q'.inertia G' = ⊥ := by
  have hP : (Q'.comap f).IsPrime := Ideal.IsPrime.comap _
  rw [eq_bot_iff]
  intro σ' hσ'
  have hin : g.symm σ' ∈ (Q'.comap f).inertia G := by
    intro y
    show f (g.symm σ' • y - y) ∈ Q'
    rw [map_sub, hf, MulEquiv.apply_symm_apply]
    exact hσ' (f y)
  rw [h _ hP, Subgroup.mem_bot] at hin
  rw [Subgroup.mem_bot, ← g.apply_symm_apply σ', hin, map_one]

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- `L` is a finite Galois subextension of `Ω/K`, unramified over `A`. -/
def UnrIn (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
    (L : IntermediateField K Ω) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧
    ∀ Q : Ideal (integralClosure A L), Q.IsPrime → Q.inertia (L ≃ₐ[K] L) = ⊥

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

theorem map_map_symm (ι : Ω₁ ≃ₐ[K] Ω₂) (L : IntermediateField K Ω₁) :
    (L.map (ι : Ω₁ →ₐ[K] Ω₂)).map (ι.symm : Ω₂ →ₐ[K] Ω₁) = L := by
  ext x
  simp only [IntermediateField.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨ι x, ⟨x, hx, rfl⟩, by simp⟩

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPBC_B_ProjA =====
section

/-!
# S4-EtPBC-B, E2: the projection formula on stalks, rank one

For `c : Cpt f` with `PBCGood` for `c.fbar` at `s` and `K` on `B` with `s^* K ≅ Λ` (a lisse sheaf of rank one
at a geometric point): **`proj_stalk_one`**: `(R^q f_!(F ⊗ f^* K))_s ≃+ (R^q f_! F)_s`.
Through `rshriek_stalk`: on the geometric fibre `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* s^* K ≅ ι_X^* F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Proj

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) (Λ : Type u) [CommRing Λ]

/-- The fibre square: `ι_X ≫ f = f_s ≫ s`. -/
theorem cptιX_comp : cptιX c s ≫ f = cptfs c s ≫ s.pt := by
  have h1 : cptιX c s ≫ f = cptιX c s ≫ c.j ≫ c.i ≫ c.fbar := congrArg (cptιX c s ≫ ·) c.comm'
  rw [h1]
  dsimp only [cptιX, cptfs, cptιZ, fibι]
  rw [pullback.condition_assoc, pullback.condition_assoc, pullback.condition]
  simp only [Category.assoc]

end Proj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtArith_A_FrobNat =====
section

/-!
# S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`

* `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` for a sheaf map `a : F ⟶ G` (`S = univ`);
* `hcIso_natural`: `hcIso` (S4-EtPBC-B) commutes with `hcMapU`.
(Part 6b, `Def_RP_EtArith_A_FrobNatB`: `hcTr_natural`, `arithHc_natural`, `frobHc_natural`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section ExtAlg

end ExtAlg

variable {Λ : Type u} [CommRing Λ]

section Map

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (Λ) in
/-- **`H^n_c(X, -)` on sheaf maps** (`S = univ`, through `cut univ ≅ id`). -/
def hcMapU {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) : c.Hc Λ Set.univ F n →+ c.Hc Λ Set.univ G n :=
  Hmap Λ ((c.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)) n

end Map

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_FrobNatB =====
section

/-!
# S4-EtArith-A, part 6b (row FROB-HC): naturality of `frob` on `H_c` in Weil maps

* `cutTrIso_natural`, **`hcTr_natural`** (S4-EtPBC-C2's `hcTr d` is natural in the sheaf, for a self-`CptIso`
  `d : CptIso c c`, the Frobenius setting);
* **`arithHc_natural`, `frobHc_natural`**: for a Weil map `a : W ⟶ W'` on `(X, d.eX)`,
  `frob ∘ a_* = a_* ∘ frob` on `H^n_c(X, -)`.

Kernel cost note: every declaration whose statement mentions `H^n_c` pays about 2.5 s of kernel time per scheme
(the raw `HasExt` proof `H._proof_8`); `hcTr_natural` is therefore stated for `d : CptIso c c` (one scheme), and
`arithHc_natural` is a term-mode instance of the generic `comm2`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

universe u

section GenSq

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D']

/-- Generic form of the `cutTrIso` square: a twisting iso `τ : E ⋙ P ≅ Q ⋙ E'` conjugated by isos. -/
theorem trSq_natural (E : C ⥤ D) (P : D ⥤ D') (Q : C ⥤ C') (E' : C' ⥤ D') (τ : E ⋙ P ≅ Q ⋙ E')
    {F G F₀ G₀ : C} {F₁ G₁ : C'} (uF : F₀ ≅ F) (uG : G₀ ≅ G) (vF : F₁ ≅ Q.obj F) (vG : G₁ ≅ Q.obj G)
    (a : F ⟶ G) :
    P.map (E.map (uF.hom ≫ a ≫ uG.inv)) ≫ (τ.app G₀ ≪≫ E'.mapIso (Q.mapIso uG ≪≫ vG.symm)).hom =
      (τ.app F₀ ≪≫ E'.mapIso (Q.mapIso uF ≪≫ vF.symm)).hom ≫ E'.map (vF.hom ≫ Q.map a ≫ vG.inv) := by
  have e := τ.hom.naturality (uF.hom ≫ a ≫ uG.inv)
  simp only [Functor.comp_map] at e
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, reassoc_of% e]
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]

end GenSq

variable {Λ : Type u} [CommRing Λ]

section Tr

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- The square behind `hcTr_natural` (generic `trSq_natural`). -/
theorem cutTrIso_natural {F G : EtSh Λ X₁} (a : F ⟶ G) :
    (pull d.eP.hom Λ).map ((c₁.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)) ≫
        (cutTrIso d Λ G).hom =
      (cutTrIso d Λ F).hom ≫ (c₂.ext Λ).map ((cutUnivIso _).hom ≫ (pull d.eX.hom Λ).map a ≫
        (cutUnivIso _).inv) := by
  rw [cutTrIso_eq, cutTrIso_eq]
  exact trSq_natural (c₁.ext Λ) (pull d.eP.hom Λ) (pull d.eX.hom Λ) (c₂.ext Λ) (extTr d Λ)
    (cutUnivIso F) (cutUnivIso G) (cutUnivIso _) (cutUnivIso _) a

end Tr

section Frob

end Frob

end RamanujanPetersson.EtArithA

end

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

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- The boundary sheaf has zero generic stalk. -/
theorem P1.isZero_bdQ (hη : P1.genPt k ∈ Set.range j) (G : EtSh Λ U) :
    IsZero (Cech.Mx (bdQ j G) (P1.genPt k)) := by
  obtain ⟨t, ht⟩ := hη
  rw [← ht]
  exact StkTr.isZero_cokernel_counit j _ t

/-- **`H^(m+1)(P¹, Q) = 0`**. -/
theorem P1.bdQ_acyclic (hη : P1.genPt k ∈ Set.range j) (G : EtSh Λ U) :
    ∀ (m : ℕ) (e : H Λ (bdQ j G) (m + 1)), e = 0 :=
  P1.H_closed k _ (P1.isZero_bdQ j hη G)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtLeray_ExtV =====
section

/-!
# S4-EtLeray, part 17: vanishing below the row (`Ext` form)

`adj : L ⊣ R`, `L : D ⥤ C` exact, `C` with enough injectives, `R` left exact.
* `ext1_eq_zero`: `R N` injective and `R¹ N = 0` ⇒ `Ext¹(L A, N) = 0`;
* `ext_row_eq_zero j`: `R N` injective, `R^(q+1) N = 0` for `q ≠ j` ⇒ `Ext^(n+1)(L A, N) = 0` for `n < j`;
* **`ext_eq_zero_of_lt`**: `R^q N = 0` for all `q ≠ i` ⇒ `Ext^n(L A, N) = 0` for `n < i`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D)

attribute [local instance] Ext.subsingleton_of_injective

include adj in
/-- `R N` injective and `R¹ N = 0` ⇒ `Ext¹(L A, N) = 0`. -/
theorem ext1_eq_zero {N : C} (P : InjectiveResolution N) [Injective (R.obj N)]
    (h1 : IsZero ((R.rightDerived 1).obj N)) (x : Ext (L.obj A) N 1) : x = 0 := by
  have : Injective ((presQ P).map R).X₁ := injective_presQR_X₁ P R
  have : Injective (presQ P).X₂ := (inferInstance : Injective (P.cocomplex.X 0))
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ (L.obj A) (presQ_shortExact P) x
    (Subsingleton.elim _ _) (zero_add 1)
  obtain ⟨y0, rfl⟩ := (edge_zero_bijective adj A (Qc P)).2 y
  have : Injective (R.obj (presQ P).X₁) := injective_presQR_X₁ P R
  have hs : Subsingleton (Ext A (R.obj (presQ P).X₁) (0 + 1)) := Ext.subsingleton_of_injective _ _ 0
  exact (edge_comp_extClass adj A (presQ_shortExact P) (presQ_map_shortExact P R h1) y0).symm.trans
    ((congrArg (edge adj A (presQ P).X₁ (0 + 1)) (@Subsingleton.elim _ hs _ 0)).trans (map_zero _))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_Swan_LocQa =====
section

/-!
# S4-Swan (K2), part 7: tools for the quotient formula (Serre, Local Fields IV §1 Prop 3)

For `H` normal in `G` and `ϖH ∈ L^H` with `v ϖH = |H|`, where `v(L^H \ 0) ⊆ |H| ℤ` (`QData`):
`v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)` for `σ ∉ H` (`v_quot`). Serre's proof with `f = ∏_{h ∈ H} (X - h ϖ)`;
monogenicity `B = A[ϖ]` is replaced by successive approximation through `res` (`approx`) plus the fact that
`∑_{k < |H|} c_k ϖ^k` with `c_k ∈ L^H` has the valuation of its smallest term (`v_sum_le_of_distinct`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Polynomial

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

variable (H : Subgroup G) [Fintype H]

variable {D H}

theorem QData.resH {ϖH : L} (hq : D.QData H ϖH) : ∀ x : L, (∀ h ∈ H, h • x = x) → 0 ≤ D.v x →
    ∃ a : L, (∀ σ : G, σ • a = a) ∧ ((Fintype.card H : ℕ) : WithTop ℤ) ≤ D.v (x - a) := by
  intro x hxH hx
  obtain ⟨a, ha, hva⟩ := D.res x hx
  refine ⟨a, ha, ?_⟩
  by_cases h0 : x - a = 0
  · rw [h0, AddValuation.map_zero]; exact le_top
  obtain ⟨k, hk⟩ := hq.val (x - a) (fun h hh => by rw [smul_sub, hxH h hh, ha h]) h0
  rw [hk] at hva ⊢
  have h1 : (1 : ℤ) ≤ Fintype.card H * k := WithTop.coe_le_coe.1 (by rw [WithTop.coe_one]; exact hva)
  have hc : (0 : ℤ) ≤ Fintype.card H := Int.natCast_nonneg _
  have hk1 : 1 ≤ k := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_mul_of_one_le_right hc hk1

theorem QData.v_term_ne {ϖH : L} (hq : D.QData H ϖH) {c d : L} (hc : ∀ h ∈ H, h • c = c)
    (hd : ∀ h ∈ H, h • d = d) {i j : ℕ} (hi : i < Fintype.card H) (hj : j < Fintype.card H)
    (hij : i ≠ j) (hc0 : c * D.ϖ ^ i ≠ 0) : D.v (c * D.ϖ ^ i) ≠ D.v (d * D.ϖ ^ j) := by
  obtain ⟨m, hm⟩ := hq.val c hc (left_ne_zero_of_mul hc0)
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul, AddValuation.map_zero]
    exact fun h => hc0 ((D.v.top_iff).1 h)
  obtain ⟨n, hn⟩ := hq.val d hd hd0
  rw [D.v_mul_pow, D.v_mul_pow, hm, hn, ← WithTop.coe_natCast, ← WithTop.coe_natCast,
    ← WithTop.coe_add, ← WithTop.coe_add, Ne, WithTop.coe_eq_coe]
  intro h
  have he : (0 : ℤ) ≤ Fintype.card H := Int.natCast_nonneg _
  have hi' : (i : ℤ) < Fintype.card H := by exact_mod_cast hi
  have hj' : (j : ℤ) < Fintype.card H := by exact_mod_cast hj
  have hij' : (i : ℤ) ≠ j := by exact_mod_cast hij
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · have : m + 1 ≤ n := hmn
    nlinarith
  · subst hmn; exact hij' (by linarith)
  · have : n + 1 ≤ m := hmn
    nlinarith

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_HerbQ =====
section

/-!
# S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula

`π : G →* Q` surjective with kernel `H`, ramification functions `R` on `G` and `S` on `Q` satisfying Serre's
quotient formula (IV §1 Prop 3) `i_Q(s) |H| = ∑_{π σ = s} i_G(σ)` for `s ≠ 1` (`QuotFormula`). Then
(Serre IV §3 Lemma 5, Prop 15, Herbrand's theorem):
* `i_Q(s) - 1 = φ_H(i_G(σ_s) - 1)` for a lift `σ_s` of maximal `i` (`toNat_i_eq`);
* `φ_Q(φ_H(m)) = φ_G(m)` whenever `φ_H(m)` is a natural number (`phi_trans`);
* `π(G^v) = Q^v` (`map_upper`): upper numbering is compatible with quotients.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace RamFn

variable {G Q : Type*} [Group G] [Group Q] [Fintype G] [Fintype Q] [DecidableEq Q]
  (R : RamFn G) (S : RamFn Q) (π : G →* Q)

/-- Serre IV §1 Prop 3: `i_Q(s) |H| = ∑_{π σ = s} i_G(σ)` for `s ≠ 1`. -/
def QuotFormula : Prop :=
  ∀ s : Q, s ≠ 1 → (S.i s).toNat * Nat.card π.ker = ∑ σ ∈ fib π s, (R.i σ).toNat

/-- `∑_σ w σ m = |G| (φ m + 1)`. -/
theorem sum_w {K : Type*} [Group K] [Fintype K] (T : RamFn K) (m : ℕ) :
    (∑ σ : K, (T.w σ m : ℚ)) = Nat.card K * (T.phi m + 1) := by
  rw [phi, sub_add_cancel, mul_div_cancel₀ _ (cardG_pos (G := K)).ne']

variable {π} (hπ : Function.Surjective π)
include R hπ

theorem fib_nonempty (s : Q) : (fib π s).Nonempty := by
  obtain ⟨σ, hσ⟩ := hπ s
  exact ⟨σ, by simp [fib, hσ]⟩

/-- A lift of `s` with maximal `i`. -/
def best (s : Q) : G :=
  Classical.choose (Finset.exists_max_image (fib π s) R.i (fib_nonempty R hπ s))

theorem best_spec (s : Q) :
    R.best hπ s ∈ fib π s ∧ ∀ σ ∈ fib π s, R.i σ ≤ R.i (R.best hπ s) :=
  Classical.choose_spec (Finset.exists_max_image (fib π s) R.i (fib_nonempty R hπ s))

theorem map_best (s : Q) : π (R.best hπ s) = s := by
  have h := (R.best_spec hπ s).1
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

theorem best_one : R.best hπ 1 = 1 := by
  rw [← R.i_eq_top]
  have h := (R.best_spec hπ 1).2 1 (by simp [fib])
  rw [R.i_one] at h
  exact top_le_iff.1 h

theorem best_ne_one {s : Q} (hs : s ≠ 1) : R.best hπ s ≠ 1 := fun h => hs (by
  rw [← R.map_best hπ s, h, map_one])

theorem map_best_mul (s : Q) (τ : π.ker) : π (R.best hπ s * τ) = s := by
  rw [map_mul, R.map_best hπ s, (MonoidHom.mem_ker).1 τ.2, mul_one]

theorem i_best_mul (s : Q) (τ : π.ker) :
    R.i (R.best hπ s * τ) = min (R.i τ) (R.i (R.best hπ s)) :=
  R.i_mul_eq_min ((R.best_spec hπ s).2 _ (by simp [fib, R.map_best_mul hπ s τ]))

/-- The fibre over `s` is `σ_s H`. -/
theorem sum_fib {M : Type*} [AddCommMonoid M] (s : Q) (g : G → M) :
    ∑ σ ∈ fib π s, g σ = ∑ τ : π.ker, g (R.best hπ s * τ) := by
  symm
  refine Finset.sum_bij (fun τ _ => R.best hπ s * τ) (fun τ _ => ?_) (fun a _ b _ h => ?_)
    (fun σ hσ => ?_) (fun τ _ => rfl)
  · simp [fib, R.map_best_mul hπ s τ]
  · exact Subtype.ext (mul_left_cancel h)
  · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨⟨(R.best hπ s)⁻¹ * σ, ?_⟩, Finset.mem_univ _, mul_inv_cancel_left _ _⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, R.map_best hπ s, hσ, inv_mul_cancel]

theorem sum_total {M : Type*} [AddCommMonoid M] (g : G → M) :
    ∑ σ : G, g σ = ∑ s : Q, ∑ τ : π.ker, g (R.best hπ s * τ) := by
  rw [← Finset.sum_fiberwise Finset.univ π g]
  exact Finset.sum_congr rfl fun s _ => R.sum_fib hπ s g

theorem card_eq : (Nat.card G : ℚ) = Nat.card Q * Nat.card π.ker := by
  have h := R.sum_total hπ (fun _ => (1 : ℚ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h]

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_Rep =====
section

/-!
# S4-Swan (K2), part 3: the Swan conductor of a representation

For a ramification function `R` on a finite group `G` (totally ramified, `G = G_0`) and a finite-dimensional
representation `ρ` of `G` over a field `k`, the Swan conductor (Serre, Local Fields VI §2)
`Sw(ρ) = ∑_{u ≥ 1} (|G_u|/|G|) codim V^{G_u}` (`swan`). It needs no hypothesis on `k`.
In characteristic zero it has the character form
`|G| Sw(ρ) = ∑_σ (i(σ) - 1)(dim V - tr ρ(σ))` (`card_mul_swan`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module

section Fix

end Fix

namespace RamFn

variable {G : Type*} [Group G] [Fintype G] (R : RamFn G)

/-- An index past every jump of the lower filtration. -/
def top : ℕ := Finset.univ.sup R.jdx

theorem jdx_le_top (σ : G) : R.jdx σ ≤ R.top := Finset.le_sup (Finset.mem_univ σ)

theorem lower_eq_bot {u : ℕ} (hu : R.top ≤ u) : R.lower (u + 1) = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ
  rw [Subgroup.mem_bot]
  by_contra h
  have h1 := (R.mem_lower_iff h (u + 1)).1 hσ
  have h2 := R.jdx_le_top σ
  omega

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- The Swan conductor `Sw(ρ) = ∑_{u ≥ 1} (|G_u|/|G|) codim V^{G_u}` (Serre VI §2). -/
def swan : ℚ := ∑ u ∈ Finset.range R.top,
  (Nat.card (R.lower (u + 1)) : ℚ) / Nat.card G * cod ρ (R.lower (u + 1))

theorem swan_eq_range {n : ℕ} (hn : R.top ≤ n) : R.swan ρ = ∑ u ∈ Finset.range n,
    (Nat.card (R.lower (u + 1)) : ℚ) / Nat.card G * cod ρ (R.lower (u + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [swan, Finset.sum_range_add]
  have h0 : ∀ x ∈ Finset.range d, (Nat.card (R.lower (R.top + x + 1)) : ℚ) / Nat.card G *
      cod ρ (R.lower (R.top + x + 1)) = 0 := by
    intro x _
    rw [R.lower_eq_bot (by omega : R.top ≤ R.top + x), cod_bot]
    simp
  rw [Finset.sum_eq_zero h0, add_zero]

/-- The Swan conductor as a sum of `φ`-increments (the integral of `codim V^{G^v}` over `v > 0`). -/
theorem swan_eq_phi {n : ℕ} (hn : R.top ≤ n) : R.swan ρ = ∑ u ∈ Finset.range n,
    (R.phi (u + 1) - R.phi u) * cod ρ (R.lower (u + 1)) := by
  rw [R.swan_eq_range ρ hn]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [R.phi_succ u, add_sub_cancel_left]

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_LocQc =====
section

/-!
# S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data

For `H ⊴ G` and `ϖH` with `D.QData H ϖH`, `nq σ = v(σ ϖH - ϖH)` is right-`H`-invariant, divisible by `|H|`
off `H`, and (quotient formula, part 9) `nq σ = ∑_{h ∈ H} i_G(σ h)`. So `i_{G/H}(σH) := nq σ / |H|` is a
`RamFn (G ⧸ H)` (`QData.ram`) satisfying Serre's `QuotFormula` (`QData.quotFormula`); hence Herbrand's theorem
`π(G^v) = (G/H)^v` (`QData.map_upper`) and `Sw_G(inf ρ) = Sw_{G/H}(ρ)` (`QData.swan_comp`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

theorem eq_natCast {w : WithTop ℤ} (h0 : 0 ≤ w) (ht : w ≠ ⊤) :
    w = ((toENat w).toNat : WithTop ℤ) := by
  induction w with
  | top => exact absurd rfl ht
  | coe a =>
    have ha : 0 ≤ a := by exact_mod_cast h0
    rw [toENat_coe, ENat.toNat_natCast, ← WithTop.coe_natCast, Int.toNat_of_nonneg ha]

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

/-- `v(σ ϖH - ϖH)` as a natural number. -/
def nq (ϖH : L) (σ : G) : ℕ := (toENat (D.v (σ • ϖH - ϖH))).toNat

variable {D} {H : Subgroup G} [Fintype H] {ϖH : L}

theorem QData.v_nonneg (hq : D.QData H ϖH) : 0 ≤ D.v ϖH := by
  rw [hq.v_eq]; exact_mod_cast Nat.zero_le _

end LocData

end

end Swan
end RamanujanPetersson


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

/-- Tower hypotheses (see the module docstring). -/
structure Tower : Prop where
  surj : Function.Surjective r
  compat : ∀ (σ : G') (x : L), σ • ι x = ι (r σ • x)
  v_iota : ∀ (x : L) (m : ℤ), D.v x = m →
    D'.v (ι x) = (((Fintype.card r.ker : ℤ) * m : ℤ) : WithTop ℤ)
  val : ∀ x : L', (∀ h ∈ r.ker, h • x = x) → x ≠ 0 →
    ∃ k : ℤ, D'.v x = (((Fintype.card r.ker : ℤ) * k : ℤ) : WithTop ℤ)

variable {D D' ι r}

/-- `ι ϖ` is quotient data for `ker r`. -/
theorem Tower.qdata (hT : Tower D D' ι r) : D'.QData r.ker (ι D.ϖ) where
  fix h hh := by rw [hT.compat, (MonoidHom.mem_ker).1 hh, one_smul]
  v_eq := by
    rw [hT.v_iota D.ϖ 1 (by rw [D.v_ϖ]; rfl), mul_one]
    rfl
  val := hT.val

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_BdLes =====
section

/-!
# S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`

`bdδ j G n : H^n(X, Q) → H^(n+1)(X, j_! j^* j_* G)` and elementwise exactness **`bd_exact₃`** (at `H^n(X, Q)`) and
**`bd_exact₁`** (at `H^(n+1)(X, j_! j^* j_* G)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The boundary map `H^n(X, Q) → H^(n+1)(X, j_! j^* j_* G)`. -/
def bdδ (G : EtSh Λ U) (n : ℕ) : H Λ (bdQ j G) n →+ H Λ (bdSC j G).X₁ (n + 1) :=
  (bd_shortExact j G).extClass.postcomp _ rfl

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_ParCoc =====
section

/-!
# S4-EtCompact, (c) T7c: a cocycle with a fixed lift is a coboundary on the fixing subgroup

For an extension `0 → M →i E →p Λ → 0` of representations (`IsRepExt`) and `w ∈ E`, if some `w'` with
`p w' = p w` is fixed by a subgroup `H`, then **`extCocycle h w`** restricted to `H` is a coboundary
(**`extCocycle_cobdry_of_fixed`**).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact.ParCoc

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

/-- **(T7c)** If `w'` with `p w' = p w` is fixed by `H`, then `g ↦ i⁻¹(g w - w)` is a coboundary on `H`. -/
theorem extCocycle_cobdry_of_fixed (h : IsRepExt ρ ρE i p) (w w' : E) (hp : p w' = p w) (H : Subgroup G)
    (hw' : ∀ τ ∈ H, ρE τ w' = w') : ∃ b : M, ∀ τ ∈ H, extCocycle h w τ = ρ τ b - b := by
  have hk : w' - w ∈ LinearMap.range i := by
    rw [h.exact, LinearMap.mem_ker, map_sub, hp, sub_self]
  obtain ⟨b', hb'⟩ := hk
  refine ⟨-b', fun τ hτ => h.inj ?_⟩
  have e1 : i (ρ τ b') = ρE τ (i b') := by
    rw [← LinearMap.comp_apply i (ρ τ), h.equiv_i τ, LinearMap.comp_apply]
  rw [i_extCocycle]
  simp only [map_sub, map_neg, e1, hb', hw' τ hτ]
  abel

end RamanujanPetersson.EtCompact.ParCoc

end

end

-- ===== S4.Def_RP_EtCompact_RelAlg =====
section

/-!
# S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)

For an extension `0 → M →i E →p Λ → 0` of representations (`IsRepExt`), a lift `w` of `1` and, for every
boundary index `s`, an `I_s`-fixed lift `w'_s` of `1`:

* `relB` (`b_s := i⁻¹ (w - w'_s)`), `relPair` (`(c_w, b)` with `c_w = extCocycle`), **`relPair_mem`** (it is a
  relative cocycle of `CurveCoh.Z1c`), `relClass` (its class in `CurveCoh.H1c`);
* **`relClass_congr`**: the class does not depend on the lift `w`;
* **`relPair_eq_of`**: a characterization through any linear `φ : E → I₀` that restricts to an injective `ι` on `M`
  and intertwines the actions with operators `T τ`; consequences **`relPair_add`**, **`relPair_eq_zero`**,
  **`relClass_add`**.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P]
  {M : Type} [AddCommGroup M] [Module Λ M] {ρ : Representation Λ P M}
  {E : Type} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ P E} {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}
  {S : Type}

/-- The boundary trivialisation `b_s := i⁻¹ (w - w'_s)`. -/
def relB (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w) (s : S) : M :=
  h.pre ⟨w - w' s, by rw [h.exact, LinearMap.mem_ker, map_sub, hp s, sub_self]⟩

omit [TopologicalSpace P] in
theorem i_relB (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w) (s : S) :
    i (relB h w w' hp s) = w - w' s :=
  h.i_pre _

/-- The relative cochain `(c_w, b)`. -/
def relPair (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w) :
    ((⊤ : Subgroup P) → M) × (S → M) :=
  (fun g => extCocycle h w g.1, relB h w w' hp)

section Phi

end Phi

end RamanujanPetersson.EtCompact.RelAlg

end

end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] [IsDomain A] in
theorem pi_fst_apply (x : P1 k) (y : stalk Λ (pbSES s).X₂ x) :
    (((geomPtAt x).stalkF Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))).hom
      ((((geomPtAt x).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)).hom y) =
      (((geomPtAt x).stalkF Λ).map s).hom ((((geomPtAt x).stalkF Λ).map (pbSES s).g).hom y) := by
  have e : pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s ≫ cokernel.π (Injective.ι (bdSC j G).X₁) =
      (pbSES s).g ≫ s := pullback.condition
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ y) (((geomPtAt x).stalkF Λ).map_comp _ _)).symm.trans
    ((congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt x).stalkF Λ).map φ) y) e).trans
      (congrArg (fun φ => ModuleCat.Hom.hom φ y) (((geomPtAt x).stalkF Λ).map_comp _ _)))

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLpsi_BrH1c =====
section

/-!
# S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`

* **`mapH1cEquiv`**: an equivariant linear equivalence `M ≃ₗ N` gives `H1c ρ Γ I ≃ₗ H1c ρ' Γ I`
  (`mapH1c` both ways).
* **`bridgeEquiv`** `: L_ψ(f)_η̄ ≃ₗ[Λ] Λ` (from `bridgeStalk`) intertwines the fibre representation with
  S4-ArtinSchreier's `lpsi f` (**`fibRep_eq_of_aut`**, **`isEquivariant_of_aut`**, generic in the sheaf and the
  stalk isomorphism; **`isEquivariant_bridge`**).
* **`h1cLpsiEquiv`**: for an open `j : U = Spec A ⟶ P¹_k` (`A` noetherian, integrally closed, an `F_q`-algebra,
  `K = Frac A`), `H¹_c(U, L_ψ(f)) ≃ₗ[Λ] H1c(lpsi f, ⊤, inertia at the boundary)` through S4-EtLin's `h1cEquivL`
  on `CurveHn.P1.cptOf j`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section MapEquiv

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {ρ : Representation k G M} {ρ' : Representation k G N}

omit [TopologicalSpace G] in
theorem isEquivariant_symm {e : M ≃ₗ[k] N} (he : CurveCoh.IsEquivariant ρ ρ' e.toLinearMap) :
    CurveCoh.IsEquivariant ρ' ρ e.symm.toLinearMap := fun g n => by
  apply e.injective
  have h := he g (e.symm n)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

end MapEquiv

section Bridge

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K] [IsIntegrallyClosed A] (Λ : Type) [CommRing Λ]

/-- `fibRep_eq_of_aut` as an equivariance (generic in `F` and `e`). -/
theorem isEquivariant_of_aut {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F)
    (e : stalk Λ F (genPt A) ≅ ModuleCat.of Λ Λ) (χ : Pi1 A K →* Λ)
    (h : ∀ σ : Gal (genPt A), ((geomPtAt (genPt A)).stalkAut Λ (galSpec (genPt A) σ) (galSpec_comp (genPt A) σ)).app F ≫
      e.hom = e.hom ≫ smulHom Λ (χ (genToPi1 A K σ))) :
    CurveCoh.IsEquivariant (EssSurj.fibRep A K F hF) ((Algebra.lmul Λ Λ).toRingHom.toMonoidHom.comp χ)
      e.toLinearEquiv.toLinearMap :=
  fun σ v => fibRep_eq_of_aut A K Λ hF e χ h σ v

end Bridge

section H1c

end H1c

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_Swan_GlobPc =====
section

/-!
# S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place

If `τ • P = P'` for two height-one primes of a Dedekind domain with a Galois action, then
`v_{P'}(τ x) = v_P(x)` (`adicAdd_smul_eq`), conjugation `σ ↦ τ⁻¹ σ τ` maps the inertia group of `P'` onto that
of `P` (`conjInertia`), and the two inertia local data form a `LocData.Tower` along `τ` with trivial kernel
(`conjTower`). Isomorphic representations have equal Swan conductors and breaks (`RamFn.swan_equiv`,
`RamFn.allBrk_equiv`), so the Swan conductor and breaks of `ρ` restricted to inertia agree at `P` and `P'`.
At `∞` the base `O_∞` is local, so the cover group acts transitively on the places over `∞`
(`GalCover.exists_smul_inf`), giving `GalCover.swanInf_eq` and `GalCover.allBrkInf_eq`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson

namespace Swan

section AdicConj

end AdicConj

section ConjInertia

end ConjInertia

section ConjTower

end ConjTower

section RepEquiv

variable {G : Type*} [Group G] {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (ρ₁ ρ₂ : Representation k G V) (e : V ≃ₗ[k] V) (he : ∀ g v, ρ₁ g (e v) = e (ρ₂ g v))
include he

theorem fixd_map_equiv (H : Subgroup G) : (fixd ρ₂ H).map (e : V →ₗ[k] V) = fixd ρ₁ H := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine (mem_fixd ρ₁).2 fun σ hσ => ?_
    rw [LinearEquiv.coe_coe, he, (mem_fixd ρ₂).1 hv σ hσ]
  · intro w hw
    refine Submodule.mem_map.2 ⟨e.symm w, (mem_fixd ρ₂).2 fun σ hσ => ?_, by simp⟩
    apply e.injective
    rw [← he, e.apply_symm_apply, (mem_fixd ρ₁).1 hw σ hσ]

theorem cod_equiv (H : Subgroup G) : cod ρ₁ H = cod ρ₂ H := by
  rw [cod, cod, ← fixd_map_equiv ρ₁ ρ₂ e he H, LinearEquiv.finrank_map_eq]

namespace RamFn

variable (R : RamFn G)

/-- Isomorphic representations have the same Swan conductor. -/
theorem swan_equiv [Fintype G] : R.swan ρ₁ = R.swan ρ₂ := by
  unfold swan
  exact Finset.sum_congr rfl fun u _ => by rw [cod_equiv ρ₁ ρ₂ e he]

end RamFn

end RepEquiv

section ConjRep

end ConjRep

section ConjSwan

end ConjSwan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Place

end Place

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_AS =====
section

/-!
# S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump

`LocData.ramFn_i_of_as`: if `σ y = y + c` with `v c = 0`, `v y = -N` (`N ≥ 1`), and `x y^b` is a uniformizer
for some `σ`-fixed `x` and some `b` with `v b = 0` (`p ∤ b`), then `i(σ) = N + 1` (the `L_ψ(f)` computation at
`∞`, `N = deg f`). `RamFn.ConstI R N` (every `σ ≠ 1` has `i σ = N + 1`) gives `G_u = G` for `u ≤ N`,
`G_{N+1} = 1`, `φ(m) = m` for `m ≤ N`, `G^v = G` exactly for `v ≤ N`, `Sw(ρ) = N codim V^G`, and every character
nontrivial on `G` has all breaks `N` (`ConstI.chiAllBrk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Swan

noncomputable section

section Val

end Val

namespace LocData

end LocData

namespace RamFn

variable {G : Type*} [Group G] [Fintype G] {R : RamFn G}

/-- One jump at `N`: every `σ ≠ 1` has `i σ = N + 1`. -/
def ConstI (R : RamFn G) (N : ℕ) : Prop := ∀ σ : G, σ ≠ 1 → R.i σ = (N + 1 : ℕ)

variable {N : ℕ} (hR : R.ConstI N)
include hR

theorem ConstI.lower_of_le {u : ℕ} (hu : u ≤ N) : R.lower u = ⊤ :=
  eq_top_iff.2 fun σ _ => by
    by_cases h : σ = 1
    · subst h; exact (R.lower u).one_mem
    · rw [mem_lower, hR σ h]; exact Nat.cast_le.2 (by omega)

theorem ConstI.jdx_eq {σ : G} (h : σ ≠ 1) : R.jdx σ = N := by
  rw [jdx, hR σ h, ENat.toNat_natCast]; omega

theorem ConstI.top_le : R.top ≤ N := Finset.sup_le fun σ _ => by
  by_cases h : σ = 1
  · subst h; rw [jdx, R.i_one, ENat.toNat_top]; omega
  · rw [hR.jdx_eq h]

theorem ConstI.card_div : (Nat.card (⊤ : Subgroup G) : ℚ) / Nat.card G = 1 := by
  rw [Subgroup.card_top]; exact div_self (cardG_pos (G := G)).ne'

theorem ConstI.swan {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    R.swan ρ = N * cod ρ ⊤ := by
  have h : ∀ u ∈ Finset.range N,
      (Nat.card (R.lower (u + 1)) : ℚ) / Nat.card G * cod ρ (R.lower (u + 1)) = cod ρ ⊤ := by
    intro u hu
    rw [hR.lower_of_le (by have := Finset.mem_range.1 hu; omega), hR.card_div, one_mul]
  rw [R.swan_eq_range ρ hR.top_le, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrFix =====
section

/-!
# S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"

* `conj_mem_inertia`: inertia is stable under conjugation (translate the prime by the conjugating element).
* `mem_fixingSubgroup_iSup`: an automorphism fixes a compositum iff it fixes every piece.
* `exists_unramSet_ge`: a finite `E ⊆ K_U` lies in one unramified finite Galois `N`.
* `fix_of_unram`, `fix_of_unrIn`: an automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified
  Galois `L ⊆ M` over `K`, and (if it fixes `E`) every unramified Galois `L' ⊆ M` over `E`.
* `le_sepCl_of_unrIn`: a Galois extension `L'` of `E ⊆ N` is separable over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Conj

end Conj

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- A finite `E ⊆ K_U` lies in one unramified finite Galois subextension. -/
theorem exists_unramSet_ge (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) : ∃ N ∈ unramSet A K, E ≤ N := by
  classical
  let b := Module.finBasis K E
  let t : Finset (AlgebraicClosure K) := Finset.univ.image (fun i => ((b i : E) : AlgebraicClosure K))
  have hs : ∀ x ∈ t, x ∈ maxUnram A K := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hE (b i).2
  obtain ⟨N, hN, hadj⟩ := exists_unramSet_of_finite A K t hs
  refine ⟨N, hN, fun x hx => hadj ?_⟩
  show ((⟨x, hx⟩ : E) : AlgebraicClosure K) ∈ IntermediateField.adjoin K (t : Set (AlgebraicClosure K))
  rw [← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum]
  refine sum_mem (fun i _ => ?_)
  rw [IntermediateField.coe_smul]
  exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin K _
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

end Fix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockE =====
section

/-!
# S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart

For an open `H ≤ π₁(U)` (`U = Spec Rfin`): `exists_E_of_open` gives a finite separable `E ⊆ K_U` with
`range thetaE = H`, every `τ ∈ H` fixing `E` and every point of `K_U` fixed by `H` lying in `E` (Galois
correspondence through `pi1Congr`). `thetaE_isFrobLift_iff` transports Frobenius lifts along `thetaE` at any level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section Val

variable {K : Type} [Field K]

/-- `autCongr (equivOfEq h)` acts on underlying points of `K̄` as the original automorphism (after `subst`, so the
kernel never compares the two subtypes). -/
theorem autCongr_val {M₁ M₂ : IntermediateField K (AlgebraicClosure K)} (h : M₁ = M₂) (σ : M₁ ≃ₐ[K] M₁) (x : M₁)
    (y : M₂) (hxy : (x : AlgebraicClosure K) = y) :
    ((((IntermediateField.equivOfEq h).autCongr σ) y : M₂) : AlgebraicClosure K) = (σ x : AlgebraicClosure K) := by
  subst h
  have e : y = x := Subtype.ext hxy.symm
  subst e
  rw [IntermediateField.equivOfEq_rfl]
  rfl

end Val

section BlockE

end BlockE

section FixGen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- `exists_sub_of_isOpen` plus: the points of `K_U` fixed by `Δ` lie in `E`. -/
theorem exists_sub_fix (Δ : Subgroup (Pi1 A K)) (hΔ : IsOpen (Δ : Set (Pi1 A K))) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K), FiniteDimensional K E ∧
      (∀ τ : Pi1 A K, τ ∈ Δ ↔ ∀ x (hx : x ∈ E), τ ⟨x, hE hx⟩ = ⟨x, hE hx⟩) ∧
      (∀ y : maxUnram A K, (∀ τ ∈ Δ, τ y = y) → (y : AlgebraicClosure K) ∈ E) := by
  let F₀ := IntermediateField.fixedField Δ
  have hfix : F₀.fixingSubgroup = Δ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Δ, Subgroup.isClosed_of_isOpen Δ hΔ⟩
  have hfd : FiniteDimensional K F₀ := (InfiniteGalois.isOpen_iff_finite F₀).1 (by rw [hfix]; exact hΔ)
  refine ⟨F₀.map (maxUnram A K).val, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := (IntermediateField.mem_map _).1 hx
    exact y.2
  · exact (IntermediateField.equivMap F₀ (maxUnram A K).val).toLinearEquiv.finiteDimensional
  · intro τ
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
      exact h y hy
    · intro h y hy
      exact h y.1 ((IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩)
  · intro y hy
    exact (IntermediateField.mem_map _).2 ⟨y, (IntermediateField.mem_fixedField_iff _ _).2 hy, rfl⟩

/-- A subfield of `K_U` is separable over `K`. -/
theorem isSeparable_of_le_maxUnram (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) :
    Algebra.IsSeparable K E :=
  Algebra.IsSeparable.of_algHom (F := K) (E' := maxUnram A K) (f := IntermediateField.inclusion hE)

end FixGen

section CongrGen

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

/-- Generic coercion lemma (so the kernel never unfolds a concrete `pi1Congr` to compare coercions). -/
theorem cme_toMonoidHom_apply {M N : Type} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ* N) (x : M) : f.toMulEquiv.toMonoidHom x = f x := rfl

end CongrGen

section EOpen

end EOpen

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Hil =====
section

/-!
# S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension

For `IsGaloisGroup G K L` (function fields over `Fq`): the ramification function `iQ`, Hilbert's formula for the
different of `Rinf Fq K → Rinf Fq L`, its vanishing on `Rfin` when the finite inertia groups are trivial,
`deg Diff(L/K) = Σ_{Q | ∞} d_Q deg Q`, and `Σ_{Q | R} |I_Q| deg Q = |G| deg R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.CupDuality

section Ram

variable (L : Type*) [Field L] {G : Type*} [Group G] [MulSemiringAction G L]
variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]

/-- The uniformizer at `Q` chosen by `Swan.inertiaLocData`. -/
def unifQ (Q : HeightOneSpectrum S) : L := Classical.choose (Swan.exists_adicAdd_eq_one L Q)

/-- The ramification function `i_Q(σ) = v_Q(σ ϖ_Q - ϖ_Q)` as a natural number. -/
def iQ (σ : G) (Q : HeightOneSpectrum S) : ℕ :=
  (Swan.toENat (Swan.adicAdd (L := L) Q (σ • unifQ L Q - unifQ L Q))).toNat

end Ram

section Hil

end Hil

end RamanujanPetersson.GOS

end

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

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

theorem le_of_natCast_le_toENat {n : ℕ} (hn : 1 ≤ n) {w : WithTop ℤ} (h : (n : ℕ∞) ≤ toENat w) :
    (n : WithTop ℤ) ≤ w := by
  induction w with
  | top => exact le_top
  | coe z =>
    rw [toENat_coe, Nat.cast_le] at h
    rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
    omega

theorem ϖ_ne_zero : D.ϖ ≠ 0 := fun h0 => by
  have h := D.v_ϖ
  rw [h0, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

/-- `x = (x ϖ^{-n}) ϖ^n` and the valuation shift. -/
theorem v_shift (x : L) (n : ℕ) : D.v x = D.v (x * (D.ϖ ^ n)⁻¹) + (n : WithTop ℤ) := by
  have h : x = x * (D.ϖ ^ n)⁻¹ * D.ϖ ^ n := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero n D.ϖ_ne_zero), mul_one]
  conv_lhs => rw [h]
  rw [AddValuation.map_mul, AddValuation.map_pow, D.v_ϖ, nsmul_one]

theorem nonneg_shift {x : L} {n : ℕ} (h : (n : WithTop ℤ) ≤ D.v x) : 0 ≤ D.v (x * (D.ϖ ^ n)⁻¹) := by
  rw [D.v_shift x n, ← WithTop.coe_natCast] at h
  have h' : (0 : WithTop ℤ) + ((n : ℤ) : WithTop ℤ) ≤ D.v (x * (D.ϖ ^ n)⁻¹) + ((n : ℤ) : WithTop ℤ) := by
    rwa [zero_add]
  exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).1 h'

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_WILD =====
section

/-!
# S4-GOS-C, part WILD: wild ramification groups are `p`-groups

For local data `D` (valuation `v`, uniformizer `ϖ`, `G` acting with trivial residue action) on a field `L` of
characteristic `p`: if `i(σ) = k + 1 ≥ 2` then `σ^n ϖ - ϖ ≡ n (σ ϖ - ϖ)` modulo valuation `k + 2`, so `p ∣ orderOf σ`
(**`dvd_orderOf_of_mem_lower`**); hence **`not_dvd_card_lower`**: `l ∤ |G_u|` for `u ≥ 1` and primes `l ≠ p`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

open Swan

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

theorem v_natCast_nonneg (n : ℕ) : 0 ≤ D.v (n : L) := by
  induction n with
  | zero => rw [Nat.cast_zero, AddValuation.map_zero]; exact le_top
  | succ n ih =>
    rw [Nat.cast_succ]
    exact AddValuation.map_le_add _ ih (by rw [AddValuation.map_one])

theorem v_natCast_eq_zero {p : ℕ} [Fact p.Prime] [CharP L p] {m : ℕ} (hm : ¬ p ∣ m) : D.v (m : L) = 0 := by
  have hm0 : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set c : ZMod p := (m : ZMod p)⁻¹
  have h1 : (m : L) * ((c.val : ℕ) : L) = 1 := by
    have h2 := congrArg (ZMod.castHom (dvd_refl p) L) (mul_inv_cancel₀ hm0)
    rw [map_mul, map_natCast, map_one, ← ZMod.natCast_zmod_val (m : ZMod p)⁻¹, map_natCast] at h2
    exact h2
  have h3 := congrArg D.v h1
  rw [AddValuation.map_mul, AddValuation.map_one] at h3
  exact le_antisymm (h3 ▸ le_add_of_nonneg_right (v_natCast_nonneg D c.val)) (v_natCast_nonneg D m)

variable {σ : G} {k : ℕ} (hσ : ((k + 1 : ℕ) : WithTop ℤ) ≤ D.v (σ • D.ϖ - D.ϖ))
include hσ

theorem v_smul_pow_sub (j : ℕ) : ((j + k : ℕ) : WithTop ℤ) ≤ D.v (σ • D.ϖ ^ j - D.ϖ ^ j) := by
  induction j with
  | zero => rw [pow_zero, smul_one, sub_self, AddValuation.map_zero]; exact le_top
  | succ j ih =>
    have hdec : σ • D.ϖ ^ (j + 1) - D.ϖ ^ (j + 1) =
        σ • D.ϖ ^ j * (σ • D.ϖ - D.ϖ) + D.ϖ * (σ • D.ϖ ^ j - D.ϖ ^ j) := by
      rw [pow_succ, smul_mul']; ring
    rw [hdec]
    apply AddValuation.map_le_add
    · rw [AddValuation.map_mul, D.v_smul, AddValuation.map_pow, D.v_ϖ, nsmul_one,
        show ((j + 1 + k : ℕ) : WithTop ℤ) = (j : WithTop ℤ) + ((k + 1 : ℕ) : WithTop ℤ) by
          rw [← Nat.cast_add]; congr 1; omega]
      exact add_le_add le_rfl hσ
    · rw [AddValuation.map_mul, D.v_ϖ, show ((j + 1 + k : ℕ) : WithTop ℤ) = 1 + ((j + k : ℕ) : WithTop ℤ) by
          rw [show j + 1 + k = 1 + (j + k) by omega, Nat.cast_add, Nat.cast_one]]
      exact add_le_add le_rfl ih

omit hσ

end RamanujanPetersson.GOS

end

end


