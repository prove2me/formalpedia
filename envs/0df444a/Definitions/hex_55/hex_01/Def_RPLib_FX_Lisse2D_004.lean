-- Prove2me | Definitions.hex_55.hex_01.Def_RPLib_FX_Lisse2D_004
-- name    : RPLib_FX_Lisse2D_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:37:58.381142+00:00
-- url     : https://prove2.me/theorems/55012361-a4a9-524c-b9f4-8158c6b522b2
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 004
-- statement:
--   File 004 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_StdNbd`: S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
--   * `S4.Def_RP_Swan_GlobF`: S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions
--   * `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
--   * `S4.Def_RP_Swan_Rep`: S4-Swan (K2), part 3: the Swan conductor of a representation
--   * `S4.Def_RP_Swan_RepQ`: S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility
--   * `S4.Def_RP_Swan_LocQc`: S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data
--   * `S4.Def_RP_TameInertia_Pole`: Tame inertia, part Pole: a pole element of order `≡ 1 mod N` (S4-PD item (2), T4)
--   * `S4.Def_RP_TameInertia_Stab`: Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)
--   * `S4.Def_RP_TameInertia_Main`: Tame inertia, part Main: `Hom(I_x, ℤ/N) = ℤ/N(-1)` (S4-PD item (2))
--   * `S4.Def_RP_Cone_LocKumJ`: S4-PD (4), E4L part 2: tame inertia for a subgroup of finite exponent-index in `I(Q)`
--   * `S4.Def_RP_Cone_LocRam`: S4-PD (4), E4L part 3: the ramification converse at a finite level
--   * `S4.Def_RP_Cone_LocNorm`: S4-PD (4), E4L part 4: the normalised tame generator at a finite level
--   * `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
--   * `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_ResCard`: S4-PD (4), E4B part 3a: residue field cardinalities at a level
--   * `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_Cone_TwBdry`: S4-PD (4), arithmetic twist part 1: the boundary hypotheses `hD`, `ht` of `h2Equiv_frob`
--   * `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
--   * `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
--   * `S4.Def_RP_CurveCoh_Lim`: S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ff.hex_ab.Def_RPLib_FX_EtPBCC4_005

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 004

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_StdNbd`: S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
* `S4.Def_RP_Swan_GlobF`: S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions
* `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
* `S4.Def_RP_Swan_Rep`: S4-Swan (K2), part 3: the Swan conductor of a representation
* `S4.Def_RP_Swan_RepQ`: S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility
* `S4.Def_RP_Swan_LocQc`: S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data
* `S4.Def_RP_TameInertia_Pole`: Tame inertia, part Pole: a pole element of order `≡ 1 mod N` (S4-PD item (2), T4)
* `S4.Def_RP_TameInertia_Stab`: Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)
* `S4.Def_RP_TameInertia_Main`: Tame inertia, part Main: `Hom(I_x, ℤ/N) = ℤ/N(-1)` (S4-PD item (2))
* `S4.Def_RP_Cone_LocKumJ`: S4-PD (4), E4L part 2: tame inertia for a subgroup of finite exponent-index in `I(Q)`
* `S4.Def_RP_Cone_LocRam`: S4-PD (4), E4L part 3: the ramification converse at a finite level
* `S4.Def_RP_Cone_LocNorm`: S4-PD (4), E4L part 4: the normalised tame generator at a finite level
* `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
* `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_ResCard`: S4-PD (4), E4B part 3a: residue field cardinalities at a level
* `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_Cone_TwBdry`: S4-PD (4), arithmetic twist part 1: the boundary hypotheses `hD`, `ht` of `h2Equiv_frob`
* `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
* `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
* `S4.Def_RP_CurveCoh_Lim`: S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Tensor =====
section

/-!
# S4-EtSheaves, part 5: tensor products of etale sheaves

`EtSh Λ X` carries Mathlib's monoidal structure on sheaves (localisation of the pointwise tensor
product of presheaves; the small etale site has enough points, so sheafification is monoidal).
* stalks: `(F ⊗ G)_s ≅ F_s ⊗ G_s` (`stalkTensIso`);
* constant sheaves: `M_X ⊗ N_X ≅ (M ⊗ N)_X` (`constTensIso`);
* for an etale `g : U ⟶ X`, `g^*` is restriction along `etComp g : U.Etale ⥤ X.Etale`
  (`sheafifyPullIso`: `g^* ∘ sheafify ≅ sheafify ∘ restriction`, from uniqueness of left adjoints),
  hence `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G` (`pullTensIso`);
* `IsLisse.tens`: lisse ⊗ lisse is lisse; `IsLocConst.tens` likewise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

/-- **Constant sheaves**: `M_X ⊗ N_X ≅ (M ⊗ N)_X`. -/
def constTensIso (X : Scheme.{u}) (M N : ModuleCat.{u} Λ) :
    constSh Λ X M ⊗ constSh Λ X N ≅ constSh Λ X (M ⊗ N) :=
  Functor.Monoidal.μIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) _ _ ≪≫
    (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro V W φ
        simp))

section Etale

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- Restriction of presheaves along `etComp g` is left adjoint to restriction along `etPull g`. -/
def presheafResAdj :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj (etComp g).op ⊣
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj (etPull g).op :=
  Adjunction.whiskerLeft (ModuleCat.{u} Λ) (Adjunction.op (etCompAdj g))

/-- **For etale `g`, `g^*` is restriction**: `g^* ∘ sheafify ≅ sheafify ∘ (· ∘ etComp g)`. -/
def sheafifyPullIso :
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙ pull g Λ ≅
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj (etComp g).op ⋙
        presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ) :=
  ((sheafificationAdjunction _ _).comp (pullAdj g Λ)).leftAdjointUniq
    (((presheafResAdj Λ g).comp (sheafificationAdjunction _ _)).ofNatIsoRight
      ((etPull g).sheafPushforwardContinuousCompSheafToPresheafIso (ModuleCat.{u} Λ)
        X.smallEtaleTopology U.smallEtaleTopology).symm)

/-- `g^* F ≅ sheafify (F ∘ etComp g)` for a sheaf `F`. -/
def pullResIso (F : EtSh Λ X) :
    (pull g Λ).obj F ≅
      (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ)).obj ((etComp g).op ⋙ F.obj) :=
  (pull g Λ).mapIso (sheafificationIso F) ≪≫ (sheafifyPullIso Λ g).app F.obj

/-- **`g^*` is monoidal for etale `g`**: `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G`. -/
def pullTensIso (F G : EtSh Λ X) :
    (pull g Λ).obj (F ⊗ G) ≅ (pull g Λ).obj F ⊗ (pull g Λ).obj G :=
  (pull g Λ).mapIso (tensIso Λ F G) ≪≫ (sheafifyPullIso Λ g).app (F.obj ⊗ G.obj) ≪≫
    (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso
      (compTensIso Λ (etComp g).op F.obj G.obj) ≪≫
    (Functor.Monoidal.μIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) _ _).symm ≪≫
    tensorIso (pullResIso Λ g F).symm (pullResIso Λ g G).symm

end Etale

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_PullTens =====
section

/-!
# S4-EtSheaves, part 27: pullback is monoidal along every morphism

For any `f : X ⟶ Y` and etale sheaves `F G` on `Y`: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G` (`pullTensIsoGen`),
and the `Core` form `IsEt.pullTensAny`.

Route: the comparison map `δ : f^*(F ⊗ G) ⟶ f^*F ⊗ f^*G` (`pullTensMap`) is the adjoint transpose of
`γ : F ⊗ G ⟶ f_*(f^*F ⊗ f^*G)` (`tensUnit`: sheafified `η_F ⊗ η_G`). It is an isomorphism on stalks:
the base-change map `ρ_A : (f_*A)_{s ≫ f} ⟶ A_s` (`pushFib`, on germs `A(V ×_Y X)` at `b`) satisfies
`β_F = ψ(η_F) ≫ ρ_{f^*F}` for Mathlib's stalk isomorphism `β = sheafFiberComapIso` (`comapIso_hom_app`),
and `ψ(γ) ≫ ρ` is computed on germs of `z₁ ⊗ z₂` (`fib_tensUnitPre`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Gen

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Pullback is monoidal** along every morphism: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G`. -/
def pullTensIsoGen (F G : EtSh Λ Y) :
    (pull f Λ).obj (F ⊗ G) ≅ (pull f Λ).obj F ⊗ (pull f Λ).obj G :=
  asIso (pullTensMap Λ f F G)

end Gen

namespace IsEt

end IsEt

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

/-- `σ ∈ ker resL` iff `σ` fixes the image of `L`. -/
theorem resL_eq_one_of_fix (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    (σ : Pi1 A K) (h : ∀ y : L, σ (IntermediateField.inclusion (le_maxUnram A K L hL) y) =
      IntermediateField.inclusion (le_maxUnram A K L hL) y) :
    resL A K L hL σ = 1 := by
  show (show L ≃ₐ[K] L from resL A K L hL σ) = 1
  refine AlgEquiv.ext fun y => ?_
  rw [AlgEquiv.one_apply]
  exact Subtype.ext (congrArg (fun z : maxUnram A K => (z : AlgebraicClosure K))
    ((resL_spec A K L hL σ y).trans (h y)))

variable {A K} (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem factorRep_comp (ρ' : Representation Λ (Pi1 A K) V) (hk : (resL A K L hL).ker ≤ ρ'.ker) :
    (factorRep L hL Λ ρ' hk).comp (resL A K L hL) = ρ' :=
  MonoidHom.ext (factorRep_resL L hL Λ ρ' hk)

end RamanujanPetersson.EtSheaves.TorSec

end

end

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

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (Λ : Type) [CommRing Λ]

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsNoetherianRing A] in
/-- The Galois invariants of the generic stalk are the `π₁`-invariants of the fibre representation. -/
theorem fibRep_invariants (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    (EssSurj.fibRep A K G hG).invariants = (galRep Λ G (genPt A)).invariants := by
  ext v
  simp only [Representation.mem_invariants]
  constructor
  · intro h σ
    rw [← EssSurj.fibRep_genToPi1 A K G hG σ]
    exact h _
  · intro h τ
    obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
    rw [EssSurj.fibRep_genToPi1 A K G hG σ]
    exact h σ

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **Dimension bound for curves in `P¹`**: `H^(n+3)_c(S, F) = 0` for every compactification whose ambient is a
closed subscheme of `P¹`, every `S` and every `F`. -/
theorem Cpt.hc_add_three_eq_zero_P1 {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ι : c.P ⟶ P1 k)
    [IsClosedImmersion ι] (S : Set X) (F : EtSh Λ X) (n : ℕ) (e : c.Hc Λ S F (n + 3)) : e = 0 :=
  (closedH Λ ι _ (n + 3)).symm.injective (by
    rw [map_zero]
    exact P1.H_add_three_eq_zero_all k l hl m hΛ _ n _)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- The constant family `m` in the sections of the skyscraper `x̄_* M` over `T`. -/
def constFam {M : ModuleCat.{u} Λ} (ι : Type u) (m : M) : (∏ᶜ fun _ : ι => M : ModuleCat.{u} Λ) :=
  (Pi.lift fun _ : ι => ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)).hom (1 : Λ)

theorem π_constFam {M : ModuleCat.{u} Λ} (ι : Type u) (m : M) (i : ι) :
    (Pi.π (fun _ : ι => M) i).hom (constFam ι m) = m := by
  rw [constFam, ← ModuleCat.comp_apply, Pi.lift_π]
  exact one_smul Λ m

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

/-- Galois equivariance of a function on the lifts of `geomPtAt x0` to `V`. -/
def Equi (μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0) : Prop :=
  ∀ (σ : Gal x0) (a : (geomPtAt x0).point.fiber.obj V), μ ((galAct x0 σ).app V a) = galRep Λ G x0 σ (μ a)

/-- `y ∈ G(T)` is good over `g : T ⟶ V`: its germ at every lift `a` is `μ (g a)`. -/
def Good (μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0) {T : X.Etale} (g : T ⟶ V)
    (y : G.obj.obj (op T)) : Prop :=
  ∀ a : (geomPtAt x0).point.fiber.obj T,
    ((geomPtAt x0).point.toPresheafFiber T a G.obj).hom y = μ ((geomPtAt x0).point.fiber.map g a)

variable {x0 G}

variable (x0 G)

theorem galRep_mul_apply (σ τ : Gal x0) (v : stalk Λ G x0) :
    galRep Λ G x0 (σ * τ) v = galRep Λ G x0 σ (galRep Λ G x0 τ v) := by
  rw [map_mul]
  rfl

open Classical in
/-- The equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero off the orbit). -/
def orbFun (b : (geomPtAt x0).point.fiber.obj V) (m : stalk Λ G x0) :
    (geomPtAt x0).point.fiber.obj V → stalk Λ G x0 := fun a =>
  if h : ∃ σ : Gal x0, (galAct x0 σ).app V b = a then galRep Λ G x0 (Classical.choose h) m else 0

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_ResPt =====
section

/-!
# S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`

`X = Spec R`, `t : X`, `Ω_t = κ(t)^sep` (the field of `geomPtAt t`).
* `chi t : R ⟶ Ω_t`, the ring map of `geomPtAt t`; `chi_eq`: it is `R → κ(t) → Ω_t`.
* For `A` of finite type over `k = k̄` and `t` closed: `base_bijective` (`k → κ(t)` is bijective),
  `isAlgClosed_residue`, **`isAlgClosed_Om`** (`Ω_t` is algebraically closed) and **`chi_surjective`**.
* Fibre points of `geomPtAt t` over an etale `V` with `e : V ⟶ Spec B`: `psi t e a : B ⟶ Ω_t`,
  `psi_comp` (on the structure map it is `chi t`), `psiAlg` (an `R`-algebra map for the structure `chi t`),
  `fiber_ext_psi` (`e` mono: fibre points are determined by `psi`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

/-- `F → F^sep` is onto for an algebraically closed `F`. -/
theorem sepClosure_surjective (F : Type u) [Field F] [IsAlgClosed F] :
    Function.Surjective (algebraMap F (SeparableClosure F)) :=
  IsSepClosed.algebraMap_surjective (k := F) (K := SeparableClosure F)

section Gen

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- The field `Ω_t = κ(t)^sep` of `geomPtAt t`. -/
abbrev Om : Type u := SeparableClosure ((Spec (CommRingCat.of R)).residueField t)

/-- The residue map `R → κ(t)`. -/
def rho : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).residueField t :=
  Spec.preimage ((Spec (CommRingCat.of R)).fromSpecResidueField t)

/-- The ring map `R → Ω_t` of the geometric point `geomPtAt t`. -/
def chi : CommRingCat.of R ⟶ CommRingCat.of (Om t) :=
  Spec.preimage (geomPtAt t).pt

theorem pt_eq : (geomPtAt t).pt = Spec.map (CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of R)).residueField t) (Om t))) ≫ (Spec (CommRingCat.of R)).fromSpecResidueField t :=
  rfl

/-- `chi t = R → κ(t) → Ω_t`. -/
theorem chi_eq : chi t = rho t ≫ CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of R)).residueField t) (Om t)) := by
  have h1 : Spec.map (rho t) = (Spec (CommRingCat.of R)).fromSpecResidueField t := Spec.map_preimage _
  apply Spec.map_injective
  refine (Spec.map_preimage _).trans ?_
  refine Eq.trans ?_ (Spec.map_comp _ _).symm
  first
    | exact (pt_eq t).trans (congrArg (fun f => Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (CommRingCat.of R)).residueField t) (Om t))) ≫ f) h1.symm)
    | (rw [h1]; exact pt_eq t)

variable {V : (Spec (CommRingCat.of R)).Etale} {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- The ring map `B → Ω_t` of `Spec Ω_t → V → Spec B` at a fibre point `a`. -/
def psi (a : (geomPtAt t).point.fiber.obj V) : B ⟶ CommRingCat.of (Om t) :=
  Spec.preimage (((geomPtAt t).liftOf a).left ≫ e)

/-- On the structure map of `B`, `psi` is `chi t`. -/
theorem psi_comp (φB : CommRingCat.of R ⟶ B) (he : e ≫ Spec.map φB = V.hom)
    (a : (geomPtAt t).point.fiber.obj V) : φB ≫ psi t e a = chi t := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φB) (Spec.map_preimage _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((geomPtAt t).liftOf a).left ≫ ·) he).trans ?_
  exact (Over.w ((geomPtAt t).liftOf a)).trans (Spec.map_preimage _).symm

/-- `psi` as an `R`-algebra map, for the `R`-algebra structure `chi t` on `Ω_t`. -/
def psiAlg {B' : Type u} [CommRing B'] [Algebra R B'] {V : (Spec (CommRingCat.of R)).Etale}
    (e : V.left ⟶ Spec (CommRingCat.of B'))
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap R B')) = V.hom) (a : (geomPtAt t).point.fiber.obj V) :
    @AlgHom R B' (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  letI := (chi t).hom.toAlgebra
  { toRingHom := (psi t e a).hom
    commutes' := fun r => congrArg (fun f => f.hom r) (psi_comp t e _ he a) }

theorem psiAlg_apply {B' : Type u} [CommRing B'] [Algebra R B'] {V : (Spec (CommRingCat.of R)).Etale}
    (e : V.left ⟶ Spec (CommRingCat.of B'))
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap R B')) = V.hom) (a : (geomPtAt t).point.fiber.obj V)
    (c : B') : psiAlg t e he a c = (psi t e a).hom c :=
  rfl

end Gen

section Closed

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

omit [IsAlgClosed k] in
theorem lft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)

include k ht in
/-- `k → κ(t)` is bijective at a closed point. -/
theorem base_bijective : Function.Bijective (CommRingCat.ofHom (algebraMap k A) ≫ rho t).hom := by
  have := lft k A
  have h : CommRingCat.ofHom (algebraMap k A) ≫ rho t =
      (residueFieldIsoBase (Spec.map (CommRingCat.ofHom (algebraMap k A))) t ht).inv := by
    apply Spec.map_injective
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp]
    simp only [rho, Spec.map_preimage]
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

include k ht in
theorem isAlgClosed_residue : IsAlgClosed ((Spec (CommRingCat.of A)).residueField t) :=
  IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ (base_bijective k A t ht))

include k ht in
/-- **`Ω_t` is algebraically closed** at a closed point. -/
theorem isAlgClosed_Om : IsAlgClosed (Om t) := by
  have := isAlgClosed_residue k A t ht
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective
    (algebraMap ((Spec (CommRingCat.of A)).residueField t) (Om t))
    ⟨(algebraMap ((Spec (CommRingCat.of A)).residueField t) (Om t)).injective, sepClosure_surjective _⟩)

include k ht in
/-- **`chi t : A → Ω_t` is onto** at a closed point. -/
theorem chi_surjective : Function.Surjective (chi t).hom := by
  have := isAlgClosed_residue k A t ht
  intro z
  obtain ⟨c, rfl⟩ := sepClosure_surjective _ z
  obtain ⟨a, rfl⟩ := (base_bijective k A t ht).2 c
  refine ⟨algebraMap k A a, ?_⟩
  rw [chi_eq]
  rfl

end Closed

end RamanujanPetersson.EtCompact.ResPt

end

end

-- ===== S4.Def_RP_EtCompact_StdNbd =====
section

/-!
# S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points

`X = Spec R`, `t : X`. Every point `a` of the fibre of `geomPtAt t` over an etale `W → X` comes from a standard etale
neighbourhood (`exists_std`): there are `P : StandardEtalePair R`, `g : Spec P.Ring ⟶ W` over `X` and a fibre point
`a'` over `Spec P.Ring` with `g a' = a`.

Proof (as in `EtSheaves.ChartSch.hChart`): an affine open `Spec S ⊆ W` around the image of `a` (`S` etale over `R`),
`Algebra.IsEtaleAt.exists_isStandardEtale` at that prime gives `f₀` with `S_{f₀}` standard etale, and `a` lifts
through the open immersions `Spec S_{f₀} ⊆ Spec S ⊆ W`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.StdNbd

open RamanujanPetersson.EtSheaves

variable (R : Type u) [CommRing R]

/-- `Spec B → Spec R` as an object of the small etale site of `Spec R`. -/
def specE (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] : (Spec (CommRingCat.of R)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance))

variable {R}

/-- **Standard etale neighbourhoods**: every fibre point of `geomPtAt t` over an etale `W` comes from the spectrum
of a standard etale `R`-algebra mapping to `W`. -/
theorem exists_std (t : Spec (CommRingCat.of R)) (W : (Spec (CommRingCat.of R)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) :
    ∃ (P : StandardEtalePair R) (g : specE R P.Ring ⟶ W) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)),
      (geomPtAt t).point.fiber.map g a' = a := by
  have : Etale W.hom := W.prop
  obtain ⟨p0⟩ : Nonempty (Spec (CommRingCat.of (geomPtAt t).Ω)) := ⟨default⟩
  have hsub : ∀ p : Spec (CommRingCat.of (geomPtAt t).Ω), p = p0 := fun p =>
    Subsingleton.elim (α := PrimeSpectrum (geomPtAt t).Ω) _ _
  obtain ⟨S, j, _, ⟨y, hy⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := W.left)
    (x := ((geomPtAt t).liftOf a).left p0) (U := ⊤) (by simp)
  have hR : Set.range ((geomPtAt t).liftOf a).left ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    exact ⟨y, by rw [hsub p]; exact hy⟩
  have hlf := IsOpenImmersion.lift_fac j ((geomPtAt t).liftOf a).left hR
  have hl : IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR p0 = y := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hlf]
    exact hy.symm
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ W.hom)
  let _ : Algebra R S := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale R S :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hyP : y.asIdeal.IsPrime := y.isPrime
  have : Algebra.IsEtaleAt R y.asIdeal := Algebra.FormallyEtale.comp R S (Localization.AtPrime y.asIdeal)
  obtain ⟨f₀, hf₀, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) y.asIdeal
  let Pr := hstd.nonempty_standardEtalePresentation.some
  let e : Localization.Away f₀ ≃ₐ[R] Pr.Ring := Pr.equivRing
  have hdisj : Disjoint (Submonoid.powers f₀ : Set S) y.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf₀
  have hprime : (y.asIdeal.map (algebraMap S (Localization.Away f₀))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₀) _ y.asIdeal hyP hdisj
  have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₀) (Localization.Away f₀) hyP hdisj
  rw [Ideal.under] at h1
  have hR2 : Set.range (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀)))) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨y.asIdeal.map (algebraMap S (Localization.Away f₀)), hprime⟩, ?_⟩
    rw [hsub p, hl]
    exact PrimeSpectrum.ext h1
  have hlf2 := IsOpenImmersion.lift_fac (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
    (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2
  have hring : CommRingCat.ofHom (algebraMap R Pr.Ring) = ψ ≫
      CommRingCat.ofHom (algebraMap S (Localization.Away f₀)) ≫ CommRingCat.ofHom e.toAlgHom.toRingHom := by
    ext r
    show algebraMap R Pr.Ring r = e (algebraMap S (Localization.Away f₀) (ψ r))
    rw [← e.commutes r, IsScalarTower.algebraMap_apply R S (Localization.Away f₀)]
    rfl
  have hcancel : Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp]
    have h2 : CommRingCat.ofHom e.toAlgHom.toRingHom ≫ CommRingCat.ofHom e.symm.toAlgHom.toRingHom = 𝟙 _ := by
      ext x
      exact e.symm_apply_apply x
    rw [h2, Spec.map_id]
  have hh : (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))) ≫ j) ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R Pr.Ring)) := by
    rw [hring, Spec.map_comp, Spec.map_comp, hψ]
    simp only [Category.assoc]
  have hfin : (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
      (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2 ≫
        Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) ≫
      (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))) ≫ j) =
      ((geomPtAt t).liftOf a).left := by
    rw [Category.assoc, ← Category.assoc (Spec.map _) (Spec.map _), hcancel, Category.id_comp,
      ← Category.assoc, hlf2, hlf]
  have hw : (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
      (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2 ≫
        Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R Pr.Ring)) = (geomPtAt t).pt := by
    rw [← hh, ← Category.assoc, hfin]
    exact Over.w ((geomPtAt t).liftOf a)
  refine ⟨Pr.P, MorphismProperty.Over.homMk _ hh trivial,
    (Over.homMk _ hw : CategoryTheory.Over.mk (geomPtAt t).pt ⟶
      (Scheme.Etale.forget _).obj (specE R Pr.Ring)), ?_⟩
  exact fiber_ext _ hfin

end RamanujanPetersson.EtCompact.StdNbd

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

/-- Roots congruent modulo a prime, with derivative outside the prime, coincide. -/
theorem root_eq_of_sub_mem {R : Type*} [CommRing R] [IsDomain R] (𝔓 : Ideal R) [𝔓.IsPrime]
    (f : R[X]) {a b : R} (ha : f.eval a = 0) (hb : f.eval b = 0) (hab : b - a ∈ 𝔓)
    (hd : f.derivative.eval a ∉ 𝔓) : a = b := by
  obtain ⟨k, hk⟩ := binomExpansion f a (b - a)
  have e : a + (b - a) = b := by ring
  rw [e] at hk
  have h : (b - a) * (f.derivative.eval a + k * (b - a)) = 0 := by
    linear_combination -hk + hb - ha
  rcases mul_eq_zero.mp h with h | h
  · exact (sub_eq_zero.mp h).symm
  · exfalso
    apply hd
    have h2 : f.derivative.eval a = -(k * (b - a)) := eq_neg_of_add_eq_zero_left h
    rw [h2]
    exact 𝔓.neg_mem_iff.mpr (𝔓.mul_mem_left k hab)

/-- A simple root over a separably closed field lies in that field. -/
theorem mem_range_of_simple_root {F E : Type*} [Field F] [IsSepClosed F] [Field E] [Algebra F E]
    {g : F[X]} {r : E} (hr : aeval r g = 0) (hr' : aeval r (derivative g) ≠ 0) :
    r ∈ (algebraMap F E).range := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hr' (by simp)
  have hint : IsIntegral F r := (IsAlgebraic.isIntegral ⟨g, hg0, hr⟩)
  have hirr := minpoly.irreducible hint
  have hdvd : minpoly F r ∣ g := minpoly.dvd F r hr
  have hsep : (minpoly F r).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hirr]
    intro h0
    obtain ⟨h, hh⟩ := hdvd
    apply hr'
    rw [hh, derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  exact minpoly.mem_range_of_degree_eq_one F r
    (IsSepClosed.degree_eq_one_of_irreducible F hirr hsep)

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- A root of a monic polynomial is integral. -/
theorem isIntegral_of_root {S : Type*} [CommRing S] [Algebra A S] {f : A[X]} (hf : f.Monic) {x : S}
    (hx : aeval x f = 0) : IsIntegral A x :=
  ⟨f, hf, by rw [← aeval_def]; exact hx⟩

theorem mem_ic {S : Type*} [CommRing S] [Algebra A S] {x : S} (h : IsIntegral A x) :
    x ∈ integralClosure A S := h

theorem ic_isIntegral {S : Type*} [CommRing S] [Algebra A S] (b : integralClosure A S) :
    IsIntegral A (b : S) := b.2

theorem coe_aeval {S : Type*} [CommRing S] [Algebra A S] (B : Subalgebra A S) (y : B) (q : A[X]) :
    ((aeval y q : B) : S) = aeval (y : S) q :=
  (aeval_algHom_apply B.val y q).symm

theorem nontriv {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] : Nontrivial (R ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)

/-- The action of an `A`-automorphism of `Ω` on the integral closure. -/
def galB (σ : Ω ≃ₐ[A] Ω) : integralClosure A Ω →ₐ[A] integralClosure A Ω :=
  ((σ : Ω →ₐ[A] Ω).comp (integralClosure A Ω).val).codRestrict (integralClosure A Ω)
    (fun b => mem_ic ((ic_isIntegral b).map (σ : Ω →ₐ[A] Ω)))

theorem galB_coe (σ : Ω ≃ₐ[A] Ω) (b : integralClosure A Ω) : ((galB σ b : integralClosure A Ω) : Ω) = σ b :=
  rfl

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

/-- A unit modulo `𝔓` is nonzero in `Ω`. -/
theorem ne_zero_of_isUnit_mk {x : integralClosure A Ω} (hx : IsUnit (Ideal.Quotient.mk 𝔓 x)) :
    (x : Ω) ≠ 0 := by
  haveI := nontriv 𝔓
  intro h
  have hx0 : x = 0 := Subtype.ext h
  rw [hx0, map_zero] at hx
  exact not_isUnit_zero hx

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

omit [𝔓.IsPrime] in
/-- `B ⧸ 𝔓` is integral over `A`. -/
theorem quot_isIntegral (x : integralClosure A Ω ⧸ 𝔓) : IsIntegral A x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := (integralClosure.isIntegral b).map (Ideal.Quotient.mkₐ A 𝔓)
  rwa [Ideal.Quotient.mkₐ_eq_mk] at h

omit [𝔓.IsPrime] in
/-- The kernel of `A → B ⧸ 𝔓` is `𝔓 ∩ A`. -/
theorem ker_quot : RingHom.ker (algebraMap A (integralClosure A Ω ⧸ 𝔓)) =
    𝔓.comap (algebraMap A (integralClosure A Ω)) := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable {κ : Type u} [Field κ] [Algebra A κ]

omit [𝔓.IsPrime] in
/-- Every element of `B` is congruent modulo `𝔓` to an element of `A`. -/
theorem exists_sub_mem (hs : Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)))
    (b : integralClosure A Ω) : ∃ a : A, b - algebraMap A (integralClosure A Ω) a ∈ 𝔓 := by
  obtain ⟨a, ha⟩ := hs (Ideal.Quotient.mk 𝔓 b)
  have h2 : Ideal.Quotient.mk 𝔓 b = Ideal.Quotient.mk 𝔓 (algebraMap A (integralClosure A Ω) a) :=
    ha.symm
  exact ⟨a, Ideal.Quotient.eq.mp h2⟩

/-- Lying over for `A ⊆ Ω`. -/
theorem exists_prime_over (hinj : Function.Injective (algebraMap A Ω)) (m : Ideal A) [m.IsPrime] :
    ∃ 𝔔 : Ideal (integralClosure A Ω), 𝔔.IsPrime ∧
      𝔔.comap (algebraMap A (integralClosure A Ω)) = m := by
  haveI : Algebra.IsIntegral A (integralClosure A Ω) := ⟨fun x => integralClosure.isIntegral x⟩
  refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain m ?_
  intro a ha
  have h0 : algebraMap A Ω a = 0 := congrArg Subtype.val (RingHom.mem_ker.mp ha)
  rw [hinj (h0.trans (map_zero _).symm)]
  exact m.zero_mem

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenAlg =====
section

/-!
# (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart

`genLift_reduce`: whenever the generic lift of `w` sends `z` into `B = integralClosure A Ω`, the
reduction mod `𝔓` is `w z` (transported by `quotEquiv`).
`genLift_comp`: for an `A`-algebra map `φ : P₁.Ring → P₃.Ring` of standard etale algebras,
`genLift (w₃ ∘ φ) = genLift w₃ ∘ φ`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

/-- A standard etale algebra is presented by its own pair. -/
def selfPres {A : Type u} [CommRing A] (P : StandardEtalePair A) :
    StandardEtalePresentation A P.Ring :=
  ⟨P, P.X, P.hasMap_X, by
    rw [StandardEtalePair.lift_X_left]
    exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- (C2d-iii-a) `psi` is natural in the etale neighbourhood. -/
theorem psi_map {V V' : (Spec (CommRingCat.of R)).Etale} {B B' : CommRingCat.{u}}
    (e : V.left ⟶ Spec B) (e' : V'.left ⟶ Spec B') (h : V ⟶ V') (φ : B' ⟶ B)
    (hc : e ≫ Spec.map φ = h.left ≫ e') (a : (geomPtAt t).point.fiber.obj V) :
    φ ≫ psi t e a = psi t e' ((geomPtAt t).point.fiber.map h a) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φ) (Spec.map_preimage _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hc).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (Spec.map_preimage
    (((geomPtAt t).liftOf ((geomPtAt t).point.fiber.map h a)).left ≫ e')).symm

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- The ring map of a morphism of standard charts is an `R`-algebra map. -/
theorem chart_comm {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) :
    CommRingCat.ofHom (algebraMap R P.Ring) ≫
      Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring)) =
      CommRingCat.ofHom (algebraMap R P₄.Ring) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap R P.Ring))) (Spec.map_preimage _)).trans ?_
  exact MorphismProperty.Over.w k

/-- The `R`-algebra map `P.Ring → P₄.Ring` of a morphism `k : specE P₄ ⟶ specE P` of standard charts. -/
def chartHom {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) : P.Ring →ₐ[R] P₄.Ring :=
  { toRingHom := (Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring))).hom
    commutes' := fun r => congrArg (fun f => f.hom r) (chart_comm k) }

theorem map_chartHom {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) :
    Spec.map (CommRingCat.ofHom (chartHom k).toRingHom) = k.left :=
  Spec.map_preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring))

/-- `psiAlg` on a standard chart (the chart map is the identity). -/
def psiS (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    @AlgHom R P.Ring (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  psiAlg t (B' := P.Ring) (V := specE R P.Ring) (𝟙 _) (Category.id_comp _) a'

/-- (C2d-iii-a) `psiS` is natural along maps of standard charts. -/
theorem psiS_map (P P₄ : StandardEtalePair R) (k : specE R P₄.Ring ⟶ specE R P.Ring)
    (a₄ : (geomPtAt t).point.fiber.obj (specE R P₄.Ring)) (c : P.Ring) :
    psiS t P ((geomPtAt t).point.fiber.map k a₄) c = psiS t P₄ a₄ (chartHom k c) :=
  (congrArg (fun f => f.hom c) (psi_map t (V := specE R P₄.Ring) (V' := specE R P.Ring)
    (B := CommRingCat.of P₄.Ring) (B' := CommRingCat.of P.Ring) (𝟙 _) (𝟙 _) k
    (Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring)))
    ((Category.id_comp _).trans ((Spec.map_preimage _).trans (Category.comp_id _).symm)) a₄)).symm

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime] [IsAlgClosed (Om t)] (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))

include hs in
/-- `Spec σ` lies over `Spec R`. -/
theorem tau_w (σ : s.Ω ≃ₐ[R] s.Ω) : Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω)) ≫ s.pt = s.pt := by
  refine (congrArg (Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω)) ≫ ·) hs).trans ?_
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ hs.symm)
  refine congrArg Spec.map ?_
  ext r
  exact σ.commutes r

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A))

/-- The generic geometric point `x̄0 ≫ gen A` of `Spec A`. -/
abbrev genS : GeomPt (Spec (CommRingCat.of A)) := (geomPtAt (x0 A)).map (gen A)

instance algS : Algebra A (genS A).Ω := (GenFrac.algΩ A : Algebra A (SeparableClosure (κ0 A)))

theorem genS_pt : (genS A).pt = Spec.map (CommRingCat.ofHom (algebraMap A (genS A).Ω)) :=
  (Spec.map_preimage ((geomPtAt (x0 A)).pt ≫ gen A)).symm.trans (congrArg Spec.map (preimage_pt A))

theorem genS_inj : Function.Injective (algebraMap A (genS A).Ω) :=
  (algebraMap (κ0 A) (SeparableClosure (κ0 A))).injective.comp (IsFractionRing.injective A (κ0 A))

/-- A prime of `integralClosure A Ω` over `t` exists (lying over). -/
theorem exists_PP : ∃ 𝔓 : Ideal (integralClosure A (genS A).Ω), 𝔓.IsPrime ∧
    𝔓.comap (algebraMap A (integralClosure A (genS A).Ω)) = RingHom.ker (chi t).hom := by
  have : (RingHom.ker (chi t).hom).IsPrime := RingHom.ker_isPrime _
  exact exists_prime_over (genS_inj A) _

/-- A chosen prime `𝔓` of `integralClosure A Ω` over the closed point `t`. -/
def PP : Ideal (integralClosure A (genS A).Ω) := (exists_PP A t).choose

instance PP_isPrime : (PP A t).IsPrime := (exists_PP A t).choose_spec.1

theorem PP_ker : RingHom.ker (chi t).hom = (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
  (exists_PP A t).choose_spec.2.symm

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- The isomorphism of geometric points behind `etaS`. -/
abbrev eS : CategoryTheory.Over.mk (genS A).pt ≅ CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt :=
  overIsoGeomPtAt (GenBr.genPt A) (genS A) _ (pt_map_gen A) (sep_gen A)

/-- The identification `Ω_η ≃ Ω_genS` underlying `etaS` (the `IsSepClosure.equiv` of `overIsoGeomPtAt`). -/
def sepE : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ≃+*
    SeparableClosure (κ0 A) :=
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  haveI : IsSepClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ⟨inferInstance, sep_gen A⟩
  (IsSepClosure.equiv ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
      (SeparableClosure (κ0 A))).toRingEquiv

/-- `σ ∈ Gal(Ω_η/κ(η))` transported to `Ω_genS` along `sepE`. -/
def conjR (σ : Gal (GenBr.genPt A)) : SeparableClosure (κ0 A) ≃+* SeparableClosure (κ0 A) :=
  (sepE A).symm.trans (σ.toRingEquiv.trans (sepE A))

theorem conjR_apply (σ : Gal (GenBr.genPt A)) (x : SeparableClosure (κ0 A)) :
    conjR A σ x = sepE A (σ ((sepE A).symm x)) := rfl

/-- `σ` as an endomorphism of `Over.mk η̄.pt`. -/
abbrev galH (σ : Gal (GenBr.genPt A)) :
    CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt ⟶ CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt :=
  Over.homMk (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ)

end Conj

section Stab

variable (A : Type) [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A))

/-- The stabilizer of `PP A t` (decomposition group = inertia group: the residue field at `t` is `k`). -/
def stabPP : Subgroup ((genS A).Ω ≃ₐ[A] (genS A).Ω) where
  carrier := {σ | ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t}
  mul_mem' {σ τ} hσ hτ := by
    have hσ' : ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := hσ
    have hτ' : ∀ b, galB τ b ∈ PP A t ↔ b ∈ PP A t := hτ
    intro b
    have e : galB (σ * τ) b = galB σ (galB τ b) := Subtype.ext rfl
    rw [e]
    exact (hσ' _).trans (hτ' b)
  one_mem' := by
    intro b
    have e : galB (1 : (genS A).Ω ≃ₐ[A] (genS A).Ω) b = b := Subtype.ext rfl
    rw [e]
  inv_mem' {σ} hσ := by
    have hσ' : ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := hσ
    intro b
    have e : galB σ (galB σ⁻¹ b) = b := Subtype.ext (σ.apply_symm_apply (b : (genS A).Ω))
    have h := hσ' (galB σ⁻¹ b)
    rw [e] at h
    exact h.symm

theorem mem_stabPP (σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
    σ ∈ stabPP A t ↔ ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := Iff.rfl

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U)

omit [IsOpenImmersion j] in

theorem pt_map_open : ((geomPtAt u0).map j).pt =
    Spec.map (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))) ≫
      X.fromSpecResidueField (j u0) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))) ≫
    U.fromSpecResidueField u0) ≫ j = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u0)
        (SeparableClosure (U.residueField u0)))) ≫ ·)
      (j.SpecMap_residueFieldMap_fromSpecResidueField u0).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ X.fromSpecResidueField (j u0)) (Spec.map_comp _ _).symm)))

theorem sep_open : @Algebra.IsSeparable (X.residueField (j u0)) (SeparableClosure (U.residueField u0)) _ _
    (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (j u0)) (SeparableClosure (U.residueField u0)) :=
    (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := U.residueField u0) (B₁ := SeparableClosure (U.residueField u0))
    (asIso (j.residueFieldMap u0)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (j.residueFieldMap u0).hom ((asIso (j.residueFieldMap u0)).inv.hom r) = r :=
    congrArg (fun f => f.hom r) (asIso (j.residueFieldMap u0)).inv_hom_id
  exact congrArg (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0))) e

/-- **The two geometric points at `j u0`**: `geomPtAt (j u0) ≅ comapPt j (geomPtAt u0)`. -/
def openPtIso : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0) :=
  (ptIso (overIsoGeomPtAt (j u0) ((geomPtAt u0).map j) _ (pt_map_open j u0) (sep_open j u0))).symm ≪≫
    comapPtIso j (geomPtAt u0)

end Push

section Orbit

variable (A : Type) [CommRing A] [IsDomain A]

/-- On a chart with one generic prime, one vanishing generic germ forces all generic germs to vanish
(the lifts of `η̄` form one `Gal(η)`-orbit). -/
theorem germs_zero_of_uniq {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) {B : Type} [CommRing B]
    [Algebra A B] [Algebra.Etale A B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂)
    (b₀ : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B)) (z : F.obj.obj (op (LT.specEt A B)))
    (hz : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber _ b₀ F.obj).hom z = 0)
    (b : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B)) :
    ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber _ b F.obj).hom z = 0 := by
  have e2 := Cech.fib_over (GenBr.genPt A) b
  have e3 := Cech.fib_over (GenBr.genPt A) b₀
  have hpt : Cech.fpt (GenBr.genPt A) b₀ = Cech.fpt (GenBr.genPt A) b :=
    huniq _ _ (congrArg PrimeSpectrum.asIdeal e3) (congrArg PrimeSpectrum.asIdeal e2)
  obtain ⟨τ, hτ⟩ := Cech.exists_galAct_eq_of_pt (GenBr.genPt A) _ _ hpt
  subst hτ
  exact (Trans.galRep_germ (GenBr.genPt A) Λ F τ _ _ _).symm.trans
    ((congrArg (galRep Λ F (GenBr.genPt A) τ) hz).trans (galRep Λ F (GenBr.genPt A) τ).map_zero)

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A] (t : Spec (CommRingCat.of A)) {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- The generic point of `Spec A` is `j u0` for a generic point `u0` of `U`. -/
theorem exists_gen_open [Nonempty U] :
    ∃ u0 : U, j u0 = GenBr.genPt A ∧ ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O := by
  obtain ⟨u0, hu0⟩ := EssSurj.genPt_mem A (Set.range j) j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ⟨u0, hu0, fun O hO hne => ?_⟩
  obtain ⟨v, hv, hjv⟩ := EssSurj.genPt_mem A (j '' O) (j.isOpenEmbedding.isOpenMap O hO) (hne.image _)
  exact (j.isOpenEmbedding.injective (hjv.trans hu0.symm)) ▸ hv

/-- Shrink an etale neighbourhood of `t̄` to a chart with one generic prime, lifting the fibre point. -/
theorem exists_chart_lift (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (Fm : LT.specEt A B ⟶ W)
      (a' : (geomPtAt t).point.fiber.obj (LT.specEt A B)), (geomPtAt t).point.fiber.map Fm a' = a ∧
      ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
        P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂ := by
  obtain ⟨B, _, _, _, Fm, P₀, hP₀, huniq⟩ := Chart.exists_chart A W (Cech.fpt t a)
  obtain ⟨a', ha', -⟩ := Cech.exists_lift_fib Fm t a P₀ hP₀
  exact ⟨B, inferInstance, inferInstance, inferInstance, Fm, a', ha', huniq⟩

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_DecSep =====
section

/-!
# S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group

`G` profinite acting continuously on a discrete `A`-algebra `B`, `P` a maximal ideal of `B`, `H ≤ G` open and
containing the stabilizer of `P`. Then some `x ∈ P` is fixed by `H` with `g • x ∉ P` for every `g ∉ H`
(prime avoidance in `B^H` against the finitely many primes `(g⁻¹ • P) ∩ B^H`, `g ∉ H`; they differ from
`P ∩ B^H` by transitivity of `H` on the primes over `P ∩ B^H`).
-/

set_option autoImplicit false

open Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.DecSep

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {G : Type*} [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]

omit [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B] in
theorem fix_mem (H : Subgroup G) [SMulCommClass H A B] (x : FixedPoints.subalgebra A B H) (h : H) :
    (h : G) • (x : B) = x :=
  x.2 h

end RamanujanPetersson.EtCompact.DecSep

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

variable {A K Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- A product of elements of `B` outside a prime `P` is outside `P`. -/
theorem exists_prod_notMem (P : Ideal (integralClosure A Ω)) [P.IsPrime] (s : Multiset Ω)
    (hs : ∀ y ∈ s, ∃ b : integralClosure A Ω, (b : Ω) = y ∧ b ∉ P) :
    ∃ b : integralClosure A Ω, (b : Ω) = s.prod ∧ b ∉ P := by
  revert hs
  refine Multiset.induction_on s (fun _ => ⟨1, by simp, fun h => ?_⟩) (fun a s ih hs => ?_)
  · exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).2 h)
  · obtain ⟨b₁, hb₁, hb₁P⟩ := hs a (Multiset.mem_cons.2 (Or.inl rfl))
    obtain ⟨b₂, hb₂, hb₂P⟩ := ih fun y hy => hs y (Multiset.mem_cons.2 (Or.inr hy))
    refine ⟨b₁ * b₂, ?_, fun h => ?_⟩
    · rw [Multiset.prod_cons, ← hb₁, ← hb₂]
      rfl
    · rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h with h | h
      exacts [hb₁P h, hb₂P h]

/-- The standard etale pair `(f, f')`, `f` the minimal polynomial of `x` over `A`. -/
def sepPair (x : integralClosure A Ω) : StandardEtalePair A where
  f := minpoly A (x : Ω)
  monic_f := minpoly.monic (ic_isIntegral x)
  g := derivative (minpoly A (x : Ω))
  cond := ⟨1, 0, 1, by ring⟩

variable [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [IsScalarTower A K Ω]
  [IsIntegrallyClosed A] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

variable (K) in
/-- **`f'(x) ∉ P`** when `x ∈ P` and every other conjugate of `x` lies outside `P`. -/
theorem deriv_notMem (P : Ideal (integralClosure A Ω)) (hP : P.IsPrime) (x : integralClosure A Ω) (hxP : x ∈ P)
    (hout : ∀ y : integralClosure A Ω, (y : Ω) ≠ x → minpoly K (y : Ω) = minpoly K (x : Ω) → y ∉ P) :
    aeval x (derivative (minpoly A (x : Ω))) ∉ P := by
  classical
  have := hP
  have hx : IsIntegral A (x : Ω) := ic_isIntegral x
  have hK : minpoly K (x : Ω) = (minpoly A (x : Ω)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hx
  obtain ⟨fΩ, hfΩ⟩ : ∃ p : Polynomial Ω, p = (minpoly A (x : Ω)).map (algebraMap A Ω) := ⟨_, rfl⟩
  have hfK : fΩ = (minpoly K (x : Ω)).map (algebraMap K Ω) := by
    rw [hfΩ, hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsepK : (minpoly K (x : Ω)).Separable := Algebra.IsSeparable.isSeparable K (x : Ω)
  have hspl : fΩ.Splits := by
    rw [hfK]
    exact IsSepClosed.splits_codomain (f := algebraMap K Ω) _ hsepK
  have hmon : fΩ.Monic := by
    rw [hfΩ]
    exact (minpoly.monic hx).map _
  have hnd : fΩ.roots.Nodup := by
    rw [hfK]
    exact nodup_roots hsepK.map
  have hroot : (x : Ω) ∈ fΩ.roots := by
    rw [mem_roots hmon.ne_zero, IsRoot, hfΩ, eval_map_algebraMap, minpoly.aeval]
  have hd := hspl.eval_root_derivative hmon hroot
  have hs : ∀ y ∈ (fΩ.roots.erase (x : Ω)).map ((x : Ω) - ·),
      ∃ b : integralClosure A Ω, (b : Ω) = y ∧ b ∉ P := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨hzx, hz⟩ := hnd.mem_erase_iff.1 hz
    have hz0 : aeval z (minpoly A (x : Ω)) = 0 := by
      rw [mem_roots hmon.ne_zero, IsRoot, hfΩ, eval_map_algebraMap] at hz
      exact hz
    let zB : integralClosure A Ω := ⟨z, mem_ic (isIntegral_of_root (minpoly.monic hx) hz0)⟩
    have hxK : IsIntegral K (x : Ω) := Algebra.IsSeparable.isIntegral K (x : Ω)
    have hzK : minpoly K z = minpoly K (x : Ω) := by
      refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxK) ?_ (minpoly.monic hxK)).symm
      rw [hK, aeval_map_algebraMap]
      exact hz0
    refine ⟨x - zB, rfl, fun h => hout zB hzx hzK ?_⟩
    have h2 := P.sub_mem hxP h
    rwa [sub_sub_cancel] at h2
  obtain ⟨b, hb, hbP⟩ := exists_prod_notMem P _ hs
  have he : aeval x (derivative (minpoly A (x : Ω))) = b := by
    apply Subtype.ext
    rw [coe_aeval, hb, ← hd, hfΩ, derivative_map, eval_map_algebraMap]
  rw [he]
  exact hbP

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

/-- The transport `(j_* G)_{x̄} → G_{ū₀}` at `x = j u0`. -/
def pushTr (v : stalk Λ ((push j Λ).obj G) (j u0)) : stalk Λ G u0 :=
  (pushFib Λ j (geomPtAt u0) G).hom
    (((GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) (openPtIso j u0).inv).app
      ((push j Λ).obj G).obj).hom v)

theorem eHom_inv (W : X.Etale) (b : (geomPtAt (j u0)).point.fiber.obj W) :
    (openPtIso j u0).hom.hom.app W ((openPtIso j u0).inv.hom.app W b) = b := by
  have h0 : ((openPtIso j u0).hom ≫ (openPtIso j u0).inv).hom.app W b = b := by
    rw [Iso.hom_inv_id]
    try rfl
  exact h0

theorem eHom_nat {W W' : X.Etale} (g : W' ⟶ W) (a : (comapPt j (geomPtAt u0)).fiber.obj W') :
    (geomPtAt (j u0)).point.fiber.map g ((openPtIso j u0).hom.hom.app W' a) =
      (openPtIso j u0).hom.hom.app W ((comapPt j (geomPtAt u0)).fiber.map g a) := by
  have h := ConcreteCategory.congr_hom ((openPtIso j u0).hom.hom.naturality g) a
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

theorem eInv_nat {W W' : X.Etale} (g : W' ⟶ W) (b : (geomPtAt (j u0)).point.fiber.obj W') :
    (comapPt j (geomPtAt u0)).fiber.map g ((openPtIso j u0).inv.hom.app W' b) =
      (openPtIso j u0).inv.hom.app W ((geomPtAt (j u0)).point.fiber.map g b) := by
  have h := ConcreteCategory.congr_hom ((openPtIso j u0).inv.hom.naturality g) b
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

/-- One point over `x` upstairs gives one point over `u0` on the pullback to `U`. -/
theorem uniq_pull (W2 : X.Etale) (huniq : ∀ w₁ w₂ : W2.left, W2.hom w₁ = j u0 → W2.hom w₂ = j u0 → w₁ = w₂)
    (w₁ w₂ : ((etPull j).obj W2).left) (h₁ : ((etPull j).obj W2).hom w₁ = u0)
    (h₂ : ((etPull j).obj W2).hom w₂ = u0) : w₁ = w₂ := by
  have key : ∀ w : ((etPull j).obj W2).left, ((etPull j).obj W2).hom w = u0 →
      W2.hom (pullback.fst W2.hom j w) = j u0 := by
    intro w hw
    let w' : (pullback W2.hom j : Scheme.{u}) := w
    have e : W2.hom (pullback.fst W2.hom j w') = j (pullback.snd W2.hom j w') :=
      (Scheme.Hom.comp_apply (pullback.fst W2.hom j) W2.hom w').symm.trans
        ((congrArg (fun φ : pullback W2.hom j ⟶ X => φ w') pullback.condition).trans
          (Scheme.Hom.comp_apply (pullback.snd W2.hom j) j w'))
    exact e.trans (congrArg j hw)
  exact (pullback.fst W2.hom j).isOpenEmbedding.injective (huniq _ _ (key w₁ h₁) (key w₂ h₂))

end Push

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on an open of `Spec A` have charts at the generic point.** -/
theorem hChart_open {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] (u0 : U)
    (hu0 : j u0 = GenBr.genPt A) (G : EtSh Λ U) (hG : IsLisse Λ G) : FullAbs.HChart u0 G := by
  intro V v
  have : Etale V.hom := V.prop
  obtain ⟨U₁, v₁, hv₁, M, -, ⟨e⟩⟩ := hG (V.hom v)
  have : Etale U₁.hom := U₁.prop
  obtain ⟨p, hp₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := U₁.hom) v v₁ hv₁.symm
  let 𝒱 := (pullback V.hom U₁.hom).affineOpenCover
  obtain ⟨q, hq⟩ := 𝒱.covers p
  let b1 := 𝒱.f (𝒱.idx p)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (b1 ≫ pullback.snd V.hom U₁.hom ≫ U₁.hom ≫ j)
  let _ : Algebra A (𝒱.X (𝒱.idx p)) := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale A (𝒱.X (𝒱.idx p)) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hqP : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨f₀, f₁, P₀, hP₀, huniq⟩ := ChartAlg.exists_chartAlg (A := A) (R := 𝒱.X (𝒱.idx p)) q.asIdeal
  have hin : Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀) = q :=
    PrimeSpectrum.ext hP₀
  have key : ∀ w : Spec (CommRingCat.of (Localization.Away f₁)),
      j (U₁.hom (pullback.snd V.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w))))) =
      Spec.map ψ (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w)) := by
    intro w
    rw [hψ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  refine ChartSch.chart_of u0 v
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀))) ≫ b1) M e P₀ ?_ ?_
  · have h1 : pullback.fst V.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀))) = v :=
      ((congrArg (pullback.fst V.hom U₁.hom) (congrArg b1 hin)).trans
        (congrArg (pullback.fst V.hom U₁.hom) hq)).trans hp₁
    exact h1
  · intro w₁ w₂ h₁ h₂
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₁ h₂
    have e₁ := congrArg PrimeSpectrum.asIdeal ((key w₁).symm.trans ((congrArg j h₁).trans hu0))
    have e₂ := congrArg PrimeSpectrum.asIdeal ((key w₂).symm.trans ((congrArg j h₂).trans hu0))
    exact huniq w₁ w₂ e₁ e₂

/-- Every lift of `η̄` shrinks to a chart with one point over the generic point. -/
theorem hone_spec (W : (Spec (CommRingCat.of A)).Etale) (d : (geomPtAt (GenBr.genPt A)).point.fiber.obj W) :
    ∃ (W2 : (Spec (CommRingCat.of A)).Etale) (g : W2 ⟶ W) (d' : (geomPtAt (GenBr.genPt A)).point.fiber.obj W2),
      (geomPtAt (GenBr.genPt A)).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = GenBr.genPt A → W2.hom w₂ = GenBr.genPt A → w₁ = w₂ := by
  obtain ⟨B, _, _, _, Fm, P₀, hP₀, huniq⟩ := Chart.exists_chart A W (Cech.fpt (GenBr.genPt A) d)
  obtain ⟨d', hd', -⟩ := Cech.exists_lift_fib Fm (GenBr.genPt A) d P₀ hP₀
  exact ⟨_, Fm, d', hd', fun w₁ w₂ h₁ h₂ =>
    huniq w₁ w₂ (congrArg PrimeSpectrum.asIdeal h₁) (congrArg PrimeSpectrum.asIdeal h₂)⟩

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

variable {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

variable (Λ : Type u) [CommRing Λ]

/-- `(j_* G)_(c t) ≅ (j'_* (i^* G))_t` for an open immersion `c`. -/
def stkBC [IsOpenImmersion c] (G : EtSh Λ U) (t : V) :
    stalk Λ ((push j Λ).obj G) (c t) ≅
      stalk Λ ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) t :=
  ((StkTr.resStkIso c Λ t).app ((push j Λ).obj G)).symm ≪≫
    ((geomPtAt t).stalkF Λ).mapIso ((pushResBC c j Λ).app G)

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k]

theorem isClosed_p1Pt (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) : IsClosed ({p1Pt k s} : Set (A1 k)) := by
  have e : (p1Chart k s) ⁻¹' {s} = {p1Pt k s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact (p1Chart k s).isOpenEmbedding.injective (h.trans (p1Chart_p1Pt k s).symm)
    · rintro rfl
      exact p1Chart_p1Pt k s
  rw [← e]
  exact hs.preimage (p1Chart k s).continuous

end P1

end RamanujanPetersson.EtCompact.PushBC

end

end

-- ===== S4.Def_RP_Swan_GlobV =====
section

/-!
# S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group

For a Dedekind domain `S` with fraction field `L` and a height-one prime `P`, `adicAdd P` is the `P`-adic
valuation of `L` as an `AddValuation L (WithTop ℤ)` (`-log` of Mathlib's multiplicative `P.valuation L`).
It has a uniformizer, integral elements are approximated by elements of `S` modulo `P`, and it is invariant
under every automorphism of `S` (compatibly extended to `L`) that stabilizes `P`.

If a finite group `G` is a Galois group for `S / R` (`IsGaloisGroup G R S`) and `S ⧸ P` is finite, every element
of `S` is congruent mod `P` to an element fixed by the inertia group `I = P.inertia G` (the residue field
extension of `S` over `S^I` is trivial: `card_stabilizer_eq_card_inertia_mul_finrank` with stabilizer = inertia
= `I`). Hence `(I, L, adicAdd P)` is local data (`inertiaLocData`), so `Swan.LocData.ramFn` applies.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.Swan

section AdicAdd

section Smul

end Smul

end AdicAdd

section Residue

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {G : Type*} [Group G]
  [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]

include R in
attribute [local instance] Ideal.Quotient.field in
/-- Every element of `S` is congruent mod `Q` to an element fixed by the inertia group of `Q`. -/
theorem exists_inertia_fixed_sub_mem (Q : Ideal S) [Q.IsMaximal] [Finite (S ⧸ Q)] (b : S) :
    ∃ a : S, (∀ σ ∈ Q.inertia G, σ • a = a) ∧ b - a ∈ Q := by
  set I := Q.inertia G with hI
  let A := FixedPoints.subalgebra R S I
  haveI : Algebra.IsInvariant A S I := IsGaloisGroup.isInvariant
  haveI : Algebra.IsIntegral A S := Algebra.IsInvariant.isIntegral A S I
  let p := Q.under A
  have : Finite (A ⧸ p) :=
    Finite.of_injective (algebraMap (A ⧸ p) (S ⧸ Q)) (RingHom.injective _)
  have : Finite p.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField p).2
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := I) p Q
  have hinert : Q.inertia I = ⊤ := by
    ext σ
    simp only [Subgroup.mem_top, iff_true]
    exact σ.2
  rw [hinert, Subgroup.card_top] at hcard
  have hle : Nat.card I * Q.inertiaDeg A ≤ Nat.card I * 1 := by
    rw [mul_one, ← hcard]; exact Subgroup.card_le_card_group _
  rw [Ideal.inertiaDeg_eq_of_isMaximal p Q] at hle
  haveI : Module.Finite (A ⧸ p) (S ⧸ Q) := Module.Finite.of_finite
  haveI : Module.Free (A ⧸ p) (S ⧸ Q) := Module.Free.of_divisionRing _ _
  have hpos : 0 < Module.finrank (A ⧸ p) (S ⧸ Q) := Module.finrank_pos
  have h1 : Module.finrank (A ⧸ p) (S ⧸ Q) = 1 := by
    have := Nat.le_of_mul_le_mul_left hle Nat.card_pos
    omega
  have hsurj : Function.Surjective (algebraMap (A ⧸ p) (S ⧸ Q)) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1).2
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk Q b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨(a : S), fun σ hσ => a.2 ⟨σ, hσ⟩, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc, Ideal.Quotient.algebraMap_mk_of_liesOver]
  rfl

end Residue

section Inertia

end Inertia

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_GlobF =====
section

/-!
# S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions

* `isDedekindDomain_fixed`: if `S` is a Dedekind domain, finite and torsion-free over a Dedekind domain `R`, and
  `H` is a group of `R`-automorphisms of `S`, then the fixed ring `S^H = FixedPoints.subalgebra R S H` is a
  Dedekind domain (Noetherian as an `R`-submodule of `S`, dimension one as an integral extension of `R`,
  integrally closed because `S` is and `H` fixes the integral closure inside `Frac (S^H)`), and `S` is finite
  over it.
* `exists_fixed_mul_eq`: for a finite group `H` acting compatibly on `S` and `L = Frac S`, every `H`-fixed
  `x ∈ L` is a quotient of `H`-fixed elements of `S` (multiply by the norm `∏_h h b` of a denominator `b`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.Swan

section FixedRing

end FixedRing

section NormTrick

variable {S : Type*} [CommRing S] [IsDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] {G : Type*} [Group G] [MulSemiringAction G S] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (H : Subgroup G) [Finite H]
include hc

/-- An `H`-fixed element of `L = Frac S` is a quotient of `H`-fixed elements of `S`. -/
theorem exists_fixed_mul_eq (x : L) (hx : ∀ h ∈ H, h • x = x) :
    ∃ c1 c2 : S, (∀ h ∈ H, h • c1 = c1) ∧ (∀ h ∈ H, h • c2 = c2) ∧ c2 ≠ 0 ∧
      x * algebraMap S L c2 = algebraMap S L c1 := by
  classical
  letI := Fintype.ofFinite H
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap S L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).2 hb0
  set P : S := ∏ h ∈ Finset.univ.erase (1 : H), (h : G) • b with hP
  have hc2 : ∏ h : H, (h : G) • b = b * P := by
    rw [hP, ← Finset.mul_prod_erase Finset.univ (fun h : H => (h : G) • b) (Finset.mem_univ 1)]
    simp
  have hfix2 : ∀ g ∈ H, g • ∏ h : H, (h : G) • b = ∏ h : H, (h : G) • b := by
    intro g hg
    rw [Finset.smul_prod']
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ (fun h => ?_)
    rw [Equiv.coe_mulLeft, Subgroup.coe_mul, Subgroup.coe_mk, mul_smul]
  have hmul : algebraMap S L a / algebraMap S L b * algebraMap S L (∏ h : H, (h : G) • b) =
      algebraMap S L (a * P) := by
    rw [hc2, map_mul, map_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hb']
  refine ⟨a * P, ∏ h : H, (h : G) • b, fun g hg => ?_, hfix2, ?_, hmul⟩
  · apply IsFractionRing.injective S L
    rw [← hc, ← hmul, smul_mul', hx g hg, hc, hfix2 g hg]
  · rw [Finset.prod_ne_zero_iff]
    exact fun h _ => (smul_ne_zero_iff_ne _).2 hb0

end NormTrick

end RamanujanPetersson.Swan

end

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

theorem cast_min_enat (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.2 h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.2 h)]

variable {G Q : Type*} [Group G] [Group Q] [Fintype G] [Fintype Q] [DecidableEq Q] (π : G →* Q)

/-- The fibre of `π` over `s`. -/
def fib (s : Q) : Finset G := Finset.univ.filter (fun σ => π σ = s)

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

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- The subspace fixed by a subgroup `H`. -/
def fixd (H : Subgroup G) : Submodule k V := Representation.invariants (ρ.comp H.subtype)

theorem mem_fixd {H : Subgroup G} {v : V} : v ∈ fixd ρ H ↔ ∀ σ ∈ H, ρ σ v = v :=
  ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h τ => h τ τ.2⟩

/-- Codimension of the fixed space of `H`. -/
def cod (H : Subgroup G) : ℕ := finrank k V - finrank k (fixd ρ H)

theorem fixd_bot : fixd ρ ⊥ = ⊤ := by
  rw [eq_top_iff]; intro v _
  rw [mem_fixd]; intro σ hσ
  rw [Subgroup.mem_bot.1 hσ, map_one, Module.End.one_apply]

theorem cod_bot : cod ρ ⊥ = 0 := by
  rw [cod, fixd_bot, finrank_top, Nat.sub_self]

theorem fixd_anti {H K : Subgroup G} (h : H ≤ K) : fixd ρ K ≤ fixd ρ H := fun _ hv =>
  (mem_fixd ρ).2 fun σ hσ => (mem_fixd ρ).1 hv σ (h hσ)

/-- Inflation: fixed vectors of `H` acting through `π` are the fixed vectors of `π(H)`. -/
theorem fixd_comp {Q : Type*} [Group Q] (ρ' : Representation k Q V) (π : G →* Q) (H : Subgroup G) :
    fixd (ρ'.comp π) H = fixd ρ' (H.map π) := by
  ext v
  rw [mem_fixd, mem_fixd]
  constructor
  · rintro h _ ⟨σ, hσ, rfl⟩
    exact h σ hσ
  · intro h σ hσ
    exact h (π σ) ⟨σ, hσ, rfl⟩

theorem cod_comp {Q : Type*} [Group Q] (ρ' : Representation k Q V) (π : G →* Q) (H : Subgroup G) :
    cod (ρ'.comp π) H = cod ρ' (H.map π) := by
  rw [cod, cod, fixd_comp]

end Fix

namespace RamFn

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_RepQ =====
section

/-!
# S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility

`G^v = G_{idxR v}` for real `v` (`idxR v` = least `m` with `v ≤ φ(m)`), and
`Sw(ρ) = ∫_0^T codim V^{G^v} dv` for `T ≥ φ(top)` (`swan_eq_integral`). With Herbrand's theorem (`map_upper`)
this gives the quotient compatibility `Sw_G(Infl ρ) = Sw_{G/H}(ρ)` over any field (`swan_comp`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module MeasureTheory

theorem cod_mono {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) {H K : Subgroup G} (h : H ≤ K) : cod ρ H ≤ cod ρ K := by
  unfold cod
  have := Submodule.finrank_mono (fixd_anti ρ h)
  omega

namespace RamFn

section Quot

end Quot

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

theorem natCast_inj' {a b : ℕ} : ((a : ℕ) : WithTop ℤ) = (b : WithTop ℤ) ↔ a = b := by
  rw [← WithTop.coe_natCast, ← WithTop.coe_natCast, WithTop.coe_eq_coe, Nat.cast_inj]

namespace LocData

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Pole =====
section

/-!
# Tame inertia, part Pole: a pole element of order `≡ 1 mod N` (S4-PD item (2), T4)

Let `A` be a domain with fraction field `K` and `v` a height-one prime of a Dedekind domain `R0` with the same
fraction field. If some `a ∈ A` has a pole at `v` (`1 < v(a)`), then for every `N = M + 1 ≥ 1` some `f ∈ A` has
a pole of order exactly `N n + 1` with `n > 0` (`exists_pole_mod`). Proof: write a uniformizer as `b / c`
with `b, c ∈ A`; for `k` large, `f₁ = a^k b` and `f₂ = a^k c` have consecutive pole orders `n₀, n₀ + 1`, and
`f₁^M f₂` has pole order `N n₀ + 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace TameInertia

open IsDedekindDomain

noncomputable section

section Pole

variable {A K R0 : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

theorem val_exp_of_ne_zero (v : HeightOneSpectrum R0) {x : K} (hx : x ≠ 0) :
    ∃ α : ℤ, v.valuation K x = WithZero.exp α :=
  ⟨WithZero.log (v.valuation K x), (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩

/-- The pole order `(M + 1) n + 1` is prime to `M + 1`. -/
theorem coprime_pole_order (M n : ℕ) : Nat.Coprime ((M + 1) * n + 1) (M + 1) := by
  exact (Nat.coprime_mul_left_add_left 1 (M + 1) n).2 (Nat.coprime_one_left _)

end Pole

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Stab =====
section

/-!
# Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)

`Fix` shows that inertia elements fix the unique small root of the split trinomial `X^(p+1) - F X + 1`. The same proof
only uses that `σ` stabilises the prime (`σ • b ∈ P ↔ b ∈ P`), so it holds for the whole decomposition group:
`valuation_smul_lt_one_stab`, `fix_small_root_stab`, and at a finite level of the pro-chart `fix_of_stab_small`.
Also: inertia elements stabilise their prime (`stab_of_mem_inertia`), and the inertia group is normalised by the
stabiliser (`inertia_conj`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Gen

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : B), σ • algebraMap B L s = algebraMap B L (σ • s))

include hc in
/-- Elements stabilising `P` preserve `v_P(w) < 1`. -/
theorem valuation_smul_lt_one_stab (P : HeightOneSpectrum B) {σ : G}
    (hσ : ∀ b : B, σ • b ∈ P.asIdeal ↔ b ∈ P.asIdeal) {w : L}
    (hw : P.valuation L w < 1) : P.valuation L (σ • w) < 1 := by
  obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer w hw.le
  have hd1 : P.valuation L (algebraMap B L d) = 1 := (P.valuation_eq_one_iff_notMem (K := L)).2 d.2
  have hn : n ∈ P.asIdeal := by
    refine (P.valuation_lt_one_iff_mem (K := L) n).1 ?_
    show P.valuation L (algebraMap B L n) < 1
    rw [← hnd, map_mul, hd1, mul_one]
    exact hw
  have hσn : σ • n ∈ P.asIdeal := (hσ n).2 hn
  have hσd : σ • (d : B) ∉ P.asIdeal := fun h => d.2 ((hσ _).1 h)
  have hmul : σ • w * algebraMap B L (σ • (d : B)) = algebraMap B L (σ • n) := by
    rw [← hc, ← hc, ← smul_mul', hnd]
  have h1 : P.valuation L (algebraMap B L (σ • (d : B))) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := L)).2 hσd
  have h2 : P.valuation L (algebraMap B L (σ • n)) < 1 := (P.valuation_lt_one_iff_mem (K := L) _).2 hσn
  rw [← hmul, map_mul, h1, mul_one] at h2
  exact h2

end Gen

section Level

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Main =====
section

/-!
# Tame inertia, part Main: `Hom(I_x, ℤ/N) = ℤ/N(-1)` (S4-PD item (2))

At a boundary prime `Q` of the pro-chart (a pole at `x = Q ∩ R0`), with `N` a unit and `ζ` a primitive `N`-th root of
unity fixed by inertia: the Kummer character `θ = kchar ζ Z` of the radical `Z` of `exists_inertia_zeta_mul` is a
locally constant homomorphism `I(Q) → ℤ/N` taking the value `1`, every locally constant homomorphism
`χ : I(Q) → ℤ/N` is `k θ` for a unique `k`, and `θ` is twisted by the cyclotomic character: for `φ ∈ Pi1` stabilising
`Q` with `φ ζ = ζ ^ w`, `θ σ = w θ (φ⁻¹ σ φ)` (`exists_tame_char`). So `Hom(I(Q), ℤ/N) ≅ ℤ/N(-1)` as a module over the
decomposition group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

theorem epow_one_eq {E : Type} [Field E] {N : ℕ} [NeZero N] {ζ : E} (hζ : IsPrimitiveRoot ζ N) :
    epow ζ (1 : ZMod N) = ζ := by
  rw [epow, ZMod.val_one_eq_one_mod, pow_mod_N hζ, pow_one]

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocKumJ =====
section

/-!
# S4-PD (4), E4L part 2: tame inertia for a subgroup of finite exponent-index in `I(Q)`

* `exists_div_char`: an additive character `r : G → ℤ/(N d)` whose image contains `p^k d` (`p` prime to `N d`) yields,
  by dividing by the generator `e ∣ d` of its image, an additive character `f ∘ r : G → ℤ/N` taking the value `1`.
* `tame_inertia_le`: for `J ≤ I(Q)` with `σ ^ (p^k d) ∈ J` for all `σ ∈ I(Q)` (e.g. `J = I(Q) ⊓ ker π` for a finite
  quotient `π` of order `p^k d`), there are a locally constant character `θ_J : J → ℤ/N` and `τ₀ ∈ J` with
  `θ_J τ₀ = 1`, `θ_J` invariant under conjugation by `I(Q)`, and every locally constant character `J → ℤ/N` a multiple
  of `θ_J` (so `Hom_cont(J, ℤ/N) ≅ ℤ/N` by evaluation at `τ₀`). Uses `tame_inertia` at level `N d` and the pigeonhole
  bound `exists_ne_eq_of_family_le`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Div

/-- Dividing an additive character `r : G → ℤ/(N d)` by the generator of its image. -/
theorem exists_div_char {G : Type} [Group G] {N d p k : ℕ} [NeZero N] [NeZero d] (hp0 : 0 < p)
    (hp : Nat.Coprime p (N * d)) (r : G → ZMod (N * d)) (hr : ∀ σ τ, r (σ * τ) = r σ + r τ) {g : G}
    (hg : r g = ((p ^ k * d : ℕ) : ZMod (N * d))) :
    ∃ f : ZMod (N * d) → ZMod N, (∀ σ τ, f (r (σ * τ)) = f (r σ) + f (r τ)) ∧ ∃ τ, f (r τ) = 1 := by
  classical
  have : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne d)⟩
  have h1 : r 1 = 0 := by
    have h := hr 1 1
    rw [mul_one] at h
    linear_combination -h
  have hinv : ∀ σ, r σ⁻¹ = -r σ := fun σ => by
    have h := hr σ⁻¹ σ
    rw [inv_mul_cancel, h1] at h
    linear_combination -h
  have hpow : ∀ σ (n : ℕ), r (σ ^ n) = (n : ZMod (N * d)) * r σ := by
    intro σ n
    induction n with
    | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
    | succ n ih => rw [pow_succ, hr, ih, Nat.cast_succ]; ring
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ σ, r σ = (n : ZMod (N * d)) :=
    ⟨p ^ k * d, Nat.mul_pos (pow_pos hp0 k) (NeZero.pos d), g, hg⟩
  obtain ⟨he0, τ₀, hτ₀⟩ := Nat.find_spec hex
  have hdvd : ∀ n : ℕ, (∃ σ, r σ = (n : ZMod (N * d))) → Nat.find hex ∣ n := by
    rintro n ⟨σ, hσ⟩
    have hlt : n % Nat.find hex < Nat.find hex := Nat.mod_lt _ he0
    by_contra hne
    have hpos : 0 < n % Nat.find hex := Nat.pos_of_ne_zero fun h => hne (Nat.dvd_of_mod_eq_zero h)
    refine Nat.find_min hex hlt ⟨hpos, σ * (τ₀ ^ (n / Nat.find hex))⁻¹, ?_⟩
    have key : (n : ZMod (N * d)) = ((n % Nat.find hex : ℕ) : ZMod (N * d)) +
        ((Nat.find hex : ℕ) : ZMod (N * d)) * ((n / Nat.find hex : ℕ) : ZMod (N * d)) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    rw [hr, hinv, hpow, hσ, hτ₀, key]
    ring
  set e := Nat.find hex with he_def
  have he_Nd : e ∣ N * d := hdvd (N * d) ⟨1, by rw [h1, ZMod.natCast_self]⟩
  have he_D : e ∣ p ^ k * d := hdvd _ ⟨g, hg⟩
  have hcop : Nat.Coprime e (p ^ k) := Nat.Coprime.pow_right k (Nat.Coprime.coprime_dvd_left he_Nd hp.symm)
  obtain ⟨c, hc⟩ : e ∣ d := hcop.dvd_of_dvd_mul_left he_D
  refine ⟨fun y => ((y.val / e : ℕ) : ZMod N), fun σ τ => ?_, τ₀, ?_⟩
  · obtain ⟨a, ha⟩ := hdvd (r σ).val ⟨σ, (ZMod.natCast_zmod_val _).symm⟩
    obtain ⟨b, hb⟩ := hdvd (r τ).val ⟨τ, (ZMod.natCast_zmod_val _).symm⟩
    have hNd : N * d = e * (N * c) := by rw [hc]; ring
    show (((r (σ * τ)).val / e : ℕ) : ZMod N) = (((r σ).val / e : ℕ) : ZMod N) + (((r τ).val / e : ℕ) : ZMod N)
    rw [hr, ZMod.val_add, ha, hb, ← mul_add, hNd, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ he0,
      Nat.mul_div_cancel_left _ he0, Nat.mul_div_cancel_left _ he0]
    conv_rhs => rw [← Nat.cast_add, ← Nat.mod_add_div (a + b) (N * c)]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul, add_zero]
  · show (((r τ₀).val / e : ℕ) : ZMod N) = 1
    by_cases hN1 : N = 1
    · subst hN1
      have h := (ZMod.natCast_eq_natCast_iff' ((r τ₀).val / e) 1 1).2 (by simp [Nat.mod_one])
      rwa [Nat.cast_one] at h
    · have hdlt : d < N * d := by
        have h2 : 2 ≤ N := by have := NeZero.pos N; omega
        have := NeZero.pos d
        nlinarith
      have hlt : e < N * d := lt_of_le_of_lt (Nat.le_of_dvd (NeZero.pos d) ⟨c, hc⟩) hdlt
      rw [hτ₀, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_self he0, Nat.cast_one]

end Div

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

omit [IsDomain A] [IsFractionRing A K] in
/-- A unit `n` of `A` (`K` of characteristic `p`) is prime to `p`. -/
theorem coprime_of_isUnit {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} (hn : IsUnit (n : A)) : Nat.Coprime p n := by
  refine (Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun h => ?_
  have h1 : IsUnit (n : K) := by simpa using hn.map (algebraMap A K)
  rw [(CharP.cast_eq_zero_iff K p n).2 h] at h1
  exact not_isUnit_zero h1

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocRam =====
section

/-!
# S4-PD (4), E4L part 3: the ramification converse at a finite level

* `log_val_eq_card_mul`: for a finite Galois level `L` over `K` and a subextension `F ≤ L`, the valuation of `x ∈ F` at
  a prime `w` of `B_L = integralClosure R0 L` is `#(I_w ∩ Gal(L/F))` times its valuation at `w ∩ B_F` (Hilbert
  ramification theory, `Ideal.card_inertia_eq_ramificationIdxIn`, for the subgroup `Gal(L/F)` over `B_F`).
* `dvd_val_of_fix_lev` (R): `γ ∈ K_U`, `γ ^ N = a ∈ M` for a finite level `M ≤ K_U`, and every inertia element at `Q`
  fixing `M` fixes `γ`: then `N ∣ v(a)` at `v = Q ∩ B_M` (converse of `fix_of_val_dvd_lev`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- Valuations of elements of `F ≤ L` at a prime `w` of `B_L` are `#(I_w ∩ Gal(L/F))` times those at `w ∩ B_F`. -/
theorem log_val_eq_card_mul [Ring.HasFiniteQuotients R0] {L F : IntermediateField K (AlgebraicClosure K)}
    [FiniteDimensional K L] [IsGalois K L] (hFL : F ≤ L)
    [IsDedekindDomain (integralClosure R0 F)] [IsFractionRing (integralClosure R0 F) F]
    [IsDedekindDomain (integralClosure R0 L)] [IsFractionRing (integralClosure R0 L) L]
    (w : HeightOneSpectrum (integralClosure R0 L)) (vF : HeightOneSpectrum (integralClosure R0 F))
    (hvF : vF.asIdeal = w.asIdeal.comap (incl R0 K hFL)) (x : F) :
    WithZero.log (w.valuation L (IntermediateField.inclusion hFL x)) =
      (Nat.card ↥(w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hFL).fixingSubgroup) : ℤ) *
        WithZero.log (vF.valuation F x) := by
  classical
  have : FiniteDimensional K F :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hFL).toLinearMap
      (IntermediateField.inclusion hFL).injective
  have : Algebra.IsSeparable K F :=
    Algebra.IsSeparable.of_algHom (F := K) (E := F) (E' := L) (f := IntermediateField.inclusion hFL)
  have : Module.Finite R0 (integralClosure R0 L) := IsIntegralClosure.finite R0 K L (integralClosure R0 L)
  have : Module.Finite R0 (integralClosure R0 F) := IsIntegralClosure.finite R0 K F (integralClosure R0 F)
  have hGal : IsGaloisGroup (L ≃ₐ[K] L) R0 (integralClosure R0 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) R0 (integralClosure R0 L) K L
  letI : Algebra (integralClosure R0 F) (integralClosure R0 L) := (incl R0 K hFL).toRingHom.toAlgebra
  letI : SMul (integralClosure R0 F) (integralClosure R0 L) := Algebra.toSMul
  letI : Algebra F L := (IntermediateField.inclusion hFL).toRingHom.toAlgebra
  letI : Algebra (integralClosure R0 F) L :=
    ((algebraMap F L).comp (algebraMap (integralClosure R0 F) F)).toAlgebra
  have : @IsScalarTower (integralClosure R0 F) F L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : @IsScalarTower (integralClosure R0 F) (integralClosure R0 L) L Algebra.toSMul Algebra.toSMul
      Algebra.toSMul := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R0 (integralClosure R0 F) (integralClosure R0 L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
  have : Module.IsTorsionFree (integralClosure R0 F) (integralClosure R0 L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : integralClosure R0 L => ((z : L) : AlgebraicClosure K)) h))
  have : Module.Finite (integralClosure R0 F) (integralClosure R0 L) :=
    Module.Finite.of_restrictScalars_finite R0 _ _
  have : Module.Flat (integralClosure R0 F) (integralClosure R0 L) := inferInstance
  have : Ring.HasFiniteQuotients (integralClosure R0 F) := Ring.HasFiniteQuotients.of_module_finite R0 _
  have : Finite (integralClosure R0 F ⧸ vF.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient vF.ne_bot
  have : w.asIdeal.LiesOver vF.asIdeal := ⟨hvF.trans (Ideal.ext fun _ => Iff.rfl)⟩
  set H := (IntermediateField.restrict hFL).fixingSubgroup
  have hfixH : ∀ h : H, ∀ c : integralClosure R0 F,
      (h : L ≃ₐ[K] L) • algebraMap (integralClosure R0 F) (integralClosure R0 L) c =
        algebraMap (integralClosure R0 F) (integralClosure R0 L) c := by
    intro h c
    apply Subtype.ext
    show (h : L ≃ₐ[K] L) (IntermediateField.inclusion hFL (c : F)) = IntermediateField.inclusion hFL (c : F)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h.2 _
      ((IntermediateField.mem_restrict hFL _).2 (c : F).2)
  have : IsGaloisGroup H (integralClosure R0 F) (integralClosure R0 L) := by
    refine ⟨⟨fun {h1 h2} heq => Subtype.ext (hGal.faithful.eq_of_smul_eq_smul fun b => heq b)⟩,
      ⟨fun h c b => ?_⟩, ⟨fun b hb => ?_⟩⟩
    · rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
      congr 1
      exact hfixH h c
    · have hbF : (b : L) ∈ IntermediateField.restrict hFL := by
        rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hFL),
          IntermediateField.mem_fixedField_iff]
        intro f hf
        exact congrArg (fun z : integralClosure R0 L => (z : L)) (hb ⟨f, hf⟩)
      rw [IntermediateField.mem_restrict] at hbF
      have hint : IsIntegral R0 (⟨((b : L) : AlgebraicClosure K), hbF⟩ : F) := by
        rw [← isIntegral_algHom_iff ((IntermediateField.inclusion hFL).restrictScalars R0)
          (IntermediateField.inclusion hFL).injective]
        exact b.2
      exact ⟨⟨⟨_, hbF⟩, hint⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := H) vF.asIdeal w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx vF.asIdeal w.asIdeal H] at hcard
  have he' : vF.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (integralClosure R0 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ vF.ne_bot
  have hval := HeightOneSpectrum.valuation_liesOver L vF w x
  have hc : Nat.card ↥(w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ H) = Nat.card ↥(w.asIdeal.inertia H) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (inf_le_right : w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ H ≤ H)).toEquiv, Subgroup.inf_subgroupOf_right]
    rfl
  rw [hc, hcard, ← he']
  change WithZero.log (w.valuation L (algebraMap F L x)) = _
  rw [← hval, WithZero.log_pow, nsmul_eq_mul]

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocNorm =====
section

/-!
# S4-PD (4), E4L part 4: the normalised tame generator at a finite level

* `zmod_exists_mul_of_nsmul`, `zmod_exists_unit_mul`: in `ℤ/N`, `ord(c) • g = 0` makes `g` a multiple of `c`, and
  elements of the same additive order differ by a unit.
* `exists_norm_tau` (N): for a boundary prime `Q`, a finite level `M ≤ K_U` with the prime `v = Q ∩ B_M`, and
  `J = I(Q) ∩ Fix(M)` (of finite exponent-index in `I(Q)`), there are `τ ∈ J` and a locally constant character
  `θ : J → ℤ/N` with `θ τ = 1`, invariant under `I(Q)`-conjugation, such that every locally constant character
  `χ : J → ℤ/N` is `χ(τ) • θ`, and `τ` is normalised by valuations: `kchar(α)(τ) = v(α ^ N) mod N` whenever
  `α ^ N ∈ M`. Uses `tame_inertia_le`, the valuation criterion `kchar_eq_of_val_lev` and the ramification converse
  `dvd_val_of_fix_lev`, through the cyclic subgroup of `ℤ/N` of valuations of level-`M` radicands.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section ZModAux

/-- In `ℤ/N`, an element killed by the additive order of `c` is a multiple of `c`. -/
theorem zmod_exists_mul_of_nsmul {N : ℕ} [NeZero N] (c g : ZMod N) (h : addOrderOf c • g = 0) :
    ∃ x : ZMod N, g = x * c := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hord : addOrderOf c = N / N.gcd c.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact ZMod.addOrderOf_coe _ (NeZero.ne N)
  rw [hord, nsmul_eq_mul, ← ZMod.natCast_zmod_val g, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have hq : 0 < N / N.gcd c.val := Nat.div_pos (Nat.gcd_le_left _ hN) (Nat.gcd_pos_of_pos_left _ hN)
  have hdvd : N.gcd c.val ∣ g.val := by
    refine (Nat.mul_dvd_mul_iff_left hq).1 ?_
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left N c.val)]
    exact h
  obtain ⟨t, ht⟩ := hdvd
  have hb : ((N.gcd c.val : ℕ) : ZMod N) = c * (N.gcdB c.val : ZMod N) := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod N)) (Nat.gcd_eq_gcd_ab N c.val)
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val] at h1
    exact h1
  refine ⟨(N.gcdB c.val : ZMod N) * t, ?_⟩
  rw [← ZMod.natCast_zmod_val g, ht, Nat.cast_mul, hb]
  ring

end ZModAux

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResFrob =====
section

/-!
# S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees

* `isUnit_of_pow_eq_self`, `card_le_of_pow_eq`: elementary facts on `d ^ n = d`.
* `exists_frob_mem` (abstract, profinite `H` with invariants `A'`): some `h ∈ H` acts as `x ↦ x^(p^k)` modulo `P`.
* `exists_frob_level`: at the pro-chart, for a level `L` on whose ring `y^(p^k) ≡ y` modulo `P`.
* `mem_fix_sup`, `mem_fix_constLevel`: such an `h` fixes `L ⊔ K(𝔽_{p^k})`.
* `card_quot_sup_le`: the residue field of `L ⊔ K(𝔽_{p^k})` under `P` has at most `p^k` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer

noncomputable section

theorem isUnit_of_pow_eq_self {B : Type*} [CommRing B] [IsDomain B] {d : B} {n : ℕ} (hn : 2 ≤ n)
    (hd : d ^ n = d) (h0 : d ≠ 0) : IsUnit d := by
  have h1 : d ^ (n - 1) = 1 :=
    mul_right_cancel₀ h0 (by rw [← pow_succ, Nat.sub_add_cancel (by omega), hd, one_mul])
  have h2 : d * d ^ (n - 2) = 1 := by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, h1]
  exact ⟨⟨d, d ^ (n - 2), h2, by rw [mul_comm]; exact h2⟩, rfl⟩

/-- A field all of whose elements satisfy `z ^ n = z` (`1 < n`) is finite with at most `n` elements. -/
theorem card_le_of_pow_eq {k : Type*} [Field k] {n : ℕ} (hn : 1 < n) (h : ∀ z : k, z ^ n = z) :
    Finite k ∧ Nat.card k ≤ n := by
  classical
  have hX : (X ^ n - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hn
  have hmem : ∀ z : k, z ∈ (X ^ n - X : k[X]).roots.toFinset := fun z => by
    rw [Multiset.mem_toFinset, mem_roots hX]
    simp [h z]
  haveI hfin : Finite k := Finite.of_injective
    (fun z : k => (⟨z, hmem z⟩ : (X ^ n - X : k[X]).roots.toFinset)) (fun a b hab => congrArg Subtype.val hab)
  letI : Fintype k := Fintype.ofFinite k
  refine ⟨hfin, ?_⟩
  calc Nat.card k = (Finset.univ : Finset k).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (X ^ n - X : k[X]).roots.toFinset.card := Finset.card_le_card fun z _ => hmem z
    _ ≤ Multiset.card (X ^ n - X : k[X]).roots := Multiset.toFinset_card_le _
    _ ≤ (X ^ n - X : k[X]).natDegree := card_roots' _
    _ = n := FiniteField.X_pow_card_sub_X_natDegree_eq k hn

section AbsFrob

variable {G B A' : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
  (H : Subgroup G) [CommRing A'] [Algebra A' B] [SMulCommClass H A' B] [Algebra.IsInvariant A' B H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]

/-- **Frobenius in the decomposition group**: if `B/P` is perfect of characteristic `p` and `x ↦ x^(p^k)` is the
identity on `A'` modulo `P`, some `h ∈ H` acts as `x ↦ x^(p^k)` modulo `P`. -/
theorem exists_frob_mem (P : Ideal B) [P.IsPrime] (p k : ℕ) [ExpChar (B ⧸ P) p] [PerfectRing (B ⧸ P) p]
    (hk : ∀ a : A', algebraMap A' B a ^ (p ^ k) - algebraMap A' B a ∈ P) :
    ∃ h : H, ∀ b : B, (h : G) • b - b ^ (p ^ k) ∈ P := by
  let σ0 : (B ⧸ P) ≃+* (B ⧸ P) := iterateFrobeniusEquiv (B ⧸ P) p k
  have hσ0 : ∀ b : B, σ0 (Ideal.Quotient.mk P b) = Ideal.Quotient.mk P (b ^ (p ^ k)) := fun b => by
    show iterateFrobenius (B ⧸ P) p k _ = _
    rw [iterateFrobenius_def, map_pow]
  let σ : (B ⧸ P) ≃ₐ[A' ⧸ P.under A'] (B ⧸ P) := AlgEquiv.ofRingEquiv (f := σ0) (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change σ0 (Ideal.Quotient.mk P (algebraMap A' B a)) = Ideal.Quotient.mk P (algebraMap A' B a)
    rw [hσ0]
    exact Ideal.Quotient.eq.2 (hk a))
  obtain ⟨⟨h2, hh2⟩, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) (P.under A') P σ
  refine ⟨h2, fun b => ?_⟩
  have h3 : Ideal.Quotient.mk P (h2 • b) = σ (Ideal.Quotient.mk P b) := by
    rw [← hσ]
    rfl
  exact Ideal.Quotient.eq.1 (h3.trans (hσ0 b))

end AbsFrob

section AbsFrobFix

end AbsFrobFix

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-! ## Fixed levels of one element -/

variable (A) in
/-- The elements of `K_U ⊆ K̄` fixed by `h`, as an intermediate field of `K̄ / K`. -/
def fixF (h : Pi1 A K) : IntermediateField K (AlgebraicClosure K) :=
  (IntermediateField.fixedField (Subgroup.zpowers h)).map (maxUnram A K).val

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResOrb =====
section

/-!
# S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate

Any chart `(A, K, R0)` and a finite level `L ≤ K_U`.
* `smul_inclU_of_fix`, `comap_smul_of_fix`: `Gal(K_U/L)` fixes `B_L`, so conjugate primes have the same trace on `B_L`.
* `exists_fix_smul`: `Gal(K_U/L)` is transitive on the primes of the pro-chart over one prime of `B_L` (profinite).
* `exists_fix_stab`: the stabilizer of `Q` in `Gal(K_U/L)` surjects onto the ring automorphisms of `B ⧸ Q` fixing `B_L`.
* `exists_geo_fix_smul`: if `L ⊇ K(𝔽_{p^k})` and `y ^ (p^k) ≡ y` on `B_L` modulo `Q` (the residue field of `L` at `Q`
  is `𝔽_{p^k}`), two boundary-type primes over the same prime of `B_L` are conjugate under `π₁^geo ∩ Gal(K_U/L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer

noncomputable section

section AbsStab

variable {G B A' : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
  (H : Subgroup G) [CommRing A'] [Algebra A' B] [SMulCommClass H A' B] [Algebra.IsInvariant A' B H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]

/-- A ring automorphism of `B ⧸ P` fixing `A'` comes from the stabilizer of `P` in `H` (profinite). -/
theorem exists_stab_mem (P : Ideal B) [P.IsPrime] (eR : (B ⧸ P) ≃+* (B ⧸ P))
    (heR : ∀ a : A', eR (Ideal.Quotient.mk P (algebraMap A' B a)) = Ideal.Quotient.mk P (algebraMap A' B a)) :
    ∃ h : H, (h : G) • P = P ∧ ∀ b : B, Ideal.Quotient.mk P ((h : G) • b) = eR (Ideal.Quotient.mk P b) := by
  let σ : (B ⧸ P) ≃ₐ[A' ⧸ P.under A'] (B ⧸ P) := AlgEquiv.ofRingEquiv (f := eR) (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact heR a)
  obtain ⟨⟨h2, hh2⟩, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) (P.under A') P σ
  refine ⟨h2, hh2, fun b => ?_⟩
  have h3 : Ideal.Quotient.mk P (h2 • b) = σ (Ideal.Quotient.mk P b) := by
    rw [← hσ]
    rfl
  exact h3

end AbsStab

section AbsStabFix

end AbsStabFix

section Chart

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LevProd =====
section

/-!
# S4-PD (4), E4B part 1: the product formula at a finite level

For a function field `F / Fq` (S3 setting) and a finite separable level `M / F` inside `F̄`, the places of `M` are
the primes of `B_M = integralClosure (Rfin Fq F) M` (finite) and `B∞_M = integralClosure (Rinf Fq F) M` (over `∞`).
* `valuation_equiv'`, `card_equiv'`: valuations and residue cardinalities are transported along a ring isomorphism of
  Dedekind domains with the same fraction field.
* `finEquivM`, `infEquivM`: `Rfin Fq M ≃+* B_M` and `Rinf Fq M ≃+* B∞_M` (same carrier in `M`).
* `dvd_sum_bdry` (residue sum at a level): if `N ∣ v_y(f)` at every finite place, every finite residue field has
  cardinality `(q^m)^k` and every boundary residue field has cardinality `q^m`, then `N ∣ Σ_w v_w(f)` over the
  boundary places. From the S3 product formula `degS_fin_add_degS_inf` for `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Transport

variable {S S' : Type*} [CommRing S] [IsDedekindDomain S] [CommRing S'] [IsDedekindDomain S']

theorem equiv_asIdeal' (e : S ≃+* S') (P : HeightOneSpectrum S) :
    (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal = P.asIdeal.map e := by
  rw [← Ideal.comap_symm]; rfl

end Transport

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (M : IntermediateField F (AlgebraicClosure F))

instance isScalarTower_polyM : IsScalarTower Fq[X] (RatFunc Fq) M :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext <| by
    show algebraMap Fq[X] (AlgebraicClosure F) c =
      algebraMap (RatFunc Fq) (AlgebraicClosure F) (algebraMap Fq[X] (RatFunc Fq) c)
    rw [IsScalarTower.algebraMap_apply Fq[X] F (AlgebraicClosure F),
      IsScalarTower.algebraMap_apply (RatFunc Fq) F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) F]

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResCard =====
section

/-!
# S4-PD (4), E4B part 3a: residue field cardinalities at a level

* `card_quot_eq_pow`: a finite residue field of a ring receiving a finite field `k1` has `#k1 ^ k` elements.
* `pow_card_pow_sub_mem`: `b ^ (#(B/y) ^ j) ≡ b` modulo a maximal ideal `y` with finite residue field.
* `card_quot_levelField`: if a field `M ⊇ R` contains a primitive `(q^m - 1)`-th root of unity (so `𝔽_{q^m} ⊆ M`),
  every finite residue field of the integral closure of `R` in `M` has `q^(m*k)` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Residue

noncomputable section

/-- A finite quotient field of a ring receiving a finite field `k1` has `#k1 ^ k` elements. -/
theorem card_quot_eq_pow {B k1 : Type} [CommRing B] [Field k1] [Fintype k1] (φ : k1 →+* B) (y : Ideal B)
    [y.IsMaximal] [Finite (B ⧸ y)] : ∃ k : ℕ, Nat.card (B ⧸ y) = Fintype.card k1 ^ k := by
  letI : Field (B ⧸ y) := Ideal.Quotient.field y
  letI : Algebra k1 (B ⧸ y) := ((Ideal.Quotient.mk y).comp φ).toAlgebra
  letI : Fintype (B ⧸ y) := Fintype.ofFinite _
  exact ⟨Module.finrank k1 (B ⧸ y), by rw [Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank⟩

/-- `b ^ (#(B/y) ^ j) ≡ b` modulo a maximal ideal `y` with finite residue field. -/
theorem pow_card_pow_sub_mem {B : Type} [CommRing B] (y : Ideal B) [y.IsMaximal] [Finite (B ⧸ y)] (j : ℕ)
    (b : B) : b ^ (Nat.card (B ⧸ y) ^ j) - b ∈ y := by
  letI : Field (B ⧸ y) := Ideal.Quotient.field y
  letI : Fintype (B ⧸ y) := Fintype.ofFinite _
  rw [← Ideal.Quotient.eq, map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResMax =====
section

/-!
# S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels

* `exists_stable`: finitely many families of subsets of `ℤ/N`, monotone along divisibility, are all constant on the
  multiples of one index `k₀`.
* `radVal` (valuation classes of the radicands of a level at `Q ∩ B_L`), `radVal_mono` (they grow along extensions in
  which inertia fixing the smaller level fixes the larger one).
* `exists_stable_tau`: for boundary primes `Q t` (`t` in a finite type) there are `k₀ > 0` and generators `τ t`
  normalised at every constant level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k` (from one normalisation per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer TameInertia IsDedekindDomain Polynomial

noncomputable section

/-- Monotone families of subsets of `ℤ/N` stabilise simultaneously along divisibility. -/
theorem exists_stable {T : Type} [Fintype T] {N : ℕ} [NeZero N] (S : T → ℕ → Set (ZMod N))
    (hmono : ∀ t k k', 0 < k → 0 < k' → k ∣ k' → S t k ⊆ S t k') :
    ∃ k₀, 0 < k₀ ∧ ∀ t k, 0 < k → k₀ ∣ k → S t k ⊆ S t k₀ := by
  classical
  let g : ℕ → ℕ := fun k => ∑ t, (S t k).ncard
  have hbdd : BddAbove (g '' {k | 0 < k}) := by
    refine ⟨Fintype.card T * N, ?_⟩
    rintro _ ⟨k, -, rfl⟩
    calc g k = ∑ t, (S t k).ncard := rfl
      _ ≤ ∑ _t : T, N := Finset.sum_le_sum fun t _ => by
          calc (S t k).ncard ≤ (Set.univ : Set (ZMod N)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
            _ = N := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
      _ = Fintype.card T * N := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hne : (g '' {k | 0 < k}).Nonempty := ⟨g 1, 1, Nat.one_pos, rfl⟩
  obtain ⟨k₀, hk₀, hg₀⟩ := Nat.sSup_mem hne hbdd
  refine ⟨k₀, hk₀, fun t k hk hdvd => ?_⟩
  have hsub : ∀ t, S t k₀ ⊆ S t k := fun t => hmono t k₀ k hk₀ hk hdvd
  have hle : ∀ t ∈ (Finset.univ : Finset T), (S t k₀).ncard ≤ (S t k).ncard :=
    fun t _ => Set.ncard_le_ncard (hsub t)
  have hgk : g k ≤ g k₀ := by
    rw [hg₀]
    exact le_csSup hbdd ⟨k, hk, rfl⟩
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hgk)
  exact (Set.eq_of_subset_of_ncard_le (hsub t) (heq t (Finset.mem_univ t)).ge).ge

section Chart

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResCos =====
section

/-!
# S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)

`π : G →* Gf`, `Γ ≤ G`, subgroups `I s`. The cover points are `CosT = Σ s, π(Γ) ⧸ π(Γ ∩ I s)` (left cosets), with lifts
`cosX t ∈ Γ` of the coset representatives (`cosX = 1` on the trivial coset).

* `cos_rep`: every `p ∈ π(Γ)` lies in exactly one coset `π(x_t) π(Γ ∩ I s)` over `s` (the `hrep` field of `ResDat`).
* `cos_cover`, `cos_disj`: for an action of `G` with `I s ≤ Stab(P s)`, every `γ • P s` (`γ ∈ Γ`) is `g • (x_t • P s)` with
  `g ∈ Γ ∩ ker π`, and such a `t` is unique when `Γ`-conjugate base points coincide and `Γ`-stabilisers lie in `I s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Cos

variable {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- The subgroup `π(Γ ∩ I s)` of `π(Γ)`. -/
abbrev cosD (s : S) : Subgroup (Γ.map π) := ((Γ ⊓ I s).map π).subgroupOf (Γ.map π)

end Cos

section Act

end Act

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwBdry =====
section

/-!
# S4-PD (4), arithmetic twist part 1: the boundary hypotheses `hD`, `ht` of `h2Equiv_frob`

* `map_inf_conj_iff` (pure group theory): conjugate inertia groups have conjugate images `(Γ ⊓ I)`.
* `inert_conj_iff` (chart-generic): `P' = g⁻¹ • P` gives `x ∈ I(P') ↔ g x g⁻¹ ∈ I(P)`.
* `tt_injective`, `tt_bijective`: a boundary permutation `t` with `ψ⁻¹ • P s = h_s • P (t s)` (`h_s ∈ Γ`, `Γ` normal,
  points disjoint modulo `Γ`) is bijective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

open CurveCoh
open scoped Pointwise

theorem map_inf_conj_iff {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) [hΓ : Γ.Normal]
    {I1 I2 : Subgroup G} (g : G) (h : ∀ x, x ∈ I1 ↔ g * x * g⁻¹ ∈ I2) (d : Gf) :
    d ∈ (Γ ⊓ I1).map π ↔ π g * d * (π g)⁻¹ ∈ (Γ ⊓ I2).map π := by
  constructor
  · rintro ⟨x, ⟨hxΓ, hxI⟩, rfl⟩
    exact ⟨g * x * g⁻¹, ⟨hΓ.conj_mem x hxΓ g, (h x).1 hxI⟩, by simp only [map_mul, map_inv]⟩
  · rintro ⟨y, ⟨hyΓ, hyI⟩, hy⟩
    refine ⟨g⁻¹ * y * g, ⟨?_, (h _).2 ?_⟩, ?_⟩
    · simpa using hΓ.conj_mem y hyΓ g⁻¹
    · have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
      rw [e]
      exact hyI
    · rw [map_mul, map_mul, map_inv, hy]
      group

section Gen

end Gen

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwLoc =====
section

/-!
# S4-PD (4), arithmetic twist part A: the local twist of tame characters

For `J ≤ I(Q)` with `σ ^ (p^k d) ∈ J` on `I(Q)` (as in `tame_inertia_le`), and `φ` stabilising `Q` with
`φ ζ = ζ ^ q` (`ζ` a primitive `N d`-th root of unity fixed by inertia):

* `exists_twist_char`: a generator `θ : J → ℤ/N` of the locally constant characters with
  `θ (φ σ φ⁻¹) = q • θ σ` (the cyclotomic twist, from the twist clause of `exists_tame_char` at level `N d`).
* `twist_hom`: every locally constant homomorphism `χ : J → M` to an abelian group killed by `N` satisfies
  `χ (φ σ φ⁻¹) = q • χ σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Alg

/-- An additive character takes `σ ^ n` to `n • r σ`. -/
theorem char_pow {G : Type} [Group G] {B : Type} [AddCommGroup B] (r : G → B)
    (hr : ∀ σ τ, r (σ * τ) = r σ + r τ) (σ : G) (n : ℕ) : r (σ ^ n) = n • r σ := by
  have h1 : r 1 = 0 := by
    have h := hr 1 1
    rw [mul_one] at h
    simpa using h
  induction n with
  | zero => rw [pow_zero, h1, zero_nsmul]
  | succ n ih => rw [pow_succ, hr, ih, succ_nsmul]

end Alg

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_CupDuality_GysD =====
section

/-!
# S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`

Route G (session 44). `Γ_L` (`fixLev`) fixes the constants of level `L`; these sets are closed, directed, and
`⋂ Γ_L = π₁^geo`, so by compactness some `Γ_L` lies in the open set `π₁^geo · N` (`exists_fixLev_sub`). Any `ψ`
acts on `𝔽_{q^L} ⊆ K_U` as a power `x ↦ x^{q^j}` (`exists_pow_lev`, CP4a's `exists_frob_pow_of_finite`), as does `φ^j`
for a Frobenius lift `φ`; hence `(φ^j)⁻¹ ψ ∈ Γ_L` and `ψ = φ^j γ n` (`exists_frobPow_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open PicDescent CurveCoh Kummer GalCover
open scoped Pointwise Polynomial

noncomputable section

section Gen

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- `Γ_L`: the automorphisms fixing the constants of level `L`. -/
def fixLev (q L : ℕ) : Set (Pi1 A K) := {σ | ∀ x : maxUnram A K, x ^ q ^ L = x → σ x = x}

end Gen

section S3

end S3

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Lim =====
section

/-!
# S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit

Review END-2 / decision R19: the cohomology of parts 1-5 is stated over ANY commutative ring `k`, so it applies to
each level `O_λ ⧸ λⁿ` of an S4-Coeffs `CoeffTower` (`O_λ` the ring of integers of a finite `E_λ/ℚ_l`). For the
`λ`-adic limit we work over the one ring `k = O_λ`: an inverse system of `k`-representations `M n` of `G` (each
killed by `λⁿ`, i.e. an `O ⧸ λⁿ`-module viewed over `O`) with equivariant transition maps `f n : M (n+1) → M n`.

* `IsEquivariant`, `mapH0`, `mapH1`, `mapH1c`: functoriality of `H⁰`, `H¹`, `H¹_c` in the coefficients;
  `mapH1c_frobH1c`: it commutes with the operators `T_ψ` (so with the geometric Frobenius `F = T_{φ⁻¹}`);
  `mapH1c_bdryToH1c`, `h1cToH1_mapH1c`: it commutes with the maps of the exact sequence.
* `H0Lim`, `H1Lim`, `H1cLim`: the inverse limits `lim_n Hⁱ(M n)` (submodules of `Π n, Hⁱ(M n)`), and
  `frobH1cLim`: the geometric Frobenius on `lim_n H¹_c(M n)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {ρ : Representation k G M} {ρ' : Representation k G N} (Γ : Subgroup G) {S : Type}

/-- `f : M → N` is a morphism of representations. -/
def IsEquivariant (ρ : Representation k G M) (ρ' : Representation k G N) (f : M →ₗ[k] N) : Prop :=
  ∀ (g : G) (m : M), f (ρ g m) = ρ' g (f m)

/-! ## Functoriality -/

theorem push_mem_Z1 {f : M →ₗ[k] N} (hf : IsEquivariant ρ ρ' f) {c : Γ → M} (hc : c ∈ Z1 ρ Γ) :
    f.compLeft Γ c ∈ Z1 ρ' Γ :=
  ⟨hc.1.comp f, fun g h => by
    show f (c (g * h)) = f (c g) + ρ' g (f (c h))
    rw [hc.2 g h, map_add, hf]⟩

/-- Pushing cone cochains along `f`. -/
def pushc (f : M →ₗ[k] N) : ((Γ → M) × (S → M)) →ₗ[k] ((Γ → N) × (S → N)) :=
  LinearMap.prodMap (f.compLeft Γ) (f.compLeft S)

theorem pushc_apply (f : M →ₗ[k] N) (p : (Γ → M) × (S → M)) :
    pushc Γ f p = (fun g => f (p.1 g), fun s => f (p.2 s)) := rfl

section Frob

end Frob

/-! ## The `λ`-adic limit -/

section Lim

section Frob

end Frob

end Lim

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Shapiro =====
section

/-!
# S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1

A finite etale cover `f : U → V` corresponds to an open subgroup `H = π₁(U)` of finite index in `G = π₁(V)`.
For a representation `σ` of `H` on `M` (a lisse sheaf on `U`), `f_* M` is the coinduced representation
`pushRep Γ H σ` of `G` on `coindV H.subtype σ`: `H`-equivariant functions `F : G → M`, `(g • F) x = F (x * g)`.
The geometric fundamental group of `U` is `Γ ∩ H` (`geoU Γ H`), and `U` is geometrically connected over the
constant field of `V` exactly when `G = H Γ` (hypothesis `hcov`).

Results (over any commutative ring `k`):
* `shapiroH0Equiv : H⁰(Γ, f_* M) ≃ₗ H⁰(Γ ∩ H, M)` (`F ↦ F 1`);
* `shapiroH1 : H¹(Γ, f_* M) →ₗ H¹(Γ ∩ H, M)` (restrict to `Γ ∩ H`, evaluate at `1`): injective (`hcov`), surjective
  (`hcov`, `H` open, representatives of `(Γ ∩ H) \ Γ`, which exist for finite index: `exists_cosetReps`), hence
  `shapiroH1Equiv`;
* `shapiroH1_frobH1`: Shapiro commutes with the operators `T_ψ`, `ψ ∈ H`; in particular with the GEOMETRIC Frobenius
  `F = T_{φ⁻¹}` for a Frobenius lift `φ ∈ π₁(U)` (which is also one for `V`), so purity is preserved.
Part 5 (`Def_RP_CurveCoh_ShapiroCone`) treats the cone `H¹_c`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

open Representation

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) (σ : Representation k H M)

/-- `f_* M`: the representation of `G = π₁(V)` coinduced from the representation `σ` of `H = π₁(U)`. -/
abbrev pushRep : Representation k G (coindV H.subtype σ) := coind H.subtype σ

/-- The geometric fundamental group `Γ ∩ H` of the cover, as a subgroup of `H`. -/
abbrev geoU : Subgroup H := Γ.subgroupOf H

/-- `Γ ∩ H` inside `Γ`. -/
def geoToΓ (h : geoU Γ H) : Γ := ⟨((h : H) : G), Subgroup.mem_subgroupOf.mp h.2⟩

variable {H σ} in
theorem coind_mul_apply (F : coindV H.subtype σ) (h : H) (x : G) :
    (F : G → M) ((h : G) * x) = σ h ((F : G → M) x) := F.2 h x

variable {H σ} in
theorem coind_apply_of_mem (F : coindV H.subtype σ) (h : H) :
    (F : G → M) (h : G) = σ h ((F : G → M) 1) := by
  rw [← coind_mul_apply F h 1, mul_one]

theorem rep_mul_apply {K : Type} [Group K] (τ : Representation k K M) (a b : K) (m : M) :
    τ a (τ b m) = τ (a * b) m := by
  rw [map_mul]; rfl

/-! ## Extension from `Γ` to `G = H Γ` -/

section Ext

variable (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)

/-- The `H`-part of the chosen decomposition `x = h * γ` (`G = H Γ`). -/
def hdec (x : G) : H := Classical.choose (hcov x)

/-- The `Γ`-part of the chosen decomposition. -/
def gdec (x : G) : Γ := Classical.choose (Classical.choose_spec (hcov x))

theorem dec_spec (x : G) : x = (hdec Γ H hcov x : G) * gdec Γ H hcov x :=
  Classical.choose_spec (Classical.choose_spec (hcov x))

/-- Equivariance on `Γ` under the elements of `H` that move `Γ` into itself (those of `Γ ∩ H`). -/
def EquivOnΓ (φ : Γ → M) : Prop := ∀ (h : H) (y y' : Γ), (y' : G) = h * y → φ y' = σ h (φ y)

/-- Extension of a function on `Γ` to `G = H Γ` by `H`-equivariance. -/
def coindExt (φ : Γ → M) (x : G) : M := σ (hdec Γ H hcov x) (φ (gdec Γ H hcov x))

theorem dec_aux {h A C : H} {B1 B2 : Γ} {x : G} (h1 : x = (C : G) * B1) (h2 : (h : G) * x = A * B2) :
    (B2 : G) = ((A⁻¹ * h * C : H) : G) * B1 := by
  subst h1
  calc (B2 : G) = (A : G)⁻¹ * (A * B2) := by group
    _ = (A : G)⁻¹ * (h * (C * B1)) := by rw [← h2]
    _ = ((A⁻¹ * h * C : H) : G) * B1 := by push_cast; group

end Ext

/-! ## Degree 0 -/

/-! ## Degree 1: the map -/

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

/-- Representatives `r` of the right cosets `(Γ ∩ H) \ Γ`, with `r 1 = 1` and finitely many values. -/
structure CosetReps where
  r : Γ → Γ
  mem : ∀ y : Γ, (y : G) * (r y : G)⁻¹ ∈ H
  coset : ∀ y y' : Γ, (y' : G) * (y : G)⁻¹ ∈ H → r y' = r y
  one : r 1 = 1
  fin : (Set.range r).Finite

end

end CurveCoh
end RamanujanPetersson


end


