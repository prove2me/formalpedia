-- Prove2me | Definitions.hex_c9.hex_14.Def_RPLib_FX_EtPD2B_002
-- name    : RPLib_FX_EtPD2B_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:50:05.79377+00:00
-- url     : https://prove2.me/theorems/c9147483-9908-53f3-ade6-e5c38219ac7d
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 002
-- statement:
--   File 002 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_EtPBC_C3_A1V`: S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`
--   * `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
--   * `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
--   * `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
--   * `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
import Definitions.hex_2d.hex_69.Def_RPLib_FX_EtPBCC3_039
import Definitions.hex_d8.hex_75.Def_RPLib_FX_EtPD2B_001

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 002

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_EtPBC_C3_A1V`: S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`
* `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
* `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
* `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
* `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
* `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
-/

set_option autoImplicit false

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

variable (A K)

/-- **Essential surjectivity at the generic fibre.** A representation `ρ'` of `π₁ = Pi1 A K` on a finite
`Λ`-module `V` with open kernel factors as `ρ ∘ resL` through a finite unramified Galois `Gal(L/K)`, the sheaf
`F_V` of `coverOf L` is lisse, and its generic stalk is `V` with Galois action `ρ' ∘ genToPi1`. -/
theorem exists_lisse_of_rep [Module.Finite Λ V] (ρ' : Representation Λ (Pi1 A K) V)
    (hρ : IsOpen (ρ'.ker : Set (Pi1 A K))) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
      (ρ : Representation Λ (coverOf A K L hL).G V),
      piRep L hL Λ ρ = ρ' ∧ IsLisse Λ (FV (coverOf A K L hL) Λ ρ) ∧
      ∃ e : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) ≅ ModuleCat.of Λ V,
        ∀ (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)),
          e.hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
            ρ' (genToPi1 A K σ) (e.hom.hom w) := by
  obtain ⟨L, hL, hk⟩ := exists_resL_ker_le A K ρ'.ker hρ
  refine ⟨L, hL, factorRep L hL Λ ρ' hk, factorRep_comp L hL Λ ρ' hk, isLisse_FV Λ _,
    stalkFVAt Λ _ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL), fun σ w => ?_⟩
  rw [stalkFVGen_galRep, factorRep_resL]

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

end Full

section Rep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Essential surjectivity (O10f)**: every lisse sheaf `F` on `Spec A` is isomorphic to the sheaf `F_V` of a
representation of a finite unramified Galois group `Gal(L/K)` on `V = F_η̄` inflating to the fibre
representation of `F`. -/
theorem essSurj (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
      (ρ : Representation Λ (coverOf A K L hL).G (stalk Λ F (genPt A))),
      piRep L hL Λ ρ = fibRep A K F hF ∧ Nonempty (F ≅ FV (coverOf A K L hL) Λ ρ) := by
  have : Module.Finite Λ (stalk Λ F (genPt A)) := hF.finite_stalkF _
  obtain ⟨L, hL, ρ, hρ, hlis, e, he⟩ :=
    exists_lisse_of_rep A K Λ (fibRep A K F hF) (isOpen_ker_fibRep A K F hF)
  have he' : ∀ (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)),
      e.hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
        galRep Λ F (genPt A) σ (e.hom.hom w) := fun σ w =>
    (he σ w).trans (LinearMap.congr_fun (fibRep_genToPi1 A K F hF σ) _)
  obtain ⟨E⟩ := nonempty_iso_of_stalk A hlis hF e he'
  exact ⟨L, hL, ρ, hρ, ⟨E.symm⟩⟩

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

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

theorem hcMapU_apply {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c a n x = x.comp (Ext.mk₀ ((c.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)))
      (add_zero n) := rfl

end Map

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtPBC_C3_A1V =====
section

/-!
# S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S ⊆ P^1_S` the compactification
`A1.cptOver K gS`. The stalk at a closed point `x` is `H^q_c` of the fibre (`rshriek_stalk_A1`), which is
`H^q_c(A^1_K, Λ)` (`fibA1Iso`, `hcTr`), zero for `q ≠ 2` (`A1.hc_unit_eq_zero`). This unit is the single owner of
this vanishing.

* **`A1.isZero_rshriek_unit`**: `R^q pr_! Λ = 0` for `q ≠ 2`;
* **`A1.isZero_rshriek_tw`**: `R^q pr_! Λ(n) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **`R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`.** -/
theorem A1.isZero_rshriek_unit (q : ℕ) (hq : q ≠ 2) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (unitSh Λ (pullback (A1.toSpecK K) gS))) := by
  refine isZero_of_closed gS _ fun x hx => ?_
  show IsZero (stalk Λ _ x)
  have := isIso_geomPtAt gS x hx
  obtain ⟨e⟩ := rshriek_stalk_A1 K Λ p l hl m hΛ gS (geomPtAt x) (unitSh Λ (pullback (A1.toSpecK K) gS)) q
  have hz : ∀ z : (fibCpt (A1.cptOver K gS) (geomPtAt x)).Hc Λ Set.univ
      ((pull (fibA1Iso K gS (geomPtAt x)).eX.hom Λ).obj (unitSh Λ (A1 K))) q, z = 0 := fun z => by
    rw [← (hcTr (fibA1Iso K gS (geomPtAt x)) Λ (unitSh Λ (A1 K)) q).apply_symm_apply z,
      A1.hc_unit_eq_zero K Λ l hl m hΛ q hq ((hcTr (fibA1Iso K gS (geomPtAt x)) Λ (unitSh Λ (A1 K)) q).symm z),
      map_zero]
  have h0 : ∀ y : (fibCpt (A1.cptOver K gS) (geomPtAt x)).Hc Λ Set.univ
      ((pull (cptιX (A1.cptOver K gS) (geomPtAt x)) Λ).obj (unitSh Λ (pullback (A1.toSpecK K) gS))) q, y = 0 :=
    H_zero_of_iso (((fibCpt (A1.cptOver K gS) (geomPtAt x)).ext Λ).mapIso ((cutFunctor Λ Set.univ).mapIso
      ((pullUnit Λ (fibA1Iso K gS (geomPtAt x)).eX.hom).symm ≪≫
        pullUnit Λ (cptιX (A1.cptOver K gS) (geomPtAt x))))) hz
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective ((h0 _).trans (h0 _).symm)⟩

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtArtinVan_Rng =====
section

/-!
# S4-EtArtinVan, part 1: the vanishing-range form of Leray

`adj : L ⊣ R` with `L` exact, `C` with enough injectives.
* **`ext_eq_zero_of_range`**: if `R^q N = 0` for all `q > a` and `Ext^p(A, M) = 0` for every `M` and
  every `p > b`, then `Ext^n(L A, N) = 0` for every `n > a + b`
  (induction on `a` by the dimension shift `N ↪ P⁰ ↠ Qc P` of S4-EtLeray).
* **`H_eq_zero_of_range`** (étale sheaves, `h : X ⟶ Y`): `R^q h_* N = 0` for `q > a` and
  cohomological dimension `≤ b` on `Y` give `H^n(X, N) = 0` for `n > a + b`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtArtinVan

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe w v v' u u'

section Generic

end Generic

variable {Λ : Type u} [CommRing Λ]

/-- **Vanishing-range Leray for `h_*`**: if `R^q h_* N = 0` for `q > a` and every sheaf on `Y` has
`H^p = 0` for `p > b`, then `H^n(X, N) = 0` for `n > a + b`. -/
theorem H_eq_zero_of_range {X Y : Scheme.{u}} (h : X ⟶ Y) (b : ℕ)
    (hb : ∀ (M : EtSh Λ Y) (p : ℕ), b < p → ∀ e : H Λ M p, e = 0) (a : ℕ) (N : EtSh Λ X)
    (hN : ∀ q : ℕ, a < q → IsZero (((push h Λ).rightDerived q).obj N)) (n : ℕ) (hn : a + b < n)
    (e : H Λ N n) : e = 0 := by
  obtain ⟨x, rfl⟩ := (extIsoLeft (EtMV.pullUnit Λ h) N n).surjective e
  rw [ext_eq_zero_of_range (pullAdj h Λ) (unitSh Λ Y) b hb a N hN n hn x, map_zero]

end RamanujanPetersson.EtArtinVan

end

end

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

variable (t : T.obj (ModuleCat.of Λ Λ))

theorem iota_natural {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (m : M) :
    T.map g (T.iota t M m) = T.iota t N (g.hom m) := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) ≫ g =
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ N (g.hom m)) := by
    ext
    simp
  rw [iota, iota, ← map_comp, h]

section Free

end Free

end HcFun

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtOrth_Fib =====
section

/-!
# S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S = A^1_K ×_K S` with the
compactification `A1.cptOver K gS`.
* `fibSec K gS s : A^1_K ⟶ A^1_S`, the fibre at a `K`-rational geometric point `s` (through `fibA1Iso`);
  `fibSec_fst : fibSec ≫ pr_1 = 𝟙`, `fibSec_snd : fibSec ≫ pr_2 = (_ ⟶ Spec Ω) ≫ s.pt`;
* **`isZero_rshriek_A1_of_fib`**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational `s`, then `R^q pr_! F = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

section Sec

end Sec

section Van

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

omit [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
/-- `H^q_c` of the fibre at `s` vanishes if `H^q_c(A^1_K, fibSec^* F)` does. -/
theorem subsingleton_fib_of_sec (s : GeomPt S) [IsIso (s.pt ≫ gS)]
    (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ)
    (h : Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull (fibSec K gS s) Λ).obj F) q)) :
    Subsingleton ((fibCpt (A1.cptOver K gS) s).Hc Λ Set.univ
      ((pull (cptιX (A1.cptOver K gS) s) Λ).obj F) q) := by
  have e2 : (pull (fibA1Iso K gS s).eX.hom Λ).obj ((pull (fibSec K gS s) Λ).obj F) ≅
      (pull (cptιX (A1.cptOver K gS) s) Λ).obj F :=
    (pullCompIso Λ (fibA1Iso K gS s).eX.hom (fibSec K gS s)).symm.app F ≪≫
      (pullCongr Λ (by simp [fibSec])).app F
  exact ((hcIso Λ (fibCpt (A1.cptOver K gS) s) e2 q).symm.trans
    (hcTr (fibA1Iso K gS s) Λ ((pull (fibSec K gS s) Λ).obj F) q).symm).injective.subsingleton

end Van

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPD2_B_Van5 =====
section

/-!
# S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`

For `A^1 × Y ⊆ P^1 × Z_d` (`(A1.cpt K).prod d`, `d` any compactification of `Y` over `K = K̄`):
* `good_prZ`: PBC for `P^1 × Z_d ⟶ Z_d` at the closed points;
* **`hc_eq_zero_of_gt`**: `H^n_c(A^1 × Y, F) = 0` for `n > 4` when every sheaf on `P_d` has `H^q = 0` for `q > 2`
  (vanishing-range Leray, S4-EtArtinVan `H_eq_zero_of_range`, with `R^q pr_! = 0` for `q ≥ 3`).
The instances for `A^2 = An K 2` and `A^1 × A^1` are in `Def_RP_EtPD2_B_Van5A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Gen

variable {Y : Scheme.{0}} [IsNoetherian Y] {gY : Y ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gY]
  (d : Cpt gY) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)]

include p l hl m hΛ in
/-- PBC for `P^1 × Z_d ⟶ Z_d` at the closed points. -/
theorem good_prZ (x : d.Z) (hx : IsClosed ({x} : Set d.Z)) :
    PBCGood Λ (prZ (A1.cpt K) d) (geomPtAt x) :=
  haveI := isIso_geomPtAt (d.i ≫ d.fbar) x hx
  good_cptOver K Λ p l hl m hΛ (d.i ≫ d.fbar) (geomPtAt x)

end Gen

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Iso =====
section

/-!
# S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`

S4-EtPBC-C2's tower model `An K 2` (where `An.cpt K 2`, hence `H^*_c(A², -)`, lives) against the ring model
`Spec K[x, y] = Spec (MvPolynomial (Fin 2) K)` (S4-EtFinite's `AnP K 2`, where lisse sheaves are given):
* **`a2AlgEquiv`**: `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`;
* **`a2Iso : An K 2 ≅ Spec K[x, y]`** (`pullback.map` with `A¹ ×_K K ≅ A¹`, then `pullbackSpecIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtCompact

variable (K : Type) [Field K]

theorem a2_eq₂ : An.toSpecK K 1 ≫ 𝟙 _ =
    pullback.fst (A1.toSpecK K) (𝟙 _) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  rw [← a1_toSpecK_eq, pullback.condition]
  rfl

/-- `A² = A¹ ×_K (A¹ ×_K K) ⟶ A¹ ×_K A¹`. -/
def a2Pb : An K 2 ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K K[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) :=
  pullback.map (A1.toSpecK K) (An.toSpecK K 1) _ _ (𝟙 _) (pullback.fst (A1.toSpecK K) (𝟙 _)) (𝟙 _)
    (a2_eq₁ K) (a2_eq₂ K)

instance isIso_a2Pb : IsIso (a2Pb K) :=
  haveI h2 : IsIso (X := An K 1) (Y := A1 K) (pullback.fst (A1.toSpecK K) (𝟙 (Spec (CommRingCat.of K)))) :=
    (inferInstance : IsIso (pullback.fst (A1.toSpecK K) (𝟙 (Spec (CommRingCat.of K)))))
  @pullback.map_isIso _ _ _ _ _ _ _ _ (A1.toSpecK K) (An.toSpecK K 1) _ _ _ _ (𝟙 _)
    (pullback.fst (A1.toSpecK K) (𝟙 _)) (𝟙 _) (a2_eq₁ K) (a2_eq₂ K) inferInstance h2 inferInstance

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Qt =====
section

/-!
# S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`

S4-EtH2-C's `qG` (`Def_RP_EtH2C_Qt`, `Def_RP_EtH2C_IsoN1`) for `A¹`, restated for any noetherian integrally closed
domain `A` (used for `A = K[x, y]`): for `G` lisse on `Spec A`, `N_G := (G_η̄)_{π₁}` (`coinvA`, coinvariants of
`EssSurj.fibRep`), `qA : G ⟶ N_G` (constant sheaf) with generic stalk map `G_η̄ ↠ N_G` (`qA_stalk`, `EssSurj.full`),
* **`epi_qA`**: `q_G` is an epimorphism (S4-EtH2-C `epi_toConst`);
* **`qA_natural`**: `q_G ≫ (φ_*)_X = φ ≫ q_{G'}` for `φ : G ⟶ G'` (`coinvMapA`, `stalk_faithful`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr RamanujanPetersson.EtH2C

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

variable (FK : Type) [Field FK] [Algebra A FK] [IsFractionRing A FK] {Λ : Type} [CommRing Λ]

theorem finite_coinvA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    Module.Finite Λ (coinvA A FK G hG) := by
  have : Module.Finite Λ (stalk Λ G (genPt A)) := hG.finite_stalkF _
  exact Module.Finite.of_surjective _ (Representation.Coinvariants.mk_surjective _)

theorem isLisse_coinvA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    IsLisse Λ ((cSA A Λ).obj (coinvA A FK G hG)) := by
  have := finite_coinvA A FK G hG
  exact isLisse_constSh (coinvA A FK G hG)

/-- The generic-stalk map `G_η̄ ↠ N_G = (N_G)_η̄`. -/
def qStalkA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    stalk Λ G (genPt A) →ₗ[Λ] stalk Λ ((cSA A Λ).obj (coinvA A FK G hG)) (genPt A) :=
  (constStalkIso Λ (geomPtAt (genPt A)) (coinvA A FK G hG)).inv.hom ∘ₗ
    Representation.Coinvariants.mk (EssSurj.fibRep A FK G hG)

theorem qStalkA_surjective (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    Function.Surjective (qStalkA A FK G hG) :=
  (iso_hom_surj (constStalkIso Λ (geomPtAt (genPt A)) (coinvA A FK G hG)).symm).comp
    (Representation.Coinvariants.mk_surjective _)

theorem qStalkA_equivariant (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (σ : Gal (genPt A))
    (v : stalk Λ G (genPt A)) :
    qStalkA A FK G hG (galRep Λ G (genPt A) σ v) =
      galRep Λ ((cSA A Λ).obj (coinvA A FK G hG)) (genPt A) σ (qStalkA A FK G hG v) := by
  rw [galRep_const, LinearMap.id_apply, qStalkA, LinearMap.comp_apply, LinearMap.comp_apply,
    ← EssSurj.fibRep_genToPi1 A FK G hG σ, Representation.Coinvariants.mk_self_apply]

/-- **The canonical quotient `q_G : G ⟶ N_G`** (constant sheaf on the coinvariants). -/
def qA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) : G ⟶ (cSA A Λ).obj (coinvA A FK G hG) :=
  (EssSurj.full A (isLisse_coinvA A FK G hG) (qStalkA A FK G hG) (qStalkA_equivariant A FK G hG)).choose

theorem qA_stalk (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    (((geomPtAt (genPt A)).stalkF Λ).map (qA A FK G hG)).hom = qStalkA A FK G hG :=
  (EssSurj.full A (isLisse_coinvA A FK G hG) (qStalkA A FK G hG) (qStalkA_equivariant A FK G hG)).choose_spec

/-- The generic stalk map of `φ` intertwines the fibre representations. -/
theorem fibRepA_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hG' : IsLisse Λ G')
    (φ : G ⟶ G') (τ : Pi1 A FK) (v : stalk Λ G (genPt A)) :
    stkA A φ (EssSurj.fibRep A FK G hG τ v) = EssSurj.fibRep A FK G' hG' τ (stkA A φ v) := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A FK τ
  rw [EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1]
  exact LinearMap.congr_fun (galRep_natural Λ φ (genPt A) σ) v

/-- **`φ_* : N_G ⟶ N_{G'}`** on the coinvariants of the fibre representations. -/
def coinvMapA {G G' : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hG' : IsLisse Λ G')
    (φ : G ⟶ G') : coinvA A FK G hG ⟶ coinvA A FK G' hG' :=
  ModuleCat.ofHom (Representation.Coinvariants.lift _
    (Representation.Coinvariants.mk (EssSurj.fibRep A FK G' hG') ∘ₗ stkA A φ) fun τ =>
      LinearMap.ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, fibRepA_natural A FK hG hG' φ τ v,
          Representation.Coinvariants.mk_self_apply])

theorem coinvMapA_mk {G G' : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hG' : IsLisse Λ G')
    (φ : G ⟶ G') (v : stalk Λ G (genPt A)) :
    (coinvMapA A FK hG hG' φ).hom (Representation.Coinvariants.mk (EssSurj.fibRep A FK G hG) v) =
      Representation.Coinvariants.mk (EssSurj.fibRep A FK G' hG') (stkA A φ v) :=
  rfl

/-- **`q_G` is natural in `G`**: `q_G ≫ (φ_*)_X = φ ≫ q_{G'}`. -/
theorem qA_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hG' : IsLisse Λ G')
    (φ : G ⟶ G') : qA A FK G hG ≫ (cSA A Λ).map (coinvMapA A FK hG hG' φ) = φ ≫ qA A FK G' hG' := by
  refine stalk_faithful hG (isLisse_coinvA A FK G' hG').isLocConst (geomPtAt (genPt A)) ?_
  rw [Functor.map_comp, Functor.map_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, qA_stalk, qA_stalk,
    qStalkA, qStalkA, LinearMap.comp_apply, LinearMap.comp_apply, constStalk_inv_natural, coinvMapA_mk]

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Fun =====
section

/-!
# S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves

* `A2.h5`: `H⁵_c(A², -) = 0` (part 1c, `Def_RP_EtPD2_B_Van5A`);
* **`hc4Fun : HcFun Λ`**, `M ↦ H⁴_c(A², M_{A²})` (S4-EtH2-C `hcCoh ∘ constantSheaf`), with `hc4Equiv` (definitional)
  and `hc4Equiv_map`. The trace `trA2` is in `Def_RP_EtPD2_B_Tr`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtH2C RamanujanPetersson.EtArithA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- The constant-sheaf functor on `A² = An K 2`. -/
abbrev cS2 : ModuleCat.{0} Λ ⥤ EtSh Λ (An K 2) :=
  constantSheaf (An K 2).smallEtaleTopology (ModuleCat.{0} Λ)

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Surj =====
section

/-!
# S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`

For `G` lisse on `Spec K[x, y]`, pulled back to the tower model `A² = An K 2` along `a2Iso`:
* `qA2`: `a2Iso^* q_G : a2Iso^* G ↠ (N_G)_{A²}` (`epi_qA2`, `qA2_natural`; `pullConst_natural`);
* `hcMapU_qA2_surjective`: `H⁴_c(A², qA2)` is onto (right exactness of `H⁴_c`, as `H⁵_c(A², -) = 0`);
* **`cA2`**: `H⁴_c(A², a2Iso^* G) →ₗ[Λ] N_G = (G_η̄)_{π₁}`, `H⁴_c(A², qA2)` followed by `hc4Equiv` and the
  Eilenberg-Watts identification `HcFun.iotaEquiv` (trace `trA2`).
`cA2_surjective` is in `Def_RP_EtPD2_B_SurjP`, `cA2_natural` in `Def_RP_EtPD2_B_Nat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArtinVan.Lisse

/-- `f^*` of constant sheaves is natural in the value. -/
theorem pullConst_natural {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : ModuleCat.{0} Λ}
    (g : M ⟶ N) :
    (pull f Λ).map ((constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).map g) ≫ (pullConst Λ f N).hom =
      (pullConst Λ f M).hom ≫ (constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).map g :=
  (pullConstIso Λ f).hom.naturality g

end RamanujanPetersson.EtPD2B

end

end


