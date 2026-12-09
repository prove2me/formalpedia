-- Prove2me | Definitions.hex_82.hex_06.Def_RPLib_FX_AuxSheaf_009
-- name    : RPLib_FX_AuxSheaf_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:47:12.087776+00:00
-- url     : https://prove2.me/theorems/820603ac-145b-5e2c-9daa-8c46e201cb10
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 009
-- statement:
--   File 009 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
--   * `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
--   * `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
--   * `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
--   * `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9e.hex_bc.Def_RPLib_FX_AuxSheaf_008

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 009

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
* `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
* `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
* `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
* `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
-/

set_option autoImplicit false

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

/-- The separating element is the same over `Fq` and over `K`. -/
theorem xF_constField : RR.xF (constField Fq F) F = RR.xF Fq F := by
  show algebraMap (constField Fq F)[X] F X = _
  rw [algebraMap_polyK, aeval_X]

theorem hx_K : algebraMap F F (RR.xF Fq F) = RR.xF (constField Fq F) F :=
  (xF_constField Fq F).symm

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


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

attribute [local instance] infChartAlg

end ChartMap

section Action

end Action

section Level

variable {A : Type} [CommRing A] [IsDomain A] {C C' : GalCover A} (f : CoverHom C C')
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable {L : Type} [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable {L' : Type} [Field L'] [Algebra C'.B L'] [IsFractionRing C'.B L'] [Algebra (RatFunc Fq) L']
  [Algebra A L'] [IsScalarTower A (RatFunc Fq) L'] [IsScalarTower A C'.B L'] [MulSemiringAction C'.G L']
  [SMulDistribClass C'.G C'.B L'] [Algebra L L'] [IsScalarTower (RatFunc Fq) L L']
variable (hf : ∀ b : C.B, algebraMap L L' (algebraMap C.B L b) = algebraMap C'.B L' (f.ringHom b))

attribute [local instance] infChartAlg infChartAction infChart_isGaloisGroup infChart_faithfulSMul infChart_faithfulSMul' infChart_isScalarTower infChart_isScalarTower' infChart_isIntegral

variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L]
  [FiniteDimensional (RatFunc Fq) L'] [Algebra.IsSeparable (RatFunc Fq) L'] [Fintype Fq]

attribute [local instance] infChart_finite'

/-- Restriction of inertia groups along `f`: `I(Q') → I(Q' ∩ L)` at places over `∞`. -/
def infInertiaRes (Q' : HeightOneSpectrum (infChart Fq L')) :
    C'.infInertia Fq L' Q'.asIdeal →* C.infInertia Fq L (underInf Fq L L' Q').asIdeal :=
  Swan.inertiaRes (S := infChart Fq L) (S' := infChart Fq L') (G := C.G) (G' := C'.G) (r := f.grpHom)
    (chart_compat f Fq hf) Q'

theorem infInertiaRes_coe (Q' : HeightOneSpectrum (infChart Fq L')) (σ : C'.infInertia Fq L' Q'.asIdeal) :
    (infInertiaRes f Fq hf Q' σ : C.G) = f.grpHom σ := rfl

end Level

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_GlobAS2 =====
section

/-!
# S4-Swan (K2), part 23: Artin-Schreier covers at `∞`

For a Galois cover `C` whose function field `L` is generated over `Fq(X)` by `y` with `y^q = y - f`,
`deg f = N ≥ 1`, `p ∤ N`, and a place `P` of `L` over `∞`: every `σ` moves `y` by a constant of `Fq`, so
`|G| ≤ q`; the valuation `v_P(y^q) = v_P(f) = -e N` forces `q ∣ e`, hence the inertia group at `P` is all of
`G` (`e = |G| = q`) and `v_P(y) = -N`; with `q m = 1 + N b` the element `π^m y^b` is a uniformizer and
`LocData.ramFn_i_of_as` gives one ramification jump at `N` (`infRamFn_constI_as`). Headlines:
`swanInf_as` (`Sw_∞(ρ) = N · codim V^G`) and `chiAllBrk_as` (a nontrivial character has all breaks `N`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASVal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]

attribute [local instance] infChartAction infChart_isGaloisGroup

variable {C Fq L}

variable (C Fq L)

/-- **All breaks `N`**: a character of the cover group that is nontrivial has all breaks `N` at `∞`. -/
theorem chiAllBrk_as {k : Type} [Field k] (χ : C.G →* kˣ) (hχ : ∃ σ, χ σ ≠ 1)
    (P : HeightOneSpectrum (infChart Fq L)) {y : L} {f : RatFunc Fq} {N : ℕ}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f) (hf0 : f ≠ 0)
    (hfN : f.intDegree = N) (hN : 1 ≤ N) (hcop : Nat.Coprime N (Fintype.card Fq))
    (hgen : ∀ σ : C.G, σ • y = y → σ = 1) :
    (C.infRamFn Fq L P).ChiAllBrk (χ.comp (C.infInertia Fq L P.asIdeal).subtype) N := by
  apply (infRamFn_constI_as C Fq L P hy hf0 hfN hN hcop hgen).chiAllBrk
  obtain ⟨σ, hσ⟩ := hχ
  have hI : σ ∈ C.infInertia Fq L P.asIdeal := by
    rw [infInertia_eq_top_as C Fq L P hy hf0 hfN hN hcop hgen]; exact Subgroup.mem_top σ
  exact ⟨⟨σ, hI⟩, hσ⟩

end ASVal

end GalCover

end RamanujanPetersson

end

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

instance isTorsionFree_SL (L : FiniteGaloisIntermediateField K Ω) :
    Module.IsTorsionFree A (integralClosure A L) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_SL_injective L)

instance faithfulSMul_SL (L : FiniteGaloisIntermediateField K Ω) :
    FaithfulSMul A (integralClosure A L) :=
  (faithfulSMul_iff_algebraMap_injective A _).2 (algebraMap_SL_injective L)

/-- The `Gal(L/K)`-action on `S_L` is the action on `L`. -/
theorem smul_SL_coe (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L) (s : integralClosure A L) :
    ((σ • s : integralClosure A L) : L) = σ (s : L) := rfl

/-- The inclusion `S_L → integralClosure A Ω`. -/
def iota (L : FiniteGaloisIntermediateField K Ω) : integralClosure A L →ₐ[A] integralClosure A Ω :=
  (L.val.restrictScalars A).mapIntegralClosure

theorem iota_coe (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    ((iota L s : integralClosure A Ω) : Ω) = ((s : L) : Ω) := rfl

theorem iota_injective (L : FiniteGaloisIntermediateField K Ω) : Function.Injective (iota (A := A) L) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : integralClosure A Ω => ((z : Ω))) h))

variable (Q : Ideal (integralClosure A Ω))

/-- `Q_L := Q ∩ S_L`. -/
def QL (L : FiniteGaloisIntermediateField K Ω) : Ideal (integralClosure A L) := Q.comap (iota L)

theorem mem_QL (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    s ∈ QL Q L ↔ iota L s ∈ Q := Iff.rfl

end Fin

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

theorem iota_rst_smul (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (s : integralClosure A L) :
    iota L (rst L σ • s) = σ • iota L s :=
  Subtype.ext (rst_coe L σ s)

theorem iota_inclS {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) (s : integralClosure A L1) :
    iota L2 (inclS h s) = iota L1 s := rfl

end Rst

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

theorem pushGenIso_natural_apply {F F' : EtSh Λ Y} (φ : F ⟶ F') (m : stalk Λ ((push j Λ).obj F) (j u0)) :
    (pushGenIso j u0 F').hom.hom ((((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map φ)).hom m) =
      (((geomPtAt u0).stalkF Λ).map φ).hom ((pushGenIso j u0 F).hom.hom m) :=
  congrArg (fun ψ => ModuleCat.Hom.hom ψ m) (pushGenIso_natural j u0 φ)

instance isIso_stalk_unitPush : IsIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)) := by
  have h := stalk_unitPush_comp j u0 (Λ := Λ)
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

/-- A finite stalk has an open Galois kernel. -/
theorem isOpen_ker_galRep_of_finite {Z : Scheme.{u}} (F : EtSh Λ Z) (x : Z)
    (hfin : Module.Finite Λ (stalk Λ F x)) : IsOpen ((galRep Λ F x).ker : Set (Gal x)) := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose H hHo hH using fun v : stalk Λ F x => exists_open_fix Λ F x v
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hmem : (⋂ v ∈ s, (H v : Set (Gal x))) ∈ nhds (1 : Gal x) :=
    (Filter.biInter_finset_mem s).mpr fun v _ => (hHo v).mem_nhds (H v).one_mem
  refine Filter.mem_of_superset hmem fun σ hσ => ?_
  rw [Set.mem_iInter₂] at hσ
  show σ ∈ (galRep Λ F x).ker
  rw [MonoidHom.mem_ker]
  exact LinearMap.ext_on hs fun v hv => hH v σ (hσ v hv)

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

variable [Fintype C.G] (ρ : Representation Λ C.G V)

/-- **The norm epimorphism `F_{Ind V} ⟶ F_V`.** -/
theorem epi_FVMap_norm : Epi (FVMap Λ (indRep (C := C) (V := V) Λ) ρ (normMap Λ ρ) (normMap_comm Λ ρ)) := by
  classical
  refine (epi_iff_stalk Λ _).2 fun x => ?_
  obtain ⟨l, hl⟩ := TorSec.exists_lift (C := C) (geomPtAt x)
  refine (ModuleCat.epi_iff_surjective _).2 fun w => ?_
  refine ⟨(stalkFVAt Λ (indRep (C := C) (V := V) Λ) (geomPtAt x) l hl).inv.hom
    (Pi.single 1 ((stalkFVAt Λ ρ (geomPtAt x) l hl).hom.hom w)), ?_⟩
  have h1 := stalkFVAt_FVMap_hom Λ (indRep (C := C) (V := V) Λ) ρ (normMap Λ ρ) (normMap_comm Λ ρ) (geomPtAt x) l hl
    ((stalkFVAt Λ (indRep (C := C) (V := V) Λ) (geomPtAt x) l hl).inv.hom
      (Pi.single 1 ((stalkFVAt Λ ρ (geomPtAt x) l hl).hom.hom w)))
  rw [iso_inv_hom_apply, normMap_single] at h1
  have h2 := congrArg (stalkFVAt Λ ρ (geomPtAt x) l hl).inv.hom h1
  rw [iso_hom_inv_apply, iso_hom_inv_apply] at h2
  exact h2

end RamanujanPetersson.EtArtinVan.Lisse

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

/-- **`KumUnif` from a `d`-divisible class group.** -/
theorem kumUnif_of_classGroup {d : ℕ} (hdiv : ∀ c : ClassGroup A, ∃ c', c' ^ d = c) : KumUnif A d := by
  intro x hx0
  have hxm : x.asIdeal.IsMaximal := x.isPrime.isMaximal hx0
  have hx0' : x.asIdeal ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero hx0
  obtain ⟨c', hc'⟩ := hdiv (ClassGroup.mk0 ⟨x.asIdeal, hx0'⟩)⁻¹
  obtain ⟨⟨E, hE⟩, hEc⟩ := ClassGroup.mk0_surjective c'⁻¹
  obtain ⟨e, -, F, hF, hFx⟩ := exists_mem_mul_eq E (nonZeroDivisors.ne_zero hE) x.asIdeal
  have hF0 : F ≠ ⊥ := fun h => hFx (h ▸ bot_le)
  have hF0' : F ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero hF0
  -- the class of `F` is `c'`
  have he0 : Ideal.span {e} ∈ (Ideal A)⁰ := by
    rw [hF]; exact Submonoid.mul_mem _ hE hF0'
  have h1 : ClassGroup.mk0 ⟨Ideal.span {e}, he0⟩ = 1 := (ClassGroup.mk0_eq_one_iff he0).2 ⟨⟨e, rfl⟩⟩
  have hmul : (⟨Ideal.span {e}, he0⟩ : (Ideal A)⁰) = ⟨E, hE⟩ * ⟨F, hF0'⟩ := Subtype.ext hF
  rw [hmul, map_mul, hEc] at h1
  have hFc : ClassGroup.mk0 ⟨F, hF0'⟩ = c' := by
    rw [← inv_mul_cancel_left c'⁻¹ (ClassGroup.mk0 ⟨F, hF0'⟩), h1, inv_inv, mul_one]
  -- `x F^d = (π)`
  have hxF : x.asIdeal * F ^ d ∈ (Ideal A)⁰ := Submonoid.mul_mem _ hx0' (Submonoid.pow_mem _ hF0' d)
  have hxFc : ClassGroup.mk0 ⟨x.asIdeal * F ^ d, hxF⟩ = 1 := by
    have : (⟨x.asIdeal * F ^ d, hxF⟩ : (Ideal A)⁰) = ⟨x.asIdeal, hx0'⟩ * ⟨F, hF0'⟩ ^ d := Subtype.ext (by simp)
    rw [this, map_mul, map_pow, hFc, hc', mul_inv_cancel]
  have hP := (ClassGroup.mk0_eq_one_iff hxF).1 hxFc
  set π := Submodule.IsPrincipal.generator (x.asIdeal * F ^ d) with hπdef
  have hπ : x.asIdeal * F ^ d = Ideal.span {π} := (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hπ0 : π ≠ 0 := by
    rintro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hπ
    exact nonZeroDivisors.ne_zero hxF hπ
  have hFd : ¬ F ^ d ≤ x.asIdeal := fun h => hFx (Ideal.IsPrime.le_of_pow_le h)
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · have : π ∈ Ideal.span {π} := Ideal.subset_span rfl
    rw [← hπ] at this
    exact (Ideal.mul_le_inf.trans inf_le_left) this
  · obtain ⟨s, hsF, hsx⟩ := SetLike.not_le_iff_exists.1 hFd
    refine ⟨s, hsx, fun a ha => ?_⟩
    rw [← hπ, mul_comm s a]
    exact Ideal.mul_mem_mul ha hsF
  · intro y hyx
    have hxy : ¬ x.asIdeal ≤ y.asIdeal := fun h =>
      hyx (PrimeSpectrum.ext (hxm.eq_of_le y.isPrime.ne_top h).symm)
    obtain ⟨s₁, hs₁x, hs₁y⟩ := SetLike.not_le_iff_exists.1 hxy
    obtain ⟨t, htF, G, hG, hGy⟩ := exists_mem_mul_eq F hF0 y.asIdeal
    have hmem : s₁ * t ^ d ∈ Ideal.span {π} := by
      rw [← hπ]
      exact Ideal.mul_mem_mul hs₁x (Ideal.pow_mem_pow htF d)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨g, s₁, t, 1, fun hgy => ?_, hs₁y, by rw [pow_one, mul_comm, hg]⟩
    -- `x F^d (g) = (s₁) F^d G^d`, cancel `F^d`
    have hid : F ^ d * (x.asIdeal * Ideal.span {g}) = F ^ d * (Ideal.span {s₁} * G ^ d) := by
      calc F ^ d * (x.asIdeal * Ideal.span {g}) = (x.asIdeal * F ^ d) * Ideal.span {g} := by ring
        _ = Ideal.span {s₁} * (Ideal.span {t}) ^ d := by
          rw [hπ, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
            Ideal.span_singleton_mul_span_singleton, mul_comm π g, hg]
        _ = F ^ d * (Ideal.span {s₁} * G ^ d) := by rw [hG, mul_pow]; ring
    have hcan := mul_left_cancel₀ (pow_ne_zero d hF0) hid
    have hGd : ¬ G ^ d ≤ y.asIdeal := fun h => hGy (Ideal.IsPrime.le_of_pow_le h)
    obtain ⟨g₂, hg₂G, hg₂y⟩ := SetLike.not_le_iff_exists.1 hGd
    have hin : s₁ * g₂ ∈ x.asIdeal * Ideal.span {g} := by
      rw [hcan]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hg₂G
    have hle : x.asIdeal * Ideal.span {g} ≤ y.asIdeal :=
      (Ideal.mul_le_inf.trans inf_le_right).trans ((Ideal.span_singleton_le_iff_mem _).2 hgy)
    exact (y.isPrime.mem_or_mem (hle hin)).elim hs₁y hg₂y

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

theorem mem_range_ratE (E : IntermediateField Fp k) {c : RatFunc k} (hn : ∀ n, c.num.coeff n ∈ E)
    (hd : ∀ n, c.denom.coeff n ∈ E) :
    algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) c ∈ Set.range (ratE E) := by
  obtain ⟨p, hp⟩ := lifts_of_coeff E hn
  obtain ⟨q, hq⟩ := lifts_of_coeff E hd
  rw [coe_mapRingHom] at hp hq
  refine ⟨algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) q, ?_⟩
  rw [map_div₀, ratE_poly, ratE_poly, hp, hq, ← map_div₀, RatFunc.num_div_denom]

/-- **Finite level**: the image in `Ω[X]` of a polynomial over `k(X)` lifts to `E(X)`, `E / Fp` finite. -/
theorem exists_level [Algebra.IsAlgebraic Fp k] (P : (RatFunc k)[X]) :
    ∃ E : IntermediateField Fp k, FiniteDimensional Fp E ∧
      P.map (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))) ∈ Polynomial.lifts (ratE E).toRingHom := by
  classical
  let S : Finset k := P.support.biUnion fun n => (P.coeff n).num.coeffs ∪ (P.coeff n).denom.coeffs
  refine ⟨IntermediateField.adjoin Fp (S : Set k), IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  rw [coeff_map]
  by_cases hn : n ∈ P.support
  · have hmem : ∀ q : k[X], q.coeffs ⊆ S → ∀ m, q.coeff m ∈ IntermediateField.adjoin Fp (S : Set k) := by
      intro q hqS m
      by_cases hm : q.coeff m = 0
      · rw [hm]; exact zero_mem _
      · exact IntermediateField.subset_adjoin Fp _ (Finset.mem_coe.2 (hqS (coeff_mem_coeffs hm)))
    have hsub1 : (P.coeff n).num.coeffs ⊆ S := fun z hz =>
      Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_left _ hz⟩
    have hsub2 : (P.coeff n).denom.coeffs ⊆ S := fun z hz =>
      Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_right _ hz⟩
    exact mem_range_ratE _ (hmem _ hsub1) (hmem _ hsub2)
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]
    exact ⟨0, map_zero _⟩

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
open RamanujanPetersson.JacComplete (PicK Pic0K clsK PrincK)

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- **Class-group divisibility from `Pic⁰` divisibility** (`K` algebraically closed). -/
theorem classGroup_pow_surj [IsAlgClosed K] {d : ℕ} (hd : ∀ x ∈ Pic0K K F, ∃ z, d • z = x)
    (c : ClassGroup (Rfin K F)) : ∃ c', c' ^ d = c := by
  classical
  refine ClassGroup.induction F (fun I => ?_) c
  have hI0 : (I : FractionalIdeal (Rfin K F)⁰ F) ≠ 0 := I.ne_zero
  let e : HeightOneSpectrum (Rfin K F) →₀ ℤ := Finsupp.ofSupportFinite
    (fun v => FractionalIdeal.count F v (I : FractionalIdeal (Rfin K F)⁰ F))
    (Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors (I : FractionalIdeal (Rfin K F)⁰ F)))
  obtain ⟨Q⟩ := PlacesK.nonempty_infPlace K F
  let D0 : Divisor K F := e.sumElim 0
  let D : Divisor K F := D0 - Finsupp.single (Sum.inr Q) D0.deg
  have hD : clsK K F D ∈ Pic0K K F := by
    rw [JacComplete.mem_Pic0K, JacComplete.degPicK_clsK, PlacesK.Divisor.deg_sub,
      JacComplete.deg_single', sub_self]
  obtain ⟨z, hz⟩ := hd _ hD
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h1 : clsK K F (d • E) = clsK K F D := by
    rw [← hz]; exact map_nsmul (QuotientAddGroup.mk' (PrincK K F)) d E
  obtain ⟨f, hf, hfD⟩ := (JacComplete.clsK_eq_iff K F).1 h1
  have hord : ∀ v : HeightOneSpectrum (Rfin K F), Places.ord v f =
      -((d : ℤ) * E (Sum.inl v)) + FractionalIdeal.count F v (I : FractionalIdeal (Rfin K F)⁰ F) := by
    intro v
    have h2 := congrArg (fun D' : Divisor K F => D' (Sum.inl v)) hfD
    simp only [PlacesK.div_apply, Places.Place.ord_inl, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
      Pi.neg_apply, Finsupp.smul_apply, nsmul_eq_mul, D, D0, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.sumElim_inl, Finsupp.single_apply, reduceCtorEq, if_false, sub_zero] at h2
    rw [h2]; rfl
  let eF : HeightOneSpectrum (Rfin K F) →₀ ℤ :=
    Finsupp.comapDomain Sum.inl E Sum.inl_injective.injOn
  let J : FractionalIdeal (Rfin K F)⁰ F := eF.prod (fun v n => (v.asIdeal : FractionalIdeal (Rfin K F)⁰ F) ^ n)
  have hJ0 : J ≠ 0 := Finsupp.prod_ne_zero_iff.2 fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)
  have hcJ : ∀ v, FractionalIdeal.count F v J = E (Sum.inl v) := fun v => by
    rw [FractionalIdeal.count_finsuppProd]; rfl
  have hf0 : FractionalIdeal.spanSingleton (Rfin K F)⁰ f ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.2 hf
  have hEq : (I : FractionalIdeal (Rfin K F)⁰ F) = FractionalIdeal.spanSingleton (Rfin K F)⁰ f * J ^ d := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hI0,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F (mul_ne_zero hf0 (pow_ne_zero d hJ0))]
    refine finprod_congr fun v => ?_
    congr 1
    rw [FractionalIdeal.count_mul F v hf0 (pow_ne_zero d hJ0), FractionalIdeal.count_pow, hcJ,
      count_spanSingleton v hf, hord]
    ring
  refine ⟨ClassGroup.mk F (Units.mk0 J hJ0), ?_⟩
  have hU : I = Units.mk0 _ hf0 * (Units.mk0 J hJ0) ^ d := Units.ext (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, hEq])
  have hP : ClassGroup.mk F (Units.mk0 _ hf0) = 1 := by
    rw [ClassGroup.mk_eq_one_iff, Units.val_mk0, FractionalIdeal.coe_spanSingleton]
    exact ⟨⟨f, rfl⟩⟩
  rw [hU, map_mul, map_pow, hP, one_mul]

end RamanujanPetersson.EtArtinVan.ClDiv


end

-- ===== S4.Def_RP_EtArtinVan_Desc2 =====
section

/-!
# S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group

For `E ⊆ k` and `α ∈ Ω = (k(X))^alg` (scoped instances `E(X) → Ω` by `ratE`, `E[X] → Ω`):
* `Fun E α := E(X)⟮α⟯ ⊆ Ω`, with the function-field package over `E` (towers `towerFunPR`, `towerFunEP`);
* `classGroup_fbar`: for `KF` the constant field of `Fun E α` and `l ≠ char`, every class of
  `ClassGroup (Rfin k̄ (Fun · k̄))` (inside `Ω`) is an `l`-th power (`pic0K_divisible` + `ClDiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

noncomputable scoped instance algPoly (E : IntermediateField Fp k) :
    Algebra E[X] (AlgebraicClosure (RatFunc k)) :=
  ((algebraMap (RatFunc E) (AlgebraicClosure (RatFunc k))).comp (algebraMap E[X] (RatFunc E))).toAlgebra

scoped instance towerPolyRat (E : IntermediateField Fp k) :
    IsScalarTower E[X] (RatFunc E) (AlgebraicClosure (RatFunc k)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The descended function field `E(X)⟮α⟯ ⊆ Ω`. -/
noncomputable abbrev Fun (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) :
    IntermediateField (RatFunc E) (AlgebraicClosure (RatFunc k)) := (RatFunc E)⟮α⟯

end RamanujanPetersson.EtArtinVan.Desc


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

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Fixed

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem ratE_mem (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (r : RatFunc E) :
    ratE E r ∈ L := by
  rw [← RatFunc.num_div_denom r, map_div₀, ratE_poly, ratE_poly]
  exact div_mem (IntermediateField.algebraMap_mem L _) (IntermediateField.algebraMap_mem L _)

end Fixed

end Main

end RamanujanPetersson.EtArtinVan.Desc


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

end PB

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

variable [IsIntegrallyClosed A] [IsNoetherianRing A] [Nonempty U]

include k ht in
/-- **LOC-CRIT on a chart.** If every lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ at `t̄` of
`s : Λ_U ⟶ Q` lifts through `(j_* I)_t̄ → (j_* Q)_t̄`. -/
theorem exists_lift_of_fix (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (s : unitSh Λ U ⟶ S.X₃)
    (hfix : ∀ (P : EtSh Λ U) (f : S.X₁ ⟶ P) (g : P ⟶ unitSh Λ U) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsLisse Λ P → FixLift A t j g) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt t).stalkF Λ).map (ParExt.unitPush j ≫ (push j Λ).map s)).hom (oneStalk Λ t) := by
  have hpb := pb_shortExact hS s
  have hP : IsLisse Λ (pullback S.g s) := isLisse_of_ext hG hpb
  obtain ⟨w', hw', h1⟩ := hfix _ _ _ _ hpb hP
  obtain ⟨y, hy⟩ := exists_lift_of_inv k A t ht j hP (isLisse_unitSh (Λ := Λ) (X := U)) (pullback.snd S.g s)
    ((((geomPtAt t).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ t)) w' hw' (h1.trans (by
      rw [spInv_natural, spInv_oneStalk]))
  refine ⟨(((geomPtAt t).stalkF Λ).map ((push j Λ).map (pullback.fst S.g s))).hom y, ?_⟩
  have e : (push j Λ).map (pullback.fst S.g s) ≫ (push j Λ).map S.g =
      (push j Λ).map (pullback.snd S.g s) ≫ (push j Λ).map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  have e2 := congrArg (fun φ => (((geomPtAt t).stalkF Λ).map φ).hom y) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e2 ⊢
  rw [e2, hy]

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

/-- **A chart with one generic point is a domain.** -/
theorem isDomain_of_uniq [Nontrivial B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂) : IsDomain B := by
  have hred : IsReduced B := EtPBC.EtKum.isReduced_of_loc fun m hm =>
    EtPBC.EtKum.isDomain_loc_of_etale k[X] (Polynomial.not_isField k) B m hm
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  have := hM.isPrime
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ M)
  have hall : ∀ q ∈ minimalPrimes B, q = p := fun q hq =>
    congrArg PrimeSpectrum.asIdeal (huniq ⟨q, hq.1.1⟩ ⟨p, hp.1.1⟩ (comap_eq_bot_of_minimal k B hq)
      (comap_eq_bot_of_minimal k B hp))
  have hp0 : p = ⊥ := by
    have h1 : InfSet.sInf (minimalPrimes B) = p :=
      le_antisymm (sInf_le hp) (le_sInf fun q hq => (hall q hq).ge)
    rw [← h1]
    exact (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal B))).trans (nilradical_eq_zero B)
  have hbot : (⊥ : Ideal B).IsPrime := hp0 ▸ hp.1.1
  have : NoZeroDivisors B := ⟨fun {a b} hab => by
    have := hbot.mem_or_mem (Ideal.mem_bot.2 hab)
    simpa only [Ideal.mem_bot] using this⟩
  exact NoZeroDivisors.to_isDomain B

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

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- The four `Over`-squares compose: `Spec(EE) ≫ pt_A = pt_B ≫ g`. -/
theorem specMap_EE : Spec.map (CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω)) ≫
    (GenPt.genS A).pt = (GenPt.genS B).pt ≫ gM A B := by
  have h1 : Spec.map (CommRingCat.ofHom ((GenPt.sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) ≫
      (GenPt.genS A).pt = (geomPtAt (GenBr.genPt A)).pt := by
    rw [← GenPt.eS_inv_left]
    exact Over.w (GenPt.eS A).inv
  have h2 := specMap_sepCongr (gM_genPt hAB)
  have h3 : Spec.map (CommRingCat.ofHom (GalTrE.sepE (gM A B) (GenBr.genPt B) :
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (gM A B (GenBr.genPt B))) →+*
        SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)))) ≫
      (geomPtAt (gM A B (GenBr.genPt B))).pt = (geomPtAt (GenBr.genPt B)).pt ≫ gM A B := by
    rw [← GalTrE.eE_hom_left]
    exact Over.w (GalTrE.eE (gM A B) (GenBr.genPt B)).hom
  have hw : Spec.map (CommRingCat.ofHom ((GenPt.sepE B).symm : SeparableClosure (κ0 B) →+*
      SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)))) ≫
      (GenPt.genS B).pt = (geomPtAt (GenBr.genPt B)).pt := by
    rw [← GenPt.eS_inv_left]
    exact Over.w (GenPt.eS B).inv
  have hid : CommRingCat.ofHom ((GenPt.sepE B).symm : SeparableClosure (κ0 B) →+*
      SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) ≫
      CommRingCat.ofHom (GenPt.sepE B : SeparableClosure ((Spec (CommRingCat.of B)).residueField
        (GenBr.genPt B)) →+* SeparableClosure (κ0 B)) = 𝟙 _ := by
    ext x
    simp
  have h4 := inv_sq _ _ hid _ _ hw
  have h4' : Spec.map (CommRingCat.ofHom (GenPt.sepE B : SeparableClosure ((Spec (CommRingCat.of B)).residueField
        (GenBr.genPt B)) →+* SeparableClosure (κ0 B))) ≫ ((geomPtAt (GenBr.genPt B)).pt ≫ gM A B) =
      (GenPt.genS B).pt ≫ gM A B :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ gM A B) h4)
  rw [ofHom_EE]
  exact four _ _ _ _ _ _ _ _ _ h1 h2 h3 h4'

/-- HEADLINE: every `ρ` whose `EE`-conjugate fixes `B` is in the range of `phi`. -/
theorem exists_phi_eq (ρ : Gal (GenBr.genPt A))
    (hρ : ∀ b : B, EE A B hAB (GenPt.conj A ρ ((EE A B hAB).symm (algebraMap B (GenPt.genS B).Ω b))) =
      algebraMap B (GenPt.genS B).Ω b) :
    ∃ σ : Gal (GenBr.genPt B), phi A B hAB σ = ρ := by
  let ρ' : (GenPt.genS B).Ω ≃+* (GenPt.genS B).Ω :=
    (EE A B hAB).symm.trans ((GenPt.conj A ρ).toRingEquiv.trans (EE A B hAB))
  let R := (GenPt.sepE B).trans (ρ'.trans (GenPt.sepE B).symm)
  have hR : ∀ r : (Spec (CommRingCat.of B)).residueField (GenBr.genPt B),
      R (algebraMap _ (SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) r) =
        algebraMap _ _ r := by
    intro r
    show (GenPt.sepE B).symm (ρ' (GenPt.sepE B (algebraMap _ _ r))) = _
    have hfx := fix_κ0 B ρ'.toRingHom hρ ((ptResidueIso (GenBr.genPt B)).hom.hom r)
    have e3 : ρ' (algebraMap (κ0 B) (SeparableClosure (κ0 B)) ((ptResidueIso (GenBr.genPt B)).hom.hom r)) =
        algebraMap (κ0 B) (SeparableClosure (κ0 B)) ((ptResidueIso (GenBr.genPt B)).hom.hom r) := hfx
    rw [GenPt.sepE_algebraMap, e3, ← GenPt.sepE_algebraMap, RingEquiv.symm_apply_apply]
  let σ : Gal (GenBr.genPt B) := AlgEquiv.ofRingEquiv (f := R) hR
  refine ⟨σ, conj_injective A fun x => ?_⟩
  rw [conj_phi]
  have e1 : ∀ z, GenPt.sepE B ((GenPt.sepE B).symm z) = z := fun z => (GenPt.sepE B).apply_symm_apply z
  have e2 : ∀ z, (EE A B hAB).symm (EE A B hAB z) = z := fun z => (EE A B hAB).symm_apply_apply z
  change (EE A B hAB).symm (GenPt.sepE B ((GenPt.sepE B).symm (EE A B hAB (GenPt.conj A ρ ((EE A B hAB).symm
    (GenPt.sepE B ((GenPt.sepE B).symm (EE A B hAB x)))))))) = GenPt.conj A ρ x
  exact (congrArg (EE A B hAB).symm (e1 _)).trans ((e2 _).trans
    ((congrArg (fun z => GenPt.conj A ρ ((EE A B hAB).symm z)) (e1 _)).trans
      (congrArg (GenPt.conj A ρ) (e2 x))))

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_Wild =====
section

/-!
# S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`, `x = j u0`, `0 → G → P → Λ_Y → 0` short exact on `Y` with `P` lisse.
* **`exists_fixed_push`**: if `Pw ≤ Gal x` is pro-(unit in `Λ`), normalised by `I ≤ Gal x`, and `(j_* G)_x̄^{Pw} = 0`,
  then `(j_* g)_x̄` hits `(unitPush)_x̄ 1` at an `I`-fixed vector (`exists_fixed_lift_of_wild` on the extension
  `(j_* G)_x̄ → (j_* P)_x̄ → Λ`, built through `pushGenIso` from `isRepExt_stalk` at `u0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- `Gal x` acts trivially on `(j_* Λ_Y)_{j u0}`. -/
theorem galRep_pushUnit (σ : Gal (j u0)) (m : stalk Λ ((push j Λ).obj (unitSh Λ Y)) (j u0)) :
    galRep Λ ((push j Λ).obj (unitSh Λ Y)) (j u0) σ m = m := by
  obtain ⟨n, rfl⟩ :=
    (asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.surjective m
  have := congrArg (fun φ => φ n) (galRep_natural Λ (ParExt.unitPush (Λ := Λ) j) (j u0) σ)
  simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at this
  exact this.symm

/-- The coordinate `(j_* Λ_Y)_{j u0} ≅ Λ` sending `(unitPush)_x̄ 1` to `1`. -/
def pushCoord : stalk Λ ((push j Λ).obj (unitSh Λ Y)) (j u0) →ₗ[Λ] Λ :=
  unitCoord Λ (j u0) ∘ₗ
    (asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.symm.toLinearMap

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPro =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map

* `proUnit_comap`: for `φ : G₁ →* G₂` such that every open `N ≤ G₁` contains `φ⁻¹ N'` for an open normal
  `N' ≤ G₂`, `ProUnit Λ P → P ≤ range φ → ProUnit Λ (P.comap φ)`.
* `phi_apply`: `phi σ = T⁻¹ ∘ σ ∘ T` for `T := GalTrE.sepE ∘ sepCongr⁻¹`.
* `phi_open`: `phi` has the property above (Krull topology: a finite subextension `E` upstairs, a basis of `E`
  pulled back by `T`, the normal closure of what it generates downstairs).
* **`proUnit_comap_phi`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPro

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- HEADLINE: open subgroups upstairs contain preimages of open normal subgroups downstairs. -/
theorem phi_open (N : Subgroup (Gal (GenBr.genPt B))) (hN : IsOpen (N : Set (Gal (GenBr.genPt B)))) :
    ∃ N' : Subgroup (Gal (GenBr.genPt A)), IsOpen (N' : Set (Gal (GenBr.genPt A))) ∧ N'.Normal ∧
      ∀ x, phi A B hAB x ∈ N' → x ∈ N := by
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff _ _ (N : Set (Gal (GenBr.genPt B)))).mp
    (hN.mem_nhds N.one_mem)
  let b := Module.finBasis ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)) E
  let S : Set (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) :=
    Set.range (fun i => (TT A B hAB).symm (b i : SeparableClosure ((Spec (CommRingCat.of B)).residueField
      (GenBr.genPt B))))
  have : Finite S := Set.finite_range _
  let E' := IntermediateField.adjoin ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) S
  have : FiniteDimensional ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) E' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E'' := IntermediateField.normalClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) E'
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
  refine ⟨E''.fixingSubgroup, E''.fixingSubgroup_isOpen, ?_, ?_⟩
  · rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  · intro x hx
    apply hEN
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    have hb : ∀ i, x (b i : SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) = b i := by
      intro i
      have hS : (TT A B hAB).symm (b i : SeparableClosure ((Spec (CommRingCat.of B)).residueField
          (GenBr.genPt B))) ∈ E'' :=
        IntermediateField.le_normalClosure E' (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hx _ hS
      rw [phi_apply, RingEquiv.apply_symm_apply] at h1
      exact (TT A B hAB).symm.injective h1
    intro y hy
    have hy' : y = ((⟨y, hy⟩ : E) : SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) := rfl
    rw [hy', ← b.sum_repr ⟨y, hy⟩]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum, map_smul, hb]

end RamanujanPetersson.EtH2W.IPro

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

end Cnj

section Pw

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

theorem hk_of_over {t : Spec (CommRingCat.of k[X])} (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X]))))
    {Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)}
    (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal) :
    ∀ a : k[X], ∃ c : k, a - algebraMap k k[X] c ∈
      Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) := by
  rw [hQt]
  exact res_const_of_closed k t ht

end Base

end RamanujanPetersson.AbsWild

end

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

end Res

section Pi1

end Pi1

section Cover

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

theorem coverHomLE_grpHom {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂)
    (h₁ : L₁ ∈ unramSet A K) (h₂ : L₂ ∈ unramSet A K) (g : L₂ ≃ₐ[K] L₂) :
    haveI := h₁.2.1
    (coverHomLE A K h h₁ h₂).grpHom g = resLE K h g := rfl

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

section K4

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
  [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (hMU : Mf ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
  (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)))) (hπs : Function.Surjective π)
  {φ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)}
  (hφ : IsFrobLift (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) φ)

open Classical in
include hq he hM hπ hπs hφ in
/-- **K4 count**: `H²_c = 0` and `Sw_∞ = N dim M` give `h¹_c = (N - 1) dim M`. -/
theorem k4_h1c (l : ℕ) [Fact l.Prime] [Fact (l ^ 1).Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {M : Type} [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Module.Finite (ZMod (l ^ 1)) M]
    (τ : Representation (ZMod (l ^ 1)) Gf M) (Q0 : HeightOneSpectrum (Rinf Fq Mf))
    [Subsingleton (H2c (τ.comp π) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)))]
    (N : ℕ) (hN : 1 ≤ N)
    (hsw : swanQ Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf) (iotaG Fq hMU π hπM) τ Q0 =
      (N : ℚ) * (Module.finrank (ZMod (l ^ 1)) M : ℚ)) :
    Module.finrank (ZMod (l ^ 1)) (H1c (τ.comp π) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
        (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) = (N - 1) * Module.finrank (ZMod (l ^ 1)) M := by
  exact k4_alg (h1c_eq_swan_sub Fq hq he hM hMU π hπM hπ hπs hφ l hlq τ Q0) hsw hN

end K4

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_AuxSheaf_Sw =====
section

/-!
# S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers

`tower_chiAllBrk` moves "all breaks `x`" of a character along a tower (Herbrand). For `M₁, M₂ ≤ K_U`,
`cmpG` is the joint image of `π₁` in `Gal(M₁) × Gal(M₂)` and `twistP_comp_iotaG` identifies `twistP ρ χ` on
`Gal(M₁ ⊔ M₂)` (through GOS's `iotaG`) with the twist of `ρ ∘ res₁` by `χ ∘ res₂`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine

section Tower

end Tower

section Iota

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2] (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

theorem resPt_trans {L : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [IsGalois (RatFunc Fq) L]
    (hL : M1 ≤ L) (hLU : L ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    resLE (RatFunc Fq) hL (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hLU σ) =
      resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1 σ := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  rw [resLE_val, resPt_apply, resPt_apply]
  rfl

end Iota

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_EtH2W_ASV =====
section

/-!
# S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart

`A = k[X]` is both the `A¹` ring (`T`) and the `∞`-chart ring (`X = 1/T`); `Φ∞ = phiP1 (chartA1 k) ∞`.

* `yInf f := Φ∞⁻¹ (yGen f)`; **`conj_yInf`**: `conj π` moves it by `-asVal (θ∞ π) f ∈ F_q`;
* `gInf f := rev f / X^N` and **`yInf_root`**: `y^q - y = g∞` (`g∞` is `f(1/X)`);
* `PInf k` (`t∞` as a height-one prime, `= (X)`) and **`adicAdd_gInf`**: `v_∞(g∞) = -deg f`;
* **`exists_pwT_asVal`**: for every `c ∈ F_q` some `π` in the absolute wild inertia `PwT Q` has
  `asVal (θ∞ π) f = c` (`p ∤ deg f`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Chart

variable (k : Type) [Field k] [IsAlgClosed k]

theorem PInf_asIdeal : (PInf k).asIdeal = Ideal.span {X} := by
  have hmax : (Ideal.span {(X : k[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact (hmax.eq_of_le (PInf k).isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 (EtPi1Geo.X_mem_p1Pt_infPt k))).symm

theorem adicAdd_X : Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) X) = 1 := by
  have h1 : ((1 : ℤ) : WithTop ℤ) ≤ Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) X) := by
    rw [show ((1 : ℤ) : WithTop ℤ) = ((1 : ℕ) : WithTop ℤ) from rfl, Swan.natCast_le_adicAdd_algebraMap_iff,
      pow_one, PInf_asIdeal]
    exact Ideal.mem_span_singleton_self _
  have h2 : ¬ ((2 : ℤ) : WithTop ℤ) ≤ Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) X) := by
    rw [show ((2 : ℤ) : WithTop ℤ) = ((2 : ℕ) : WithTop ℤ) from rfl, Swan.natCast_le_adicAdd_algebraMap_iff,
      PInf_asIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    simp at this
  have hne : Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) X) ≠ ⊤ := fun h => h2 (h ▸ le_top)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hn] at h1 h2 ⊢
  have e1 : (1 : ℤ) ≤ n := WithTop.coe_le_coe.1 h1
  have e2 : ¬ (2 : ℤ) ≤ n := fun h => h2 (WithTop.coe_le_coe.2 h)
  have : n = 1 := by omega
  rw [this]
  rfl

theorem adicAdd_reverse (f : k[X]) (hf : f ≠ 0) :
    Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) f.reverse) = 0 := by
  have h0 : 0 ≤ Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) f.reverse) :=
    Swan.adicAdd_algebraMap_nonneg (PInf k) f.reverse
  have h1 : ¬ ((1 : ℤ) : WithTop ℤ) ≤ Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) f.reverse) := by
    rw [show ((1 : ℤ) : WithTop ℤ) = ((1 : ℕ) : WithTop ℤ) from rfl, Swan.natCast_le_adicAdd_algebraMap_iff, pow_one, PInf_asIdeal, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.2 hf
  have hne : Swan.adicAdd (PInf k) (algebraMap k[X] (κ0 k[X]) f.reverse) ≠ ⊤ := fun h => h1 (h ▸ le_top)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hn] at h0 h1 ⊢
  have e0 : (0 : ℤ) ≤ n := WithTop.coe_le_coe.1 h0
  have e1 : ¬ (1 : ℤ) ≤ n := fun h => h1 (WithTop.coe_le_coe.2 h)
  have : n = 0 := by omega
  rw [this]
  rfl

end Chart

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- **`conj π` moves `y∞` by `-asVal (θ∞ π) f`**. -/
theorem conj_yInf (f : k[X]) (π : Gal (GenBr.genPt k[X])) :
    GenPt.conj k[X] π (yInf Fq k f) = yInf Fq k f - algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω
      (ιInf Fq k (asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π)))) := by
  apply (phiInf k).injective
  have h := GenFld.thetaP1_conj (chartA1 k) (P1.infPt k) π
    (GenBr.genEmb k[X] (FractionRing k[X]) (-asRootU Fq k[X] (FractionRing k[X]) f))
  rw [map_sub, phiInf_ιInf, yInf, RingEquiv.apply_symm_apply, ← h]
  exact gal_yGen Fq k f (thInf k π)

/-- **The AS equation on the `∞`-chart**: `y∞^q - y∞ = g∞`. -/
theorem yInf_root (f : k[X]) :
    yInf Fq k f ^ Fintype.card Fq - yInf Fq k f = algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω (gInf k f) := by
  apply (phiInf k).injective
  have hR : phiInf k (algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω (gInf k f)) =
      algebraMap (GenBr.genField k[X]) (SeparableClosure (GenBr.genField k[X])) (Plumb.toGen k[X] f) := by
    simp only [gInf, map_div₀, map_pow, ← IsScalarTower.algebraMap_apply k[X] (κ0 k[X]) (GenPt.genS k[X]).Ω,
      phiInf_alg]
    rw [← map_pow, ← map_div₀, iotaInf_reverse, mul_div_assoc, div_self (pow_ne_zero _ (iotaInf_ne_zero k)),
      mul_one]
  have hL : phiInf k (yInf Fq k f ^ Fintype.card Fq - yInf Fq k f) =
      algebraMap (GenBr.genField k[X]) (SeparableClosure (GenBr.genField k[X])) (Plumb.toGen k[X] f) := by
    rw [map_sub, map_pow, yInf, RingEquiv.apply_symm_apply, ← map_pow, ← map_sub, neg_root,
      ← topHom_gen', topHom_gen]
  rw [hL, hR]

end AS

end RamanujanPetersson.EtH2W

end

end


