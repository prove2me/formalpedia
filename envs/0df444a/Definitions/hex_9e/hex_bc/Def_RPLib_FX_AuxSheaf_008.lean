-- Prove2me | Definitions.hex_9e.hex_bc.Def_RPLib_FX_AuxSheaf_008
-- name    : RPLib_FX_AuxSheaf_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:44:27.797134+00:00
-- url     : https://prove2.me/theorems/9ebc9eeb-5fdd-5840-adb5-d46c4693de38
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 008
-- statement:
--   File 008 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--   * `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--   * `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_AuxSheaf_Tw`: S4-AuxSheaf L2a: twisting a `Λ`-representation by a character
--   * `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
--   * `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
--   * `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--   * `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
--   * `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ea.hex_68.Def_RPLib_FX_AuxSheaf_005
import Definitions.hex_f8.hex_75.Def_RPLib_FX_AuxSheaf_006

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

* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
* `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
* `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_AuxSheaf_Tw`: S4-AuxSheaf L2a: twisting a `Λ`-representation by a character
* `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
* `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
* `S4.Def_RP_GOS_C_K4`: S4-GOS-C, part K4: the totally wild consequences (Katz pp.13-14)
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
* `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
* `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
-/

set_option autoImplicit false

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

theorem aeval_xK_injective : Function.Injective (aeval (R := constField Fq F) (RR.xF Fq F)) :=
  transcendental_iff_injective.1 (transcendental_xK Fq F)

/-- `K(X) → F`, `X ↦ x`. -/
noncomputable instance algebra_ratK : Algebra (RatFunc (constField Fq F)) F :=
  (RatFunc.liftAlgHom (aeval (RR.xF Fq F))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (aeval_xK_injective Fq F))).toRingHom.toAlgebra

theorem algebraMap_ratK (g : RatFunc (constField Fq F)) :
    algebraMap (RatFunc (constField Fq F)) F g = RatFunc.liftAlgHom (aeval (RR.xF Fq F))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_xK_injective Fq F)) g :=
  rfl

instance isScalarTower_ratK :
    IsScalarTower (constField Fq F)[X] (RatFunc (constField Fq F)) F :=
  IsScalarTower.of_algebraMap_eq fun p => by
    rw [algebraMap_ratK, ← div_one (algebraMap (constField Fq F)[X] (RatFunc (constField Fq F)) p),
      ← map_one (algebraMap (constField Fq F)[X] (RatFunc (constField Fq F))),
      RatFunc.liftAlgHom_apply_div, map_one, div_one, algebraMap_polyK]

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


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

/-- Restriction of inertia groups along the tower: `I(Q') → I(Q' ∩ S)`. -/
def inertiaRes : Q'.asIdeal.inertia G' →* (Q'.under S).asIdeal.inertia G :=
  (r.comp (Q'.asIdeal.inertia G').subtype).codRestrict _ fun σ => map_mem_inertia hr Q' σ.2

omit [FaithfulSMul S S'] [Module.IsTorsionFree S S'] [Finite G] [Finite G'] in
theorem inertiaRes_coe (σ : Q'.asIdeal.inertia G') : (inertiaRes hr Q' σ : G) = r σ := rfl

/-- The kernel of the inertia restriction is the inertia group of `Q'` in `ker r`. -/
def inertiaResKerEquiv : Q'.asIdeal.inertia r.ker ≃ (inertiaRes hr Q').ker where
  toFun τ := ⟨⟨τ.1.1, fun x => τ.2 x⟩, by
    rw [MonoidHom.mem_ker]
    exact Subtype.ext τ.1.2⟩
  invFun σ := ⟨⟨σ.1.1, by
    have h := σ.2
    rw [MonoidHom.mem_ker] at h
    exact congrArg Subtype.val h⟩, fun x => σ.1.2 x⟩
  left_inv _ := rfl
  right_inv _ := rfl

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

attribute [local instance] infChartAlg

theorem infChart_isIntegral : Algebra.IsIntegral (infChart Fq L) (infChart Fq L') := by
  haveI := infChart_isScalarTower Fq L L'
  exact Algebra.IsIntegral.tower_top (Places.Oinf Fq)

/-- The place of `L` under a place `Q'` of `L'` over `∞`. -/
def underInf (Q' : HeightOneSpectrum (infChart Fq L')) : HeightOneSpectrum (infChart Fq L) :=
  haveI := infChart_isIntegral Fq L L'
  Q'.under (infChart Fq L)

theorem underInf_asIdeal (Q' : HeightOneSpectrum (infChart Fq L')) :
    (underInf Fq L L' Q').asIdeal = Q'.asIdeal.comap (infChartMap Fq L L') := rfl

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

attribute [local instance] infChartAlg infChartAction infChart_isGaloisGroup infChart_faithfulSMul infChart_faithfulSMul' infChart_isScalarTower infChart_isScalarTower' infChart_isIntegral

variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L]
  [FiniteDimensional (RatFunc Fq) L'] [Algebra.IsSeparable (RatFunc Fq) L'] [Fintype Fq]

theorem infChart_finite' : Module.Finite (infChart Fq L) (infChart Fq L') :=
  Module.Finite.of_restrictScalars_finite (Places.Oinf Fq) _ _

attribute [local instance] infChart_finite'

end Level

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

variable {N : ℕ} (hR : R.ConstI N)
include hR

theorem ConstI.mem_upper {σ : G} (h : σ ≠ 1) (v : ℚ) : σ ∈ R.upper v ↔ v ≤ N := by
  rw [R.mem_upper h, hR.jdx_eq h, hR.phi_of_le le_rfl]

theorem ConstI.upper_of_le {v : ℚ} (hv : v ≤ N) : R.upper v = ⊤ :=
  eq_top_iff.2 fun σ _ => by
    by_cases h : σ = 1
    · subst h; exact (R.upper v).one_mem
    · exact (hR.mem_upper h v).2 hv

theorem ConstI.upper_of_lt {v : ℚ} (hv : (N : ℚ) < v) : R.upper v = ⊥ :=
  eq_bot_iff.2 fun σ hσ => by
    rw [Subgroup.mem_bot]
    by_contra h
    exact absurd ((hR.mem_upper h v).1 hσ) (not_le.2 hv)

/-- A character nontrivial on `G` has all breaks `N`. -/
theorem ConstI.chiAllBrk {k : Type*} [Field k] (χ : G →* kˣ) (hχ : ∃ σ, χ σ ≠ 1) :
    R.ChiAllBrk χ N := by
  refine ⟨fun v hv σ hσ => ?_, ?_⟩
  · rw [hR.upper_of_lt hv, Subgroup.mem_bot] at hσ
    rw [hσ, map_one]
  · obtain ⟨σ, hσ⟩ := hχ
    have h1 : σ ≠ 1 := fun h1 => hσ (by rw [h1, map_one])
    exact ⟨σ, (hR.mem_upper h1 N).2 le_rfl, hσ⟩

end RamFn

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

instance finite_SL (L : FiniteGaloisIntermediateField K Ω) : Module.Finite A (integralClosure A L) :=
  IsIntegralClosure.finite A K L (integralClosure A L)

instance isGaloisGroup_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsGaloisGroup (L ≃ₐ[K] L) A (integralClosure A L) :=
  IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A (integralClosure A L) K L

theorem algebraMap_L_injective (L : FiniteGaloisIntermediateField K Ω) :
    Function.Injective (algebraMap A L) := by
  rw [IsScalarTower.algebraMap_eq A K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)

theorem algebraMap_SL_injective (L : FiniteGaloisIntermediateField K Ω) :
    Function.Injective (algebraMap A (integralClosure A L)) :=
  fun _ _ h => algebraMap_L_injective L (congrArg Subtype.val h)

end Fin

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

theorem v_pow_smul_sub_unit (σ : G) : ∀ n : ℕ,
    1 + 1 ≤ D.v (σ ^ n • D.ϖ - (σ • D.ϖ * D.ϖ⁻¹) ^ n * D.ϖ)
  | 0 => by simp
  | n + 1 => by
    have ih := v_pow_smul_sub_unit σ n
    have hu0 : 0 ≤ D.v (σ • D.ϖ * D.ϖ⁻¹) := v_unit_nonneg D σ
    set u := σ • D.ϖ * D.ϖ⁻¹ with hu
    have huϖ : σ • D.ϖ = u * D.ϖ := by rw [hu, inv_mul_cancel_right₀ D.ϖ_ne_zero]
    have e : σ ^ (n + 1) • D.ϖ - u ^ (n + 1) * D.ϖ =
        (σ ^ n • u) * (σ ^ n • D.ϖ - u ^ n * D.ϖ) + (σ ^ n • u - u) * (u ^ n * D.ϖ) := by
      rw [pow_succ, mul_smul, huϖ, smul_mul']; ring
    rw [e]
    refine D.v.map_le_add ?_ ?_
    · rw [D.v.map_mul, D.v_smul]
      calc (1 + 1 : WithTop ℤ) = 0 + (1 + 1) := (zero_add _).symm
        _ ≤ _ := add_le_add hu0 ih
    · rw [D.v.map_mul, D.v.map_mul, D.v.map_pow, D.v_ϖ]
      calc (1 + 1 : WithTop ℤ) = 1 + (0 + 1) := by rw [zero_add]
        _ ≤ _ := add_le_add (one_le_v_smul_sub D (σ ^ n) hu0) (add_le_add (nsmul_nonneg hu0 n) le_rfl)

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

theorem rst_eq_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ σ' : Ω ≃ₐ[K] Ω}
    (he : rst L2 σ = rst L2 σ') : rst L1 σ = rst L1 σ' := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [rst_coe, rst_coe]
  have := congrArg (fun g : L2 ≃ₐ[K] L2 => ((g ⟨(y : Ω), h y.2⟩ : L2) : Ω)) he
  simp only [rst_coe] at this
  exact this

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

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

include h12 in
/-- Fixed points of `fixH` in `L2` lie in `L1`. -/
theorem mem_L1_of_fixH {x : L2} (hx : ∀ g ∈ fixH (L1 := L1) (L2 := L2), g x = x) :
    (x : Ω) ∈ L1.toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L1.toIntermediateField, IntermediateField.mem_fixedField_iff]
  intro f hf
  have hfH : rst L2 f ∈ fixH (L1 := L1) (L2 := L2) := fun y hy =>
    Subtype.ext (by rw [rst_coe]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf _ hy)
  calc f (x : Ω) = ((rst L2 f x : L2) : Ω) := (rst_coe L2 f x).symm
    _ = x := by rw [hx _ hfH]

include h12 in
/-- Elements of `Gal(Ω/K)` whose restriction to `L2` lies in `fixH` restrict to `1` on `L1`. -/
theorem rst_eq_one_of_fixH {σ : Ω ≃ₐ[K] Ω} (hσ : rst L2 σ ∈ fixH (L1 := L1) (L2 := L2)) :
    rst L1 σ = 1 := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [rst_coe]
  have := congrArg Subtype.val (hσ ⟨(y : Ω), h12 y.2⟩ y.2)
  rw [rst_coe] at this
  exact this

end Tow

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

/-- `pushGenIso` is natural. -/
theorem pushGenIso_natural {F F' : EtSh Λ Y} (φ : F ⟶ F') :
    ((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map φ) ≫ (pushGenIso j u0 F').hom =
      (pushGenIso j u0 F).hom ≫ ((geomPtAt u0).stalkF Λ).map φ := by
  have h1 := SpNat.resTrIso_natural Λ j u0 ((push j Λ).map φ)
  have h2 : ((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map φ) ≫ (resTrIso j u0 Λ ((push j Λ).obj F')).inv =
      (resTrIso j u0 Λ ((push j Λ).obj F)).inv ≫
        ((geomPtAt u0).stalkF Λ).map ((res j Λ).map ((push j Λ).map φ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  rw [pushGenIso_hom, pushGenIso_hom, reassoc_of% h2, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact (resAdj j Λ).counit_naturality φ

/-- On the stalk at `j u0`, `unitPush` is `resTrIso⁻¹` followed by `j^* Λ_X ≅ Λ_Y`. -/
theorem stalk_unitPush_comp :
    ((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush j) ≫ (pushGenIso j u0 (unitSh Λ Y)).hom =
      (resTrIso j u0 Λ (unitSh Λ X)).inv ≫ ((geomPtAt u0).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom := by
  have h1 := SpNat.resTrIso_natural Λ j u0 (ParExt.unitPush (Λ := Λ) j)
  have h2 : ((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush j) ≫
      (resTrIso j u0 Λ ((push j Λ).obj (unitSh Λ Y))).inv =
      (resTrIso j u0 Λ (unitSh Λ X)).inv ≫ ((geomPtAt u0).stalkF Λ).map ((res j Λ).map (ParExt.unitPush j)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h3 : (res j Λ).map (ParExt.unitPush (Λ := Λ) j) ≫ (resAdj j Λ).counit.app (unitSh Λ Y) =
      (resUnitIsoOf (Λ := Λ) j).hom := by
    have := ParExt.adj_tri (resAdj j Λ) (resUnitIsoOf (Λ := Λ) j)
    rw [Iso.inv_comp_eq, Category.comp_id] at this
    exact this
  rw [pushGenIso_hom, reassoc_of% h2, ← Functor.map_comp, h3]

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

theorem normMap_apply (f : C.G → V) : normMap Λ ρ f = ∑ τ, ρ τ (f τ) := rfl

theorem normMap_single [DecidableEq C.G] (v : V) : normMap Λ ρ (Pi.single 1 v) = v := by
  rw [normMap_apply, Finset.sum_eq_single (1 : C.G)]
  · rw [Pi.single_eq_same, map_one, Module.End.one_apply]
  · intro τ _ hτ
    rw [Pi.single_eq_of_ne hτ, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem normMap_comm (σ : C.G) : normMap Λ ρ ∘ₗ indRep (C := C) (V := V) Λ σ = ρ σ ∘ₗ normMap Λ ρ := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, normMap_apply, normMap_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [indRep_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Module.End.mul_apply]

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

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem cpt_th (T : (SX A).Etale) (σ τ : C.G) (s : (VX A Λ (C.G → V)).obj.obj (op T)) :
    cpt Λ T τ (((th C Λ (indRep (C := C) (V := V) Λ) σ).hom.app (op T)).hom s) = cpt Λ T (σ * τ) s := by
  have h : th C Λ (indRep (C := C) (V := V) Λ) σ ≫
      cMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) τ) =
      cMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) (σ * τ)) := by
    unfold th cMap
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    show g (σ⁻¹⁻¹ * τ) = g (σ * τ)
    rw [inv_inv]
  exact congrArg (fun φ => (φ.hom.app (op T)).hom s) h

/-- The comparison `F_{Ind V} ⟶ SV`: the component at `1`. -/
def indMap : FV C Λ (indRep (C := C) (V := V) Λ) ⟶ SV C Λ V :=
  eqι (SV C Λ (C.G → V)) (aS C Λ (C.G → V)) (bS C Λ (indRep (C := C) (V := V) Λ)) ≫
    sMap Λ (LinearMap.proj (R := Λ) (φ := fun _ : C.G => V) 1)

theorem indMap_app (U : (SX A).Etale) (s : (FV C Λ (indRep (C := C) (V := V) Λ)).obj.obj (op U)) :
    ((indMap (C := C) (V := V) Λ).hom.app (op U)).hom s = cpt Λ (pU (C := C) U) 1 s.1 := rfl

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

theorem fibAct_left (y : SX A) (l : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt y).pt) (σ : C.G) : (fibAct C y l hl σ).left = l ≫ act C σ := rfl

theorem fibAct_bijective (y : SX A) (l : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt y).pt) : Function.Bijective (fibAct C y l hl) := by
  obtain ⟨γ, rfl⟩ : ∃ γ, Spec.map γ = l := ⟨_, Spec.map_preimage l⟩
  constructor
  · intro σ τ h
    have h1 : Spec.map γ ≫ act C σ = Spec.map γ ≫ act C τ :=
      congrArg (fun t : (geomPtAt y).point.fiber.obj (prEt C) => t.left) h
    rw [act, act, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h1
    refine eq_of_comp_eq C γ.hom ?_
    have h2 := congrArg CommRingCat.Hom.hom h1
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using h2
  · intro t
    have ht : t.left ≫ pr C = (geomPtAt y).pt := Over.w t
    obtain ⟨β, hβ⟩ : ∃ β, Spec.map β = t.left := ⟨_, Spec.map_preimage t.left⟩
    have hA : γ.hom.comp (algebraMap A C.B) = β.hom.comp (algebraMap A C.B) := by
      have h0 : Spec.map γ ≫ pr C = Spec.map β ≫ pr C := by
        rw [hl, hβ]
        exact ht.symm
      have h1 : CommRingCat.ofHom (algebraMap A C.B) ≫ γ = CommRingCat.ofHom (algebraMap A C.B) ≫ β := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_comp]
        exact h0
      have h2 := congrArg CommRingCat.Hom.hom h1
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using h2
    obtain ⟨σ, hσ⟩ := exists_eq_comp C γ.hom β.hom hA
    refine ⟨σ, Over.OverMorphism.ext ?_⟩
    rw [fibAct_left, ← hβ, act, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, hσ]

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

variable {Y : Scheme.{0}} {Λ : Type} [CommRing Λ]

/-- **`H^n(Y, Λ^ι) = 0` from `H^n(Y, Λ) = 0`** (finite `ι`). -/
theorem H_pi_eq_zero (ι : Type) [Finite ι] (n : ℕ) (h0 : ∀ e : H Λ (unitSh Λ Y) n, e = 0)
    (e : H Λ (constSh Λ Y (ModuleCat.of Λ (ι → Λ))) n) : e = 0 := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let p : ι → (constSh Λ Y (ModuleCat.of Λ (ι → Λ)) ⟶ unitSh Λ Y) := fun i =>
    (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).map
      (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => Λ) i))
  let j : ι → (unitSh Λ Y ⟶ constSh Λ Y (ModuleCat.of Λ (ι → Λ))) := fun i =>
    (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).map
      (ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i))
  have htot : ∑ i, p i ≫ j i = 𝟙 (constSh Λ Y (ModuleCat.of Λ (ι → Λ))) := by
    simp only [p, j, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_sum,
      sum_proj_single, CategoryTheory.Functor.map_id]
  let φ : (constSh Λ Y (ModuleCat.of Λ (ι → Λ)) ⟶ constSh Λ Y (ModuleCat.of Λ (ι → Λ))) →+
      H Λ (constSh Λ Y (ModuleCat.of Λ (ι → Λ))) n :=
    { toFun := fun g => e.comp (Ext.mk₀ g) (add_zero n)
      map_zero' := by simp only [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun g g' => by simp only [Ext.mk₀_add, Ext.comp_add] }
  have hφ : ∀ i, φ (p i ≫ j i) = 0 := by
    intro i
    show e.comp (Ext.mk₀ (p i ≫ j i)) (add_zero n) = 0
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h0 (e.comp (Ext.mk₀ (p i)) (add_zero n)),
      Ext.zero_comp]
  calc e = φ (𝟙 _) := (Ext.comp_mk₀_id e).symm
    _ = φ (∑ i, p i ≫ j i) := by rw [htot]
    _ = ∑ i, φ (p i ≫ j i) := map_sum φ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => hφ i

end RamanujanPetersson.EtArtinVan.Lisse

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

/-- `E(X) → Ω`, `X ↦ x`. -/
noncomputable def ratE (E : IntermediateField Fp k) : RatFunc E →ₐ[E] AlgebraicClosure (RatFunc k) :=
  JacComplete.ratHom E (transcendental_xO E)

theorem ratE_poly (E : IntermediateField Fp k) (p : E[X]) :
    ratE E (algebraMap E[X] (RatFunc E) p) =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (RatFunc k) (p.map (algebraMap E k))) := by
  rw [algebraMap_poly_eq_aeval, aeval_map_algebraMap, ratE, JacComplete.ratHom_algebraMap]

end RamanujanPetersson.EtArtinVan.Desc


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

noncomputable scoped instance algRat (E : IntermediateField Fp k) :
    Algebra (RatFunc E) (AlgebraicClosure (RatFunc k)) :=
  (ratE E).toRingHom.toAlgebra

theorem algebraMap_rat (E : IntermediateField Fp k) :
    algebraMap (RatFunc E) (AlgebraicClosure (RatFunc k)) = (ratE E).toRingHom := rfl

scoped instance towerRat (E : IntermediateField Fp k) :
    IsScalarTower E (RatFunc E) (AlgebraicClosure (RatFunc k)) :=
  IsScalarTower.of_algebraMap_eq fun c => ((ratE E).commutes c).symm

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

/-- Every element of `k` (algebraic over a finite field) satisfies `c ^ N = c`. -/
theorem exists_pow_eq_self_k (Fp : Type) [Field Fp] [Fintype Fp] {k : Type} [Field k] [Algebra Fp k]
    [Algebra.IsAlgebraic Fp k] (c : k) : ∃ N, 2 ≤ N ∧ c ^ N = c :=
  exists_pow_eq_self (K := Fp) (Algebra.IsIntegral.isIntegral c)

section Main

section Fixed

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

/-- `(j_* g)_t̄` hits `x` once an `II A t`-fixed generic vector maps to `sp x`. -/
theorem exists_lift_of_inv {E L : EtSh Λ U} (hE : IsLisse Λ E) (hL : IsLisse Λ L) (g : E ⟶ L)
    (x : stalk Λ ((push j Λ).obj L) t) (w' : stalk Λ ((push j Λ).obj E) (GenBr.genPt A))
    (hw' : w' ∈ invII A t ((push j Λ).obj E))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map g)).hom w' =
      (spInv k A t ht _ x : stalk Λ ((push j Λ).obj L) (GenBr.genPt A))) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map g)).hom y = x := by
  refine ⟨(stalkEquiv k A t ht j E hE).symm ⟨w', hw'⟩, (spInv_bijective k A t ht j L hL).1 (Subtype.ext ?_)⟩
  rw [spInv_natural, ← h1]
  congr 1
  exact congrArg Subtype.val ((stalkEquiv k A t ht j E hE).apply_symm_apply ⟨w', hw'⟩)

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

theorem algebraMap_injective [Nontrivial B] : Function.Injective (algebraMap k[X] B) :=
  (injective_iff_map_eq_zero _).2 fun a ha => by
    by_contra h0
    exact nonZeroDivisors.ne_zero (algebraMap_mem_nonZeroDivisors k B h0) ha

/-- Minimal primes of `B` lie over `0`. -/
theorem comap_eq_bot_of_minimal {p : Ideal B} (hp : p ∈ minimalPrimes B) :
    p.comap (algebraMap k[X] B) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  by_contra h0
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) (Ideal.mem_comap.1 ha)
    (algebraMap_mem_nonZeroDivisors k B h0)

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

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- Fixed generic lifts of `1` for every lisse extension of `Λ` by `G'`, on every etale chart over `t`. -/
def FixAt (t : A1 k) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] (G' : EtSh Λ U) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k[X] B] [Algebra.Etale k[X] B] (v : Spec (CommRingCat.of B)),
    chMap k B v = t →
    ∀ (P : EtSh Λ (pullback (chMap k B) jI))
      (f : (res (pullback.snd (chMap k B) jI) Λ).obj G' ⟶ P)
      (g : P ⟶ unitSh Λ (pullback (chMap k B) jI)) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsLisse Λ P →
        FixLift B v (pullback.fst (chMap k B) jI) g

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

theorem galCongr_apply {y y' : X} (h : y = y') (σ : Gal y) (x : SeparableClosure (X.residueField y')) :
    galCongr h σ x = sepCongr h (σ ((sepCongr h).symm x)) := by
  subst h
  rfl

theorem specMap_sepCongr {y y' : X} (h : y = y') :
    Spec.map (CommRingCat.ofHom ((sepCongr h).symm : SeparableClosure (X.residueField y') →+*
      SeparableClosure (X.residueField y))) ≫ (geomPtAt y').pt = (geomPtAt y).pt := by
  subst h
  have e : CommRingCat.ofHom ((sepCongr (rfl : y = y)).symm : SeparableClosure (X.residueField y) →+*
      SeparableClosure (X.residueField y)) = 𝟙 _ := rfl
  rw [e, Spec.map_id]
  exact Category.id_comp _

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- `Ω_A ≃+* Ω_B` behind `phi`. -/
def EE : (GenPt.genS A).Ω ≃+* (GenPt.genS B).Ω :=
  (GenPt.sepE A).symm.trans ((sepCongr (gM_genPt hAB)).symm.trans
    ((GalTrE.sepE (gM A B) (GenBr.genPt B)).trans (GenPt.sepE B)))

theorem EE_apply (x : (GenPt.genS A).Ω) : EE A B hAB x =
    GenPt.sepE B (GalTrE.sepE (gM A B) (GenBr.genPt B) ((sepCongr (gM_genPt hAB)).symm ((GenPt.sepE A).symm x))) :=
  rfl

theorem EE_symm_apply (x : (GenPt.genS B).Ω) : (EE A B hAB).symm x =
    GenPt.sepE A (sepCongr (gM_genPt hAB) ((GalTrE.sepE (gM A B) (GenBr.genPt B)).symm ((GenPt.sepE B).symm x))) :=
  rfl

/-- The Galois map of the chart, `Gal(genPt B) →* Gal(genPt A)`. -/
def phi : Gal (GenBr.genPt B) →* Gal (GenBr.genPt A) :=
  (galCongr (gM_genPt hAB)).toMonoidHom.comp (GalTrE.galTrEHom (gM A B) (GenBr.genPt B))

/-- HEADLINE: `conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE`. -/
theorem conj_phi (σ : Gal (GenBr.genPt B)) (x : (GenPt.genS A).Ω) :
    GenPt.conj A (phi A B hAB σ) x = (EE A B hAB).symm (GenPt.conj B σ (EE A B hAB x)) := by
  have h1 : ∀ z, phi A B hAB σ z = sepCongr (gM_genPt hAB) ((GalTrE.sepE (gM A B) (GenBr.genPt B)).symm
      (σ (GalTrE.sepE (gM A B) (GenBr.genPt B) ((sepCongr (gM_genPt hAB)).symm z)))) := by
    intro z
    rw [phi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, galCongr_apply]
    rfl
  have e1 : ∀ z, (GenPt.sepE B).symm (GenPt.sepE B z) = z := fun z => (GenPt.sepE B).symm_apply_apply z
  rw [GenPt.conj_apply, GenPt.conj_apply]
  change GenPt.sepE A (phi A B hAB σ ((GenPt.sepE A).symm x)) = GenPt.sepE A (sepCongr (gM_genPt hAB)
    ((GalTrE.sepE (gM A B) (GenBr.genPt B)).symm ((GenPt.sepE B).symm (GenPt.sepE B (σ ((GenPt.sepE B).symm
      (GenPt.sepE B (GalTrE.sepE (gM A B) (GenBr.genPt B) ((sepCongr (gM_genPt hAB)).symm
        ((GenPt.sepE A).symm x))))))))))
  rw [e1, e1, h1]

theorem ofHom_EE : CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω) =
    CommRingCat.ofHom ((GenPt.sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) ≫
    CommRingCat.ofHom ((sepCongr (gM_genPt hAB)).symm : SeparableClosure ((Spec (CommRingCat.of A)).residueField
      (GenBr.genPt A)) →+* SeparableClosure ((Spec (CommRingCat.of A)).residueField (gM A B (GenBr.genPt B)))) ≫
    CommRingCat.ofHom (GalTrE.sepE (gM A B) (GenBr.genPt B) :
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (gM A B (GenBr.genPt B))) →+*
        SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) ≫
    CommRingCat.ofHom (GenPt.sepE B : SeparableClosure ((Spec (CommRingCat.of B)).residueField
        (GenBr.genPt B)) →+* SeparableClosure (κ0 B)) := by
  ext x
  rfl

end Gen

end RamanujanPetersson.EtH2W.IPl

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

theorem eT_coe (x : integralClosure A Ω) : ((eT x : integralClosure B Ω) : Ω) = x := rfl

theorem galE_coe (ρ : Ω ≃ₐ[A] Ω) (x : integralClosure A Ω) : ((galE ρ x : integralClosure A Ω) : Ω) = ρ x := rfl

end RamanujanPetersson.EtH2W.IFld

end

end

-- ===== S4.Def_RP_EtH2W_Thm =====
section

/-!
# S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts

`k` algebraically closed, `t` a point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `WildAt k t jI G'`: on every etale chart `(Spec B, v)` over `t` (`B` a domain) there is a pro-(unit in `Λ`) subgroup
  `Pw ≤ Gal(η̄_B)`, normalised by the inertia `II B v`, with no nonzero `Pw`-fixed vector in the generic stalk of
  `G'` pulled back to `Spec B ×_{A¹} U` and pushed to `Spec B` (absolute wild inertia, chart form);
* `fixAt_of_wildAt`: `WildAt → FixAt` (`exists_fixed_push` at the generic point of the chart);
* **`hc2_eq_zero_of_wildAt`** (H2W, chart form): `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with `WildAt` at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- Absolute wild inertia at `t`, chart form. -/
def WildAt (t : A1 k) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] (G' : EtSh Λ U) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k[X] B] [Algebra.Etale k[X] B] (v : Spec (CommRingCat.of B)),
    chMap k B v = t → ∃ Pw : Subgroup (Gal (GenBr.genPt B)),
      (∀ σ ∈ GenPt.II B v, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) ∧ ProUnit Λ Pw ∧
      ∀ m : stalk Λ ((push (pullback.fst (chMap k B) jI) Λ).obj
          ((res (pullback.snd (chMap k B) jI) Λ).obj G')) (GenBr.genPt B),
        (∀ π ∈ Pw, galRep Λ _ (GenBr.genPt B) π m = m) → m = 0

omit [IsAlgClosed k] in
/-- A chart over a point meets every nonempty open of `A¹`. -/
theorem nonempty_pb_chMap (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (v : Spec (CommRingCat.of B)) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] [Nonempty U] :
    Nonempty (pullback (chMap k B) jI : Scheme.{0}) := by
  obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
    (chMap k B).isOpenMap.isOpen_range jI.isOpenEmbedding.isOpen_range ⟨_, v, rfl⟩ (Set.range_nonempty _)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
  exact ⟨z⟩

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

/-- `Sep κ(genPt A) ≃+* Sep κ(genPt B)` conjugating `phi`. -/
def TT : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ≃+*
    SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)) :=
  (sepCongr (gM_genPt hAB)).symm.trans (GalTrE.sepE (gM A B) (GenBr.genPt B))

theorem phi_apply (σ : Gal (GenBr.genPt B)) (z : SeparableClosure ((Spec (CommRingCat.of A)).residueField
    (GenBr.genPt A))) : phi A B hAB σ z = (TT A B hAB).symm (σ (TT A B hAB z)) := by
  rw [phi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, galCongr_apply]
  rfl

end RamanujanPetersson.EtH2W.IPro

end

end

-- ===== S4.Def_RP_EtH2W_IStk =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly

For `A → B` injective with `gM A B` étale and an open immersion `jI : U ⟶ Spec A`, the generic stalk of
`(push fst)(res snd G')` on `Spec B` is linearly isomorphic to the generic stalk of `(push jI) G'` on `Spec A`,
equivariantly along `phi : Gal(genPt B) →* Gal(genPt A)` (`exists_stalkTr`): base change `pushResBC`, the stalk
of a restriction `GalTrE.resTrIsoE`, and the point transport `gM (genPt B) = genPt A`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2W.IStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- HEADLINE: the generic stalk of the chart restriction of `(push jI) G'`, equivariantly along `phi`. -/
theorem exists_stalkTr {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (jI : U ⟶ Spec (CommRingCat.of A))
    (G' : EtSh Λ U) :
    ∃ T : stalk Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
        (GenBr.genPt B) ≃ₗ[Λ] stalk Λ ((push jI Λ).obj G') (GenBr.genPt A),
      ∀ σ m, T (galRep Λ _ (GenBr.genPt B) σ m) = galRep Λ _ (GenBr.genPt A) (phi A B hAB σ) (T m) := by
  obtain ⟨e3, he3⟩ := exists_congr ((push jI Λ).obj G') (gM_genPt hAB)
  let φ := ((PushBC.pushResBC (gM A B) jI Λ).app G').inv
  let e1 : stalk Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
      (GenBr.genPt B) ≃ₗ[Λ] stalk Λ ((res (gM A B) Λ).obj ((push jI Λ).obj G')) (GenBr.genPt B) :=
    (((geomPtAt (GenBr.genPt B)).stalkF Λ).mapIso ((PushBC.pushResBC (gM A B) jI Λ).app G').symm).toLinearEquiv
  let e2 := (GalTrE.resTrIsoE (gM A B) (GenBr.genPt B) Λ ((push jI Λ).obj G')).toLinearEquiv
  refine ⟨e1.trans (e2.trans e3), fun σ m => ?_⟩
  have h1 : e1 (galRep Λ _ (GenBr.genPt B) σ m) = galRep Λ _ (GenBr.genPt B) σ (e1 m) :=
    LinearMap.congr_fun (galRep_natural Λ φ (GenBr.genPt B) σ) m
  have h2 : ∀ w, e2 (galRep Λ _ (GenBr.genPt B) σ w) =
      galRep Λ _ (gM A B (GenBr.genPt B)) (GalTrE.galTrE (gM A B) (GenBr.genPt B) σ) (e2 w) :=
    fun w => GalTrE.galRep_resTrE (gM A B) (GenBr.genPt B) Λ ((push jI Λ).obj G') σ w
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, h2, he3]
  rfl

end RamanujanPetersson.EtH2W.IStk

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

instance isGalois_KS : IsGalois (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω :=
  (inferInstance : IsGalois (EtCompact.GenFrac.κ0 A) (SeparableClosure (EtCompact.GenFrac.κ0 A)))

/-- **`Gal(genPt A) ≃* Gal(Ω_A / κ0)`**, `σ ↦ sepE ∘ σ ∘ sepE⁻¹`. -/
def conjK : Gal (GenBr.genPt A) ≃*
    ((EtCompact.GenPt.genS A).Ω ≃ₐ[EtCompact.GenFrac.κ0 A] (EtCompact.GenPt.genS A).Ω) where
  toFun σ := AlgEquiv.ofRingEquiv (f := EtCompact.GenPt.conjR A σ) (EtCompact.GenPt.conjR_fix A σ)
  invFun g := AlgEquiv.ofRingEquiv
    (f := (EtCompact.GenPt.sepE A).trans (g.toRingEquiv.trans (EtCompact.GenPt.sepE A).symm))
    (fun r => by
      show (EtCompact.GenPt.sepE A).symm (g (EtCompact.GenPt.sepE A (algebraMap _ _ r))) = algebraMap _ _ r
      exact (congrArg (fun z => (EtCompact.GenPt.sepE A).symm (g z)) (EtCompact.GenPt.sepE_algebraMap A r)).trans
        ((congrArg (EtCompact.GenPt.sepE A).symm (g.commutes _)).trans
          ((congrArg (EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE_algebraMap A r)).symm.trans
            ((EtCompact.GenPt.sepE A).symm_apply_apply _))))
  left_inv σ := AlgEquiv.ext fun x => by
    show (EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE A
      (σ ((EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE A x)))) = σ x
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv g := AlgEquiv.ext fun x => by
    show EtCompact.GenPt.sepE A ((EtCompact.GenPt.sepE A).symm
      (g (EtCompact.GenPt.sepE A ((EtCompact.GenPt.sepE A).symm x)))) = g x
    exact ((EtCompact.GenPt.sepE A).apply_symm_apply _).trans
      (congrArg (fun z => g z) ((EtCompact.GenPt.sepE A).apply_symm_apply x))
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun y => EtCompact.GenPt.sepE A (σ y))
      ((EtCompact.GenPt.sepE A).symm_apply_apply (ρ ((EtCompact.GenPt.sepE A).symm x))).symm

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]

/-- `CharP κ0 p` from `CharP k p`. -/
theorem charP_κ0 (p : ℕ) [CharP k p] : CharP (EtCompact.GenFrac.κ0 A) p :=
  charP_of_injective_ringHom (f := (algebraMap A (EtCompact.GenFrac.κ0 A)).comp (algebraMap k A))
    (RingHom.injective _) p

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

/-- A closed point of `A¹_k` is a nonzero prime. -/
theorem asIdeal_ne_bot_of_closed (t : Spec (CommRingCat.of k[X]))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X])))) : t.asIdeal ≠ ⊥ := by
  have hmax : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  intro h
  rw [h] at hmax
  exact Polynomial.not_isField (R := k) (Ring.isField_iff_maximal_bot.2 hmax)

/-- At a closed point of `A¹_k` every function is congruent to a constant (Nullstellensatz). -/
theorem res_const_of_closed (t : Spec (CommRingCat.of k[X]))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X])))) :
    ∀ a : k[X], ∃ c : k, a - algebraMap k k[X] c ∈ t.asIdeal := by
  have hmax : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  intro a
  let _ := Ideal.Quotient.field t.asIdeal
  have : Module.Finite k (k[X] ⧸ t.asIdeal) := finite_of_finite_type_of_isJacobsonRing k (k[X] ⧸ t.asIdeal)
  obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k[X] ⧸ t.asIdeal)).2
    (Ideal.Quotient.mk t.asIdeal a)
  refine ⟨c0, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_algebraMap, hc0, sub_self]

variable {k} in
theorem h0_of_over {t : Spec (CommRingCat.of k[X])} (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X]))))
    {Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)}
    (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal) :
    Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) ≠ ⊥ := by
  rw [hQt]
  exact asIdeal_ne_bot_of_closed k t ht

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

end Tw

section Prod

variable {G G1 G2 : Type} [Group G] [Group G1] [Group G2] (π1 : G →* G1) (π2 : G →* G2)

theorem prodR_surjective : Function.Surjective (prodR π1 π2) := MonoidHom.rangeRestrict_surjective _

theorem ker_prodR : (prodR π1 π2).ker = π1.ker ⊓ π2.ker := by
  rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_prod]

theorem prodR_eq_one_iff (σ : G) : prodR π1 π2 σ = 1 ↔ π1 σ = 1 ∧ π2 σ = 1 := by
  rw [← MonoidHom.mem_ker, ker_prodR, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker]

theorem isOpen_ker_prodR [TopologicalSpace G] [IsTopologicalGroup G] (h1 : IsOpen (π1.ker : Set G))
    (h2 : IsOpen (π2.ker : Set G)) : IsOpen ((prodR π1 π2).ker : Set G) := by
  rw [ker_prodR, Subgroup.coe_inf]
  exact h1.inter h2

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

section Cmp

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]
  (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

/-- The joint restriction `π₁ → Gal(M₁) × Gal(M₂)`, onto its range. -/
noncomputable abbrev cmpPi : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →*
    ((resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1).prod (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)).range :=
  prodR (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)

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

theorem resLE_val {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂) [Normal K L₁]
    (σ : L₂ ≃ₐ[K] L₂) (x : L₁) :
    ((resLE K h σ x : L₁) : AlgebraicClosure K) = ((σ (IntermediateField.inclusion h x) : L₂) : AlgebraicClosure K) := by
  letI : Algebra L₁ L₂ := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K L₁ L₂ := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ L₁ x)

theorem resLE_surjective {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂) [Normal K L₁]
    [Normal K L₂] : Function.Surjective (resLE K h) := by
  letI : Algebra L₁ L₂ := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K L₁ L₂ := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  exact AlgEquiv.restrictNormalHom_surjective L₂

end Res

section Pi1

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- Restriction `π₁(U) → Gal(L/K)` for `L ∈ unramSet`. -/
noncomputable def resHom {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) :
    Pi1 A K →* (L ≃ₐ[K] L) :=
  haveI := hL.2.1
  resLE K (le_maxUnram A K hL)

end Pi1

section Cover

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- The cover map `coverOf L₁ ← coverOf L₂` for `L₁ ≤ L₂` (inclusion of integral closures, restriction). -/
noncomputable def coverHomLE {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂)
    (h₁ : L₁ ∈ unramSet A K) (h₂ : L₂ ∈ unramSet A K) :
    GalCover.CoverHom (coverOf A K L₁ h₁) (coverOf A K L₂ h₂) :=
  haveI := h₁.2.1
  haveI := h₂.2.1
  { ringHom := incl A K h
    grpHom := resLE K h
    surj := resLE_surjective K h
    equivariant := fun (g : L₂ ≃ₐ[K] L₂) (b : integralClosure A L₁) => by
      show (incl A K h (resLE K h g • b) : integralClosure A L₂) = g • incl A K h b
      apply Subtype.ext
      apply Subtype.ext
      exact resLE_val K h g (b : L₁) }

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
/-- With `H²_c = 0`: `h¹_c = Sw_∞ - dim M`. -/
theorem h1c_eq_swan_sub (l : ℕ) [Fact l.Prime] [Fact (l ^ 1).Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {M : Type} [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Module.Finite (ZMod (l ^ 1)) M]
    (τ : Representation (ZMod (l ^ 1)) Gf M) (Q0 : HeightOneSpectrum (Rinf Fq Mf))
    [Subsingleton (H2c (τ.comp π) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)))] :
    (Module.finrank (ZMod (l ^ 1)) (H1c (τ.comp π) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
        (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) : ℚ) =
      swanQ Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf) (iotaG Fq hMU π hπM) τ Q0 -
        Module.finrank (ZMod (l ^ 1)) M := by
  have h := gos_A1 Fq hq he hM hMU π hπM hπ hπs hφ l hlq τ Q0
  have h0 : Module.finrank (ZMod (l ^ 1))
      (H2c (τ.comp π) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))) = 0 :=
    Module.finrank_zero_of_subsingleton
  exact h1c_alg h h0

end K4

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtH2W_WInf =====
section

/-!
# S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`

* `tInf k`, `jInf k`, `sInf k`: the point `∞` on the `∞`-chart `k[X]` (`X = 1/T`) and the overlap
  `U∞ = Spec k[X] ×_{P¹} A¹` with its two open immersions;
* **`WInf k G`** `:= WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)` (absolute wild inertia at `∞`);
* `WGen k G` (generic-stalk form, along `θ∞ = thetaP1 (chartA1 k) ∞`) and **`wInf_of_wGen`**;
* `WTame k F`: `Pw` acts trivially on the generic stalk of `F`;
* **`hc2_eq_zero_of_wInf`**: `H²_c(A¹, G) = 0` for `G` lisse with `WInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k]

variable {Λ : Type} [CommRing Λ]

/-- **W∞** (absolute wild inertia at `∞`): `WildBase` on the `∞`-chart for `G|U∞`. -/
abbrev WInf (G : EtSh Λ (A1 k)) : Prop :=
  WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_TwL =====
section

/-!
# S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`

For `L1 ≤ L2` finite Galois levels of `Ω / K` and a prime `Q` of `integralClosure A Ω` over a point with residue
field `k = k̄`:

* `res12 h12 : Gal(L2/K) →* Gal(L1/K)` (restriction), `res12_coe`, `res12_rst` (`res12 (rst L2 σ) = rst L1 σ`);
* `resI h12 Q : I(Q_L2) →* I(Q_L1)` on inertia groups;
* `tower12`: `AbsWild.locData L1`, `AbsWild.locData L2` form a `Swan.LocData.Tower` along `L1 ⊆ L2` and `resI`
  (`Tw.resTower`; onto by `AbsWild.exists_rst_inertia`);
* **`map_upper12`** (Herbrand): `resI (I(Q_L2)^v) = I(Q_L1)^v` for every `v : ℚ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

open AbsWild

section Lev

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

theorem res12_rst (σ : Ω ≃ₐ[K] Ω) : res12 h12 (rst L2 σ) = rst L1 σ :=
  AlgEquiv.ext fun x => Subtype.ext (by
    rw [res12_coe, rst_coe, rst_coe]
    rfl)

end Lev

end RamanujanPetersson.EtH2W.Tw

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

/-- `t∞` as a height-one prime of the `∞`-chart `k[X]`. -/
def PInf : HeightOneSpectrum k[X] :=
  ⟨(tInf k).asIdeal, (tInf k).isPrime, AbsWild.asIdeal_ne_bot_of_closed k (tInf k) (isClosed_tInf k)⟩

end Chart

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

omit [Fintype Fq] in
theorem phiInf_ιInf (c : Fq) :
    phiInf k (algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω (ιInf Fq k c)) =
      GenBr.genEmb k[X] (FractionRing k[X]) (cU Fq k[X] (FractionRing k[X]) c) := by
  show phiInf k (algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω (algebraMap k[X] (κ0 k[X]) (algebraMap Fq k[X] c))) = _
  rw [← IsScalarTower.algebraMap_apply k[X] (κ0 k[X]) (GenPt.genS k[X]).Ω, phiInf_alg,
    Polynomial.algebraMap_apply, iotaInf_C, ← Polynomial.algebraMap_apply, ← topHom_gen,
    ← topHom_ιA Fq k[X] (FractionRing k[X]) c]
  rfl

end AS

end RamanujanPetersson.EtH2W

end

end


