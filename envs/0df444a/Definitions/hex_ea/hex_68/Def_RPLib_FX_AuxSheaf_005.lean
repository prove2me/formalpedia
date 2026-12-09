-- Prove2me | Definitions.hex_ea.hex_68.Def_RPLib_FX_AuxSheaf_005
-- name    : RPLib_FX_AuxSheaf_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:37:27.636241+00:00
-- url     : https://prove2.me/theorems/ea6813de-08df-5f87-a31b-c6ef639eb302
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 005
-- statement:
--   File 005 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_Swan_Brk`: S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--   * `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
--   * `S4.Def_RP_EtArtinVan_GlobL`: S4-EtArtinVan, DED-GLS part 2: the global Kummer section, good wherever `π` is locally a `d`-th power
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8e.hex_9b.Def_RPLib_FX_AuxSheaf_001
import Definitions.hex_3c.hex_cd.Def_RPLib_FX_AuxSheaf_002
import Definitions.hex_69.hex_e1.Def_RPLib_FX_AuxSheaf_003
import Definitions.hex_4a.hex_98.Def_RPLib_FX_AuxSheaf_004

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 005

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_Swan_Brk`: S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
* `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
* `S4.Def_RP_EtArtinVan_GlobL`: S4-EtArtinVan, DED-GLS part 2: the global Kummer section, good wherever `π` is locally a `d`-th power
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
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

theorem transcendental_xK : Transcendental (constField Fq F) (RR.xF Fq F) :=
  (transcendental_xF Fq F).extendScalars (constField Fq F)

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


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

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- All breaks equal `x`. -/
def AllBrk (x : ℚ) : Prop := R.BrkLE ρ x ∧ fixd ρ (R.upper x) = ⊥

/-- If all breaks equal `x > 0` then `Sw = x dim V`. -/
theorem swan_of_allBrk [FiniteDimensional k V] {x : ℚ} (_hx : 0 < x) (h : R.AllBrk ρ x) :
    R.swan ρ = x * finrank k V := by
  set m := R.upperIdx x
  have hxm : x ≤ R.phi m := (R.upperIdx_le_iff x m).1 le_rfl
  have hbot : fixd ρ (R.lower m) = ⊥ := h.2
  rcases eq_or_lt_of_le hxm with heq | hlt
  · rw [R.swan_eq_phi ρ (le_max_left R.top m)]
    have hterm : ∀ u ∈ Finset.range (max R.top m), (R.phi (u + 1) - R.phi u) * (cod ρ (R.lower (u + 1)) : ℚ)
        = if u < m then (R.phi (u + 1) - R.phi u) * finrank k V else 0 := by
      intro u _
      split_ifs with hu
      · have hf : fixd ρ (R.lower (u + 1)) = ⊥ :=
          eq_bot_iff.2 (hbot ▸ fixd_anti ρ (R.lower_antitone (show u + 1 ≤ m by omega)))
        rw [cod, hf, finrank_bot, Nat.sub_zero]
      · have hlt' : x < R.phi (u + 1) := heq ▸ R.phi_strictMono (show m < u + 1 by omega)
        have hf : fixd ρ (R.lower (u + 1)) = ⊤ := by
          rw [← R.upper_phi]; exact h.1 _ hlt'
        rw [cod, hf, finrank_top, Nat.sub_self]
        simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfil : (Finset.range (max R.top m)).filter (fun u => u < m) = Finset.range m := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, ← Finset.sum_mul, Finset.sum_range_sub R.phi m, R.phi_zero, sub_zero, ← heq]
  · have htop : fixd ρ (R.lower m) = ⊤ := by
      rw [← R.upper_phi]; exact h.1 _ hlt
    have hd : finrank k V = 0 := by
      rw [← finrank_top k V, ← htop, hbot, finrank_bot]
    rw [hd]
    unfold swan
    simp [cod, hd]

end RamFn

end

end Swan
end RamanujanPetersson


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

theorem infChart_isScalarTower : IsScalarTower (Places.Oinf Fq) (infChart Fq L) (infChart Fq L') :=
  IsScalarTower.of_algHom (infChartMap Fq L L')

theorem infChart_faithfulSMul' : FaithfulSMul (infChart Fq L) (infChart Fq L') := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro a b h
  exact Subtype.ext ((algebraMap L L').injective (congrArg Subtype.val h))

theorem infChart_isScalarTower' : IsScalarTower (infChart Fq L) (infChart Fq L') L' :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end ChartMap

section Action

end Action

section Level

attribute [local instance] infChartAlg infChartAction infChart_isGaloisGroup infChart_faithfulSMul infChart_faithfulSMul' infChart_isScalarTower infChart_isScalarTower'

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

theorem ConstI.phi_of_le {m : ℕ} (hm : m ≤ N) : R.phi m = m := by
  have h : ∀ u ∈ Finset.range m, (Nat.card (R.lower (u + 1)) : ℚ) / Nat.card G = 1 := by
    intro u hu
    rw [hR.lower_of_le (by have := Finset.mem_range.1 hu; omega), hR.card_div]
  rw [R.phi_eq_sum, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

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

instance isDedekindDomain_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsDedekindDomain (integralClosure A L) :=
  integralClosure.isDedekindDomain (A := A) (K := K) (L := L)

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

theorem rst_coe (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (x : L) :
    ((rst L σ x : L) : Ω) = σ (x : Ω) :=
  AlgEquiv.restrictNormal_commutes σ L x

theorem rst_surjective [Normal K Ω] (L : FiniteGaloisIntermediateField K Ω) :
    Function.Surjective (rst L) :=
  AlgEquiv.restrictNormalHom_surjective Ω

/-- The inclusion `S_L1 → S_L2` for `L1 ≤ L2`. -/
def inclS {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) :
    integralClosure A L1 →ₐ[A] integralClosure A L2 :=
  ((IntermediateField.inclusion h).restrictScalars A).mapIntegralClosure

end Rst

end RamanujanPetersson.AbsWild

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

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

/-- Preimages under `rst L` are closed (`Gal(L/K)` is finite discrete, `rst L` is continuous). -/
theorem isClosed_rst_preimage (L : FiniteGaloisIntermediateField K Ω) (S : Set (L ≃ₐ[K] L)) :
    IsClosed ((rst L) ⁻¹' S) :=
  (isClosed_discrete S).preimage (InfiniteGalois.restrictNormalHom_continuous (L : IntermediateField K Ω))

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

theorem pushGenIso_hom (F : EtSh Λ Y) : (pushGenIso j u0 F).hom =
    (resTrIso j u0 Λ ((push j Λ).obj F)).inv ≫ ((geomPtAt u0).stalkF Λ).map ((resAdj j Λ).counit.app F) := rfl

end RamanujanPetersson.EtH2W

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

theorem tE_mul (σ τ : C.G) (U : (SX A).Etale) : tE C σ U ≫ tE C τ U = tE C (σ * τ) U :=
  MorphismProperty.Over.Hom.ext (tL_mul σ τ U)

theorem tE_one (U : (SX A).Etale) : tE C 1 U = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (tL_one U)

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem cpt_map {T T' : (SX A).Etale} (f : T' ⟶ T) (τ : C.G) (s : (VX A Λ (C.G → V)).obj.obj (op T)) :
    cpt Λ T' τ (((VX A Λ (C.G → V)).obj.map f.op).hom s) = ((VX A Λ V).obj.map f.op).hom (cpt Λ T τ s) :=
  app_map _ f s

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

/-- The lift `l ≫ σ_Y` of a geometric point, as a point of the fibre. -/
def fibAct (y : SX A) (l : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ SY C) (hl : l ≫ pr C = (geomPtAt y).pt)
    (σ : C.G) : (geomPtAt y).point.fiber.obj (prEt C) :=
  Over.homMk (l ≫ act C σ) (by
    change (l ≫ act C σ) ≫ pr C = (geomPtAt y).pt
    rw [Category.assoc, act_pr, hl])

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

/-- Every nonzero prime has a local uniformiser that is a unit times a `d`-th power at every other prime. -/
def KumUnif (A : Type*) [CommRing A] (d : ℕ) : Prop :=
  ∀ x : PrimeSpectrum A, x.asIdeal ≠ ⊥ → ∃ π : A, LocGen x.asIdeal π ∧ ∀ y : PrimeSpectrum A, y ≠ x →
    LocPow d y.asIdeal π

section LF

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra A B]
  [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]

/-- **Local factorisation** at a prime `w` over `x` with `LocGen x π`. -/
theorem exists_mul_eq_unit_mul_pow' (x : Ideal A) [x.IsPrime] (π : A) (hπx : LocGen x π) (w : Ideal B) [w.IsPrime]
    (hw : w.comap (algebraMap A B) = x) (hπ : algebraMap A B π ≠ 0) {a : B} (ha : a ≠ 0) :
    ∃ (n : ℕ) (v s : B), v ∉ w ∧ s ∉ w ∧ s * a = v * algebraMap A B π ^ n := by
  obtain ⟨hπmem, s₀, hs₀, hsx⟩ := hπx
  have : w.LiesOver x := ⟨hw.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver x w
  have : Algebra.IsUnramifiedAt A w := Algebra.FormallyUnramified.comp A B (Localization.AtPrime w)
  have hm0 := ((Algebra.isUnramifiedAt_iff_map_eq A x w).mp inferInstance).2
  have hsu : IsUnit (algebraMap A (Localization.AtPrime w) s₀) := by
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime w)]
    refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w) w _).2 fun h => hs₀ ?_
    rw [← hw]
    exact h
  have hxπ : Ideal.map (algebraMap A (Localization.AtPrime w)) x =
      Ideal.span {algebraMap A (Localization.AtPrime w) π} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a' ha'
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hsx a' ha')
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨algebraMap A (Localization.AtPrime w) c * ↑hsu.unit⁻¹, ?_⟩
      have h2 : algebraMap A (Localization.AtPrime w) c * algebraMap A (Localization.AtPrime w) π =
          algebraMap A (Localization.AtPrime w) s₀ * algebraMap A (Localization.AtPrime w) a' := by
        rw [← map_mul, ← map_mul, hc]
      calc algebraMap A (Localization.AtPrime w) c * ↑hsu.unit⁻¹ * algebraMap A (Localization.AtPrime w) π
          = (algebraMap A (Localization.AtPrime w) c * algebraMap A (Localization.AtPrime w) π) *
              ↑hsu.unit⁻¹ := by ring
        _ = algebraMap A (Localization.AtPrime w) a' := by
          rw [h2, mul_comm, ← mul_assoc]
          have h3 : (↑hsu.unit⁻¹ : Localization.AtPrime w) * algebraMap A (Localization.AtPrime w) s₀ = 1 := by
            exact hsu.val_inv_mul
          rw [h3, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hπmem
  have hm : Ideal.span {algebraMap A (Localization.AtPrime w) π} = IsLocalRing.maximalIdeal _ :=
    hxπ.symm.trans hm0
  have hinj : Function.Injective (algebraMap B (Localization.AtPrime w)) :=
    IsLocalization.injective (Localization.AtPrime w) (Ideal.primeCompl_le_nonZeroDivisors w)
  have hprinc : (IsLocalRing.maximalIdeal (Localization.AtPrime w)).IsPrincipal := ⟨⟨_, hm.symm⟩⟩
  have ha' : algebraMap B (Localization.AtPrime w) a ≠ 0 := fun h => ha (hinj (h.trans (map_zero _).symm))
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (R := Localization.AtPrime w) hprinc
    (Ideal.span {algebraMap B (Localization.AtPrime w) a}) (by simpa using ha')
  rw [← hm, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hn
  obtain ⟨c, hc⟩ := hn
  obtain ⟨⟨v, s⟩, hvs⟩ := IsLocalization.surj w.primeCompl (↑c⁻¹ : Localization.AtPrime w)
  refine ⟨n, v, s, ?_, s.2, ?_⟩
  · intro hv
    have hu : IsUnit (algebraMap B (Localization.AtPrime w) v) := by
      rw [← hvs]; exact c⁻¹.isUnit.mul (IsLocalization.map_units (Localization.AtPrime w) s)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w) w v).mp hu hv
  · apply hinj
    have ha2 : algebraMap B (Localization.AtPrime w) a = algebraMap A (Localization.AtPrime w) π ^ n * ↑c⁻¹ := by
      rw [← hc, mul_assoc, Units.mul_inv, mul_one]
    rw [map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ha2, ← hvs]
    ring

end LF

section LFq

end LFq

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_GlobL =====
section

/-!
# S4-EtArtinVan, DED-GLS part 2: the global Kummer section, good wherever `π` is locally a `d`-th power

**`exists_globQ'`**: `GlobQ.exists_globQ` with the stronger goodness statement: `a ≫ c` vanishes near every point
`y` at which `π` is a unit times a `d`-th power (`LocPow d y π`), not only on `D(π)`. Local triviality over
`A[1/(s w)]` with the unit `w / s ^ n` and its root `ϖ / t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.Kummer RamanujanPetersson.EtCompact.LT RamanujanPetersson.EtCompact.GlobQ

variable {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (ι : Ns ⟶ I) (p : I ⟶ Q)

/-- **The global Kummer section at `π`**, good wherever `π` is locally a unit times a `d`-th power. -/
theorem exists_globQ' (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    (π : A) (hπ : π ≠ 0) (r : stalk Λ Ns (x0 A)) :
    ∃ (ϖ : SeparableClosure (κ0 A)) (m : stalk Λ I (x0 A))
      (a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q),
      ϖ ^ d = algebraMap A (SeparableClosure (κ0 A)) π ∧
      (∀ σ : Gal (x0 A), galRep Λ I (x0 A) σ m - m =
        (((geomPtAt (x0 A)).stalkF Λ).map ι).hom ((dlog hζ (σ ϖ / ϖ)).val • r)) ∧
      (∀ (V : (Spec (CommRingCat.of A)).Etale) (b : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj V)),
        ((geomPtAt (x0 A)).point.toPresheafFiber _ b Q.obj).hom (Supp.sc a V) =
          (((geomPtAt (x0 A)).stalkF Λ).map p).hom m) ∧
      ∀ {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C), (push (gen A) Λ).map p ≫ c = 0 →
        ∀ y : Spec (CommRingCat.of A), LocPow d y.asIdeal π → y ∈ Supp.Good A (a ≫ c) := by
  have hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ ι).1 inferInstance (x0 A))
  have hinjΩ : Function.Injective (algebraMap A (SeparableClosure (κ0 A))) := by
    rw [IsScalarTower.algebraMap_eq A (κ0 A) (SeparableClosure (κ0 A))]
    exact (algebraMap (κ0 A) (SeparableClosure (κ0 A))).injective.comp (IsFractionRing.injective A (κ0 A))
  -- the root `ϖ`
  have : NeZero ((d : ℕ) : SeparableClosure (κ0 A)) := ⟨by
    rw [← map_natCast (algebraMap A (SeparableClosure (κ0 A)))]
    exact (hdA.map _).ne_zero⟩
  obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap A (SeparableClosure (κ0 A)) π) d
  have hπ0 : algebraMap A (SeparableClosure (κ0 A)) π ≠ 0 := fun h => hπ (hinjΩ (h.trans (map_zero _).symm))
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne d)] at hϖ
    exact hπ0 hϖ.symm
  have hϖG : ∀ σ : Gal (x0 A), σ (ϖ ^ d) = ϖ ^ d := by
    intro σ
    rw [hϖ, IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  -- the character and its twist lift
  let χ : Gal (x0 A) → stalk Λ Ns (x0 A) := fun σ => (dlog hζ (σ ϖ / ϖ)).val • r
  have hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ := by
    intro σ τ
    show (dlog hζ ((σ * τ) ϖ / ϖ)).val • r = (dlog hζ (σ ϖ / ϖ)).val • r + (dlog hζ (τ ϖ / ϖ)).val • r
    rw [dlog_mul hζ hζG hϖ0 hϖG]
    exact RamanujanPetersson.EtCompact.GlobQ.val_add_nsmul (hd r) _ _
  have hχc : ∃ H : Subgroup (Gal (x0 A)), IsOpen (H : Set (Gal (x0 A))) ∧ ∀ σ ∈ H, χ σ = 0 := by
    refine ⟨MulAction.stabilizer (Gal (x0 A)) ϖ, stabilizer_isOpen_of_isIntegral ϖ, fun σ hσ => ?_⟩
    have hσ' : σ ϖ = ϖ := hσ
    show (dlog hζ (σ ϖ / ϖ)).val • r = 0
    rw [hσ', div_self hϖ0]
    have h0 := dlog_epow hζ (0 : ZMod d)
    rw [epow, ZMod.val_zero, pow_zero] at h0
    rw [h0, ZMod.val_zero, zero_smul]
  obtain ⟨m, hm⟩ := Twist.exists_twist_lift (x0 A) hN ι χ hχ hχc
  -- the fixed germ and the global section
  have hpι : ∀ v, (((geomPtAt (x0 A)).stalkF Λ).map p).hom ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom v) = 0 := by
    intro v
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hιp, Functor.map_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  have hy : ∀ σ, galRep Λ Q (x0 A) σ ((((geomPtAt (x0 A)).stalkF Λ).map p).hom m) =
      (((geomPtAt (x0 A)).stalkF Λ).map p).hom m := by
    intro σ
    have h1 := LinearMap.congr_fun (galRep_natural Λ p (x0 A) σ) m
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, ← sub_eq_zero, ← map_sub, hm σ, hpι]
  refine ⟨ϖ, m, aMap A _ hy, hϖ, hm, fun V b => germ_aMap A _ hy V b, ?_⟩
  intro C c hc y hy'
  obtain ⟨s, w, t, n, hs, hw, hrel⟩ := hy'
  -- local triviality over `A[1/(s w)]`
  let B := Localization.Away (s * w)
  have hsw : IsUnit (algebraMap A B (s * w)) := IsLocalization.Away.algebraMap_isUnit (s * w)
  have hsB : IsUnit (algebraMap A B s) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hsw)
  have hwB : IsUnit (algebraMap A B w) := isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hsw)
  let u : Fin 1 → Bˣ := fun _ => hwB.unit * (hsB.unit ^ n)⁻¹
  have hs0 : s ≠ 0 := fun h => hs (h ▸ y.asIdeal.zero_mem)
  have hS : algebraMap A (SeparableClosure (κ0 A)) s ≠ 0 := fun h => hs0 (hinjΩ (h.trans (map_zero _).symm))
  have hrelΩ : algebraMap A (SeparableClosure (κ0 A)) π * algebraMap A (SeparableClosure (κ0 A)) s ^ n =
      algebraMap A (SeparableClosure (κ0 A)) w * algebraMap A (SeparableClosure (κ0 A)) t ^ d := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, hrel]
  have hT : algebraMap A (SeparableClosure (κ0 A)) t ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne d), mul_zero] at hrelΩ
    exact mul_ne_zero hπ0 (pow_ne_zero _ hS) hrelΩ
  have hσT : ∀ σ : Gal (x0 A), σ (algebraMap A (SeparableClosure (κ0 A)) t) =
      algebraMap A (SeparableClosure (κ0 A)) t := fun σ => by
    rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  have hq : ∀ σ : Gal (x0 A), σ (ϖ / algebraMap A (SeparableClosure (κ0 A)) t) /
      (ϖ / algebraMap A (SeparableClosure (κ0 A)) t) = σ ϖ / ϖ := fun σ => by
    rw [map_div₀, hσT σ, div_div_div_cancel_right₀ hT]
  have hkc : KC A ι p hζ B (Supp.sc (alpha A _ hy) ((etPull (gen A)).obj (specEt A B))) u (fun _ => r) := by
    intro a'
    refine ⟨m, ?_, fun _ => ϖ / algebraMap A (SeparableClosure (κ0 A)) t, fun _ => ?_, fun σ _ => ?_⟩
    · exact ((Supp.stalk_sc (alpha A _ hy) (x0 A) _ a').symm.trans (alpha_stalk A _ hy)).symm
    · show (ϖ / algebraMap A (SeparableClosure (κ0 A)) t) ^ d =
        phiB A a' ((hwB.unit * (hsB.unit ^ n)⁻¹ : Bˣ) : B)
      rw [Units.val_mul, map_mul, map_units_inv, Units.val_pow_eq_pow_val, map_pow, IsUnit.unit_spec,
        IsUnit.unit_spec, AlgHom.commutes, AlgHom.commutes, div_pow, hϖ, div_eq_iff (pow_ne_zero _ hT),
        mul_comm (algebraMap A (SeparableClosure (κ0 A)) w), mul_assoc, ← hrelΩ]
      field_simp
    · rw [Fin.sum_univ_one, hq σ]
      exact Obs.obs_eq_of hι (hm σ).symm
  obtain ⟨V', F, hF, f, hf⟩ := LT.exists_lift hex hdA hζ hζG 1 B _ u (fun _ => r) hkc
  have hr := PrimeSpectrum.localization_away_comap_range B (s * w)
  obtain ⟨c₀, hc₀⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
    rw [hr]
    exact fun h => (y.isPrime.mem_or_mem h).elim hs hw
  obtain ⟨v', hv'⟩ := hF c₀
  refine ⟨V', v', (congrArg (fun φ => φ v') (MorphismProperty.Over.w F)).symm.trans
    ((congrArg (fun z => (specEt A B).hom z) hv').trans hc₀), ?_⟩
  have h1 : Supp.sc (aMap A _ hy) V' = (((push (gen A) Λ).map p).hom.app (op V')).hom f := by
    rw [← Supp.sc_map (aMap A _ hy) F, sc_aMap]
    exact hf.symm
  have h2 := congrArg (fun ψ => (ψ.hom.app (op V')).hom f) hc
  rw [Supp.sc_comp, h1]
  refine h2.trans ?_
  simp
  rfl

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

theorem transcendental_xO (E : IntermediateField Fp k) : Transcendental E (xO k) := by
  have h1 : Transcendental k (xO k) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective).2
      RatFunc.transcendental_X
  intro h
  exact h1 (h.tower_top (L := k))

theorem algebraMap_poly_eq_aeval (q : k[X]) :
    algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (RatFunc k) q) = aeval (xO k) q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (RatFunc.X : RatFunc k) q
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at h
  exact h.symm

end RamanujanPetersson.EtArtinVan.Desc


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

instance etale_chMap (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B] : Etale (chMap k B) :=
  (LT.specEt k[X] B).prop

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

variable {A B} in
theorem gM_genPt (hAB : Function.Injective (algebraMap A B)) : gM A B (GenBr.genPt B) = GenBr.genPt A :=
  PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ hAB)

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

/-- An inertia automorphism `τ ⊗ 1` preserves the kernel of `α ⊗ β`. -/
theorem mu_tauT_eq_zero (P0 : StandardEtalePresentation A R') (α : T →ₐ[A] O) (hα : Function.Injective α)
    (β : R' →ₐ[A] O) (τ : T ≃ₐ[A] T) (hτ : ∀ x, α (τ x - x) ∈ IsLocalRing.maximalIdeal O)
    (s : T ⊗[A] R') (hs : mu α β s = 0) : mu α β (InertiaFix.tauT τ s) = 0 := by
  let μ := mu α β
  let 𝔮 : Ideal (T ⊗[A] R') := (IsLocalRing.maximalIdeal O).comap μ
  let 𝔭 : Ideal (T ⊗[A] R') := RingHom.ker μ
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  let Q : Ideal T := (IsLocalRing.maximalIdeal O).comap α
  have hQ : ∀ b ∈ Q, b ⊗ₜ[A] (1 : R') ∈ 𝔮 := by
    intro b hb
    show μ (b ⊗ₜ[A] (1 : R')) ∈ IsLocalRing.maximalIdeal O
    have e : μ (b ⊗ₜ[A] (1 : R')) = α b := by simp [μ, mu]
    rw [e]
    exact hb
  have hτQ : ∀ b, τ b - b ∈ Q := fun b => hτ b
  have h𝔮 : 𝔮.comap (InertiaFix.tauT τ) = 𝔮 := InertiaFix.comap_tauT_eq τ Q hτQ 𝔮 hQ
  have h𝔭𝔮 : 𝔭 ≤ 𝔮 := by
    intro s hs
    show μ s ∈ IsLocalRing.maximalIdeal O
    rw [RingHom.mem_ker.mp hs]
    exact Ideal.zero_mem _
  have h0 : 𝔭.comap (algebraMap T (T ⊗[A] R')) = ⊥ := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot, 𝔭, RingHom.mem_ker]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    constructor
    · intro h
      apply hα
      simpa [μ, mu] using h
    · rintro rfl
      simp
  have h0' : (𝔭.comap (InertiaFix.tauT τ)).comap (algebraMap T (T ⊗[A] R')) = ⊥ := by
    ext x
    simp only [Ideal.mem_comap]
    rw [InertiaFix.tauT_algebraMap, ← Ideal.mem_comap, h0, Ideal.mem_bot,
      Ideal.mem_bot, map_eq_zero_iff τ τ.injective]
  have h1 : 𝔭.comap (InertiaFix.tauT τ) ≤ 𝔮 := by
    calc 𝔭.comap (InertiaFix.tauT τ) ≤ 𝔮.comap (InertiaFix.tauT τ) := Ideal.comap_mono h𝔭𝔮
      _ = 𝔮 := h𝔮
  have heq : 𝔭.comap (InertiaFix.tauT τ) = 𝔭 :=
    Unibranch.unibranch (P0.baseChange (T := T)) h1 h𝔭𝔮 h0' h0
  have : s ∈ 𝔭.comap (InertiaFix.tauT τ) := by
    rw [heq]
    exact RingHom.mem_ker.mpr hs
  exact RingHom.mem_ker.mp (Ideal.mem_comap.mp this)

end RamanujanPetersson.EtH2W.IFix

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

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

omit [IsDomain A] in
theorem towerAB : IsScalarTower A B (GenPt.genS B).Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] towerAB

end RamanujanPetersson.EtH2W.IStab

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

/-- Stalks along an equality of points, equivariantly along `galCongr`. -/
theorem exists_congr {X : Scheme.{0}} {Λ : Type} [CommRing Λ] (F : EtSh Λ X) {y y' : X} (h : y = y') :
    ∃ e : stalk Λ F y ≃ₗ[Λ] stalk Λ F y', ∀ σ m, e (galRep Λ F y σ m) = galRep Λ F y' (galCongr h σ) (e m) := by
  subst h
  exact ⟨LinearEquiv.refl Λ _, fun _ _ => rfl⟩

end RamanujanPetersson.EtH2W.IStk

end

end

-- ===== S4.Def_RP_EtH2W_IThm =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart

`WildBase t jI G'`: for every prime `Q` of `integralClosure A Ω_A` over `t` there is a subgroup `Pw` of
`Gal(genPt A)` inside the stabilizer of `Q`, normalised by that stabilizer, with `ProUnit Λ Pw`, and with no
nonzero `Pw`-fixed vector in the generic stalk of `(push jI) G'`. This is the absolute wild inertia at `t`
(the stabilizer of `Q` is the inertia group at `t`, the residue field being algebraically closed).

* `chart_wild`: on an étale chart `(B, v)` over `t` with trivial residue extension, `Pw.comap phi` works:
  normalised by `II B v` (`IStab.phi_mem_stab`), pro-unit (`IPro.proUnit_comap_phi`, as `Pw ⊆ range phi` by
  `IStab.exists_phi_of_stab`), no fixed vectors (`IStk.exists_stalkTr`).
* **`wildAt_of_wildBase`** (`A = k[X]`, `t` closed), and **`hc2_eq_zero_of_wildBase`**: H2W under `WildBase`
  at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtH2W.IPl

section Base

variable {Λ : Type} [CommRing Λ]

/-- **Absolute wild inertia at the base point `t`** (for every prime `Q` of `integralClosure A Ω_A` over `t`). -/
def WildBase {A : Type} [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A)) {U : Scheme.{0}}
    (jI : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion jI] (G' : EtSh Λ U) : Prop :=
  ∀ Q : Ideal (integralClosure A (GenPt.genS A).Ω), Q.IsPrime →
    Q.comap (algebraMap A (integralClosure A (GenPt.genS A).Ω)) = t.asIdeal →
    ∃ Pw : Subgroup (Gal (GenBr.genPt A)),
      (∀ π ∈ Pw, ∀ y, galB (GenPt.conj A π) y ∈ Q ↔ y ∈ Q) ∧
      (∀ σ : Gal (GenBr.genPt A), (∀ y, galB (GenPt.conj A σ) y ∈ Q ↔ y ∈ Q) → ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) ∧
      ProUnit Λ Pw ∧
      ∀ m : stalk Λ ((push jI Λ).obj G') (GenBr.genPt A),
        (∀ π ∈ Pw, galRep Λ _ (GenBr.genPt A) π m = m) → m = 0

end Base

end RamanujanPetersson.EtH2W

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

instance towerKS : IsScalarTower A (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω :=
  EtCompact.GenFrac.towerΩ A

end Cnj

section Pw

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

end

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

variable {G L G' L' : Type} [Group G] [Field L] [MulSemiringAction G L]
  [Group G'] [Field L'] [MulSemiringAction G' L']
  {D : Swan.LocData G L} {D' : Swan.LocData G' L'} {ι : L →+* L'} {r : G' →* G} [Fintype r.ker]
  [Fintype G] [Fintype G'] [DecidableEq G]

/-- A character has all breaks `x` at the top of a tower iff it does at the bottom (Herbrand). -/
theorem tower_chiAllBrk {k : Type} [Field k] (hT : Swan.LocData.Tower D D' ι r) (χ : G →* kˣ) (x : ℚ) :
    D'.ramFn.ChiAllBrk (χ.comp r) x ↔ D.ramFn.ChiAllBrk χ x := by
  constructor
  · rintro ⟨h1, σ, hσ, hne⟩
    refine ⟨fun v hv σ0 hσ0 => ?_, r σ, ?_, hne⟩
    · rw [← hT.map_upper v] at hσ0
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ0
      exact h1 v hv τ hτ
    · rw [← hT.map_upper x]
      exact Subgroup.mem_map_of_mem r hσ
  · rintro ⟨h1, σ0, hσ0, hne⟩
    refine ⟨fun v hv τ hτ => h1 v hv (r τ) ?_, ?_⟩
    · rw [← hT.map_upper v]
      exact Subgroup.mem_map_of_mem r hτ
    · rw [← hT.map_upper x] at hσ0
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ0
      exact ⟨τ, hτ, hne⟩

end Tower

section Iota

end Iota

end RamanujanPetersson.AuxSheaf

end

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

/-- Primes of `integralClosure k[X] Ω` (`∞`-chart) over `t∞`. -/
abbrev OverInf (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) : Prop :=
  Q.comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) = (tInf k).asIdeal

end RamanujanPetersson.EtH2W

end

end


