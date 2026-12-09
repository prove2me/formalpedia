-- Prove2me | Definitions.hex_72.hex_68.Def_RPLib_FX_AuxSheaf_015
-- name    : RPLib_FX_AuxSheaf_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:00:34.540226+00:00
-- url     : https://prove2.me/theorems/7268bdde-b7bf-580e-ab6c-31b182bbb98d
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 015
-- statement:
--   File 015 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
--   * `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
--   * `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
--   * `S4.Def_RP_AuxSheaf_SwU`: S4-AuxSheaf L2d (part 2): breaks at `∞` on the composite cover `M₁ ⊔ M₂`
--   * `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
--   * `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
--   * `S4.Def_RP_EtH2W_BrkC`: S4-EtH2-W, phase 3 (BrkC): Herbrand lifts into the absolute wild inertia `Pw0`
--   * `S4.Def_RP_EtH2W_Brk1`: S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8f.hex_05.Def_RPLib_FX_AuxSheaf_013
import Definitions.hex_d3.hex_08.Def_RPLib_FX_AuxSheaf_014

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 015

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
* `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
* `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
* `S4.Def_RP_AuxSheaf_SwU`: S4-AuxSheaf L2d (part 2): breaks at `∞` on the composite cover `M₁ ⊔ M₂`
* `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
* `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
* `S4.Def_RP_EtH2W_BrkC`: S4-EtH2-W, phase 3 (BrkC): Herbrand lifts into the absolute wild inertia `Pw0`
* `S4.Def_RP_EtH2W_Brk1`: S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_H2Ded =====
section

/-!
# S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`

`A` a noetherian integrally closed domain, `g = gen A`.

* **`lift_all'`**, **`hs_gen'`**: `Hs.lift_all` / `Hs.hs_gen` with `KumUnif A d` in place of a PID (noetherian
  induction on the bad set; the step at `x` (`exists_step'`) creates no new bad point);
* **`H_two_eq_zero_of_kumUnif`**: `H²(Spec κ(η), -) = 0`, `d` a unit with a primitive `d`-th root of unity in `A`,
  `d • Λ = 0`, `KumUnif A d`: `H²(Spec A, Λ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.Kummer RamanujanPetersson.EtCompact.LT

section Lift

end Lift

/-- **`H²(Spec A, Λ) = 0`** under `KumUnif A d` when the generic point has `H² = 0` (DED-GLS core). -/
theorem H_two_eq_zero_of_kumUnif (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] {Λ : Type} [CommRing Λ]
    (hη : ∀ (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (e : H Λ M 2), e = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) (hK : KumUnif A d) {ζ₀ : A} (hζ₀ : IsPrimitiveRoot ζ₀ d) (hΛ : (d : Λ) = 0)
    (e : H Λ (unitSh Λ (Spec (CommRingCat.of A))) 2) : e = 0 := by
  have hζ : IsPrimitiveRoot (algebraMap A (SeparableClosure (κ0 A)) ζ₀) d :=
    hζ₀.map_of_injective Chart.alg_injective
  have hζG : ∀ σ : Gal (x0 A), σ (algebraMap A (SeparableClosure (κ0 A)) ζ₀) = algebraMap A _ ζ₀ := by
    intro σ
    rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  have hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ (unitSh Λ _) (x0 A)), galRep Λ (unitSh Λ _) (x0 A) σ v = v := by
    intro σ v
    rw [galRep_unitSh]
    rfl
  have hd : ∀ v : stalk Λ (unitSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (x0 A),
      d • v = 0 := by
    intro v
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  have h0 := H_push_two_eq_zero' hη (unitSh Λ _) (hs_gen' (unitSh Λ _) hN hdA hK hζ hζG hd)
    (e.comp (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).hom) (add_zero 2))
  have he : e = (e.comp (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).hom) (add_zero 2)).comp
      (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).inv) (add_zero 2) := by
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Abelian.Ext.comp_mk₀_id]
  rw [he, h0, Abelian.Ext.zero_comp]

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

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **DED-GLS**: `H²(Spec B, Λ) = 0` for a Dedekind `B` over `k = k̄` with fraction field algebraic over `k(T)` and
`ℓ`-divisible class group, `ℓ ≠ char k`, `ℓ^m = 0` in `Λ`. -/
theorem H_two_eq_zero_of_alg (B : Type) [CommRing B] [IsDedekindDomain B] [Algebra k B]
    (L : Type) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (hdiv : ∀ c : ClassGroup B, ∃ c', c' ^ l = c)
    (e : H Λ (unitSh Λ (Spec (CommRingCat.of B))) 2) : e = 0 := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hlm : ((l ^ m : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hlm
  have hdA : IsUnit ((l ^ m : ℕ) : B) := by
    rw [← map_natCast (algebraMap k B)]
    exact (isUnit_iff_ne_zero.2 hlm).map _
  exact H_two_eq_zero_of_kumUnif B (fun M e => H_genPt_eq_zero_of_alg k B L l hl m hΛ 0 M e) hdA
    (kumUnif_of_classGroup (pow_root hdiv m)) (hζ.map_of_injective (algebraMap k B).injective) hΛ e

end RamanujanPetersson.EtArtinVan.Ded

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

/-- `exists_fixed_push` at a named point `x = j u0`. -/
theorem exists_fixed_push' {Y X : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y) (x : X) (hx : j u0 = x)
    {G P : EtSh Λ Y} {f : G ⟶ P} {g : P ⟶ unitSh Λ Y} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hP : IsLisse Λ P)
    (I Pw : Subgroup (Gal x)) (hPn : ∀ σ ∈ I, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) (hPu : ProUnit Λ Pw)
    (hM : ∀ m : stalk Λ ((push j Λ).obj G) x, (∀ π ∈ Pw, galRep Λ ((push j Λ).obj G) x π m = m) → m = 0) :
    ∃ w' : stalk Λ ((push j Λ).obj P) x, (∀ σ ∈ I, galRep Λ ((push j Λ).obj P) x σ w' = w') ∧
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map g)).hom w' =
        (((geomPtAt x).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ x) := by
  subst hx
  exact exists_fixed_push j u0 hS hP I Pw hPn hPu hM

omit [IsAlgClosed k] in
/-- **`WildAt → FixAt`.** -/
theorem fixAt_of_wildAt (t : A1 k) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] [Nonempty U]
    (G' : EtSh Λ U) (hW : WildAt k t jI G') : FixAt k t jI G' := by
  intro B _ _ _ _ v hv P f g w hS hP
  obtain ⟨Pw, hPn, hPu, hM⟩ := hW B v hv
  have := nonempty_pb_chMap k B v jI
  obtain ⟨u0, hu0⟩ : GenBr.genPt B ∈ Set.range (pullback.fst (chMap k B) jI) :=
    GenTr.genPt_mem B _ (pullback.fst (chMap k B) jI).isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  obtain ⟨w', hfix, heq⟩ := exists_fixed_push' (pullback.fst (chMap k B) jI) u0 _ hu0 hS hP
    (GenPt.II B v) Pw hPn hPu hM
  exact ⟨w', hfix, heq⟩

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AuxSheaf_SwU =====
section

/-!
# S4-AuxSheaf L2d (part 2): breaks at `∞` on the composite cover `M₁ ⊔ M₂`

`fixd_upper_sup_left`: if `I^x` acts trivially on `ρ` at every place of `M₁` over `∞`, then it does on `ρ ∘ res₁` at
every place of `M₁ ⊔ M₂` (Herbrand along `coverHomLE`). `chiAllBrk_sup_right`: a nontrivial character of an
Artin-Schreier group `Gal(M₂)` of conductor `N` has all breaks `N` at every place of `M₁ ⊔ M₂` over `∞`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine

section Sw

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

/-- A nontrivial character of an Artin-Schreier group has all breaks `N` at every place of `M₁ ⊔ M₂` over `∞`. -/
theorem chiAllBrk_sup_right (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    {y : M2} {f : RatFunc Fq} {N : ℕ} (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    {k : Type} [Field k] (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* kˣ) (hχ : ∃ σ, χ σ ≠ 1)
    (Q0 : HeightOneSpectrum (infChart Fq ↥(M1 ⊔ M2))) :
    ((covM Fq hM).infRamFn Fq ↥(M1 ⊔ M2) Q0).ChiAllBrk
      ((χ.comp (resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2))).comp
        ((covM Fq hM).infInertia Fq ↥(M1 ⊔ M2) Q0.asIdeal).subtype) N := by
  classical
  letI : Algebra M2 ↥(M1 ⊔ M2) := (IntermediateField.inclusion le_sup_right).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) M2 ↥(M1 ⊔ M2) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion le_sup_right)
  have hf : ∀ b : (covM Fq hM2).B, algebraMap M2 ↥(M1 ⊔ M2) (algebraMap (covM Fq hM2).B M2 b) =
      algebraMap (covM Fq hM).B ↥(M1 ⊔ M2)
        ((coverHomLE (Rfin Fq (RatFunc Fq)) (RatFunc Fq) le_sup_right hM2 hM).ringHom b) := fun _ => rfl
  haveI : Fintype (infInertiaRes (coverHomLE (Rfin Fq (RatFunc Fq)) (RatFunc Fq) le_sup_right hM2 hM)
    Fq hf Q0).ker := Fintype.ofFinite _
  exact (tower_chiAllBrk
    (infTower (coverHomLE (Rfin Fq (RatFunc Fq)) (RatFunc Fq) le_sup_right hM2 hM) Fq hf Q0) _ _).2
    (hAS.chiAllBrk χ hχ (underInf Fq M2 ↥(M1 ⊔ M2) Q0))

end Sw

end RamanujanPetersson.AuxSheaf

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

variable (Q : Ideal (integralClosure A Ω))

variable [IsGalois K Ω] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk in
/-- **Herbrand's theorem between two finite levels**: `resI (I(Q_L2)^v) = I(Q_L1)^v`. -/
theorem map_upper12 [Fintype ((QL Q L1).inertia (L1 ≃ₐ[K] L1))]
    [Fintype ((QL Q L2).inertia (L2 ≃ₐ[K] L2))] [DecidableEq ((QL Q L1).inertia (L1 ≃ₐ[K] L1))]
    [Fintype (resI h12 Q).ker] (v : ℚ) :
    ((locData k h0 hk L2).ramFn.upper v).map (resI h12 Q) = (locData k h0 hk L1).ramFn.upper v :=
  (tower12 h12 Q k h0 hk).map_upper v

end Lev

end RamanujanPetersson.EtH2W.Tw

end

end

-- ===== S4.Def_RP_EtH2W_ASU =====
section

/-!
# S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)

For `L ⊆ Ω` generated over `K` by a root `y` of `y^q - y = g` with `v_P(g) = -N`, `1 ≤ N`, `(N, q) = 1`
(K-model copy of `Swan.infRamFn_constI_as`):

* `as_card_inertia_val`: `|I(Q_L)| = |Gal(L/K)| = q` and `v_{Q_L}(y) = -N`;
* `adicAdd_const`: nonzero constants `ιq c` have valuation `0`;
* **`as_constI`**: every `σ ≠ 1` in `I(Q_L)` has `i(σ) = N + 1` (`Swan.ramFn_i_of_as` with the uniformizer
  `t^m y^b`, `q m = 1 + N b`);
* `as_upper_top`, `as_upper_bot`: `I(Q_L)^v = ⊤` for `v ≤ N` and `= ⊥` for `v > N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section ASU

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include hk ιq in
/-- `I(Q_L)^v = ⊤` for `v ≤ N` at an Artin-Schreier level. -/
theorem as_upper_top (L : FiniteGaloisIntermediateField K Ω) {y : L} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K L g)
    (hg : Swan.adicAdd ((AbsWild.QLh h0 L).under A) g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (hgen : ∀ σ : L ≃ₐ[K] L, σ y = y → σ = 1)
    [Fintype ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L))] {v : ℚ} (hv : v ≤ N) :
    (AbsWild.locData k h0 hk L).ramFn.upper v = ⊤ :=
  (as_constI k h0 hk Fq ιq L hy hg hN hcop hgen).upper_of_le hv

end ASU

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_BrkC =====
section

/-!
# S4-EtH2-W, phase 3 (BrkC): Herbrand lifts into the absolute wild inertia `Pw0`

Setting of `AbsWild` (`Ω / K` Galois, `char K = p`).

* `exists_pw0_upper`: for `v > 0`, every `τ1 ∈ I(Q_L1)^v` is `rst L1 π` for some `π ∈ Pw0` whose image at any other
  level `L0` lies in `I(Q_L0)^v` (Herbrand `map_upper12` at `L0 ⊔ L1`, then `exists_pw0_rst`);
* `exists_pw0_shift_upper` (core of f3): for an Artin-Schreier root `y` (`v(g) = -N`, `(N, q) = 1`) and `c ∈ F_q`,
  some `π ∈ Pw0` has `π y = y + c` and `rst L0 π ∈ I(Q_L0)^N`;
* `exists_pw0_upper_fix` (core of f4): for `v > N`, every `τ0 ∈ I(Q_L0)^v` is `rst L0 π` with `π ∈ Pw0`, `π y = y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

open AbsWild

section Core

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
/-- **Herbrand lift into `Pw0`**: `τ1 ∈ I(Q_L1)^v` (`v > 0`) is `rst L1 π` for some `π ∈ Pw0` with
`rst L0 π ∈ I(Q_L0)^v`. -/
theorem exists_pw0_upper (L0 L1 : FiniteGaloisIntermediateField K Ω)
    [Fintype ((QL Q L0).inertia (L0 ≃ₐ[K] L0))] [Fintype ((QL Q L1).inertia (L1 ≃ₐ[K] L1))]
    {v : ℚ} (hv : 0 < v) {τ1 : (QL Q L1).inertia (L1 ≃ₐ[K] L1)}
    (hτ1 : τ1 ∈ (locData k h0 hk L1).ramFn.upper v) :
    ∃ π ∈ Pw0 K k h0 hk, rst L1 π = τ1 ∧
      ∃ τ0 ∈ (locData k h0 hk L0).ramFn.upper v, (τ0 : L0 ≃ₐ[K] L0) = rst L0 π := by
  classical
  have h0L : L0 ≤ L0 ⊔ L1 := le_sup_left
  have h1L : L1 ≤ L0 ⊔ L1 := le_sup_right
  letI : Fintype ((QL Q (L0 ⊔ L1)).inertia ((L0 ⊔ L1 : FiniteGaloisIntermediateField K Ω) ≃ₐ[K]
    (L0 ⊔ L1 : FiniteGaloisIntermediateField K Ω))) := Fintype.ofFinite _
  rw [← map_upper12 h1L Q k h0 hk v] at hτ1
  obtain ⟨σL, hσL, hστ⟩ := Subgroup.mem_map.1 hτ1
  have hW : (σL : (L0 ⊔ L1 : FiniteGaloisIntermediateField K Ω) ≃ₐ[K] (L0 ⊔ L1 : FiniteGaloisIntermediateField K Ω))
      ∈ W k h0 hk (L0 ⊔ L1) :=
    (mem_W_iff k h0 hk (L0 ⊔ L1) σL).2 ((locData k h0 hk (L0 ⊔ L1)).ramFn.upper_le_lower_one hv hσL)
  obtain ⟨π, hπ, hπL⟩ := exists_pw0_rst k h0 hk (p := p) (L0 ⊔ L1) hW
  refine ⟨π, hπ, ?_, resI h0L Q σL, ?_, ?_⟩
  · rw [← res12_rst h1L, hπL, ← resI_coe h1L Q, hστ]
  · rw [← map_upper12 h0L Q k h0 hk v]
    exact Subgroup.mem_map_of_mem _ hσL
  · rw [resI_coe, ← hπL, res12_rst]

variable (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include p ιq in
/-- **Core of f3**: an Artin-Schreier shift `y ↦ y + c` realised in `Pw0` by some `π` with `rst L0 π ∈ I(Q_L0)^N`. -/
theorem exists_pw0_shift_upper {y : Ω} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g) (P : HeightOneSpectrum A)
    (hP : P.asIdeal = Q.comap (algebraMap A (integralClosure A Ω)))
    (hg : Swan.adicAdd P g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (c : Fq) (L0 : FiniteGaloisIntermediateField K Ω)
    [Fintype ((QL Q L0).inertia (L0 ≃ₐ[K] L0))] :
    ∃ π ∈ Pw0 K k h0 hk, π y = y + algebraMap K Ω (ιq c) ∧
      ∃ τ0 ∈ (locData k h0 hk L0).ramFn.upper (N : ℚ), (τ0 : L0 ≃ₐ[K] L0) = rst L0 π := by
  set L := asFld Fq ιq hy with hL
  set yL : L := ⟨y, mem_asFld Fq ιq hy⟩ with hyL_def
  have hyL : yL ^ Fintype.card Fq - yL = algebraMap K L g := by
    apply (algebraMap L Ω).injective
    rw [map_sub, map_pow, ← IsScalarTower.algebraMap_apply K L Ω]
    exact hy
  have hgen : ∀ σ : L ≃ₐ[K] L, σ yL = yL → σ = 1 := fun σ hσ => asFld_gen Fq ιq hy σ hσ
  have hPu : (QLh h0 L).under A = P := by
    refine HeightOneSpectrum.ext ?_
    rw [HeightOneSpectrum.under_asIdeal, hP]
    exact QL_under Q L
  obtain ⟨he, hG⟩ := as_card_inertia k h0 hk Fq ιq L hyL (hPu ▸ hg) hN hcop hgen
  have htop : (QL Q L).inertia (L ≃ₐ[K] L) = ⊤ := Subgroup.eq_top_of_card_eq _ (he.trans hG.symm)
  choose d hd using as_exists_shift Fq ιq hyL
  have hinj := as_shift_injective Fq ιq hgen d hd
  obtain ⟨τ, hτ⟩ := (hinj.bijective_of_nat_card_le (by rw [hG, Nat.card_eq_fintype_card])).2 c
  have hτy : τ yL = yL + algebraMap K L (ιq c) := hτ ▸ hd τ
  letI : Fintype ((QL Q L).inertia (L ≃ₐ[K] L)) := Fintype.ofFinite _
  have hτI : τ ∈ (QL Q L).inertia (L ≃ₐ[K] L) := htop ▸ Subgroup.mem_top τ
  have hup : (⟨τ, hτI⟩ : (QL Q L).inertia (L ≃ₐ[K] L)) ∈ (locData k h0 hk L).ramFn.upper (N : ℚ) := by
    rw [as_upper_top k h0 hk Fq ιq L hyL (hPu ▸ hg) hN hcop hgen le_rfl]
    exact Subgroup.mem_top _
  obtain ⟨π, hπ, hπL, hL0⟩ := exists_pw0_upper k h0 hk (p := p) L0 L (by exact_mod_cast hN) hup
  refine ⟨π, hπ, ?_, hL0⟩
  have h1 := rst_coe L π yL
  rw [hπL] at h1
  rw [← h1]
  show ((τ yL : L) : Ω) = _
  rw [hτy]
  rfl

end Core
end RamanujanPetersson.EtH2W.Tw
end

end

-- ===== S4.Def_RP_EtH2W_Brk1 =====
section

/-!
# S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`

* `UpperTriv k F v` (the `hbrk` form, K-model): for every prime `Q` over `t∞` there is a finite level `L0` such that
  every `x` with `rst L0 (conjK x) ∈ I(Q_L0)^v` acts trivially on `F_η̄` ("`G^v` acts trivially on `F`", i.e. all
  breaks `< v`);
* `exists_pw_shift_upper` (generic `A`): an Artin-Schreier shift realised in `Pw` by some `σ` with
  `rst L0 (conjK σ) ∈ I(Q_L0)^N` (`Tw.exists_pw0_shift_upper`, Herbrand at `L0 ⊔ L_f`);
* `exists_pwT_asVal_upper`: the same on `k[X]` with `asVal f`;
* **`wInf_tens_Lpsi_brk`** (f3): `WInf k (F ⊗ L_ψ(f))` for `UpperTriv k F (deg f)`, `1 ≤ deg f`, `p ∤ deg f`;
* **`hc2_eq_zero_tens_Lpsi_brk`**: `H²_c(A¹_k, F ⊗ L_ψ(f)) = 0` for such `F` lisse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Defs

end Defs

section Cnj

variable (A : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k]
  [Algebra k A] {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* κ0 A)

include hk in
/-- **AS shifts in `Pw` with image in `I(Q_L0)^N`** at any finite level `L0`. -/
theorem exists_pw_shift_upper {p : ℕ} [Fact p.Prime] [CharP (κ0 A) p] {y : (EtCompact.GenPt.genS A).Ω}
    {g : κ0 A} {N : ℕ} (hy : y ^ Fintype.card Fq - y = algebraMap (κ0 A) (EtCompact.GenPt.genS A).Ω g)
    (P : HeightOneSpectrum A) (hP : P.asIdeal = Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))
    (hg : Swan.adicAdd P g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (c : Fq)
    (L0 : FiniteGaloisIntermediateField (κ0 A) (EtCompact.GenPt.genS A).Ω)
    [Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 A] L0))] :
    ∃ σ ∈ AbsWild.Pw A k h0 hk,
      AbsWild.conjK A σ y = y + algebraMap (κ0 A) (EtCompact.GenPt.genS A).Ω (ιq c) ∧
      AbsWild.rst L0 (AbsWild.conjK A σ) ∈
        ((AbsWild.locData k h0 hk L0).ramFn.upper (N : ℚ)).map (Subgroup.subtype _) := by
  obtain ⟨σ0, hσ0, h, τ0, hτ0, hτ0e⟩ :=
    Tw.exists_pw0_shift_upper k h0 hk (p := p) Fq ιq hy P hP hg hN hcop c L0
  refine ⟨(AbsWild.conjK A).symm σ0, ?_, ?_, ?_⟩
  · rw [AbsWild.mem_Pw, MulEquiv.apply_symm_apply]
    exact hσ0
  · rw [MulEquiv.apply_symm_apply]
    exact h
  · rw [MulEquiv.apply_symm_apply, ← hτ0e]
    exact Subgroup.mem_map_of_mem _ hτ0

end Cnj

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- The AS shifts of `f` in `PwT` at `Q` with image in `I(Q_L0)^{deg f}` at a finite level `L0`. -/
theorem exists_pwT_asVal_upper (f : k[X]) (hN : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [hQ : Q.IsPrime] (hQt : OverInf k Q) (c : Fq)
    (L0 : FiniteGaloisIntermediateField (κ0 k[X]) (GenPt.genS k[X]).Ω)
    [Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0))] :
    ∃ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt,
      asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π)) = c ∧
      AbsWild.rst L0 (AbsWild.conjK k[X] π) ∈
        ((AbsWild.locData k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
          (AbsWild.hk_of_over k (isClosed_tInf k) hQt) L0).ramFn.upper (f.natDegree : ℚ)).map
          (Subgroup.subtype _) := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := AbsWild.charP_κ0 k[X] k (ringChar Fq)
  have hf : f ≠ 0 := fun h => by simp [h] at hN
  obtain ⟨π, hπ, h, hup⟩ := exists_pw_shift_upper k[X] k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
    (AbsWild.hk_of_over k (isClosed_tInf k) hQt) Fq (ιInf Fq k) (p := ringChar Fq) (yInf_root Fq k f)
    (PInf k) hQt.symm (adicAdd_gInf k f hf) hN (coprime_card Fq _ hpN) (-c) L0
  refine ⟨π, hπ, (ιInf Fq k).injective ((algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω).injective ?_), hup⟩
  have h4 : AbsWild.conjK k[X] π (yInf Fq k f) = GenPt.conj k[X] π (yInf Fq k f) := rfl
  rw [h4, conj_yInf, map_neg, map_neg] at h
  linear_combination -h

end AS

section F3

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **(f3) `F ⊗ L_ψ(f)` is totally wild at `∞`** when `G^{deg f}` acts trivially on `F` (all `∞`-breaks of `F`
are `< deg f`), `1 ≤ deg f`, `p ∤ deg f`. -/
theorem wInf_tens_Lpsi_brk (F : EtSh Λ (A1 k)) (f : k[X]) (hN : 1 ≤ f.natDegree)
    (hpN : ¬ ringChar Fq ∣ f.natDegree) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : UpperTriv k F f.natDegree) :
    WInf k (F ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f)) := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  rw [lpsi_eq_pullA1]
  refine wInf_of_wGen k (p := ringChar Fq) hl hΛ _ fun Q hQ hQt v hv => ?_
  have := hQ
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨L0, hL0⟩ := hFb Q hQ hQt
  letI : Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0)) := Fintype.ofFinite _
  obtain ⟨π, hπ, hπa, hπup⟩ := exists_pwT_asVal_upper Fq k f hN hpN Q hQt a L0
  refine noFix_tens F ((pull (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) Λ).obj (Lu Fq Λ ψ)) (GenBr.genPt k[X])
    {thInf k π} (bridgeA1 Fq ψ k f)
    (fun σ => lpsiChar Fq k[X] (FractionRing k[X]) ψ f (GenBr.genToPi1 k[X] (FractionRing k[X]) σ))
    (bridgeA1_aut Fq ψ k f) ?_ ⟨thInf k π, rfl, ?_⟩ v ?_
  · rintro σ rfl w
    rw [hL0 π hπup]
    rfl
  · rw [lpsiChar_apply, hπa]
    exact ha
  · rintro σ rfl
    exact hv π hπ

end F3

end RamanujanPetersson.EtH2W

end

end


