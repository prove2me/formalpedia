-- Prove2me | Definitions.hex_c0.hex_89.Def_RPLib_FX_AuxSheaf_018
-- name    : RPLib_FX_AuxSheaf_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:07:03.084119+00:00
-- url     : https://prove2.me/theorems/c0899b4f-4fe5-501c-8bed-2ce13d07717a
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 018
-- statement:
--   File 018 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_CntH`: S4-AuxSheaf L2f (part 2): `H²_c = 0` over a local coefficient ring `Λ`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_76.hex_1a.Def_RPLib_FX_AuxSheaf_007
import Definitions.hex_4b.hex_2b.Def_RPLib_FX_AuxSheaf_017

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 018

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_CntH`: S4-AuxSheaf L2f (part 2): `H²_c = 0` over a local coefficient ring `Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_CntH =====
section

/-!
# S4-AuxSheaf L2f (part 2): `H²_c = 0` over a local coefficient ring `Λ`

`exists_geo_scalar`: on `M₁ ⊔ M₂` (joint restriction `cmpPi`), if `I^N` acts trivially on the `Λ`-representation
`ρ` at every place of `M₁` over `∞` and `χ` is a nontrivial `Λ`-valued Artin-Schreier character of conductor `N`
(`χ σ ≠ 1 → χ σ - 1` a unit), some `g ∈ π₁^geo` acts on `twistP ρ χ` by a scalar `c` with `c - 1` a unit.
**`subsingleton_h2c_of_twist`**: hence `H²_c(π₁^geo, τ) = 0` for every representation `τ` (over any ring) with the
action of `twistP ρ χ`, e.g. its restriction of scalars to `ℤ/l`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh Representation

section H2R

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

include hq he in
/-- Some `g ∈ π₁^geo` acts on `twistP ρ χ` by a scalar `c` with `c - 1` a unit. -/
theorem exists_geo_scalar (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1) :
    ∃ g ∈ pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq), ∃ c : Λ, IsUnit (c - 1) ∧
      ∀ v, twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)
        ρ χ (cmpPi Fq h1 h2 g) v = c • v := by
  classical
  have Q0 : HeightOneSpectrum (Rinf Fq ↥(M1 ⊔ M2)) := Classical.choice (nonempty_infPlace Fq _)
  obtain ⟨σ, hσN, hσχ⟩ := (chiUnit_sup_right Fq hM2 hM hAS χ hχ hχu Q0).2
  have hfix := upperTriv_sup_left Fq hM1 hM ρ (N : ℚ) hρ Q0 σ hσN
  obtain ⟨g, hg, hgτ⟩ := exists_geo_lift Fq hq he hMU Q0 (τ := σ.1) σ.2
  refine ⟨g, hg, χ (resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2) σ.1), hσχ, fun v => ?_⟩
  show χ (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2 g) • ρ (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1 g) v = _
  rw [← resPt_trans Fq h1 le_sup_left hMU g, ← resPt_trans Fq h2 le_sup_right hMU g, hgτ, hfix]
  rfl

end H2R

end RamanujanPetersson.AuxSheaf

end

end


