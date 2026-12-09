-- Prove2me | Definitions.hex_41.hex_5e.Def_RPLib_FX_AuxSheaf_021
-- name    : RPLib_FX_AuxSheaf_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:11:32.496189+00:00
-- url     : https://prove2.me/theorems/415e47fd-eb8e-5b0c-b29c-4a0af2e099bb
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 021
-- statement:
--   File 021 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_CntF`: S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module
--   * `S4.Def_RP_AuxSheaf_CntD`: S4-AuxSheaf L2f (part 5): dévissage from `l`-torsion to `Λ` for `ρ ⊗ L_ψ(f)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fb.hex_a8.Def_RPLib_FX_AuxSheaf_020

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 021

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_CntF`: S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module
* `S4.Def_RP_AuxSheaf_CntD`: S4-AuxSheaf L2f (part 5): dévissage from `l`-torsion to `Λ` for `ρ ⊗ L_ψ(f)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_CntF =====
section

/-!
# S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module

`swanQ_of_twist`: on `M₁ ⊔ M₂`, every representation `τ` over a field with the action of `twistP ρ χ` (`ρ` over a local
ring `Λ`, `I^N` trivial on `ρ` at `∞`, `χ` a nontrivial Artin-Schreier character of conductor `N`) has all breaks `N`
at `∞`, so `Sw_Q0(τ) = N dim τ`. **`card_h1c_twist_l`**: for a finite `Λ`-module `W` killed by `l`,
`|H¹_c(π₁^geo, twistP ρ χ)| = |W|^(N-1)` (GOS-C's `k4_h1c` for the restriction of scalars to `ℤ/l`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a Representation EtOrth

section CntF

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

include hq he in
/-- **L2f (K4 count on `l`-torsion)**: `|H¹_c(π₁^geo, twistP ρ χ)| = |W|^(N-1)` for `W` killed by `l`. -/
theorem card_h1c_twist_l (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) [Fintype (cmpG Fq h1 h2)]
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W] [Finite W]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1)
    (hW : ∀ x : W, l • x = 0) :
    Nat.card (H1c ((twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1)
      (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ).comp (cmpPi Fq h1 h2))
        (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) =
      Nat.card W ^ (N - 1) := by
  have hl : l.Prime := Fact.out
  haveI : Fact (l ^ 1).Prime := ⟨by rw [pow_one]; exact hl⟩
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero 1 hl.ne_zero⟩
  letI instW : Module (ZMod (l ^ 1)) W := AddCommGroup.zmodModule (n := l ^ 1) (by simpa using hW)
  haveI finW : Module.Finite (ZMod (l ^ 1)) W := Module.Finite.of_finite
  exact card_h1c_twist_l_aux Fq hq he hM1 hM2 hM h1 h2 hMU l hlq ρ χ hχ hχu hAS hρ (instM := instW) (instF := finW)

end CntF

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_CntD =====
section

/-!
# S4-AuxSheaf L2f (part 5): dévissage from `l`-torsion to `Λ` for `ρ ⊗ L_ψ(f)`

**`card_h1c_twist_pow`**: `|H¹_c(π₁^geo, twR ρ χ)| = |W|^(N-1)` for every finite `Λ`-module `W` killed by `l^m`
with `I^N` trivial on `ρ` at `∞` (induction on `m` through `0 → lW → W → W/lW → 0`: `EtOrth_Surj`
`card_h1c_eq_mul` / `mapH1c_surjective_of_cx1`, base `card_h1c_twist_l`; mirrors `EtOrth_CntB`).
**`card_h1c_twist`**: the same for every finite `Λ`-module (`l^n = 0` in `Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a PerfectCx Representation EtOrth

section CntD

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

include hq he in
/-- **Dévissage**: `|H¹_c(twR ρ χ)| = |W|^(N-1)` for every finite `Λ`-module `W` killed by `l^m`. -/
theorem card_h1c_twist_pow (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N) (m : ℕ) :
    ∀ (W : Type) [AddCommGroup W] [Module Λ W] [Finite W] (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W),
      (∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1) →
      (∀ x : W, (l ^ m) • x = 0) →
      Nat.card (H1c (twR Fq h1 h2 ρ χ) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (bdryInf Fq (RatFunc Fq)).inertia) = Nat.card W ^ (N - 1) := by
  classical
  haveI : Fintype (cmpG Fq h1 h2) := Fintype.ofFinite _
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have hc1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at hc1
  have hall := CdOne.h2All_geo (Rfin Fq (RatFunc Fq)) Fq he hq (Kummer.perfect_Rfin Fq (RatFunc Fq)) l
    (isUnit_cast_Rfin hl0) (picDivU Fq (RatFunc Fq) l hlq) Λ n
  haveI : Nonempty (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    nonempty_bdry (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl)
  induction m with
  | zero =>
    intro W _ _ _ ρ _ hW
    haveI : Subsingleton W := ⟨fun x y => by
      have hx := hW x
      have hy := hW y
      rw [pow_zero, one_smul] at hx hy
      rw [hx, hy]⟩
    haveI := subsingleton_H1c_of_subsingleton (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (bdryInf Fq (RatFunc Fq)).inertia (twR Fq h1 h2 ρ χ)
    rw [Nat.card_of_subsingleton (0 : H1c (twR Fq h1 h2 ρ χ)
          (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia),
      Nat.card_of_subsingleton (0 : W), one_pow]
  | succ m ih =>
    intro W _ _ _ ρ hρ hW
    set A : Submodule Λ W := LinearMap.range (l • LinearMap.id : W →ₗ[Λ] W) with hAdef
    have hAc : ∀ g, A ≤ A.comap (ρ g) := by
      intro g x hx
      obtain ⟨w, rfl⟩ := hx
      refine Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨ρ g w, ?_⟩)
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]
    have hA : ∀ x : A, (l ^ m) • x = 0 := by
      rintro ⟨x, w, rfl⟩
      ext
      rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]
      show (l ^ m) • ((l • LinearMap.id : W →ₗ[Λ] W) w) = 0
      rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ, hW]
    have hC : ∀ x : W ⧸ A, l • x = 0 := by
      intro x
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective A x
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨w, rfl⟩
    haveI : Finite (W ⧸ A) := Finite.of_surjective _ (Submodule.mkQ_surjective A)
    have hcC := card_h1c_twist_l Fq hq he hM1 hM2 hM h1 h2 hMU l hlq (ρ.quotient A hAc) χ hχ hχu hAS
      (fun P σ hσ => quotient_eq_one _ _ _ (hρ P σ hσ)) hC
    have hWn : ∀ x : W, (l ^ n) • x = 0 := fun x => by
      rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
    have eA := isEquivariant_twR Fq h1 h2 χ (ρ := ρ.subrepresentation A hAc) (ρ' := ρ) (φ := A.subtype)
      fun _ _ => rfl
    have eQ := isEquivariant_twR Fq h1 h2 χ (ρ := ρ) (ρ' := ρ.quotient A hAc) (φ := A.mkQ) fun _ _ => rfl
    have hses := card_h1c_eq_mul (Γ := pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (I := (bdryInf Fq (RatFunc Fq)).inertia) (isOpen_ker_twR Fq h1 h2 ρ χ)
      eA A.injective_subtype eQ A.mkQ_surjective (LinearMap.exact_subtype_mkQ A)
      (mapH1c_surjective_of_cx1 hall hWn (isOpen_ker_twR Fq h1 h2 (ρ.subrepresentation A hAc) χ)
        (isOpen_ker_twR Fq h1 h2 ρ χ) eA A.injective_subtype eQ A.mkQ_surjective (LinearMap.exact_subtype_mkQ A)
        (cx1_surjective_twist Fq hq he hM1 hM2 hM h1 h2 hMU l hlq n hΛ (ρ.subrepresentation A hAc) χ hχ hχu hAS
          fun P σ hσ => subrep_eq_one _ _ _ (hρ P σ hσ)))
    rw [hses, ih A (ρ.subrepresentation A hAc) (fun P σ hσ => subrep_eq_one _ _ _ (hρ P σ hσ)) hA, hcC,
      ← mul_pow, ← card_eq_mul_of_exact A.subtype.toAddMonoidHom A.mkQ.toAddMonoidHom A.injective_subtype
      A.mkQ_surjective (LinearMap.exact_subtype_mkQ A)]

end CntD

end RamanujanPetersson.AuxSheaf

end

end


