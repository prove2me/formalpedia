-- Prove2me | Definitions.hex_e7.hex_e5.Def_RPLib_FX_Lisse2D_174
-- name    : RPLib_FX_Lisse2D_174
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:17:27.01623+00:00
-- url     : https://prove2.me/theorems/e7e5e63c-d9a5-5ecf-ba15-5cc12de7e867
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 174
-- statement:
--   File 174 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
--   * `S4.Def_RP_EtOrth_CntB`: S4-EtOrth, part 22 (COUNT): `|H¹_c(W ⊗ L_ψ(f))| = |W|^(N-1)` for every finite `Λ`-module `W`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a2.hex_4d.Def_RPLib_FX_Lisse2D_173

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 174

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
* `S4.Def_RP_EtOrth_CntB`: S4-EtOrth, part 22 (COUNT): `|H¹_c(W ⊗ L_ψ(f))| = |W|^(N-1)` for every finite `Λ`-module `W`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_AsVan =====
section

/-!
# S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model

For the Artin-Schreier cover of `f ∈ R_fin` of degree `N = 1` with `π₁^geo ↠ Gal(M_f/K)`:
**`subsingleton_h1c_as_one`** (every finite `𝔽_l`-representation `τ`: `h¹_c = 0` by `finrank_h1c_as` and the
finiteness `finite_h1c_gos`), the rank-one representation **`asRepL`** `g ↦ ψ(val g)` with
**`lpsi_eq_asRepL`** `lpsi f = asRepL ∘ asPi`, and **`subsingleton_h1c_lpsi_one`**: `H¹_c(lpsi f) = 0` over every
finite ring `Λ` killed by `l^m` (dévissage `dev_subsingleton` from the base case **`subsingleton_h1c_as_int`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- The dévissage base case over `ℤ`: `H¹_c(τ ∘ π) = 0` for every finite `G_f`-module killed by `l`
(`N = 1`). -/
theorem subsingleton_h1c_as_int {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) 1)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    (Q : Type) [AddCommGroup Q] [Finite Q] (τ : Representation ℤ (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) Q)
    (hQ : ∀ x : Q, l • x = 0) :
    Subsingleton (H1c (τ.comp (asPi Fq f)) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (bdryInf Fq (RatFunc Fq)).inertia) := by
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero 1 hl.ne_zero⟩
  letI instQ : Module (ZMod (l ^ 1)) Q := AddCommGroup.zmodModule (n := l ^ 1) (by simpa using hQ)
  haveI finQ : Module.Finite (ZMod (l ^ 1)) Q := Module.Finite.of_finite
  exact (subsingleton_H1c_congr _ _ (τ.comp (asPi Fq f)) ((toZModRep (n := l ^ 1) τ).comp (asPi Fq f))
    fun _ _ => rfl).2 (@subsingleton_h1c_as_one Fq _ _ _ f _ _ _ _ hq he _ h hgeo l _ hlq Q _ instQ finQ
      (toZModRep (n := l ^ 1) τ))

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_CntB =====
section

/-!
# S4-EtOrth, part 22 (COUNT): `|H¹_c(W ⊗ L_ψ(f))| = |W|^(N-1)` for every finite `Λ`-module `W`

**`card_h1c_asRepW_pow`**: induction on the `l`-power killing `W` along `0 → lW → W → W/lW → 0`: the order formula
`card_h1c_eq_mul` (right exactness `mapH1c_surjective_of_cx1`, `H²_c(lW) = 0`), the count over `𝔽_l`
`card_h1c_asRepW_l` for `W/lW`, and induction for `lW`. **`card_h1c_asRepW`**: the case of all `Λ`-modules.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a PerfectCx CupDuality

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- `|H¹_c(W ⊗ L_ψ(f))| = |W|^(N-1)` for every finite `Λ`-module `W` killed by `l^m`. -/
theorem card_h1c_asRepW_pow {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] [Finite Λ] (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1)) (m : ℕ) :
    ∀ (W : Type) [AddCommGroup W] [Module Λ W] [Finite W], (∀ x : W, (l ^ m) • x = 0) →
      Nat.card (H1c ((asRepW Fq f h ψ W).comp (asPi Fq f))
        (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) =
        Nat.card W ^ (N - 1) := by
  have hl : l.Prime := Fact.out
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at h1
  have hall := CdOne.h2All_geo (Rfin Fq (RatFunc Fq)) Fq he hq (Kummer.perfect_Rfin Fq (RatFunc Fq)) l
    (isUnit_cast_Rfin hl0) (picDivU Fq (RatFunc Fq) l hlq) Λ n
  haveI : Nonempty (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    nonempty_bdry (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl)
  induction m with
  | zero =>
    intro W _ _ _ hW
    haveI : Subsingleton W := ⟨fun x y => by
      have hx := hW x
      have hy := hW y
      rw [pow_zero, one_smul] at hx hy
      rw [hx, hy]⟩
    haveI := subsingleton_H1c_of_subsingleton (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (bdryInf Fq (RatFunc Fq)).inertia ((asRepW Fq f h ψ W).comp (asPi Fq f))
    rw [Nat.card_of_subsingleton (0 : H1c ((asRepW Fq f h ψ W).comp (asPi Fq f))
        (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia),
      Nat.card_of_subsingleton (0 : W), one_pow]
  | succ m ih =>
    intro W _ _ _ hW
    set A : Submodule Λ W := LinearMap.range (l • LinearMap.id : W →ₗ[Λ] W) with hAdef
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
    haveI : NeZero (l ^ 1) := ⟨pow_ne_zero 1 hl.ne_zero⟩
    letI instC : Module (ZMod (l ^ 1)) (W ⧸ A) := AddCommGroup.zmodModule (n := l ^ 1) (by simpa using hC)
    haveI finC : Module.Finite (ZMod (l ^ 1)) (W ⧸ A) := Module.Finite.of_finite
    have hcC := @card_h1c_asRepW_l Fq _ _ _ f p e _ _ hq he _ N h hgeo l _ hlq Λ _ ψ hψ (W ⧸ A) _ _ instC finC
    have hWn : ∀ x : W, (l ^ n) • x = 0 := fun x => by
      rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
    have hses := card_h1c_eq_mul (Γ := pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (I := (bdryInf Fq (RatFunc Fq)).inertia) (isOpen_ker_asRepW Fq f h ψ W)
      (isEquivariant_asRepW Fq f h ψ A.subtype) A.injective_subtype (isEquivariant_asRepW Fq f h ψ A.mkQ)
      A.mkQ_surjective (LinearMap.exact_subtype_mkQ A)
      (mapH1c_surjective_of_cx1 hall hWn (isOpen_ker_asRepW Fq f h ψ A) (isOpen_ker_asRepW Fq f h ψ W)
        (isEquivariant_asRepW Fq f h ψ A.subtype) A.injective_subtype (isEquivariant_asRepW Fq f h ψ A.mkQ)
        A.mkQ_surjective (LinearMap.exact_subtype_mkQ A)
        (cx1_surjective_asRepW Fq f hq he h hgeo l hlq n hΛ ψ hψ A))
    rw [hses, ih A hA, hcC, ← mul_pow, ← card_eq_mul_of_exact A.subtype.toAddMonoidHom A.mkQ.toAddMonoidHom
      A.injective_subtype A.mkQ_surjective (LinearMap.exact_subtype_mkQ A)]

end AS

end RamanujanPetersson.EtOrth

end

end


