-- Prove2me | Definitions.hex_34.hex_a0.Def_RPLib_FX_Lisse2D_176
-- name    : RPLib_FX_Lisse2D_176
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:31:07.440281+00:00
-- url     : https://prove2.me/theorems/34a06f6c-d067-51a1-ba08-cca2f2c2077a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 176
-- statement:
--   File 176 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_LLin`: S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**
--   * `S4.Def_RP_EtOrth_FreeB`: S4-EtOrth, part 24 (COUNT, freeness): `H¹_c(W ⊗ L_ψ(f))` is free of rank `r(N-1)` (`π₁` model)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_7a.hex_9a.Def_RPLib_FX_Lisse2D_175

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 176

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_LLin`: S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**
* `S4.Def_RP_EtOrth_FreeB`: S4-EtOrth, part 24 (COUNT, freeness): `H¹_c(W ⊗ L_ψ(f))` is free of rank `r(N-1)` (`π₁` model)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_LLin =====
section

/-!
# S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**

For `K` algebraically closed and algebraic over `𝔽_q` and `Λ` a finite ring killed by `l^m` (`l ≠ char K`):
**`lpsiLin`** `H^q_c(A¹_K, L_ψ(a + T·b)) = 0` for `b ≠ 0`, `q ≤ 1` (the hypothesis `LpsiLin` of FOV-REL and FOV-LINE).
`q = 0` is S4-EtPD2-A; `q = 1` goes through `h1cLpsiEquiv` (étale ↔ `π₁`), `lpsi_trace` to the finite field
`F = 𝔽_q(a, b)` (**`subsingleton_lpsi_lin`**), `subsingleton_h1c_kX` (`k[X]` ↔ `R_fin`) and the `π₁`-model vanishing
`subsingleton_h1c_lpsi_one` (**`subsingleton_h1c_kX_one`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPD2A

section One

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

include p in
/-- `H¹_c(π₁(A¹_k), L_ψ(f₀)) = 0` for `f₀ ∈ 𝔽_q[X]` of degree one. -/
theorem subsingleton_h1c_kX_one (f0 : Fq[X]) (hdeg : f0.natDegree = 1) (l : ℕ) [Fact l.Prime]
    (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] [Finite Λ] (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
    (ψ : AddChar Fq Λ) :
    Subsingleton (H1c (lpsi Fq k[X] FK ψ (f0.map (algebraMap Fq k))) (⊤ : Subgroup (Pi1 k[X] FK))
      (fun b : EtCompact.RelDat.Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)) := by
  obtain ⟨n, -, hq⟩ := FiniteField.card Fq p
  haveI : CharP (RatFunc Fq) p := charP_RF Fq p
  haveI hfin := finite_bdryS (Fq := Fq) (F := RatFunc Fq) hq n.pos
  letI := @Fintype.ofFinite _ hfin
  have hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0) =
      algebraMap Fq[X] (RatFunc Fq) f0 :=
    (IsScalarTower.algebraMap_apply Fq[X] (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f0).symm
  have hdeg' : (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
      (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0)).intDegree = 1 := by
    rw [hf, RatFunc.intDegree_polynomial, hdeg, Nat.cast_one]
  have h := isASGen Fq _ hdeg' le_rfl (Nat.coprime_one_left _)
  have hgeo := geo_top p Fq k FK f0 _ hf h
  exact subsingleton_h1c_kX p Fq k FK f0 _ hf ψ
    (subsingleton_h1c_lpsi_one Fq _ hq n.pos h hgeo l hlq m hΛ ψ)

end One

section Field

end Field

section Main

end Main

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FreeB =====
section

/-!
# S4-EtOrth, part 24 (COUNT, freeness): `H¹_c(W ⊗ L_ψ(f))` is free of rank `r(N-1)` (`π₁` model)

**`basis_h1c_asRepW`**: over a finite local `Λ` with principal maximal ideal `𝔪 = (λ)`, for `W` free of rank `r`:
`|H¹_c(W)| = |Λ|^(r(N-1))` (`card_h1c_asRepW`), and `ker(H¹_c(W) → H¹_c(W ⧸ 𝔪W)) ⊆ 𝔪·H¹_c(W)` because
`H¹_c(𝔪W) → H¹_c(W)` is exact there and `W ↠ 𝔪W, w ↦ λw` stays onto on `H¹_c` (right exactness), so
`|H¹_c(W) ⧸ 𝔪| ≤ |H¹_c(W ⧸ 𝔪W)| = |κ|^(r(N-1))`; `nonempty_basis_of_card` concludes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a PerfectCx CupDuality

section Gen

end Gen

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- **COUNT, freeness (`π₁` model)**: `H¹_c(W ⊗ L_ψ(f))` is free of rank `r(N-1)` over a finite local `Λ` with
principal maximal ideal, for `W` free of rank `r`. -/
theorem basis_h1c_asRepW {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) {W : Type} [AddCommGroup W] [Module Λ W]
    {ι : Type} [Fintype ι] (b : Module.Basis ι Λ W) :
    Nonempty (Module.Basis (Fin (Fintype.card ι * (N - 1))) Λ (H1c ((asRepW Fq f h ψ W).comp (asPi Fq f))
      (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia)) := by
  classical
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at h1
  have hall := CdOne.h2All_geo (Rfin Fq (RatFunc Fq)) Fq he hq (Kummer.perfect_Rfin Fq (RatFunc Fq)) l
    (isUnit_cast_Rfin hl0) (picDivU Fq (RatFunc Fq) l hlq) Λ n
  haveI : Finite W := Finite.of_equiv _ b.equivFun.symm.toEquiv
  obtain ⟨T, hT⟩ : ∃ T : Submodule Λ W, T = IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ W) := ⟨_, rfl⟩
  haveI : Finite (W ⧸ T) := Finite.of_surjective _ (Submodule.mkQ_surjective T)
  have hlamm : lam ∈ IsLocalRing.maximalIdeal Λ := by
    rw [hlam]
    exact Ideal.mem_span_singleton_self lam
  obtain ⟨μ, hμdef⟩ : ∃ μ : W →ₗ[Λ] T, ∀ w, (μ w : W) = lam • w :=
    ⟨LinearMap.codRestrict T (lam • LinearMap.id : W →ₗ[Λ] W) (fun w => by
      rw [hT]
      exact Submodule.smul_mem_smul hlamm Submodule.mem_top), fun _ => rfl⟩
  have hμ : Function.Surjective μ := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hT, hlam, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hy'
    obtain ⟨w, -, rfl⟩ := hy'
    exact ⟨w, Subtype.ext (hμdef w)⟩
  have hWn : ∀ x : W, (l ^ n) • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  have hμH := mapH1c_surjective_of_cx1 hall hWn (isOpen_ker_asRepW Fq f h ψ (LinearMap.ker μ))
    (isOpen_ker_asRepW Fq f h ψ W) (isEquivariant_asRepW Fq f h ψ (LinearMap.ker μ).subtype)
    (LinearMap.ker μ).injective_subtype (isEquivariant_asRepW Fq f h ψ μ) hμ
    (LinearMap.exact_subtype_ker_map μ) (cx1_surjective_asRepW Fq f hq he h hgeo l hlq n hΛ ψ hψ (LinearMap.ker μ))
  have hker := ker_mapH1c_mkQ_le (isOpen_ker_asRepW Fq f h ψ W) (isEquivariant_asRepW Fq f h ψ T.subtype)
    (isEquivariant_asRepW Fq f h ψ T.mkQ) (isEquivariant_asRepW Fq f h ψ μ) hμH lam hμdef hlamm
  have hWc : Nat.card W = Nat.card Λ ^ Fintype.card ι := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  have hTc : Nat.card (W ⧸ T) = Nat.card (IsLocalRing.ResidueField Λ) ^ Fintype.card ι := by
    rw [hT]
    exact card_quot_smul_top_of_basis b
  have hY := card_h1c_asRepW Fq f hq he h hgeo l hlq n hΛ ψ hψ (W ⧸ T)
  haveI : Finite (IsLocalRing.ResidueField Λ) :=
    Finite.of_surjective _ (IsLocalRing.residue_surjective (R := Λ))
  refine nonempty_basis_of_card _ ?_ ?_
  · rw [card_h1c_asRepW Fq f hq he h hgeo l hlq n hΛ ψ hψ W, hWc, ← pow_mul]
  · refine (card_quot_le_of_ker_le _ ?_ hker).trans (le_of_eq ?_)
    · rw [hY, hTc]
      exact pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne')
    · rw [hY, hTc, ← pow_mul]

end AS

end RamanujanPetersson.EtOrth

end

end


