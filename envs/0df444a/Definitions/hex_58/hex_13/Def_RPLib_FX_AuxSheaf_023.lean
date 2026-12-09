-- Prove2me | Definitions.hex_58.hex_13.Def_RPLib_FX_AuxSheaf_023
-- name    : RPLib_FX_AuxSheaf_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:21:39.362809+00:00
-- url     : https://prove2.me/theorems/58133025-475a-5f21-b4ce-f1080acb5196
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 023
-- statement:
--   File 023 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_Free`: S4-AuxSheaf L2g: `H¹_c(π₁^geo, ρ ⊗ L_ψ(f))` is free of rank `r(N-1)` over `Λ`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_c6.hex_33.Def_RPLib_FX_AuxSheaf_022

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 023

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_Free`: S4-AuxSheaf L2g: `H¹_c(π₁^geo, ρ ⊗ L_ψ(f))` is free of rank `r(N-1)` over `Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_Free =====
section

/-!
# S4-AuxSheaf L2g: `H¹_c(π₁^geo, ρ ⊗ L_ψ(f))` is free of rank `r(N-1)` over `Λ`

**`basis_h1c_twist`**: over a finite local `Λ` with `𝔪 = (λ)`, for `W` free of rank `r`, `H¹_c(twR ρ χ)` is free of
rank `r(N-1)` (as `EtOrth_FreeB`: `ker(H¹_c(W) → H¹_c(W/𝔪W)) ⊆ 𝔪 H¹_c(W)` and `nonempty_basis_of_card`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a PerfectCx Representation EtOrth

section Free

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

include hq he in
/-- **L2g (freeness)**: `H¹_c(π₁^geo, ρ ⊗ L_ψ(f))` is free of rank `r(N-1)` for `W ≅ Λ^r`. -/
theorem basis_h1c_twist (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    [AddCommGroup W] [Module Λ W]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1)
    {ι : Type} [Fintype ι] (b : Module.Basis ι Λ W) :
    Nonempty (Module.Basis (Fin (Fintype.card ι * (N - 1))) Λ (H1c (twR Fq h1 h2 ρ χ)
      (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia)) := by
  classical
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have hc1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at hc1
  have hall := CdOne.h2All_geo (Rfin Fq (RatFunc Fq)) Fq he hq (Kummer.perfect_Rfin Fq (RatFunc Fq)) l
    (isUnit_cast_Rfin hl0) (picDivU Fq (RatFunc Fq) l hlq) Λ n
  haveI : Finite W := Finite.of_equiv _ b.equivFun.symm.toEquiv
  obtain ⟨T, hT⟩ : ∃ T : Submodule Λ W, T = IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ W) := ⟨_, rfl⟩
  have hTc : ∀ g, T ≤ T.comap (ρ g) := by
    intro g x hx
    rw [Submodule.mem_comap]
    rw [hT, hlam, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
    obtain ⟨w, -, rfl⟩ := hx
    exact ⟨ρ g w, Submodule.mem_top, (map_smul (ρ g) lam w).symm⟩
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
  have hKc : ∀ g, LinearMap.ker μ ≤ (LinearMap.ker μ).comap (ρ g) := by
    intro g x hx
    have hx' : lam • x = 0 := by
      rw [← hμdef]
      exact congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    refine Submodule.mem_comap.2 (LinearMap.mem_ker.2 (Subtype.ext ?_))
    rw [hμdef, ← map_smul, hx', map_zero]
    rfl
  have hWn : ∀ x : W, (l ^ n) • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  have eμ : IsEquivariant (twR Fq h1 h2 ρ χ) (twR Fq h1 h2 (ρ.subrepresentation T hTc) χ) μ :=
    isEquivariant_twR Fq h1 h2 χ fun g w => Subtype.ext (by
      show (μ (ρ g w) : W) = ρ g (μ w : W)
      rw [hμdef, hμdef, map_smul])
  have hμH := mapH1c_surjective_of_cx1 hall hWn
    (isOpen_ker_twR Fq h1 h2 (ρ.subrepresentation (LinearMap.ker μ) hKc) χ) (isOpen_ker_twR Fq h1 h2 ρ χ)
    (isEquivariant_twR Fq h1 h2 χ (ρ := ρ.subrepresentation (LinearMap.ker μ) hKc) (ρ' := ρ)
      (φ := (LinearMap.ker μ).subtype) fun _ _ => rfl)
    (LinearMap.ker μ).injective_subtype eμ hμ (LinearMap.exact_subtype_ker_map μ)
    (cx1_surjective_twist Fq hq he hM1 hM2 hM h1 h2 hMU l hlq n hΛ (ρ.subrepresentation (LinearMap.ker μ) hKc) χ hχ
      hχu hAS fun P σ hσ => subrep_eq_one _ _ _ (hρ P σ hσ))
  have hker := ker_mapH1c_mkQ_le (isOpen_ker_twR Fq h1 h2 ρ χ)
    (isEquivariant_twR Fq h1 h2 χ (ρ := ρ.subrepresentation T hTc) (ρ' := ρ) (φ := T.subtype) fun _ _ => rfl)
    (isEquivariant_twR Fq h1 h2 χ (ρ := ρ) (ρ' := ρ.quotient T hTc) (φ := T.mkQ) fun _ _ => rfl)
    eμ hμH lam hμdef hlamm
  have hWc : Nat.card W = Nat.card Λ ^ Fintype.card ι := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  have hTq : Nat.card (W ⧸ T) = Nat.card (IsLocalRing.ResidueField Λ) ^ Fintype.card ι := by
    rw [hT]
    exact card_quot_smul_top_of_basis b
  have hY := card_h1c_twist Fq hq he hM1 hM2 hM h1 h2 hMU l hlq n hΛ (ρ.quotient T hTc) χ hχ hχu hAS
    fun P σ hσ => quotient_eq_one _ _ _ (hρ P σ hσ)
  haveI : Finite (IsLocalRing.ResidueField Λ) :=
    Finite.of_surjective _ (IsLocalRing.residue_surjective (R := Λ))
  refine nonempty_basis_of_card _ ?_ ?_
  · rw [card_h1c_twist Fq hq he hM1 hM2 hM h1 h2 hMU l hlq n hΛ ρ χ hχ hχu hAS hρ, hWc, ← pow_mul]
  · refine (card_quot_le_of_ker_le _ ?_ hker).trans (le_of_eq ?_)
    · rw [hY, hTq]
      exact pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne')
    · rw [hY, hTq, ← pow_mul]

end Free

end RamanujanPetersson.AuxSheaf

end

end


