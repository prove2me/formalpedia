-- Prove2me | Definitions.hex_4b.hex_2b.Def_RPLib_FX_AuxSheaf_017
-- name    : RPLib_FX_AuxSheaf_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:05:52.707882+00:00
-- url     : https://prove2.me/theorems/4b2b7ab6-4355-5fca-81ec-f8bfcbeeca9a
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 017
-- statement:
--   File 017 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
--   * `S4.Def_RP_AuxSheaf_CntF`: S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_72.hex_68.Def_RPLib_FX_AuxSheaf_015

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 017

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
* `S4.Def_RP_AuxSheaf_CntF`: S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_CntR =====
section

/-!
# S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`

For the count over a finite local ring `Λ` the representations are `Λ`-linear, not over a field.
* `chiRes χ`: the residue character `G → (Λ/𝔪)ˣ` of `χ : G →* Λ`; if `χ g ≠ 1` forces `χ g - 1` to be a unit
  (`hχu`, true for `p`-th roots of unity with `p` a unit in `Λ`), `chiRes χ` has the kernel of `χ`.
* `upperTriv_sup_left`: if `I^x` acts trivially on a `Λ`-representation `ρ` at every place of `M₁` over `∞`, it does
  on `ρ ∘ res₁` at every place of `M₁ ⊔ M₂` (Herbrand, `Tower.map_upper`).
* `chiUnit_sup_right`: for a nontrivial `Λ`-valued Artin-Schreier character of conductor `N`, `I^v` (`v > N`) is in
  its kernel and some `σ ∈ I^N` at every place of `M₁ ⊔ M₂` over `∞` has `χ σ - 1` a unit.
* `coinvKer_eq_top_of_surj`, `surj_sub_of_unit`: an element `w` with `ρ w - 1` onto kills all coinvariants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine Representation

section Res

end Res

section Coinv

end Coinv

section Up

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

/-- A nontrivial `Λ`-valued Artin-Schreier character of conductor `N` at every place of `M₁ ⊔ M₂` over `∞`:
`I^v ⊆ ker χ` for `v > N`, and some `σ ∈ I^N` has `χ σ - 1` a unit. -/
theorem chiUnit_sup_right (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    {y : M2} {f : RatFunc Fq} {N : ℕ} (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) (Q0 : HeightOneSpectrum (infChart Fq ↥(M1 ⊔ M2))) :
    (∀ v : ℚ, (N : ℚ) < v → ∀ σ ∈ ((covM Fq hM).infRamFn Fq ↥(M1 ⊔ M2) Q0).upper v,
      χ (resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2) σ.1) = 1) ∧
    ∃ σ ∈ ((covM Fq hM).infRamFn Fq ↥(M1 ⊔ M2) Q0).upper N,
      IsUnit (χ (resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2) σ.1) - 1) := by
  obtain ⟨σ0, h0⟩ := hχ
  have h := chiAllBrk_sup_right Fq hM2 hM hAS (chiRes χ)
    ⟨σ0, fun h => h0 ((chiRes_eq_one_iff χ hχu σ0).1 h)⟩ Q0
  refine ⟨fun v hv σ hσ => (chiRes_eq_one_iff χ hχu _).1 (h.1 v hv σ hσ), ?_⟩
  obtain ⟨σ, hσ, hσχ⟩ := h.2
  exact ⟨σ, hσ, (chiRes_ne_one_iff χ _).1 hσχ⟩

end Up

end RamanujanPetersson.AuxSheaf

end

end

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

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

/-- `Sw_Q0(τ) = N dim τ` for every `τ` over a field with the action of `twistP ρ χ`. -/
theorem swanQ_of_twist (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) [Fintype (cmpG Fq h1 h2)]
    {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1)
    {k : Type} [Field k] [Module k W] [FiniteDimensional k W] (τ : Representation k (cmpG Fq h1 h2) W)
    (hτ : ∀ g v, τ g v = twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1)
      (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ g v)
    (Q0 : HeightOneSpectrum (Rinf Fq ↥(M1 ⊔ M2))) :
    swanQ Fq (RatFunc Fq) ↥(M1 ⊔ M2) (↥(M1 ⊔ M2) ≃ₐ[RatFunc Fq] ↥(M1 ⊔ M2))
      (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU)) τ Q0 = (N : ℚ) * (finrank k W : ℚ) := by
  have hact : ∀ (x : ↥(M1 ⊔ M2) ≃ₐ[RatFunc Fq] ↥(M1 ⊔ M2)) (w : W),
      τ (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU) x) w =
        χ (resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2) x) •
          ρ (resLE (RatFunc Fq) (le_sup_left : M1 ≤ M1 ⊔ M2) x) w := by
    intro x w
    rw [hτ]
    show ((twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)
      ρ χ).comp (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU))) x w = _
    rw [twistP_comp_iotaG]
    rfl
  rw [swanQ_eq_swanInf Fq hM]
  unfold GalCover.swanInf
  have hN : (0 : ℚ) < N := by exact_mod_cast hAS.one_le
  refine Swan.RamFn.swan_of_allBrk _ _ hN ?_
  unfold Swan.RamFn.AllBrk Swan.RamFn.BrkLE
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [eq_top_iff]
    intro w _
    refine (Swan.mem_fixd _ (v := w)).2 fun σ hσ => ?_
    have hr := upperTriv_sup_left Fq hM1 hM ρ (N : ℚ) hρ Q0 σ (Swan.RamFn.upper_antitone _ hv.le hσ)
    have hc := (chiUnit_sup_right Fq hM2 hM hAS χ hχ hχu Q0).1 v hv σ hσ
    refine (hact σ.1 w).trans ?_
    rw [hr, hc, one_smul]
    rfl
  · obtain ⟨σ, hσN, hσχ⟩ := (chiUnit_sup_right Fq hM2 hM hAS χ hχ hχu Q0).2
    have hr := upperTriv_sup_left Fq hM1 hM ρ (N : ℚ) hρ Q0 σ hσN
    rw [eq_bot_iff]
    intro w hw
    have h1w : τ (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU) σ.1) w = w :=
      (Swan.mem_fixd _ (v := w)).1 hw σ hσN
    have h1w' := (hact σ.1 w).symm.trans h1w
    rw [hr, Module.End.one_apply] at h1w'
    refine (Submodule.mem_bot k).2 (hσχ.smul_left_cancel.1 ?_)
    rw [smul_zero, sub_smul, one_smul]
    exact sub_eq_zero.2 h1w'

end CntF

end RamanujanPetersson.AuxSheaf

end

end


