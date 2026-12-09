-- Prove2me | Definitions.hex_fb.hex_a8.Def_RPLib_FX_AuxSheaf_020
-- name    : RPLib_FX_AuxSheaf_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:10:10.408467+00:00
-- url     : https://prove2.me/theorems/fba848d6-c59d-5b90-9562-df86d3825628
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 020
-- statement:
--   File 020 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
--   * `S4.Def_RP_AuxSheaf_CntF`: S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_6f.hex_00.Def_RPLib_FX_AuxSheaf_019

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 020

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
* `S4.Def_RP_AuxSheaf_CntF`: S4-AuxSheaf L2f (part 3): Katz's K4 count for `ρ ⊗ L_ψ(f)` on an `l`-torsion module
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_CntX =====
section

/-!
# S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`

`twR ρ χ`: `twistP ρ χ` pulled back to `π₁` along `cmpPi`, with `isOpen_ker_twR` and `isEquivariant_twR` (a
`ρ`-equivariant `Λ`-linear map is `twR`-equivariant); `subrep_eq_one` / `quotient_eq_one` (trivial actions pass to
subrepresentations and quotients). **`cx1_surjective_twist`**: the cone differential `d¹` of `twR ρ χ` is onto
(`H2K ≅ H²_c = 0`, `subsingleton_h2c_of_twist`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a PerfectCx Representation EtOrth

section Rep

end Rep

section CntX

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

set_option maxHeartbeats 1000000 in
include hq he in
/-- The cone differential `d¹` of `twistP ρ χ` is onto (`H2K ≅ H²_c = 0`). -/
theorem cx1_surjective_twist (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) [AddCommGroup W] [Module Λ W] [Finite W]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1) :
    Function.Surjective (cx1 (twR Fq h1 h2 ρ χ) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (bdryInf Fq (RatFunc Fq)).inertia (isOpen_ker_twR Fq h1 h2 ρ χ)) := by
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have hc1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at hc1
  haveI : Nonempty (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    nonempty_bdry (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl)
  obtain ⟨E, -⟩ := h2Equiv_lisse hq he hl0 n (picDivU Fq (RatFunc Fq) l hlq) (picDivX Fq (RatFunc Fq) l hlq n)
    (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl) hΛ (twR Fq h1 h2 ρ χ) (isOpen_ker_twR Fq h1 h2 ρ χ)
  haveI := subsingleton_h2c_of_twist Fq hq he hM1 hM2 hM h1 h2 hMU ρ χ hχ hχu hAS hρ
    (twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ)
    (fun _ _ => rfl)
  exact cx1_surjective_of_h2K _ E.toEquiv.subsingleton

end CntX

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

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

include hq he in
set_option maxHeartbeats 1000000 in
/-- The count for a `ℤ/l`-module structure on `W` given as an instance argument. -/
theorem card_h1c_twist_l_aux (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM2 : M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) [Fintype (cmpG Fq h1 h2)]
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (l : ℕ) [Fact l.Prime] [Fact (l ^ 1).Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W] [instM : Module (ZMod (l ^ 1)) W]
    [instF : Module.Finite (ZMod (l ^ 1)) W]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) W) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) (hχ : ∃ σ, χ σ ≠ 1)
    (hχu : ∀ σ, χ σ ≠ 1 → IsUnit (χ σ - 1)) {y : M2} {f : RatFunc Fq} {N : ℕ}
    (hAS : (covM Fq hM2).IsASGen Fq M2 y f N)
    (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1), ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper N, ρ σ.1 = 1) :
    Nat.card (H1c ((twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1)
      (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ).comp (cmpPi Fq h1 h2))
        (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) =
      Nat.card W ^ (N - 1) := by
  classical
  set τ : Representation (ZMod (l ^ 1)) (cmpG Fq h1 h2) W := toZModRep (n := l ^ 1)
    (toIntRep (twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1)
      (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ)) with hτdef
  haveI := subsingleton_h2c_of_twist Fq hq he hM1 hM2 hM h1 h2 hMU ρ χ hχ hχu hAS hρ τ (fun _ _ => rfl)
  have Q0 : HeightOneSpectrum (Rinf Fq ↥(M1 ⊔ M2)) := Classical.choice (nonempty_infPlace Fq _)
  have hsw := swanQ_of_twist Fq hM1 hM2 hM h1 h2 hMU ρ χ hχ hχu hAS hρ τ (fun _ _ => rfl) Q0
  obtain ⟨φ, hφ⟩ := exists_frobLift (constField_rat Fq) hq he
  have h0 := k4_h1c Fq hq he hM hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU) (isOpen_ker_cmpPi Fq h1 h2)
    (cmpPi_surjective Fq h1 h2) hφ l hlq τ Q0 N hAS.one_le hsw
  haveI := finite_h1c_gos Fq (RatFunc Fq) hq he l hlq hM hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU)
    (isOpen_ker_cmpPi Fq h1 h2) τ
  rw [card_h1c_congr _ _ ((twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1)
      (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ).comp (cmpPi Fq h1 h2)) (τ.comp (cmpPi Fq h1 h2))
      fun _ _ => rfl,
    Module.natCard_eq_pow_finrank (K := ZMod (l ^ 1)), h0,
    Module.natCard_eq_pow_finrank (K := ZMod (l ^ 1)) (V := W), ← pow_mul, mul_comm]

end CntF

end RamanujanPetersson.AuxSheaf

end

end


