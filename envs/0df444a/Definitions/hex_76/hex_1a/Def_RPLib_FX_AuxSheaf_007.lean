-- Prove2me | Definitions.hex_76.hex_1a.Def_RPLib_FX_AuxSheaf_007
-- name    : RPLib_FX_AuxSheaf_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:37:04.2588+00:00
-- url     : https://prove2.me/theorems/761aa8ef-6426-5832-8253-4ad33d226d68
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 007
-- statement:
--   File 007 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_InL`: S4-AuxSheaf L2e1: inertia at `∞` of a finite cover lifts to the geometric fundamental group
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_69.hex_e1.Def_RPLib_FX_AuxSheaf_003

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 007

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_InL`: S4-AuxSheaf L2e1: inertia at `∞` of a finite cover lifts to the geometric fundamental group
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_InL =====
section

/-!
# S4-AuxSheaf L2e1: inertia at `∞` of a finite cover lifts to the geometric fundamental group

For a finite Galois `M_f ≤ K_U` over `K = F_q(T)` and a place `Q₀` of `M_f` over `∞`, every element of the inertia
group `I(Q₀) ⊆ Gal(M_f/K)` is `resPt g` for some `g ∈ π₁^geo` (`exists_geo_lift`): lying over a boundary prime of the
pro-chart (`exists_bdry_comap_eq`), inertia lifting at that prime (`exists_inertia_lift`) and `I(Q) ⊆ π₁^geo`
(`inertia_le_geo_S3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo Residue Kummer TameInertia CurveCoh

section InL

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hMU : Mf ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

include hq he in
/-- **Inertia at `∞` lifts to `π₁^geo`.** -/
theorem exists_geo_lift (Q0 : HeightOneSpectrum (Rinf Fq Mf)) {τ : Mf ≃ₐ[RatFunc Fq] Mf}
    (hτ : letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
      τ ∈ Q0.asIdeal.inertia (Mf ≃ₐ[RatFunc Fq] Mf)) :
    ∃ g ∈ pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq),
      resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU g = τ := by
  have hw0 : Q0.asIdeal.map (infEquivM Fq Mf) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (infEquivM Fq Mf).injective]
    exact Q0.ne_bot
  haveI := Q0.isPrime
  haveI hP : (Q0.asIdeal.map (infEquivM Fq Mf)).IsPrime := Ideal.map_isPrime_of_equiv (infEquivM Fq Mf)
  obtain ⟨Q, hQ, hQw⟩ := exists_bdry_comap_eq (R0 := Places.Rinf Fq (RatFunc Fq)) (hwP := hP) hMU (Q0.asIdeal.map (infEquivM Fq Mf)) hw0
  haveI := hQ.1
  have hτ' : τ ∈ (Q.comap (inclU (Places.Rinf Fq (RatFunc Fq)) hMU)).inertia (Mf ≃ₐ[RatFunc Fq] Mf) := by
    rw [hQw]
    exact inertia_map_infEquivM Fq Q0 hτ
  obtain ⟨g, hg, hgy⟩ := exists_inertia_lift hMU hτ'
  refine ⟨g, inertia_le_geo_S3 hq he hQ hg, AlgEquiv.ext fun y => Subtype.ext ?_⟩
  rw [resPt_apply, hgy y]
  rfl

end InL

end RamanujanPetersson.AuxSheaf

end

end


