-- Prove2me | Definitions.hex_75.hex_c5.Def_RPLib_FX_Lisse2D_172
-- name    : RPLib_FX_Lisse2D_172
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:00:03.525567+00:00
-- url     : https://prove2.me/theorems/75c5ec53-857b-5aea-a8e6-8f02d6619666
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 172
-- statement:
--   File 172 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_GosCnt`: S4-EtOrth, part 13 (COUNT, C3-C5 over `𝔽_l`): `h¹_c = (N - 1) · cod` for every representation of the AS group
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_35.hex_af.Def_RPLib_FX_Lisse2D_171

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 172

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_GosCnt`: S4-EtOrth, part 13 (COUNT, C3-C5 over `𝔽_l`): `h¹_c = (N - 1) · cod` for every representation of the AS group
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_GosCnt =====
section

/-!
# S4-EtOrth, part 13 (COUNT, C3-C5 over `𝔽_l`): `h¹_c = (N - 1) · cod` for every representation of the AS group

With part 13a (`finrank_h2c_of_geo`) and part 13b (`swanQ_as`). **`finrank_h1c_as`**: if `π₁^geo` surjects onto
`Gal(M_f/K)` (geometric fullness, part 12), then for every finite `𝔽_l`-representation `τ` of `Gal(M_f/K)`,
`dim H¹_c(τ ∘ π) = (N - 1) (dim M - dim M^{Gf})` (from `gos_A1`, `swanQ_eq_swanInf`, `swanInf_as`).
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

open Classical in
/-- **COUNT over `𝔽_l`**: given geometric fullness, `dim H¹_c(τ ∘ π) = (N - 1)(dim M - dim M^{Gf})`. -/
theorem finrank_h1c_as {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] [Fact (l ^ 1).Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {M : Type} [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Module.Finite (ZMod (l ^ 1)) M]
    (τ : Representation (ZMod (l ^ 1)) (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) M) :
    Module.finrank (ZMod (l ^ 1)) (H1c (τ.comp (asPi Fq f)) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
        (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) =
      (N - 1) * (Module.finrank (ZMod (l ^ 1)) M - Module.finrank (ZMod (l ^ 1)) (invariants τ)) := by
  obtain ⟨φ, hφ⟩ := exists_frobLift (constField_rat Fq) hq he
  have Q0 := Classical.choice (nonempty_infPlace Fq (asMf Fq f))
  have hg := gos_A1 Fq hq he (asMf_mem Fq f) (asMf_le Fq f) (asPi Fq f) (asPi_eq_one_iff Fq f)
    (isOpen_ker_asPi Fq f) (asPi_surjective Fq f) hφ l hlq τ Q0
  rw [swanQ_as Fq f h τ Q0] at hg
  letI := invCardAs Fq f h l hlq
  exact count_alg hg (finrank_h2c_of_geo τ (asPi Fq f) _ hgeo) (Submodule.finrank_le _) h.one_le

end AS

end RamanujanPetersson.EtOrth

end

end


