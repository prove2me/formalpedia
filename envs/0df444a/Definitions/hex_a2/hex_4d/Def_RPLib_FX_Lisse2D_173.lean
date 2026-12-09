-- Prove2me | Definitions.hex_a2.hex_4d.Def_RPLib_FX_Lisse2D_173
-- name    : RPLib_FX_Lisse2D_173
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:09:51.059253+00:00
-- url     : https://prove2.me/theorems/a24df541-b1d3-5fbe-9f15-3728246194ab
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 173
-- statement:
--   File 173 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
--   * `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_75.hex_c5.Def_RPLib_FX_Lisse2D_172

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 173

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
* `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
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

/-- For `N = 1`: `H¹_c(τ ∘ π) = 0` for every finite `𝔽_l`-representation `τ` of the AS group. -/
theorem subsingleton_h1c_as_one {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) 1)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    (Q : Type) [AddCommGroup Q] [Module (ZMod (l ^ 1)) Q] [Module.Finite (ZMod (l ^ 1)) Q]
    (τ : Representation (ZMod (l ^ 1)) (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) Q) :
    Subsingleton (H1c (τ.comp (asPi Fq f)) (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (bdryInf Fq (RatFunc Fq)).inertia) := by
  classical
  haveI : Fact (l ^ 1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  haveI := finite_h1c_gos Fq (RatFunc Fq) hq he l hlq (asMf_mem Fq f) (asMf_le Fq f) (asPi Fq f)
    (asPi_eq_one_iff Fq f) (isOpen_ker_asPi Fq f) τ
  have h0 := finrank_h1c_as Fq f hq he h hgeo l hlq τ
  rw [Nat.sub_self, zero_mul] at h0
  exact Module.finrank_zero_iff.1 h0

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_CntA =====
section

/-!
# S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module

For the Artin-Schreier cover of `f` with `π₁^geo ↠ Gal(M_f/K)` and `ψ : 𝔽_q → Λ` with `ψ a - 1` a unit:
**`asRepW`** (`g ↦ ψ(val g)` acting by scalars on a `Λ`-module `W`), **`subsingleton_h2c_asRepW`** (`H²_c = 0`),
**`cx1_surjective_asRepW`** (the cone differential is onto: `H2K ≅ H²_c = 0` by `h2Equiv_lisse`) and
**`card_h1c_asRepW_l`** (`|H¹_c| = |W|^(N-1)` for `W` killed by `l`, from `finrank_h1c_as`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a PerfectCx

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

set_option maxHeartbeats 1000000 in
/-- **The count over `𝔽_l`**: `|H¹_c(W ⊗ L_ψ(f))| = |W|^(N-1)` for a `Λ`-module `W` killed by `l`. -/
theorem card_h1c_asRepW_l {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
    (hψ : ∃ a, IsUnit (ψ a - 1)) (W : Type) [AddCommGroup W] [Module Λ W] [Module (ZMod (l ^ 1)) W]
    [Module.Finite (ZMod (l ^ 1)) W] :
    Nat.card (H1c ((asRepW Fq f h ψ W).comp (asPi Fq f))
      (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia) =
      Nat.card W ^ (N - 1) := by
  classical
  haveI : Fact (l ^ 1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨σ, hσ⟩ : ∃ σ : asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f, h.val σ = a :=
    (h.val_bijective (Classical.choice (nonempty_infPlace Fq (asMf Fq f)))).2 a
  set τ : Representation (ZMod (l ^ 1)) (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) W :=
    toZModRep (n := l ^ 1) (toIntRep (asRepW Fq f h ψ W)) with hτ
  have hinv : invariants τ = ⊥ := by
    refine eq_bot_iff.2 fun w hw => (Submodule.mem_bot _).2 ?_
    have h1 : ψ (h.val σ) • w = w := hw σ
    rw [hσ] at h1
    refine ha.smul_left_cancel.1 ?_
    rw [smul_zero, sub_smul, one_smul, h1, sub_self]
  haveI := finite_h1c_gos Fq (RatFunc Fq) hq he l hlq (asMf_mem Fq f) (asMf_le Fq f) (asPi Fq f)
    (asPi_eq_one_iff Fq f) (isOpen_ker_asPi Fq f) τ
  have h0 := finrank_h1c_as Fq f hq he h hgeo l hlq τ
  rw [hinv, finrank_bot, Nat.sub_zero] at h0
  rw [card_h1c_congr _ _ ((asRepW Fq f h ψ W).comp (asPi Fq f)) (τ.comp (asPi Fq f)) fun _ _ => rfl,
    Module.natCard_eq_pow_finrank (K := ZMod (l ^ 1)), h0,
    Module.natCard_eq_pow_finrank (K := ZMod (l ^ 1)) (V := W), ← pow_mul, mul_comm]

end AS

end RamanujanPetersson.EtOrth

end

end


