-- Prove2me | Definitions.hex_de.hex_d7.Def_RPLib_FX_AuxSheaf_010
-- name    : RPLib_FX_AuxSheaf_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:46:55.146947+00:00
-- url     : https://prove2.me/theorems/ded75a0c-228d-5698-b137-64ece1f98414
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 010
-- statement:
--   File 010 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AuxSheaf_Fib`: S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)
--   * `S4.Def_RP_AuxSheaf_K6c`: S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9e.hex_bc.Def_RPLib_FX_AuxSheaf_008

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 010

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AuxSheaf_Fib`: S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)
* `S4.Def_RP_AuxSheaf_K6c`: S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AbsWild_PEl =====
section

/-!
# S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`

* `mem_lower_one_of_pow_eq_one` (generic `Swan.LocData G L` with `CharP L p`): if `σ ^ (p ^ a) = 1` then
  `σ ∈ G_1`. Proof: `σ ϖ = u ϖ` with `v u ≥ 0`; `σ` acts trivially on integral elements mod `𝔭` (`res`), so
  `v(σ^n ϖ - u^n ϖ) ≥ 2`; at `n = p^a` this gives `v((1 - u)^(p^a)) ≥ 1`, so `v(1 - u) ≥ 1` and
  `v(σ ϖ - ϖ) ≥ 2`.
* `mem_W_of_pow`: `σ ∈ inertia Q_L`, `σ ^ (p ^ a) = 1` ⇒ `σ ∈ W L Q`;
  `exists_pow_eq_one_of_mem_W`: every `τ ∈ W L Q` has `τ ^ (p ^ b) = 1` (`|W L Q|` is a power of `p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section GenPEl

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)

/-- **`p`-elements are wild**: `σ ^ (p ^ a) = 1` ⇒ `σ ∈ G_1`. -/
theorem mem_lower_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] [CharP L p] {σ : G} {a : ℕ}
    (hσ : σ ^ (p ^ a) = 1) : σ ∈ D.ramFn.lower 1 := by
  have h1 := v_pow_smul_sub_unit D σ (p ^ a)
  have hu0 : 0 ≤ D.v (σ • D.ϖ * D.ϖ⁻¹) := v_unit_nonneg D σ
  set u := σ • D.ϖ * D.ϖ⁻¹ with hu
  have huϖ : σ • D.ϖ = u * D.ϖ := by rw [hu, inv_mul_cancel_right₀ D.ϖ_ne_zero]
  rw [hσ, one_smul] at h1
  have e1 : D.ϖ - u ^ (p ^ a) * D.ϖ = (1 - u) ^ (p ^ a) * D.ϖ := by
    rw [sub_pow_char_pow, one_pow]; ring
  rw [e1, D.v.map_mul, D.v.map_pow, D.v_ϖ] at h1
  have h2 : 1 ≤ (p ^ a) • D.v (1 - u) := (WithTop.add_le_add_iff_right WithTop.one_ne_top).1 h1
  have h3 : 0 ≤ D.v (1 - u) := le_trans (le_min (by rw [D.v.map_one]) hu0) (D.v.map_sub _ _)
  have h4 : 1 ≤ D.v (1 - u) := by
    by_contra hlt0
    have hlt := not_le.mp hlt0
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hz] at hlt h3 h2
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h3
    have hz1 : z < 1 := by exact_mod_cast hlt
    have hz : z = 0 := by omega
    rw [hz, WithTop.coe_zero, smul_zero] at h2
    have h5 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by exact_mod_cast h2
    have := WithTop.coe_le_coe.1 h5
    omega
  have h5 : 1 + 1 ≤ D.v (σ • D.ϖ - D.ϖ) := by
    rw [huϖ, show u * D.ϖ - D.ϖ = (u - 1) * D.ϖ by ring, D.v.map_mul, D.v_ϖ, D.v.map_sub_swap]
    exact add_le_add h4 le_rfl
  rw [Swan.RamFn.mem_lower, D.ramFn_i]
  exact Swan.LocData.natCast_le_toENat (n := 1 + 1) (by rw [Nat.cast_add, Nat.cast_one]; exact h5)

end GenPEl

section Spec

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AuxSheaf_Fib =====
section

/-!
# S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)

* `fibPullIso`: `fibSec^* pr_T^* M ≅ M`;
* **`fibFamIsoF`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* M) ≅ M ⊗ L_ψ(f)` when `fibSec^* Fn = f`;
* **`auxStalkL`**: at a `K`-rational geometric point `s`, `(R^q pr_! (L_ψ(Fn) ⊗ pr_T^* M))_s ≃ₗ[Λ] H^q_c(A^1_K, M ⊗ L_ψ(f))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.Lisse2D

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (s : GeomPt S) [IsIso (s.pt ≫ gS)]

/-- **The fibre of the family sheaf for general `M`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* M) ≅ M ⊗ L_ψ(f)` when
`fibSec^* Fn = f`. -/
def fibFamIsoF (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (f : K[X])
    (hFn : (fibSec K gS s).appTop.hom Fn = γA K[X] f) (M : EtSh Λ (A1 K)) :
    (pull (fibSec K gS s) Λ).obj (famSh Fq K Λ ψ gS Fn M) ≅
      M ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) :=
  pullTensIsoGen Λ (fibSec K gS s) _ _ ≪≫
    tensorIso (pullLpsiIso Fq Λ ψ (fibSec K gS s) (ιP Fq K gS) Fn ≪≫
        lpsiCongr Fq Λ ψ (fibSec_ιP Fq K gS s) hFn)
      (fibPullIso K Λ gS s M) ≪≫
    tensSw _ _

variable (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **Stalks of `R^q pr_!` of the family sheaf**: `(R^q pr_! (L_ψ(Fn) ⊗ pr_T^* M))_s ≃ₗ[Λ] H^q_c(A^1_K, M ⊗ L_ψ(f))`
at a `K`-rational geometric point `s` with `fibSec^* Fn = f`. -/
def auxStalkL (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (f : K[X])
    (hFn : (fibSec K gS s).appTop.hom Fn = γA K[X] f) (M : EtSh Λ (A1 K)) (q : ℕ) :
    ToType ((s.stalkF Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj (famSh Fq K Λ ψ gS Fn M))) ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ (M ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f)) q :=
  (rshriekStalkA1L K Λ p l hl m hΛ gS s _ q).trans
    (hcIsoL Λ (A1.cpt K) (fibFamIsoF Fq K Λ ψ gS s Fn f hFn M) q)

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_K6c =====
section

/-!
# S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)

On `A^2_K = Spec K[z₀, z₁]` (`K` algebraically closed, algebraic over `F_q`), with `pr : A^1_T × A^2 ⟶ A^2` and
`G_q := R^q pr_! (pr_T^* F ⊗ L_ψ(T^N + z₀·T + z₁·T^e))` (`e < N`, `p ∤ N`; Katz's `G` is `e = 2`, or `e = 3` in
characteristic 2) for a lisse `F` on `A^1_K` with free closed stalks and all `∞`-breaks `< N` (`UpperTriv K F N`):
* **`auxR_zero`**, **`auxR_two`**, **`auxR_add_three`**: `G_0 = 0`, `G_2 = 0` (S4-EtH2-W f3 on every fibre
  `F ⊗ L_ψ(f_ab)`), `G_q = 0` for `q ≥ 3`;
* **`auxR_stalk_basis`**: given the fibrewise count `K4C` (`H^1_c(A^1_K, F ⊗ L_ψ(f_ab))` free of rank `r` at every
  `(a, b) ∈ K^2`), the stalk of `G_1` at every `K`-rational point is free of rank `r`;
* **`auxR_isLisse`**: `G_1` is lisse (S4-EtFinite LISSE-SURF, line hypothesis S4-EtOrth FOV-LINE (b) `fovLine_K6`);
* **`k6_of_count`**: the K6 bundle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtH2W

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)

variable (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

include p hl hΛ' in
/-- **Free stalks of rank `r`** of `G_1` at every `K`-rational geometric point, from the fibrewise count. -/
theorem auxR_stalk_basis (F : EtSh Λ (A1 K)) (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r)
    (s : GeomPt (AnP K 2)) [IsIso (s.pt ≫ AnP.toSpecK K 2)] :
    Nonempty (Module.Basis (Fin r) Λ ((s.stalkF Λ).obj (auxR Fq K Λ ψ F N e 1))) := by
  obtain ⟨a, ha⟩ := exists_fibSec_liftP K (AnP.toSpecK K 2) s (zc K 0)
  obtain ⟨b, hb⟩ := exists_fibSec_liftP K (AnP.toSpecK K 2) s (zc K 1)
  have hf := fibSec_famFn K (AnP.toSpecK K 2) s (X ^ N) X (X ^ e) (zc K 0) (zc K 1) a b ha hb
  obtain ⟨B⟩ := hK a b
  exact ⟨B.map (auxStalkL Fq K Λ ψ (AnP.toSpecK K 2) s p l hl m (smul_eq_zero_of_cast hΛ') _ _ hf F 1).symm⟩

end RamanujanPetersson.AuxSheaf

end

end


