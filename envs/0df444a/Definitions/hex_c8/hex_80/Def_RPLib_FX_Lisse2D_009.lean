-- Prove2me | Definitions.hex_c8.hex_80.Def_RPLib_FX_Lisse2D_009
-- name    : RPLib_FX_Lisse2D_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:40:01.603254+00:00
-- url     : https://prove2.me/theorems/c8805c47-674f-5086-b038-2fd2491fab25
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 009
-- statement:
--   File 009 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_BlockCov`: S4-Lefschetz, L3f2a: block data in the `Rfin` chart
--   * `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
--   * `S4.Def_RP_Lefschetz_BlockTr`: S4-Lefschetz, L3b: traces over a block decomposition
--   * `S4.Def_RP_Lefschetz_BlockAlg`: S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`
--   * `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_29.hex_51.Def_RPLib_FX_Lisse2D_005

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 009

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_BlockCov`: S4-Lefschetz, L3f2a: block data in the `Rfin` chart
* `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
* `S4.Def_RP_Lefschetz_BlockTr`: S4-Lefschetz, L3b: traces over a block decomposition
* `S4.Def_RP_Lefschetz_BlockAlg`: S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`
* `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- **`H^n_c(U, G) ≃ H^n(P¹, j_! G)`** for the compactification `P1.cptOf j`. -/
def P1.hcLshEquiv (G : EtSh Λ U) (n : ℕ) :
    (P1.cptOf j).Hc Λ Set.univ G n ≃+ H Λ ((lsh j Λ).obj G) n :=
  (closedH Λ (P1.cptOf j).i _ n).trans (Hiso Λ ((lsh j Λ).mapIso (cutUnivIso G)) n)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_Lefschetz_BlockGrp =====
section

/-!
# S4-Lefschetz, L3d3a: the block subgroup `H_ω`

For `g` whose inverse acts on constants as `x ↦ x ^ (q ^ m)` (e.g. `g = c0⁻¹ (φ⁻¹)^m`, `ginv_apply`), a finite
quotient `π : π₁ → Gf` and a primitive `((q^m)^|Gf| - 1)`-th root of unity `ζ` in `K_U`:
`blkH π g ζ hζ = {x | ∃ k : ℤ, π x = π g ^ k ∧ x ζ = g ^ k ζ}` is an open subgroup (`isOpen_blkH`) containing `g`
(`g_mem_blkH`) with `blkH ⊓ π₁^geo = π₁^geo ⊓ ker π` (`mem_blkH_geo_iff`), and it fixes `𝔽_{q^m}` (`blkH_fix`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh GalCover

section BlockGrp

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- Two automorphisms that agree on a primitive root `ζ` agree on every conjugate `τ ζ`. -/
theorem agree_apply_of_prim {ζ : maxUnram A K} {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    {σ ρ : Pi1 A K} (h : σ ζ = ρ ζ) (τ : Pi1 A K) : σ (τ ζ) = ρ (τ ζ) := by
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  rw [← hi, map_pow, map_pow, h]

/-- A primitive `(Q - 1)`-th root of unity satisfies `ζ ^ Q = ζ`. -/
theorem prim_pow_fix {L : Type} [Field L] {ζ : L} {Q : ℕ} (hQ : 1 ≤ Q) (hζ : IsPrimitiveRoot ζ (Q - 1)) :
    ζ ^ Q = ζ :=
  calc ζ ^ Q = ζ ^ (Q - 1 + 1) := by rw [Nat.sub_add_cancel hQ]
  _ = ζ := by rw [pow_succ, hζ.pow_eq_one, one_mul]

variable {Gf : Type} [Group Gf] (g : Pi1 A K) (ζ : maxUnram A K)

/-- `g ^ k ζ = ζ` forces `(g⁻¹) ^ |k| ζ = ζ`. -/
theorem gpow_fix_natAbs (k : ℤ) (h : (g ^ k) ζ = ζ) : (g⁻¹ ^ k.natAbs) ζ = ζ := by
  have h' : (g ^ (-k)) ζ = ζ := by
    conv_lhs => rw [← h]
    rw [← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk, zpow_neg, zpow_natCast, ← inv_pow] at h'
    exact h'
  · rw [hk, zpow_neg, zpow_natCast, ← inv_pow] at h
    exact h

/-- `ζ ^ (Q ^ n) = ζ` for a primitive `(Q^r - 1)`-th root forces `r ∣ n`. -/
theorem dvd_of_pow_fix {L : Type} [Field L] {ζ : L} {Q r n : ℕ} (hQ : 2 ≤ Q) (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ (Q ^ r - 1)) (h : ζ ^ (Q ^ n) = ζ) : r ∣ n := by
  have hQr : 2 ≤ Q ^ r := le_trans hQ (Nat.le_self_pow hr.ne' Q)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : ζ ^ (Q ^ n - 1) = 1 := by
    have e : ζ ^ (Q ^ n - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), h, one_mul]
    exact mul_right_cancel₀ hζ0 e
  have h2 : Q ^ r - 1 ∣ Q ^ n - 1 := (hζ.pow_eq_one_iff_dvd _).1 h1
  have h3 : Nat.gcd (Q ^ r - 1) (Q ^ n - 1) = Q ^ r - 1 := Nat.gcd_eq_left h2
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h3
  have h4 : Q ^ Nat.gcd r n = Q ^ r := by
    have a1 := Nat.one_le_pow (Nat.gcd r n) Q (by omega)
    have a2 := Nat.one_le_pow r Q (by omega)
    generalize Q ^ Nat.gcd r n = X at *
    generalize Q ^ r = Y at *
    omega
  have h5 : Nat.gcd r n = r := Nat.pow_right_injective hQ h4
  rw [← h5]
  exact Nat.gcd_dvd_right r n

end BlockGrp

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

variable {F L : Type} [Field F] [Field L] [Algebra F L]

/-- Generic in `S T` (a `rfl` at `S, T = maxUnram ..` makes the kernel unfold `maxUnram`: deterministic timeout). -/
theorem equivOfEq_symm_coe {S T : IntermediateField F L} (h : S = T) (x : T) :
    (((IntermediateField.equivOfEq h).symm x : S) : L) = (x : L) := by
  subst h
  rfl

theorem autCongr_equivOfEq_coe {S T : IntermediateField F L} (h : S = T) (τ : S ≃ₐ[F] S) (x : T) :
    (((IntermediateField.equivOfEq h).autCongr τ x : T) : L) =
      ((τ ((IntermediateField.equivOfEq h).symm x) : S) : L) := by
  subst h
  rfl

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCov =====
section

/-!
# S4-Lefschetz, L3f2a: block data in the `Rfin` chart

`coind_triv_eq_one` / `isOpen_ker_coind_triv`: the coinduced trivial representation from an open subgroup of a compact
group has open kernel. `isLocalRing_zmod_pow`: `ℤ/l^n` is local. `exists_block_c0`: a fixed block gives
`ψ^m = c0 g` with `c0 ∈ Γ`, `π g = a γ⁻¹ a⁻¹`. `exists_blockCover`: for `g = c0⁻¹ φ⁻¹^m` the cover `E` with
`#k'_E = q^m`, a Frobenius lift `σ` of `E` with `thetaE σ = g⁻¹`, and `x ∈ range thetaE ↔ π x = 1` on `Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh Representation

section CoindKer

variable {k G' : Type} [CommRing k] [Group G'] (U : Subgroup G') (σH : Representation k U k) (hσ : ∀ h, σH h = 1)

include hσ in
theorem coind_triv_eq_one (x : G') (hx : ∀ y : G', y * x * y⁻¹ ∈ U) : coind U.subtype σH x = 1 := by
  ext f y
  show (f : G' → k) (y * x) = (f : G' → k) y
  have h1 := (Representation.mem_coindV _ _ _).1 f.2 ⟨y * x * y⁻¹, hx y⟩ y
  rw [hσ, Module.End.one_apply] at h1
  rw [← h1]
  simp

end CoindKer

/-- `ℤ/l^n` is a local ring. -/
theorem isLocalRing_zmod_pow (l n : ℕ) (hl : l.Prime) (hn : 0 < n) : IsLocalRing (ZMod (l ^ n)) := by
  have : Fact (1 < l ^ n) := ⟨Nat.one_lt_pow hn.ne' hl.one_lt⟩
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [← ZMod.natCast_zmod_val a]
  by_cases h : l ∣ a.val
  · right
    apply IsNilpotent.isUnit_one_sub
    refine ⟨n, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd h n
  · left
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hl hn).2 h

/-- A fixed block gives the factorisation `ψ^m = c0 g`. -/
theorem exists_block_c0 {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) {a γ : Gf} {ψm : G}
    (hfix : π ψm * a * γ * a⁻¹ ∈ Γ.map π) :
    ∃ c0 ∈ Γ, ψm = c0 * (c0⁻¹ * ψm) ∧ π (c0⁻¹ * ψm) = a * γ⁻¹ * a⁻¹ := by
  obtain ⟨c0, hc0, hπc0⟩ := hfix
  refine ⟨c0, hc0, by group, ?_⟩
  rw [map_mul, map_inv, hπc0]
  group

section BlockCover

end BlockCover

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ConeMapG =====
section

/-!
# S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients

Two ambients `A`, `B` (topological groups), `Γ ≤ A`, `Γ' ≤ B`, boundary subgroups `I`, `I'`, and continuous homs
`φ : Γ' → Γ`, `φs s : Γ' ⊓ I' s → Γ ⊓ I s`. A linear map `q : M → N` with `q (ρ (φ x) m) = σ x (q m)` induces
* `zPull`: `Z¹(Γ; M) → Z¹(Γ'; N)`, `c ↦ q ∘ c ∘ φ`; `K1pull`, `K2pull` on the cone terms;
* `cx0_pull`, `cx1_pull`: naturality with the cone differentials;
* `frob0_pull`, `frob1_pull`, `frob2_pull`: `Q ∘ (f ∘ Frob_ψ) = (f' ∘ Frob_ψ') ∘ Q'` when
  `q ∘ f ∘ ρ ψ = f' ∘ σ ψ' ∘ q'` on coefficients (and `φ` matches the conjugations and correcting elements);
* `zPull_comp` (rfl), `zPull_eq_id`, `zPull_sum` and the `K1`/`K2` versions, for block idempotents.
Same-ambient use: `A = B`, `φ = id` (block idempotents `e_ω`, only `Γ`-equivariant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh

section Pull

variable {k : Type} [CommRing k] {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k A M) (σ : Representation k B N)

/-- Pull a cocycle back along a continuous hom `φ : Δ' → Δ` and push its values along `q`. -/
def zPull {Δ : Subgroup A} {Δ' : Subgroup B} (φ : Δ' →* Δ) (hφ : Continuous φ) (q : M →ₗ[k] N)
    (hq : ∀ (x : Δ') (m : M), q (ρ (φ x : A) m) = σ (x : B) (q m)) : Z1 ρ Δ →ₗ[k] Z1 σ Δ' where
  toFun c := ⟨fun x => q ((c : Δ → M) (φ x)), (mem_Z1 σ Δ' _).2
    ⟨(((mem_Z1 ρ Δ _).1 c.2).1.comp_continuous hφ).comp q, fun x y => by
      show q ((c : Δ → M) (φ (x * y))) = q ((c : Δ → M) (φ x)) + σ (x : B) (q ((c : Δ → M) (φ y)))
      rw [map_mul, ((mem_Z1 ρ Δ _).1 c.2).2, map_add, hq]⟩⟩
  map_add' c d := Subtype.ext (funext fun x => by
    show q ((c : Δ → M) (φ x) + (d : Δ → M) (φ x)) = q ((c : Δ → M) (φ x)) + q ((d : Δ → M) (φ x))
    exact map_add _ _ _)
  map_smul' r c := Subtype.ext (funext fun x => by
    show q (r • (c : Δ → M) (φ x)) = r • q ((c : Δ → M) (φ x))
    exact map_smul _ _ _)

end Pull

section Ids

end Ids

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockTr =====
section

/-!
# S4-Lefschetz, L3b: traces over a block decomposition

Pure linear algebra over a commutative ring `R`, on a free finite module `V`.
* `trace_eq_sum_blocks`: for a family of endomorphisms `P ω` summing to `1`, `tr f = Σ_ω tr (P ω * f)`;
* `trace_block_eq_zero`: if the `P ω` are orthogonal idempotents and `f` moves block `ω` to block `s ω`
  (`P (s ω) * f = f * P ω`), then a block that is not fixed by `s` contributes `0`;
* `trace_eq_sum_fixed` (headline): `tr f = Σ_{ω, s ω = ω} tr (P ω * f)`;
* `trace_transfer`: if `q : V → W`, `j : W → V` with `q ∘ j = id` and `q ∘ op = g ∘ q`, then
  `tr (j ∘ q ∘ op) = tr g`; `trace_block_transfer` is the same with `P ω = j ∘ q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

section BlockTr

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_eq_sum_blocks (P : ι → Module.End R V) (hsum : ∑ ω, P ω = 1) (f : Module.End R V) :
    LinearMap.trace R V f = ∑ ω, LinearMap.trace R V (P ω * f) := by
  rw [← map_sum, ← Finset.sum_mul, hsum, one_mul]

theorem trace_block_eq_zero (P : ι → Module.End R V)
    (hP : ∀ ω ω', P ω * P ω' = if ω = ω' then P ω else 0) (f : Module.End R V) (s : ι ≃ ι)
    (hf : ∀ ω, P (s ω) * f = f * P ω) (ω : ι) (hω : s.symm ω ≠ ω) :
    LinearMap.trace R V (P ω * f) = 0 := by
  have h1 : P ω * f = f * P (s.symm ω) := by
    have h := hf (s.symm ω)
    rwa [Equiv.apply_symm_apply] at h
  have h2 : P ω * P ω = P ω := by simpa using hP ω ω
  have h3 : P (s.symm ω) * P ω = 0 := by simpa [hω] using hP (s.symm ω) ω
  calc LinearMap.trace R V (P ω * f) = LinearMap.trace R V (P ω * (f * P (s.symm ω))) := by
        rw [← h1, ← mul_assoc, h2]
    _ = LinearMap.trace R V ((f * P (s.symm ω)) * P ω) :=
        LinearMap.trace_mul_comm (R := R) (M := V) (P ω) (f * P (s.symm ω))
    _ = 0 := by rw [mul_assoc, h3, mul_zero, map_zero]

variable {W : Type*} [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]

/-- Trace transfer through a retraction: `q ∘ j = id`, `q ∘ op = g ∘ q`. -/
theorem trace_transfer (q : V →ₗ[R] W) (j : W →ₗ[R] V) (hqj : q ∘ₗ j = LinearMap.id)
    (op : Module.End R V) (g : Module.End R W) (hop : q ∘ₗ op = g ∘ₗ q) :
    LinearMap.trace R V (j ∘ₗ q ∘ₗ op) = LinearMap.trace R W g := by
  have h := LinearMap.trace_comp_comm' (R := R) (M := W) (N := V) (f := j) (g := q ∘ₗ op)
  rw [← h, hop, LinearMap.comp_assoc, hqj, LinearMap.comp_id]

end BlockTr

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockAlg =====
section

/-!
# S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`

Pure algebra. For a subgroup `P` of a group `Gf`, the blocks are the right cosets `P x`
(`Blk P`, the quotient by `QuotientGroup.rightRel P`), and `eB P ω` is the coefficient projection of
`Λ[Gf]` onto the block `ω`.
* `sum_eB`, `eB_mul`: the `eB P ω` are orthogonal idempotents summing to `1`;
* `eB_left`: left multiplication by `single p 1`, `p ∈ P`, commutes with every `eB P ω`;
* `blkShift`, `eB_shift`: for `u` normalizing `P`, `F ↦ single u 1 * F * single v 1` maps block `ω`
  to block `blkShift P u v hu ω` (the block of `u x v`);
* `blkShift_fixed_iff`: the block of `a` is fixed iff `u * a * v * a⁻¹ ∈ P`.
-/

set_option autoImplicit false

universe u

namespace RamanujanPetersson
namespace Lefschetz

open MonoidAlgebra

section BlockAlg

variable {Λ : Type*} [CommRing Λ] {Gf : Type u} [Group Gf] (P : Subgroup Gf)

/-- The blocks: the right cosets `P x` of `P` in `Gf`. -/
def Blk : Type u := Quotient (QuotientGroup.rightRel P)

/-- The block `P x` of `x`. -/
def blk (x : Gf) : Blk P := Quotient.mk (QuotientGroup.rightRel P) x

instance [Finite Gf] : Finite (Blk P) := Quotient.finite _

noncomputable instance [Finite Gf] : Fintype (Blk P) := Fintype.ofFinite _

noncomputable instance : DecidableEq (Blk P) := Classical.decEq _

theorem blk_surjective : Function.Surjective (blk P) := Quotient.mk_surjective

end BlockAlg

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockIso =====
section

/-!
# S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module

Generic groups. `π : G →* Gf`, subgroups `Γ ≤ G'` and `H` of `G` with `H ∩ Γ = Γ ∩ ker π` (`hHΓ`) and
`G' = H Γ` (`hcov`: every `y ∈ G'` has some `c ∈ Γ` with `y c⁻¹ ∈ H`). `P := π(Γ)`, block `ω = P a`.
`N = coindV (H.subgroupOf G').subtype σH` for a trivial `σH`: functions `f : G' → Λ` with `f (h y) = f y`.
* `kap π hcov y = π c` for any `c ∈ Γ` with `y c⁻¹ ∈ H` (`kap_eq`), `kap_mul_left`, `kap_mul_right`;
* `qB : Λ[Gf] → N`, `qB F y = F.coeff ((kap y)⁻¹ a)`; `jB : N → Λ[Gf]`;
* `qB_jB : qB (jB f) = f`, `jB_qB : jB (qB F) = eB P (blk P a) F`;
* `qB_left`: `qB (single (π x) 1 * F) = coind x (qB F)` for `x ∈ Γ`;
* `qB_frob`: if `ψ = c0 g` (`c0 ∈ Γ`, `g ∈ H`, `π g = a γ⁻¹ a⁻¹`) then
  `qB (single (π ψ) 1 * F * single γ 1) = coind ψ (qB F)`;
* `map_mem_normalizer`: `π x` normalizes `π(Γ)` for `Γ` normal.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open MonoidAlgebra Representation

section BlockIso

variable {k : Type*} [CommRing k] {Gf : Type} [Group Gf] {G : Type} [Group G]
  (π : G →* Gf) {Γ H G' : Subgroup G}

theorem map_mem_normalizer [hN : Γ.Normal] (x : G) :
    π x ∈ Subgroup.normalizer ((Γ.map π : Subgroup Gf) : Set Gf) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨x * c * x⁻¹, hN.conj_mem c hc x, by simp⟩
  · rintro ⟨c, hc, hce⟩
    refine ⟨x⁻¹ * c * x, by simpa using hN.conj_mem c hc x⁻¹, ?_⟩
    rw [map_mul, map_mul, hce, map_inv]
    group

/-- The `π`-image of the `Γ`-part of `y ∈ G' = H Γ`. -/
noncomputable def kap (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H) (y : G') : Gf :=
  π (Classical.choose (hcov y y.2))

variable (σH : Representation k (H.subgroupOf G') k)

theorem coindV_eq (hσ : ∀ h, σH h = 1) (f : coindV (H.subgroupOf G').subtype σH) {y y' : G'}
    (h : (y : G) * (y' : G)⁻¹ ∈ H) : (f : G' → k) y = (f : G' → k) y' := by
  have hm : y * y'⁻¹ ∈ H.subgroupOf G' := Subgroup.mem_subgroupOf.2 (by simpa using h)
  have h1 := (Representation.mem_coindV _ _ _).1 f.2 ⟨_, hm⟩ y'
  rw [hσ, Module.End.one_apply] at h1
  rw [← h1]
  simp

/-- A point of `Γ` (inside `G'`) over `z ∈ π(Γ)`. -/
noncomputable def yOf (hΓ : Γ ≤ G') {z : Gf} (hz : z ∈ Γ.map π) : G' :=
  ⟨Classical.choose (Subgroup.mem_map.1 hz), hΓ (Classical.choose_spec (Subgroup.mem_map.1 hz)).1⟩

end BlockIso

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCone2 =====
section

/-!
# S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup

For a block `ω = π(Γ) a` fixed by `ω ↦ π(ψ') ω γ`, the block `PB ω (PC)` is a retract of the cone `KN` of
the coinduced module `NB = coind_{H ∩ G'}^{G'} σH` over `G' ⊇ Γ`, through `QB` (built from `qB`) and `JB` (built
from `jB`), compatibly with Frobenius:
* `QB_JB : QB ∘ JB = id`, `PB_eq_JB_QB : PB ω = JB ∘ QB`, `QB_op : QB ∘ op = frobKN ∘ QB`;
* headline `trace_block_eq`: `Tr(PB ω ∘ op | PC^i) = Tr(frobKN | KN^i)`;
* `KN_projective`, `KN_finite`, `KN_free` (over a local ring): `KN^i` is a retract of `PC^i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Homs

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (G' : Subgroup G)

/-- `Γ ∩ G' → Γ` as a hom (for `Γ ≤ G'` an isomorphism). -/
def downΓh : ↥(Γ.subgroupOf G') →* ↥Γ where
  toFun y := ⟨((y : G') : G), Subgroup.mem_subgroupOf.1 y.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `(Γ ∩ G') ⊓ (I s ∩ G') → Γ ⊓ I s`. -/
def downIs (s : S) : ↥(Γ.subgroupOf G' ⊓ (I s).subgroupOf G') →* ↥(Γ ⊓ I s) where
  toFun x := ⟨((x : G') : G), Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 (Subgroup.mem_inf.1 x.2).1,
    Subgroup.mem_subgroupOf.1 (Subgroup.mem_inf.1 x.2).2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {Γ G'} (hΓ : Γ ≤ G')

/-- `Γ → Γ ∩ G'` for `Γ ≤ G'`. -/
def liftΓh : ↥Γ →* ↥(Γ.subgroupOf G') where
  toFun x := ⟨⟨x, hΓ x.2⟩, Subgroup.mem_subgroupOf.2 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `Γ ⊓ I s → (Γ ∩ G') ⊓ (I s ∩ G')` for `Γ ≤ G'`. -/
def liftIs (s : S) : ↥(Γ ⊓ I s) →* ↥(Γ.subgroupOf G' ⊓ (I s).subgroupOf G') where
  toFun x := ⟨⟨x, hΓ (Subgroup.mem_inf.1 x.2).1⟩, Subgroup.mem_inf.2
    ⟨Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.1 x.2).1, Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.1 x.2).2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end Homs

section Tri2

end Tri2

section Cone

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {H G' : Subgroup G} (σH : Representation Λ (H.subgroupOf G') Λ)

/-- The coinduced coefficient module `coind_{H ∩ G'}^{G'} σH`. -/
abbrev NB : Type := coindV (H.subgroupOf G').subtype σH

end Cone

section Free

end Free

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AGTrace =====
section

/-!
# S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`

* `qΓ ω : A_Γ → Λ`, `[F] ↦ Σ_{x ∈ ω} F_x` and `jΓ a : Λ → A_Γ`, `r ↦ r [a]`: `qΓ ω ∘ jΓ a = id` and
  `eBΓ ω = jΓ a ∘ qΓ ω` for `a ∈ ω` (`[x] = [a]` in `A_Γ` for `x, a` in one block: `mk_single_eq`).
* `aΓEquiv : A_Γ ≃ (Blk (π Γ) → Λ)`, so `A_Γ` is free and finite; `H²K` of the total cone is free and finite
  (`cokE`), and so is the retract `H²K` of the `G'`-cone (`h2Q ∘ h2J = id`, free over a local ring).
* `trace_aΓ_blk`: for `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`, `Tr(eBΓ [a] ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ) = c^m`;
  with `trace_h2_tot`: `trace_h2_tot_blk`, `Tr(h2PB [a] ∘ h2Op γ ψ^m | H²K) = c^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh MonoidAlgebra Representation

section TotC

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf]

variable (Λ Gf) in
/-- The sum of all coefficients. -/
def totC : MonoidAlgebra Λ Gf →ₗ[Λ] Λ where
  toFun F := ∑ x, F.coeff x
  map_add' F F' := by
    simp only [coeff_add, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r F := by
    simp only [coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

end TotC

section Blocks

end Blocks

section Trace

end Trace

section TotH2

end TotH2

section KN

end KN

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Euler =====
section

/-!
# S4-Lefschetz L1: Euler characteristic of traces for a three-term complex

Over a local ring, for a complex `K⁰ → K¹ → K²` of free finite modules with injective `d⁰` and free finite
cohomology `H¹ = ker d¹ / im d⁰`, `H² = coker d¹`, an endomorphism `(f⁰, f¹, f²)` of the complex satisfies
`Tr f⁰ - Tr f¹ + Tr f² = Tr(f | H²) - Tr(f | H¹)` (`euler3`). The tools: traces along a split short exact sequence
(`trace_split`), the splitting of `0 → Q → P → P ⧸ Q → 0` when `P ⧸ Q` is free (`trace_eq_restrict_add_quot`), and
freeness of such `Q` over a local ring (`sub_free_finite`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open LinearMap (trace)

noncomputable section

section Intw

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Traces agree along a linear equivalence intertwining two endomorphisms. -/
theorem trace_intw (e : V ≃ₗ[R] W) {f : V →ₗ[R] V} {g : W →ₗ[R] W} (hfg : ∀ v, e (f v) = g (e v)) :
    trace R V f = trace R W g := by
  have hg : g = e.conj f := LinearMap.ext fun w => by
    rw [LinearEquiv.conj_apply_apply, hfg, LinearEquiv.apply_symm_apply]
  rw [hg, LinearMap.trace_conj']

end Intw

section Split

variable {R : Type*} [CommRing R] {P' P P'' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup P] [Module R P]
  [AddCommGroup P''] [Module R P'']

/-- Additivity of traces along a split short exact sequence of free finite modules. -/
theorem trace_split [Module.Free R P'] [Module.Finite R P'] [Module.Free R P] [Module.Finite R P]
    [Module.Free R P''] [Module.Finite R P''] {i : P' →ₗ[R] P} {r : P →ₗ[R] P'} {π : P →ₗ[R] P''}
    {s : P'' →ₗ[R] P} (hri : r ∘ₗ i = LinearMap.id) (hπs : π ∘ₗ s = LinearMap.id)
    (hsum : i ∘ₗ r + s ∘ₗ π = LinearMap.id) {φ' : P' →ₗ[R] P'} {φ : P →ₗ[R] P} {φ'' : P'' →ₗ[R] P''}
    (h1 : φ ∘ₗ i = i ∘ₗ φ') (h2 : π ∘ₗ φ = φ'' ∘ₗ π) :
    trace R P φ = trace R P' φ' + trace R P'' φ'' := by
  have e : φ = (φ ∘ₗ i) ∘ₗ r + (φ ∘ₗ s) ∘ₗ π := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, hsum, LinearMap.comp_id]
  have t1 : trace R P ((φ ∘ₗ i) ∘ₗ r) = trace R P' φ' := by
    rw [LinearMap.trace_comp_comm', h1, ← LinearMap.comp_assoc, hri, LinearMap.id_comp]
  have t2 : trace R P ((φ ∘ₗ s) ∘ₗ π) = trace R P'' φ'' := by
    rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, hπs, LinearMap.comp_id]
  rw [e, map_add, t1, t2]

end Split

section Quot

variable {R : Type*} [CommRing R] {P : Type*} [AddCommGroup P] [Module R P] (Q : Submodule R P)

theorem mem_of_sec {s : (P ⧸ Q) →ₗ[R] P} (hs : Q.mkQ ∘ₗ s = LinearMap.id) (x : P) : x - s (Q.mkQ x) ∈ Q := by
  rw [← Submodule.Quotient.mk_eq_zero Q, Submodule.Quotient.mk_sub]
  have := LinearMap.congr_fun hs (Q.mkQ x)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at this ⊢
  rw [this, sub_self]

variable [Module.Free R (P ⧸ Q)]

theorem exists_sec : ∃ s : (P ⧸ Q) →ₗ[R] P, Q.mkQ ∘ₗ s = LinearMap.id :=
  Module.projective_lifting_property Q.mkQ LinearMap.id Q.mkQ_surjective

end Quot

section Euler

variable {R : Type*} [CommRing R] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup K2] [Module R K2] (d0 : K0 →ₗ[R] K1) (d1 : K1 →ₗ[R] K2) (hd : ∀ x, d1 (d0 x) = 0)

/-- `d⁰` with values in the cocycles `ker d¹`. -/
def d0Z : K0 →ₗ[R] LinearMap.ker d1 :=
  LinearMap.codRestrict _ d0 fun x => LinearMap.mem_ker.2 (hd x)

end Euler

end

end Lefschetz
end RamanujanPetersson


end


