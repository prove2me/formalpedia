-- Prove2me | Definitions.hex_b9.hex_6a.Def_RPLib_FX_Lisse2D_146
-- name    : RPLib_FX_Lisse2D_146
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:31:43.460386+00:00
-- url     : https://prove2.me/theorems/b96ae123-7295-5ad0-a92b-4a59f6529b0c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 146
-- statement:
--   File 146 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
--   * `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
--   * `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
--   * `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_ThetaCube_Surj`: S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
--   * `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
--   * `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
--   * `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
--   * `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Gen`: S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
--   * `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_JacFrob_PiJ0`: S4-JacFrob, part PiJ0: `π_J⁰ = mor (PhiS hk g)`
--   * `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_e1.hex_77.Def_RPLib_FX_Lisse2D_145

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 146

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
* `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
* `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
* `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_ThetaCube_Surj`: S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Gen`: S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
* `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_JacFrob_PiJ0`: S4-JacFrob, part PiJ0: `π_J⁰ = mor (PhiS hk g)`
* `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaSquare_Curve1 =====
section

/-!
# Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)

* `fe P0 e = AJ ≫ transl e : X1 → J` (`p ↦ AJ(p) · e`), `feX` its underlying scheme map, `comp_fe`, `mem_W_fe`;
* **`Dc P0 e := cpull (feX P0 e) Θ`**, a cycle on the curve `X1`; `Dc_nonneg`, `Dc_eq_zero` (support in `f_e⁻¹ W`);
* `plusX` is an open immersion (`ι2`), and `plusX ≫ f_{cE · d} = τ_d ∘ κ` (`plusX_fe`);
* **`Dc_plusX_eq_one`**: `D_e` has multiplicity exactly one at the point `plusX (kpt x)` when `e = cE · c_φ⁻¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Curve1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

variable (hg : 0 < genusFK K F)

include hg in
/-- **Support**: `D_e` vanishes off `f_e⁻¹ W`. -/
theorem Dc_eq_zero (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {y : X1 K F} (hy : feX P0 e y ∉ W P0) :
    Dc P0 e y = 0 := by
  by_cases hA : Avoid (feX P0 e) (Theta P0)
  · exact cpull_eq_zero_of _ (theta_mem_weilDivisors P0 hg) hA (isClosed_W P0).isOpen_compl hy
      (fun w hw => theta_eq_zero_of_not_mem P0 hw)
  · rw [Dc, cpull, dif_neg (fun h => hA h.2)]
    rfl

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

variable (c : (Rfin K F →ₐ[K] K) → (𝟙_ (Over (Spec (.of K))) ⟶ Jac K F))
  (hc : ∀ φ, ((Multiplicative.toAdd (jacPicEquiv K F (c φ)) : Pic0K K F) : PicK K F) =
    clsK K F (Finsupp.single (Sum.inl (ptP φ)) 1) + n0 K F • clsK K F (Finsupp.single P0 1) - thetaK K F)

include hg hc in
/-- **Multiplicity one on the curve** (T4c): `D_e` is `1` at the plus-curve point `ι2 (kpt x)` when
`e = cE · c_φ⁻¹` (`φ = ptR2 x`) and `f_e` avoids `Θ`. -/
theorem Dc_plusX_eq_one (x : R2 c0 a i0 →ₐ[K] K)
    (hA : Avoid (feX P0 (cE a i0 P0 * (c (ptR2 c0 a i0 x))⁻¹)) (Theta P0)) :
    Dc P0 (cE a i0 P0 * (c (ptR2 c0 a i0 x))⁻¹) (ι2 c0 a i0 (kpt x)) = 1 := by
  haveI := isDomain_R2 c0 a i0 x
  haveI : Nonempty (Spec (.of (R2 c0 a i0))) := ⟨kpt x⟩
  haveI := isDominant_openImm (ι2 (F := F) c0 a i0)
  have hD := theta_mem_weilDivisors P0 hg
  rw [Dc, ← cpull_comp_openImm (ι2 c0 a i0) _ hD hA, plusX_fe]
  have hA2 := avoid_comp_left (ι2 c0 a i0) _ hA
  rw [plusX_fe] at hA2
  exact cpull_kappa_eq_one P0 c0 a i0 hg c hc x hA2

end Curve1

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve4 =====
section

/-!
# Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))

* `exists_of_Zdiv_pos`: a place in the support of `Zdiv S` is a point of `S`;
* `exists_mem_X0`: if `ℓ(W0 - G + 2[v]) = 1` and that class contains the reduced divisor `Zdiv S`, then `v ∈ S`;
* `exists_R2pt`: a point `φ` of an `X0` point with `φ(x - c0) ≠ 0` is `ptR2 x` for a `K`-point `x` of a plus chart;
* `Zdiv_image_eq`, `eq_cE`: class bookkeeping (`e = cE · c_φ⁻¹`);
* **`Dc_eq_one`**: for `e` of class `[W0 - G] - (g-2)[P0]` and `q` with `1 ≤ G (kPl q)`, `D_e` is `1` at `q`
  (hypotheses: `ℓ(W0 - G + 2[kPl q]) = 1`, an `X0` point in that class, `f_e` avoids `Θ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve4

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

/-- **Multiplicity one at the points of `G`** (T4c step (B)): for `e` of class `[W0 - G] - (g-2)[P0]`
(`G ≥ 0`, `deg G = g`, `ℓ(G) = 1`) avoiding `Θ`, and a `K`-point `q` of `X1` with `1 ≤ G (kPl q)` such that
`ℓ(W0 - G + 2[kPl q]) = 1` and that class contains the divisor of an `X0` point, `D_e` is `1` at `q`. -/
theorem Dc_eq_one (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) (hG : 0 ≤ G) (hd : G.deg = genusFK K F) (h1 : ellFK K F G = 1)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (he : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - G) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1))
    (hA : Avoid (feX P0 e) (Theta P0))
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (hv : 1 ≤ G (kPl q))
    (h2 : ellFK K F (W0 - G + Finsupp.single (kPl q) 2) = 1)
    (yR : LawRing K F →ₐ[K] K)
    (hy : clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) =
      clsK K F (W0 - G + Finsupp.single (kPl q) 2)) :
    Dc P0 e (q.left (IsLocalRing.closedPoint K)) = 1 := by
  obtain ⟨c0, ψ0, hcen, hq⟩ := exists_chart0 hg q
  obtain ⟨φ, hφA, hvφ⟩ := exists_mem_X0 hW hG hd h1 hv h2 _ hy
  have hcen' : IsCenter (Sum.inl (ptP φ) : Place K F) (ψ0.comp diag1) := hvφ ▸ hcen
  have hxc : φ (xcR F c0) ≠ 0 := xcR_ne_of_isCenter c0 hcen'
  obtain ⟨t, i0, x, hx, him, ht, hti⟩ := exists_R2pt c0 yR hφA hxc
  choose c hc using fun ψ => exists_cJ P0 hg ψ
  have hq2 := eq_iota2 hcen hq t i0 x (by rw [hx, hvφ])
  have hy' : clsK K F (Zdiv (Finset.univ.image t)) =
      clsK K F (W0 - G + Finsupp.single (Sum.inl (ptP (t i0))) 2) := by
    rw [him, hti, ← hvφ]
    exact hy
  have heq : e = cE t i0 P0 * (c (ptR2 c0 t i0 x))⁻¹ := by
    rw [hx, ← hti]
    exact eq_cE hg P0 e he t ht i0 hy' c hc
  rw [hq2, heq]
  rw [heq] at hA
  exact Dc_plusX_eq_one P0 hg c0 t i0 c hc x hA

end Geom

end Curve4

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve6 =====
section

/-!
# Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)

* `ell_two_eq_one`: for `G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`, `ℓ(W0 - G + 2[v]) = 1` for every place `v`;
* `exists_cK`, `exists_c2`: the constant `K`-points of classes `[W0] - (g-2)[P0] - [Θ]` and `g[P0] - [Θ]`;
* `exists_kJ`: a `K`-point of `J` whose closed point lies in `jX0 (X0)` is `kJ yR`;
* `avoid_of_not_mem`: `e ∉ W` makes `f_e` avoid `Θ`;
* **`isGoodFor_of`**: if `e ∉ W`, `c_K e⁻¹ ∈ jX0 (X0)`, and `AJ(q)² e c_2 ∈ jX0 (X0)` whenever `f_e (q) ∈ W`, then
  `e` is good for some `G` (`IsGoodFor P0 W0 e G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve6

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Goodness from classes**: `G ≥ 0` reduced of degree `g`, `[e] = [W0 - G] - (g-2)[P0]`, `e ∉ W`, and
`AJ(q)² e c_2 ∈ jX0 (X0)` whenever `f_e (q) ∈ W`. -/
theorem isGoodFor_of_cls (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) {c2 e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hG0 : 0 ≤ G) (hd : G.deg = genusFK K F) (hred : ∀ v, G v ≤ 1)
    (he : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - G) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1))
    (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0)
    (hc : ∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F, feX P0 e (q.left (IsLocalRing.closedPoint K)) ∈ W P0 →
      ((q ≫ ajO P0) * (q ≫ ajO P0) * e * c2).left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F)) :
    IsGoodFor P0 W0 e G := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have h1 : ellFK K F G = 1 := by
    have hrr := riemannRochFK' hk hW G
    rw [hd] at hrr
    have h0 : ellFK K F (W0 - G) = 0 := by
      by_contra hne
      obtain ⟨E, hE, hcE⟩ := (one_le_ell_iff (W0 - G)).1 (by omega)
      have hex : ∃ E' : Places.Divisor K F, 0 ≤ E' ∧
          clsK K F E' = clsK K F (W0 - G + Finsupp.single P0 1) :=
        ⟨E + Finsupp.single P0 1, add_nonneg hE (Finsupp.single_nonneg.2 zero_le_one), by
          rw [clsK_add (K := K) (F := F), hcE, ← clsK_add (K := K) (F := F)]⟩
      obtain ⟨t, ht⟩ := (exists_sum_ajCls_iff hg P0 hW hd _ he P0).2 hex
      rw [ajCls_self, zero_add] at ht
      exact ha ((mem_W_iff P0 e).2 ⟨t, by rw [← ht, ofAdd_toAdd]⟩)
    omega
  refine ⟨hG0, hd, h1, hred, he, avoid_of_not_mem P0 ha,
    fun v hv => ⟨ell_two_eq_one hW hG0 hd h1 hred v, ?_⟩⟩
  obtain ⟨q, rfl⟩ := exists_kPl_eq hg P0 v
  obtain ⟨yR, hyR⟩ := exists_kJ _ (hc q ((mem_W_fe_iff hg P0 hW hG0 hd h1 e he q).2 hv))
  refine ⟨yR, ?_⟩
  have h := cls_kJ yR
  rw [hyR] at h
  simp only [_root_.map_mul, toAdd_mul, AddSubgroup.coe_add] at h
  rw [jacPicEquiv_ajO, toAdd_ofAdd, coe_ajCls, he, hc2, sub_zsmul] at h
  have h2 : (Finsupp.single (kPl q) (2 : ℤ) : Places.Divisor K F) =
      Finsupp.single (kPl q) 1 + Finsupp.single (kPl q) 1 := by
    rw [← Finsupp.single_add]
    norm_num
  rw [h2, clsK_add (K := K) (F := F), clsK_add (K := K) (F := F)]
  calc clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) =
      (clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) - thetaK K F) + thetaK K F := by abel
    _ = _ := by rw [← h]; abel

/-- **`K`-point reduction** (T4c (D)): for constants `c_K`, `c_2` of classes `[W0] - (g-2)[P0] - [Θ]` and
`g[P0] - [Θ]`, a `K`-point `e ∉ W` with `c_K e⁻¹ ∈ jX0 (X0)` and `AJ(q)² e c_2 ∈ jX0 (X0)` whenever
`f_e (q) ∈ W` is good for `G := Zdiv` of the `X0` point of `c_K e⁻¹`. -/
theorem isGoodFor_of (hg : 0 < genusFK K F) (P0 : Place K F) {W0 : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) {cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hcK : ((Multiplicative.toAdd (jacPicEquiv K F cK) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0)
    (hb : (cK * e⁻¹).left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F))
    (hc : ∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F, feX P0 e (q.left (IsLocalRing.closedPoint K)) ∈ W P0 →
      ((q ≫ ajO P0) * (q ≫ ajO P0) * e * c2).left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F)) :
    ∃ G, IsGoodFor P0 W0 e G := by
  obtain ⟨yR, hyR⟩ := exists_kJ _ hb
  refine ⟨Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))),
    isGoodFor_of_cls hg P0 hW hc2 (Zdiv_nonneg _) ?_ (Zdiv_le_one _) ?_ ha hc⟩
  · rw [deg_Zdiv, card_lawPt]
  · have h := cls_kJ yR
    rw [hyR] at h
    simp only [_root_.map_mul, map_inv, toAdd_mul, toAdd_inv, AddSubgroup.coe_add, AddSubgroup.coe_neg] at h
    rw [hcK] at h
    rw [clsK_sub]
    calc ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
        (clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F) -
          (clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F +
            -((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F)) := by abel
      _ = _ := by rw [h]; abel

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve7 =====
section

/-!
# Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)

* `kapM cK : J ⟶ J`, `e ↦ c_K e⁻¹`; `mu1 P0 : J × X1 ⟶ J`, `(e, q) ↦ AJ(q) e`; `mu2 P0 c2`, `(e, q) ↦ AJ(q)² e c_2`;
* `Bad P0 c2 := mu1⁻¹ W ∩ mu2⁻¹ (J \ jX0 (X0))`, closed in `J × X1`;
* **`Ogood P0 cK c2 := Wᶜ ∩ kapM⁻¹ (jX0 (X0)) ∩ (pr_J Bad)ᶜ`**, open (`isOpen_Ogood`: `pr_J` is closed, `X1` proper);
* **`isGoodFor_of_mem`**: every `K`-point of `Ogood` is good;
* `not_mem_image_Bad`, `mem_Ogood_of`: the converse criterion (all `K`-points `(e, q)` off `Bad`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve7

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F) (cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

/-- **Every `K`-point of `Ogood` is good.** -/
theorem isGoodFor_of_mem (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    {cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hcK : ((Multiplicative.toAdd (jacPicEquiv K F cK) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (he : e.left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2) :
    ∃ G, IsGoodFor P0 W0 e G := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := he
  refine isGoodFor_of hg P0 hW hcK hc2 e ha (by rw [pt_comp_kapM]; exact hb) fun q hq => ?_
  by_contra hn
  apply hc
  refine ⟨(lift e q).left (IsLocalRing.closedPoint K), ⟨?_, ?_⟩, ?_⟩
  · show (lift e q ≫ mu1 P0).left (IsLocalRing.closedPoint K) ∈ W P0
    rw [comp_mu1]
    exact hq
  · show (lift e q ≫ mu2 P0 c2).left (IsLocalRing.closedPoint K) ∉ Set.range (jX0 K F)
    rw [comp_mu2]
    exact hn
  · show (lift e q ≫ fst (Jac K F) (X1O K F)).left (IsLocalRing.closedPoint K) = _
    rw [lift_fst]

end Curve7

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Proj =====
section

/-!
# S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)

For an abelian variety `A` (proper integral group object over an algebraically closed field) with
factorial stalks, an endomorphism `φ`, a point `b` and an effective Weil divisor `D` whose support
avoids the image of the generic point under `φ ≫ transl b`:
* `cpull_mem_weilDivisors`: the Cartier pull-back of a Weil divisor is a Weil divisor.
* `iform_cpull_comp`: `((φ ≫ τ_b)^* D)^g = deg φ · (D^g)` (projection formula, `deg φ = 0` if not dominant).
* `iform_cpull_transl`: `((τ_b)^* D)^g = (D^g)`.
* `iform_Theta_pos`: `0 < (Θ^g)` on the Jacobian.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB RamanujanPetersson.IntersectC RamanujanPetersson.ThetaSquare

universe u

section Weil

end Weil

section Proj

end Proj

section Theta

open Polynomial
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **L42 (positivity)**: `0 < (Θ^g)`. -/
theorem iform_Theta_pos (hg : 0 < genusFK K F) (g : ℕ)
    (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
    (hg' : ∃ x : (Jac K F).left, (g : ℕ∞) ≤ Order.height x) :
    0 < iform (Jac K F) g hdim (fun _ => Theta P0) := by
  have hufd : ∀ x : (Jac K F).left, UniqueFactorizationMonoid ((Jac K F).left.presheaf.stalk x) :=
    fun x => inferInstance
  rw [iform_eq_inumZ (Jac K F) hufd g hdim _ (fun _ => theta_mem_weilDivisors P0 hg)
      (fun _ z => Theta_nonneg P0 z),
    inumZ_of (Jac K F) g hdim _ (fun _ => support_effI_Theta_ne_top P0 hg)]
  exact_mod_cast inum_pos (Jac K F) hufd hdim hg' (theta_mem_weilDivisors P0 hg)
    (support_effI_Theta_ne_top P0 hg) (hsep_Theta P0 hg)

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Deg =====
section

/-!
# S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor

* `polyEnd_one`: `1(π) = 𝟙`.
* `exists_avoid`, `cTh P0 hg φ := (φ ≫ τ_b)^* Θ` for a translate `b` whose image avoids `Θ`.
* `iform_cTh`: `(cTh φ)^g = deg φ · (Θ^g)`.
* `formTh g hdim`: the intersection form as a multilinear map (`DegPoly.formOfAdd` of `iform`).
* `hD_Th`, `hproj_Th`: the hypotheses `hD` and `hproj` of `DegPoly.degreeDataOfQuad` for
  `c G := cTh (polyEnd π G)` and `deg G := degree (polyEnd π G).left`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Poly

end Poly

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The intersection form on cycles of `J`, as a multilinear map. -/
noncomputable def formTh (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g) :
    MultilinearMap ℤ (fun _ : Fin g => AlgebraicCycle (Jac K F).left ℤ) ℤ :=
  DegPoly.formOfAdd (iform (Jac K F) g hdim) (iform_update_add (Jac K F) g hdim)

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_CubeZ =====
section

/-!
# S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`

* instances on `J ⊗ J` and `P := J ⊗ (J ⊗ J)`: integral, locally Noetherian, factorial stalks;
* `q1 q2 q3 : P ⟶ J` (projections), `cubeMap α β ga = lift α (lift β ga)`;
* `cubeZ P0 x0`: the seven-term combination of `(m_S ≫ τ_{x0})^* Θ` on `P`;
* **`cpull_cubeZ`**: `(α, β, ga)^* cubeZ = cubeC (φ ↦ (φ ≫ τ_{x0})^* Θ) α β ga` (seven `Avoid` hypotheses);
* `cpull_cubeZ_hom`: the same for homomorphisms, when `x0 ∉ W`;
* **`cubeC_mem_numKer`**: if a positive multiple of `cubeZ P0 x0` is principal on `P`, the cube relation holds
  numerically for `c φ := (φ ≫ τ_{x0})^* Θ` and all homomorphisms `α β ga`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

end General

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- The cube divisor `Σ_S ± m_S^* Θ_{x0}` on `J^3`. -/
noncomputable def cubeZ (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    AlgebraicCycle (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left ℤ :=
  pbTh P0 x0 (q1 K F * q2 K F * q3 K F) - pbTh P0 x0 (q1 K F * q2 K F) - pbTh P0 x0 (q1 K F * q3 K F) -
    pbTh P0 x0 (q2 K F * q3 K F) + pbTh P0 x0 (q1 K F) + pbTh P0 x0 (q2 K F) + pbTh P0 x0 (q3 K F)

lemma cubeZ_mem (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    cubeZ P0 x0 ∈ weilDivisors (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left := by
  exact (weilDivisors _).add_mem ((weilDivisors _).add_mem ((weilDivisors _).add_mem ((weilDivisors _).sub_mem
    ((weilDivisors _).sub_mem ((weilDivisors _).sub_mem (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _))
      (pbTh_mem P0 x0 _)) (pbTh_mem P0 x0 _)) (pbTh_mem P0 x0 _)) (pbTh_mem P0 x0 _)) (pbTh_mem P0 x0 _)

/-- Pulling `pbTh` back along `(α, β, ga)`, when `cubeMap α β ga ≫ m = φ`. -/
lemma cpull_pbTh (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (m : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F) [IsDominant (m ≫ transl (Jac K F) x0).left]
    (α β ga φ : Jac K F ⟶ Jac K F) (hφ : cubeMap α β ga ≫ m = φ)
    (hA : Avoid (φ ≫ transl (Jac K F) x0).left (Theta P0)) :
    Avoid (cubeMap α β ga).left (pbTh P0 x0 m) ∧
      cpull (cubeMap α β ga).left (pbTh P0 x0 m) = cpull (φ ≫ transl (Jac K F) x0).left (Theta P0) := by
  have hA' : Avoid ((cubeMap α β ga).left ≫ (m ≫ transl (Jac K F) x0).left) (Theta P0) := by
    rw [← Over.comp_left, ← Category.assoc, hφ]
    exact hA
  refine ⟨avoid_pullback _ _ (theta_mem_weilDivisors P0 hg) hA', ?_⟩
  rw [pbTh, ← cpull_comp _ _ (theta_mem_weilDivisors P0 hg) hA', ← Over.comp_left, ← Category.assoc, hφ]

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Sym =====
section

/-!
# S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`

* `algebraMap_generic`, **`cpull_eq_pullback`**: for a dominant map, `cpull` is `JacDivisors.pullback`;
* `negJ = (𝟙 J)⁻¹` (the inverse map), `comp_negJ : φ ≫ negJ = φ⁻¹`;
* `DTh P0 x0 := τ_{x0}^* Θ + (negJ ≫ τ_{x0})^* Θ`: Weil (`DTh_mem`), effective (`DTh_nonneg`);
* `avoid_DTh`: every homomorphism avoids `DTh P0 x0` when `x0 ∉ W`;
* **`cpull_DTh`**: `φ^* D' = (φ ≫ τ_{x0})^* Θ + (φ⁻¹ ≫ τ_{x0})^* Θ`;
* **`cpull_inv_DTh`**: `(φ⁻¹)^* D' = φ^* D'` (exact symmetry).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

end General

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

lemma DTh_nonneg (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hx0 : pt (Jac K F) x0 ∉ W P0) (z : (Jac K F).left) : 0 ≤ DTh P0 x0 z := by
  have hT := theta_mem_weilDivisors P0 hg
  rw [DTh, ← cpull_eq_pullback _ hT (avoid_one_transl P0 x0 hx0),
    ← cpull_eq_pullback _ hT (avoid_negJ_transl P0 x0 hx0)]
  exact add_nonneg (cpull_nonneg _ hT (avoid_one_transl P0 x0 hx0) z fun w _ _ => Theta_nonneg P0 w)
    (cpull_nonneg _ hT (avoid_negJ_transl P0 x0 hx0) z fun w _ _ => Theta_nonneg P0 w)

/-- **`φ^* D'`** splits into the two translates. -/
theorem cpull_DTh (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hx0 : pt (Jac K F) x0 ∉ W P0) (φ : Jac K F ⟶ Jac K F) [IsMonHom φ] :
    Avoid φ.left (DTh P0 x0) ∧ cpull φ.left (DTh P0 x0) =
      cpull (φ ≫ transl (Jac K F) x0).left (Theta P0) + cpull (φ⁻¹ ≫ transl (Jac K F) x0).left (Theta P0) := by
  have hT := theta_mem_weilDivisors P0 hg
  have hA1 : Avoid (φ.left ≫ (transl (Jac K F) x0).left) (Theta P0) :=
    avoid_of_one_comp P0 x0 hx0 φ (MonObj.one_comp φ)
  have hA2 : Avoid (φ.left ≫ (negJ K F ≫ transl (Jac K F) x0).left) (Theta P0) := by
    rw [← Over.comp_left, ← Category.assoc, comp_negJ]
    exact avoid_of_one_comp P0 x0 hx0 φ⁻¹ (MonObj.one_comp φ⁻¹)
  have hB1 := avoid_pullback φ.left (transl (Jac K F) x0).left hT hA1
  have hB2 := avoid_pullback φ.left (negJ K F ≫ transl (Jac K F) x0).left hT hA2
  refine ⟨avoid_add _ hB1 hB2, ?_⟩
  rw [DTh, cpull_add φ.left (pullback_mem_weilDivisors _ _) (pullback_mem_weilDivisors _ _) hB1 hB2,
    ← cpull_comp φ.left _ hT hA1, ← cpull_comp φ.left _ hT hA2, ← Over.comp_left, ← Over.comp_left,
    ← Category.assoc, comp_negJ]

/-- **Exact symmetry** of `D'`. -/
theorem cpull_inv_DTh (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hx0 : pt (Jac K F) x0 ∉ W P0) (φ : Jac K F ⟶ Jac K F) [IsMonHom φ] :
    cpull (φ⁻¹).left (DTh P0 x0) = cpull φ.left (DTh P0 x0) := by
  rw [(cpull_DTh P0 hg x0 hx0 φ⁻¹).2, (cpull_DTh P0 hg x0 hx0 φ).2, inv_inv, add_comm]

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Surj =====
section

/-!
# S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines

Let `Φ : X1^n ⟶ Y` be surjective (`Y` integral, locally Noetherian, factorial stalks) and `E` a Weil divisor on `Y`
such that for every `K`-point `p` of `X1^n` and every direction `i`, the composite `line i p ≫ Φ`, whenever it avoids
`E`, pulls `E` back to `0` at the parameter of `p`. Then `E = 0`.
Proof: if `E y > 0` (`y` of codimension one), `exists_open_test` gives an open `U ∋ y` on which (a) every avoiding
test curve through `closure {y} ∩ U` has positive pull-back and (b) every curve through `U` whose generic point
leaves `closure {y}` avoids `E`. Take a component `T'` of `Φ⁻¹ (closure {y})` maximal among those meeting the fibre
over `y`; its generic point lies over `y`. Off the other components, every line through a point of `T' ∩ Φ⁻¹ U`
stays in `T'` (else (b) and (a) contradict the hypothesis), so `T' = X1^n` by `reach`, and `y` would be generic.
* `exists_open_test` (general curves and schemes);
* **`eq_zero_of_surj`** (line hypothesis), **`eq_zero_of_cpull_surj`** (`Φ` dominant, `cpull Φ E = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Test

end Test

section Surj

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]
variable {n : ℕ} {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

/-- **Surjections from `X1^n` detect Weil divisors by lines.** -/
theorem eq_zero_of_surj (Φ : (PP K F n).left ⟶ Y) (hsurj : Function.Surjective Φ)
    {E : AlgebraicCycle Y ℤ} (hE : E ∈ weilDivisors Y)
    (htest : ∀ i (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n), Avoid ((line K F n i p).left ≫ Φ) E →
      cpull ((line K F n i p).left ≫ Φ) E ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) = 0) :
    E = 0 := by
  ext y
  rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  by_cases hy : Order.coheight y = 1
  · rcases lt_trichotomy (E y) 0 with h | h | h
    · exfalso
      refine false_of_surj_pos Φ hsurj ((weilDivisors Y).neg_mem hE) (fun i p hA => ?_) hy ?_
      · have hA' := avoid_neg _ hA
        rw [neg_neg] at hA'
        rw [cpull_neg _ hE hA', Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, htest i p hA', neg_zero]
      · rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply]
        omega
    · exact h
    · exact (false_of_surj_pos Φ hsurj hE htest hy h).elim
  · by_contra h
    exact hy (hE y h)

end Surj

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Slice =====
section

/-!
# S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `line_prj_self`, `line_prj_ne`: a line against the projections;
* `cval q g` (the constant `g(q)` as an element of `F`), **`cval_mem`**: it lies in `K`;
* `exists_stalk_of_ord`: nonnegative place order at `q` ⇒ regular at the point `q`;
* `zPP`, `detPP` (the determinant `det_k`), `sliceRow`;
* **`slice_detPP`**: `PsiX (fpull line (detPP ..)) = det (sliceRow ..)`; **`avoid_detPP`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Slice

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **D-B2: the slice of `det_k` along the `i0`-th line through `p`.** -/
theorem slice_detPP (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτ : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l))
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (h l)) :
    PsiX K F (fpull (line K F n i0 p).left (detPP K F n τ m h)) =
      (Matrix.of (sliceRow K F n τ m i0 p h)).det := by
  have e := fpull_det_eq (line K F n i0 p).left (zPP K F n τ m) (fun _ l => phiX K F (h l))
    (reg_detPP hg n τ m h i0 p hτ hm)
  rw [detPP, e, RingHom.map_det]
  congr 1
  ext a l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rcases a with j | i
  · simp only [sliceRow, Sum.elim_inl]
    split_ifs with hj
    · rw [line_zPP_self n τ m i0 p j hj, fpull_id, PsiX_phiX]
    · rw [line_zPP_ne n τ m i0 p j hj]
      rfl
  · simp only [sliceRow, Sum.elim_inr]
    rw [line_zPP_inr n τ m i0 p i]
    rfl

/-- **`div det_k` avoids the generic point of a line along which the slice is nonzero.** -/
theorem avoid_detPP (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτ : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l))
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (h l)) (hne : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0) :
    Avoid (line K F n i0 p).left (div (PP K F n).left (detPP K F n τ m h)) := by
  obtain ⟨v, h1, h2⟩ := fpull_det (line K F n i0 p).left (zPP K F n τ m) (fun _ l => phiX K F (h l))
    (reg_detPP hg n τ m h i0 p hτ hm)
  have hv : IsUnit v := by
    refine isUnit_of_stalkMap_ne_zero _ ?_
    rw [h2]
    intro h0
    apply hne
    rw [← slice_detPP hg n τ m h i0 p hτ hm, detPP,
      fpull_det_eq (line K F n i0 p).left (zPP K F n τ m) (fun _ l => phiX K F (h l))
        (reg_detPP hg n τ m h i0 p hτ hm), h0, map_zero]
  rw [detPP, ← h1]
  exact avoid_div_of_isUnit _ hv

end Slice

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cof =====
section

/-!
# S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `det_mem_range`: a matrix with entries in `K` has its determinant in `K`;
* **`slice_mem_LFK`** (Laplace along the variable row): the slice lies in `L(D)` when every `h l` does;
* `ptRow` (the point of each row, `q` in the variable rows), `comp_line_zPP`;
* **`ord_slice_pos`**: the slice vanishes at `q` when two rows sit at `q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Cof

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Vanishing**: if two rows of the slice sit at the point `q`, the (nonzero) slice vanishes at `q`. -/
theorem ord_slice_pos (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτ : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l))
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (h l)) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (hq : ∀ l, 0 ≤ (kPl q).ord (h l)) {a b : Fin N ⊕ Fin r} (hab : a ≠ b)
    (ha : ptRow K F n τ m i0 p q a = q) (hb : ptRow K F n τ m i0 p q b = q)
    (hne : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0) :
    0 < (kPl q).ord (Matrix.of (sliceRow K F n τ m i0 p h)).det := by
  have hreg : ∀ a' l, ∃ w : (X1O K F).left.presheaf.stalk
      ((((toUnit (X1O K F) ≫ q).left ≫ (line K F n i0 p).left) ≫ zPP K F n τ m a') (genericPoint _)),
      algebraMap _ (X1O K F).left.functionField w = phiX K F (h l) := by
    intro a' l
    rw [comp_line_zPP]
    refine exists_stalk_of_ord hg _ _ ?_ (toUnit_comp_apply _ _)
    rcases a' with j | i
    · by_cases hj : τ j = i0
      · simp only [ptRow, Sum.elim_inl, if_pos hj]
        exact hq l
      · simp only [ptRow, Sum.elim_inl, if_neg hj]
        exact hτ j hj l
    · exact hm i l
  obtain ⟨v, hv1, hv2⟩ := fpull_det ((toUnit (X1O K F) ≫ q).left ≫ (line K F n i0 p).left)
    (zPP K F n τ m) (fun _ l => phiX K F (h l)) hreg
  have h0 : (Matrix.of fun a' l => fpull (((toUnit (X1O K F) ≫ q).left ≫ (line K F n i0 p).left) ≫
      zPP K F n τ m a') (phiX K F (h l))).det = 0 := by
    refine Matrix.det_zero_of_row_eq hab ?_
    funext l
    simp only [Matrix.of_apply]
    rw [comp_line_zPP, comp_line_zPP, ha, hb]
  have hD : ∃ w : (PP K F n).left.presheaf.stalk
      (((toUnit (X1O K F) ≫ q).left ≫ (line K F n i0 p).left) (genericPoint _)),
      algebraMap _ (PP K F n).left.functionField w = detPP K F n τ m h := ⟨v, hv1⟩
  obtain ⟨u, hu1, hu2⟩ := fpull_fpull (toUnit (X1O K F) ≫ q).left (line K F n i0 p).left
    (detPP K F n τ m h) hD
  have hu0 : ((toUnit (X1O K F) ≫ q).left.stalkMap (genericPoint _)).hom u = 0 := by
    rw [hu2, detPP, ← hv1, fpull_algebraMap, hv2, h0]
  have hf : fpull (line K F n i0 p).left (detPP K F n τ m h) =
      phiX K F (Matrix.of (sliceRow K F n τ m i0 p h)).det := by
    rw [← slice_detPP hg n τ m h i0 p hτ hm, phiX_PsiX]
  have hu_ne : u ≠ 0 := by
    intro hu
    apply hne
    have h1 := hu1
    rw [hu, map_zero, hf] at h1
    exact (map_eq_zero_iff (phiX K F) (phiX K F).injective).mp h1.symm
  have hu_nu : u ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h1 := hunit.map ((toUnit (X1O K F) ≫ q).left.stalkMap (genericPoint _)).hom
    rw [hu0] at h1
    exact not_isUnit_zero h1
  have hx : (toUnit (X1O K F) ≫ q).left (genericPoint (X1O K F).left) = q.left (IsLocalRing.closedPoint K) :=
    toUnit_comp_apply _ _
  have hc : Order.coheight ((toUnit (X1O K F) ≫ q).left (genericPoint (X1O K F).left)) = 1 := by
    rw [hx]
    exact coheight_kpt_X1 q
  have hpos := ord_algebraMap_stalk_pos hc hu_ne hu_nu
  rw [hu1, hf, hx] at hpos
  exact hpos.trans_eq (ord_phiX_kpt hg q _)

end Cof

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Eff =====
section

/-!
# S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `ptC`, `Zsl` (the points of the constant rows and their divisor), `ptRow_of_ne`;
* `ord_nonneg_of_mem_LFK`, `deg_finsetSum_single`, `deg_Zsl`;
* **`slice_mem_LFK_sub`**: the slice lies in `L(H - Zsl)`;
* **`slice_eff`**: `G := div f + H - Zsl` is effective of degree `deg H - (N + r - 1)`;
* **`eq_of_ell_one`**: effective, linearly equivalent, `ℓ(G) = 1` ⇒ equal.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Eff

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The slice lies in `L(H - Zsl)`.** -/
theorem slice_mem_LFK_sub (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N) (hτ0 : τ j0 = i0) (hj0 : ∀ j, τ j = i0 → j = j0)
    (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, a ≠ Sum.inl j0 → H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, a ≠ Sum.inl j0 → b ≠ Sum.inl j0 → kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b) :
    (Matrix.of (sliceRow K F n τ m i0 p h)).det ∈ LFK K F (H - Zsl K F n τ m p j0) := by
  classical
  have hL := slice_mem_LFK n τ m i0 p h j0 hτ0 hj0 H hH
  by_cases hf : (Matrix.of (sliceRow K F n τ m i0 p h)).det = 0
  · rw [hf]
    exact Submodule.zero_mem _
  rw [mem_LFK hf] at hL ⊢
  rw [Finsupp.le_def] at hL ⊢
  intro P
  have hLP := hL P
  rw [Finsupp.zero_apply, Finsupp.add_apply, PlacesK.div_apply] at hLP
  rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.sub_apply, PlacesK.div_apply]
  have hτ' : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l) := fun j hj l =>
    ord_nonneg_of_mem_LFK (hH l) (hH0 (Sum.inl j) fun e => hj (by rw [Sum.inl_injective e]; exact hτ0))
  have hm' : ∀ i l, 0 ≤ (kPl (m i)).ord (h l) := fun i l =>
    ord_nonneg_of_mem_LFK (hH l) (hH0 (Sum.inr i) Sum.inr_ne_inl)
  by_cases hP : ∃ a, a ≠ Sum.inl j0 ∧ kPl (ptC K F n τ m p a) = P
  · obtain ⟨a, ha0, rfl⟩ := hP
    have hZ : Zsl K F n τ m p j0 (kPl (ptC K F n τ m p a)) = 1 := by
      rw [Zsl, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
      · rw [Finsupp.single_apply, if_pos rfl]
      · intro b hb hba
        rw [Finsupp.single_apply, if_neg]
        exact fun e => hba (hinj b a (Finset.ne_of_mem_erase hb) ha0 e)
      · intro ha
        exact absurd (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩) ha
    rw [hZ, hH0 a ha0]
    have hpos := ord_slice_pos hg n τ m h i0 p hτ' hm' (ptC K F n τ m p a)
      (fun l => ord_nonneg_of_mem_LFK (hH l) (hH0 a ha0)) (a := a) (b := Sum.inl j0) ha0
      (ptRow_of_ne n τ m i0 p hj0 _ ha0) (by simp only [ptRow, Sum.elim_inl, if_pos hτ0]) hf
    omega
  · have hZ : Zsl K F n τ m p j0 P = 0 := by
      rw [Zsl, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finsupp.single_apply, if_neg]
      exact fun e => hP ⟨b, Finset.ne_of_mem_erase hb, e⟩
    rw [hZ, sub_zero]
    exact hLP

/-- **The residual divisor `G = div f + H - Zsl` is effective, of degree `deg H - (N + r - 1)`.** -/
theorem slice_eff (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N) (hτ0 : τ j0 = i0) (hj0 : ∀ j, τ j = i0 → j = j0)
    (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, a ≠ Sum.inl j0 → H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, a ≠ Sum.inl j0 → b ≠ Sum.inl j0 → kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b)
    (hf : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0) :
    0 ≤ PlacesK.div (Matrix.of (sliceRow K F n τ m i0 p h)).det + (H - Zsl K F n τ m p j0) ∧
      (PlacesK.div (Matrix.of (sliceRow K F n τ m i0 p h)).det + (H - Zsl K F n τ m p j0)).deg + (N + r) =
        H.deg + 1 := by
  refine ⟨(mem_LFK hf).mp (slice_mem_LFK_sub hg n τ m h i0 p j0 hτ0 hj0 H hH hH0 hinj), ?_⟩
  rw [PlacesK.Divisor.deg_add, PlacesK.deg_div hf, PlacesK.Divisor.deg_sub, ← deg_Zsl n τ m p j0]
  ring

end Eff

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Rank =====
section

/-!
# S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `ord_sub_cval_pos`: `f - f(q)` vanishes at `q` (the 2 x 2 case of `ord_slice_pos`);
* `ord_pos_sum`: sums of functions vanishing at a place vanish there;
* `comb_mem_LFK`: a `K`-combination of the `h l` whose values vanish at the points lies in `L(H - Σ pts)`;
* **`det_ne_zero_of_ker`**, `det_ne_zero_of_ker0`: the linear algebra (rank-nullity).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Rank

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **`f - f(q)` vanishes at `q`.** -/
theorem ord_sub_cval_pos (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (f : F)
    (hf : 0 ≤ (kPl q).ord f) (hne : f - cval K F q (phiX K F f) ≠ 0) :
    0 < (kPl q).ord (f - cval K F q (phiX K F f)) := by
  have p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F 1 := lift (𝟙 _) q
  have h1 : 0 ≤ (kPl q).ord (1 : F) := (PlacesK.Place.ord_one (P := kPl q)).ge
  have hreg : ∀ l : Fin 1 ⊕ Fin 1, 0 ≤ (kPl q).ord (Sum.elim (fun _ : Fin 1 => f) (fun _ : Fin 1 => (1 : F)) l) := by
    rintro (l | l)
    exacts [hf, h1]
  have hdet : (Matrix.of (sliceRow K F 1 (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => q) 0 p
      (Sum.elim (fun _ : Fin 1 => f) (fun _ : Fin 1 => (1 : F))))).det = f - cval K F q (phiX K F f) := by
    rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)), Matrix.det_fin_two]
    have e0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by first | rfl | decide | simp
    have e1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by first | rfl | decide | simp
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, e0, e1, sliceRow, Sum.elim_inl,
      Sum.elim_inr, if_true, ↓reduceIte, cval_one]
    ring
  have key := ord_slice_pos hg 1 (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => q)
    (Sum.elim (fun _ : Fin 1 => f) (fun _ : Fin 1 => (1 : F))) 0 p (fun j hj => (hj rfl).elim)
    (fun _ l => hreg l) q hreg (a := Sum.inl 0) (b := Sum.inr 0) Sum.inl_ne_inr rfl rfl (by rw [hdet]; exact hne)
  rwa [hdet] at key

end Rank

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Maps =====
section

/-!
# S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `cpull_pbTh_X1`, **`cpull_cubeZ_X1`**: the cube divisor pulled back along any `f : X1 ⟶ J^3`;
* `comp_finprod`: composition distributes over finite products in the hom-group;
* `psiS P0 n β S := Π_{k : β k ∈ S} pr_k ≫ aj` (blocks given by `β : Fin n → Fin 3`), `psiS_mul`;
* `Phi3 P0 n β := (psiS {0}, psiS {1}, psiS {2})`, `Phi3_q1`, `Phi3_q2`, `Phi3_q3`;
* **`line_psiS_transl`**: along the `i0`-th line through `p`, `psiS S ≫ τ_{x0}` is `f_e` (if `β i0 ∈ S`) or the
  constant `e`, for `e = (p ≫ psiE S i0) * x0`;
* `cpull_const_Theta`: a constant map off `W` pulls `Θ` back to `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Maps

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- Pulling `pbTh` back along `f : X1 ⟶ J^3`, when `f ≫ m = φ`. -/
lemma cpull_pbTh_X1 (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (m : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F) [IsDominant (m ≫ transl (Jac K F) x0).left]
    (f : X1O K F ⟶ Jac K F ⊗ (Jac K F ⊗ Jac K F)) (φ : X1O K F ⟶ Jac K F) (hφ : f ≫ m = φ)
    (hA : Avoid (φ ≫ transl (Jac K F) x0).left (Theta P0)) :
    Avoid f.left (pbTh P0 x0 m) ∧
      cpull f.left (pbTh P0 x0 m) = cpull (φ ≫ transl (Jac K F) x0).left (Theta P0) := by
  have hA' : Avoid (f.left ≫ (m ≫ transl (Jac K F) x0).left) (Theta P0) := by
    rw [← Over.comp_left, ← Category.assoc, hφ]
    exact hA
  refine ⟨avoid_pullback _ _ (theta_mem_weilDivisors P0 hg) hA', ?_⟩
  rw [pbTh, ← cpull_comp _ _ (theta_mem_weilDivisors P0 hg) hA', ← Over.comp_left, ← Category.assoc, hφ]

/-- **`ψ_S ≫ τ_{x0}` along a line**: `f_e` or the constant `e`, `e = ψ_S'(p) · x0`. -/
theorem line_psiS_transl (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    (line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0 =
      if β i0 ∈ S then fe P0 ((p ≫ psiE P0 n β S i0) * x0)
      else toUnit (X1O K F) ≫ ((p ≫ psiE P0 n β S i0) * x0) := by
  rw [line_comp_psiS, comp_transl]
  by_cases hS : β i0 ∈ S
  · rw [if_pos hS, if_pos hS, fe, comp_transl, MonObj.comp_mul, _root_.mul_assoc]
  · rw [if_neg hS, if_neg hS, _root_.one_mul, MonObj.comp_mul]

/-- **A constant map off `W` avoids `Θ` and pulls it back to `0`.** -/
theorem cpull_const_Theta (hg : 0 < genusFK K F) (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (he : pt (Jac K F) e ∉ W P0) :
    Avoid (toUnit (X1O K F) ≫ e).left (Theta P0) ∧ cpull (toUnit (X1O K F) ≫ e).left (Theta P0) = 0 := by
  have hA : Avoid (toUnit (X1O K F) ≫ e).left (Theta P0) :=
    ⟨(W P0)ᶜ, (isClosed_W P0).isOpen_compl, by rw [toUnit_comp_apply_J]; exact he,
      fun w hw => theta_eq_zero_of_not_mem P0 hw⟩
  refine ⟨hA, ?_⟩
  ext x
  rw [cpull_eq_zero_of _ (theta_mem_weilDivisors P0 hg) hA (isClosed_W P0).isOpen_compl
    (by rw [toUnit_comp_apply_J]; exact he) (fun w hw => theta_eq_zero_of_not_mem P0 hw)]
  rfl

end Maps

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Test =====
section

/-!
# S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
At `z = p_{i0}` on the `i0`-th line through `p`:
* `cpull_detPP_kpt`: the determinant side is `ord_{p_{i0}}` of the slice;
* `ord_slice_const`: an all-constant slice has order `0` everywhere;
* `ord_slice_eq`: the order of a one-variable slice is `G (p_{i0})` once `G ∼ H - Zsl`, `ℓ(G) = 1`;
* `cube_side_mem`, `cube_side_not_mem`: the `Θ` side via `line_psiS_transl`, `Dc_kpt_eq`, `cpull_const_Theta`;
* **`test_mem`**, **`test_not_mem`**: the two sides agree at `z` (both avoid);
* `Zsl_eq`, `jacPic_psiE`, `cls_good_eq`, **`cls_test`**: the class bookkeeping `[G_S] = [H - Zsl_S]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Test

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The determinant side at `z = p_{i0}`**: `ord_{p_{i0}}` of the slice. -/
theorem cpull_detPP_kpt (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτ : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l))
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (h l)) (hne : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0) :
    Avoid (line K F n i0 p).left (JacDivisors.div (PP K F n).left (detPP K F n τ m h)) ∧
      cpull (line K F n i0 p).left (JacDivisors.div (PP K F n).left (detPP K F n τ m h))
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) =
        (kPl (p ≫ prj K F n i0)).ord (Matrix.of (sliceRow K F n τ m i0 p h)).det := by
  have hA := avoid_detPP hg n τ m h i0 p hτ hm hne
  have h00 := fpull_algebraMap (line K F n i0 p).left 0
  rw [map_zero, map_zero] at h00
  have h0 : detPP K F n τ m h ≠ 0 := by
    intro e
    apply hne
    rw [← slice_detPP hg n τ m h i0 p hτ hm, e, h00, map_zero]
  refine ⟨hA, ?_⟩
  rw [cpull_div _ h0 hA, ← slice_detPP hg n τ m h i0 p hτ hm]
  exact div_kpt hg (p ≫ prj K F n i0) _

/-- An all-constant slice is a nonzero constant: its order is `0` at every place. -/
theorem ord_slice_const (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (hτ : ∀ j, τ j ≠ i0)
    (hne : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0) (P : Place K F) :
    P.ord (Matrix.of (sliceRow K F n τ m i0 p h)).det = 0 := by
  choose V hVs using fun (a l : Fin N ⊕ Fin r) =>
    Set.mem_range.mp (cval_mem (ptC K F n τ m p a) (phiX K F (h l)))
  have e : (Matrix.of (sliceRow K F n τ m i0 p h)).det = algebraMap K F (Matrix.of V).det := by
    rw [RingHom.map_det]
    congr 1
    ext a l
    rw [Matrix.of_apply, sliceRow_of_ne n τ m i0 p h (fun j _ => hτ j), RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, hVs]
  rw [e] at hne ⊢
  exact ord_algebraMap_K P fun h0 => hne (by rw [h0, map_zero])

end Test

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Good =====
section

/-!
# S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `IsSat n i B`: `B` contains the `i`-th line through each of its `K`-points; `isSat_iUnion`, `isSat_empty`;
* `ConstAlong n i φ`: `φ` is constant along the `i`-th lines; `isSat_preimage`, closure under `≫`, `*`, `⁻¹`,
  constants, `psiE`, `epsS := psiE · x0`;
* `ne_univ_of_compl`: finitely many closed sets with nonempty complements do not cover an irreducible space;
* `exists_ne_place`: every place has a different one;
* **`bad P0 n β i x0 cK c2 A`** `= ⋃ badC`: `e_S(p) ∉ Ogood` (all `S`), `p_k = A l` (`k ≠ i`), `p_k = p_k'`
  (`k ≠ k'`, both `≠ i`), in Abel-Jacobi coordinates; **`isClosed_bad`**, **`isSat_bad`**, **`bad_ne_univ`** (when
  `x0 ∈ Ogood`), **`of_not_mem_bad`** (the three conditions at a good `K`-point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem constAlong_psiE (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i : Fin n) :
    ConstAlong n i (psiE P0 n β S i) := fun p => by
  unfold psiE
  simp only [comp_finprod]
  exact Finset.prod_congr rfl fun k hk =>
    constAlong_comp (constAlong_prj (Finset.ne_of_mem_erase hk)) (ajO P0) p

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

theorem isClosed_badC (c : Finset (Fin 3) ⊕ (Fin n × Fin s) ⊕ (Fin n × Fin n)) :
    IsClosed (badC P0 n β i x0 cK c2 A c) := by
  rcases c with S | ⟨k, l⟩ | ⟨k, k'⟩
  · exact (isOpen_Ogood P0 cK c2).isClosed_compl.preimage (epsS P0 n β S i x0).left.continuous
  · rw [badC_mid]
    split_ifs
    · exact isClosed_empty
    · exact (JacChunk.GrpPt.isClosed_ev (Jac K F) (A l ≫ ajO P0)).preimage
        (prj K F n k ≫ ajO P0).left.continuous
  · rw [badC_pair]
    split_ifs
    · exact isClosed_empty
    · exact (JacChunk.GrpPt.isClosed_ev (Jac K F) 1).preimage
        ((prj K F n k ≫ ajO P0) * (prj K F n k' ≫ ajO P0)⁻¹).left.continuous

theorem isClosed_bad : IsClosed (bad P0 n β i x0 cK c2 A) :=
  isClosed_iUnion_of_finite (isClosed_badC P0 n β i x0 cK c2 A)

/-- **The conditions at a `K`-point off the bad set.** -/
theorem of_not_mem_bad (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hp : p.left (IsLocalRing.closedPoint K) ∉ bad P0 n β i x0 cK c2 A) :
    (∀ S, pt (Jac K F) ((p ≫ psiE P0 n β S i) * x0) ∈ Ogood P0 cK c2) ∧
      (∀ k l, k ≠ i → kPl (p ≫ prj K F n k) ≠ kPl (A l)) ∧
      (∀ k k', k ≠ i → k' ≠ i → k ≠ k' → kPl (p ≫ prj K F n k) ≠ kPl (p ≫ prj K F n k')) := by
  have hc : ∀ c, p.left (IsLocalRing.closedPoint K) ∉ badC P0 n β i x0 cK c2 A c :=
    fun c h => hp (Set.mem_iUnion.mpr ⟨c, h⟩)
  refine ⟨fun S => ?_, fun k l hk => ?_, fun k k' hk hk' hkk => ?_⟩
  · have h := hc (Sum.inl S)
    rw [badC_inl] at h
    have h' : (p ≫ epsS P0 n β S i x0).left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2 := not_not.mp h
    rw [comp_epsS] at h'
    exact h'
  · have h := hc (Sum.inr (Sum.inl (k, l)))
    rw [badC_mid, if_neg hk] at h
    intro e
    apply h
    show (p ≫ prj K F n k ≫ ajO P0).left (IsLocalRing.closedPoint K) = pt (Jac K F) (A l ≫ ajO P0)
    rw [← Category.assoc, kPl_spec P0 (p ≫ prj K F n k), kPl_spec P0 (A l), e]
    rw [pt, pt0]
  · have h := hc (Sum.inr (Sum.inr (k, k')))
    have hn : ¬ (k = i ∨ k' = i ∨ k = k') := by simp only [not_or]; exact ⟨hk, hk', hkk⟩
    rw [badC_pair, if_neg hn] at h
    intro e
    apply h
    show (p ≫ ((prj K F n k ≫ ajO P0) * (prj K F n k' ≫ ajO P0)⁻¹)).left (IsLocalRing.closedPoint K) =
      pt (Jac K F) 1
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, ← Category.assoc, kPl_spec P0 (p ≫ prj K F n k),
      kPl_spec P0 (p ≫ prj K F n k'), e, mul_inv_cancel]
    rw [pt, pt0]

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Gen =====
section

/-!
# S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
* `ord_slice_gen`: `ord_q (slice) = G q - H q + Zsl q` (no condition on `q`);
* **`test_mem_gen`**: the `β i0 ∈ S` test with the correction `- H q + Zsl q` (it cancels in the cube sum);
* **`ell_zero_of_not_mem_W`**: `deg D = g - 1`, `[e] = [W0 - D] - (g-1)[P0]`, `e ∉ W` give `ℓ(D) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The order of a one-variable slice at any place**: `G q - H q + Zsl q`. -/
theorem ord_slice_gen (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N) (hτ0 : τ j0 = i0) (hj0 : ∀ j, τ j = i0 → j = j0)
    (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, a ≠ Sum.inl j0 → H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, a ≠ Sum.inl j0 → b ≠ Sum.inl j0 → kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b)
    (hne : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0)
    {G : Places.Divisor K F} (hG : 0 ≤ G) (hell : ellFK K F G = 1)
    (hcls : clsK K F G = clsK K F (H - Zsl K F n τ m p j0)) (q : Place K F) :
    q.ord (Matrix.of (sliceRow K F n τ m i0 p h)).det = G q - H q + Zsl K F n τ m p j0 q := by
  obtain ⟨hG', -⟩ := slice_eff hg n τ m h i0 p j0 hτ0 hj0 H hH hH0 hinj hne
  have hc0 : clsK K F (PlacesK.div (Matrix.of (sliceRow K F n τ m i0 p h)).det) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (div_mem_PrincK (K := K) (F := F) hne)
  have e := eq_of_ell_one hG hG' hell (by rw [clsK_add, hc0, zero_add]; exact hcls)
  rw [e, Finsupp.add_apply, Finsupp.sub_apply, PlacesK.div_apply]
  ring

end Gen

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm1 =====
section

/-!
# S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `tauS`, `j0S`: the enumeration of the block `{k | β k ∈ S}`;
* `HS`, `YS`, `Vp`, `VS`: the correction divisors; **`cancel_VS`**: their signed cube sum is `0`;
* **`test_S`**: off `bad i0`, both sides avoid and `cpull det_S = cpull Θ_S + VS_S (p_{i0})`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem facts_of_not_mem_bad (n : ℕ) (β : Fin n → Fin 3) (i0 : Fin n)
    (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {r : ℕ} (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (q0 : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (hq0 : kPl q0 = P0) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hp : p.left (IsLocalRing.closedPoint K) ∉ bad P0 n β i0 x0 cK c2 (Matrix.vecCons q0 m)) :
    (∀ S, pt (Jac K F) ((p ≫ psiE P0 n β S i0) * x0) ∈ Ogood P0 cK c2) ∧
      (∀ k, k ≠ i0 → kPl (p ≫ prj K F n k) ≠ P0) ∧
      (∀ k l, k ≠ i0 → kPl (p ≫ prj K F n k) ≠ kPl (m l)) ∧
      (∀ k k', k ≠ i0 → k' ≠ i0 → k ≠ k' → kPl (p ≫ prj K F n k) ≠ kPl (p ≫ prj K F n k')) := by
  obtain ⟨h1, h2, h3⟩ := of_not_mem_bad P0 n β i0 x0 cK c2 (Matrix.vecCons q0 m) p hp
  refine ⟨h1, fun k hk => ?_, fun k l hk => ?_, h3⟩
  · have h := h2 k 0 hk
    rwa [Matrix.cons_val_zero, hq0] at h
  · have h := h2 k l.succ hk
    rwa [Matrix.cons_val_succ] at h

end Asm1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_NZS =====
section

/-!
# S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
* `detPP_ne_of_slice`: a nonzero slice forces `det_k ≠ 0`;
* `detPP_ne_zero_at`: off the bad set of a direction `i0`, the slice is nonzero (the two branches of `test_S`);
* `exists_not_mem_bad`: a `K`-point off the bad set (`J`acobson, `bad ≠ univ`);
* **`detPP_ne_zero`**: `det_k ≠ 0` for every block `S` (hypotheses of `cube_PP`, `n > 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section NZS

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- A nonzero slice forces `det_k ≠ 0`. -/
theorem detPP_ne_of_slice (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτ : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l))
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (h l)) (hne : (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0) :
    detPP K F n τ m h ≠ 0 := by
  have h00 := fpull_algebraMap (line K F n i0 p).left 0
  rw [map_zero, map_zero] at h00
  intro e
  apply hne
  rw [← slice_detPP hg n τ m h i0 p hτ hm, e, h00, map_zero]

end NZS

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Hook =====
section

/-!
# S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`

For one translate `x0 ∉ W` and `c G := (polyEnd π G)^* D'` (`cD`):
* `hzero_D`, `hproj_D`, **`hD_D`** (`(D'^g) > 0` by multilinear expansion), `hsym_D` (exact);
* `CubePrincipal P0 x0`: a positive multiple of the cube divisor on `J^3` is principal;
* **`hcube_D`** and **`quad_D`** (the output of `DegPoly.quad_of_cube`), conditional on `CubePrincipal P0 x0`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Poly

end Poly

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (π : Jac K F ⟶ Jac K F) [IsMonHom π]

/-- `c G := (polyEnd π G)^* D'`. -/
noncomputable def cD (G : ℤ[X]) : AlgebraicCycle (Jac K F).left ℤ :=
  cpull (IsogDegB.polyEnd π G).left (DTh P0 x0)

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_PiJ0 =====
section

/-!
# S4-JacFrob, part PiJ0: `π_J⁰ = mor (PhiS hk g)`

* `PhiS_u0_ne`: `Φ_S u0 ≠ 0` (`symMap_injective` + `PhiR_injective`);
* `piJ0 hk : J ⟶ J` over `k-bar` (`J = Jac k-bar F-bar`), the morphism induced by `Φ = (·)^q ∘ σ⁻¹` on `S_g`;
* `eJ_piJ0`: on `D(Φ_S u0) ⊆ X0` it is `Spec (rho Φ_S)` followed by `jX0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

section PiJ0

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **`π_J⁰`**: the morphism of `J = J_{F-bar}` over `k-bar` induced by `Φ = (·)^q ∘ σ⁻¹` on `S_g`. -/
noncomputable def piJ0 : Jac (kbar Fq Ω) (Fbar Fq F Ω) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω) :=
  mor (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) (PhiS_u0_ne Fq F Ω hk)

end PiJ0

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_TanG =====
section

/-!
# S4-JacFrob, part TanG: the differential of `mor φ` (generic)

For `φ : S_g →ₐ S_g` with `φ u0 ≠ 0` and `W = jX0(D(φ u0)) ⊆ J`:
* `eJ_over`: `eJ φ` lies over `Spec K` via `Spec (algebraMap K BRing)`;
* `exists_lift_DS`: a `K[ε]`-point of `J` whose closed point lies in `W` comes from a `K`-algebra map `BRing φ → K[ε]`;
* `comp_mor_const`: if every `f : BRing φ →ₐ[K] K[ε]` kills the `ε`-part of `φ(S_g)`, such a point composed with
  `mor φ` is constant;
* `tan_eq_one_of_const`: a constant tangent vector is `1`;
* **`dφ_eq_one`**: then `dψ = 1` for `ψ = mor φ · (translation)` a homomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section TanG

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

theorem comp_eq_const_of (hφ : φ (lawPre K F).u0 ≠ 0) (g : IsogDegB.DS K ⟶ Jac K F)
    (f : BRing φ →ₐ[K] DualNumber K) (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ eJ φ = g.left)
    (y : LawRing K F →ₐ[K] K) (hy : f.comp (rho φ) = (Algebra.ofId K (DualNumber K)).comp y) :
    (g ≫ mor φ hφ).left = (toUnit _ ≫ kptJ y).left := by
  rw [Over.comp_left, Over.comp_left, Over.toUnit_left, kptJ, ← hf, Category.assoc, eJ_mor]
  show Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (rho φ).toRingHom) ≫ jX0 K F =
    Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ jX0 K F
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun l => ?_)
  first
    | exact DFunLike.congr_fun hy l
    | (simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
       exact DFunLike.congr_fun hy l)

theorem comp_mor_const (hφ : φ (lawPre K F).u0 ≠ 0)
    (H : ∀ (f : BRing φ →ₐ[K] DualNumber K) (s : SymRing K (Places.Rfin K F) (genusFK K F)),
      (f (gB φ s)).snd = 0)
    (g : IsogDegB.DS K ⟶ Jac K F)
    (hg : g.left (IsLocalRing.closedPoint (DualNumber K)) ∈ (eJ φ).opensRange) :
    ∃ e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, g ≫ mor φ hφ = toUnit _ ≫ e := by
  obtain ⟨f, hf⟩ := exists_lift_DS φ g hg
  exact ⟨kptJ _, Over.OverMorphism.ext (X := Spec (.of K)) (U := IsogDegB.DS K) (V := Jac K F)
    (comp_eq_const_of φ hφ g f hf _ (rho_comp_eq φ f (H f)))⟩

/-- **`dψ = 1`** for a homomorphism `ψ = mor φ · (translation by c)`, when every `K[ε]`-point of `D(φ u0)` kills the
`ε`-part of `φ(S_g)` (the `q`-Frobenius case). -/
theorem dφ_eq_one (hφ : φ (lawPre K F).u0 ≠ 0)
    (H : ∀ (f : BRing φ →ₐ[K] DualNumber K) (s : SymRing K (Places.Rfin K F) (genusFK K F)),
      (f (gB φ s)).snd = 0)
    (c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (ψ : Jac K F ⟶ Jac K F) [IsMonHom ψ]
    (hψ : ψ = mor φ hφ * (toUnit _ ≫ c)) : IsogDegB.dφ ψ = 1 := by
  have : IsDomain (BRing φ) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (vA_ne φ hφ))
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (BRing φ)) := inferInstance
  obtain ⟨b, hb⟩ := exists_kpt_mem (eJ φ).opensRange ⟨(eJ φ) p, Scheme.Hom.mem_opensRange.2 ⟨p, rfl⟩⟩
  refine MonoidHom.ext fun t => ?_
  rw [MonoidHom.one_apply]
  have h0 : IsogDegB.ι0 K ≫ (t.1 * (toUnit _ ≫ b)) = b := by
    rw [MonObj.comp_mul, IsogDegB.tan_spec, ← Category.assoc,
      toUnit_unique (IsogDegB.ι0 K ≫ toUnit _) (𝟙 _), Category.id_comp, _root_.one_mul]
  have hW : (t.1 * (toUnit _ ≫ b)).left (IsLocalRing.closedPoint (DualNumber K)) ∈ (eJ φ).opensRange := by
    have h1 := IsogDegB.DS_eq_closedPoint K ((IsogDegB.ι0 K).left (IsLocalRing.closedPoint K))
    rw [← h1, ← comp_left_cp, h0]
    exact hb
  obtain ⟨e, he⟩ := comp_mor_const φ hφ H _ hW
  have h1 : (t.1 * (toUnit _ ≫ b)) ≫ ψ = toUnit _ ≫ (e * c) := by
    rw [hψ, MonObj.comp_mul, he, ← Category.assoc,
      toUnit_unique ((t.1 * (toUnit _ ≫ b)) ≫ toUnit _) (toUnit _), ← MonObj.comp_mul]
  rw [MonObj.mul_comp] at h1
  have h2 : t.1 ≫ ψ = toUnit _ ≫ ((e * c) * (b ≫ ψ)⁻¹) := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← h1, ← Category.assoc, _root_.mul_inv_cancel_right]
  exact tan_eq_one_of_const (IsogDegB.dφ ψ t) _ ((IsogDegB.dφ_val ψ t).trans h2)

end TanG

end RamanujanPetersson.JacFrob


end


