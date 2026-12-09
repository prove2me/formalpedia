-- Prove2me | Definitions.hex_ba.hex_4f.Def_RPLib_FX_Lisse2D_148
-- name    : RPLib_FX_Lisse2D_148
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:41:22.794322+00:00
-- url     : https://prove2.me/theorems/ba4fc720-48e6-5b16-8a9f-b25496ec3b18
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 148
-- statement:
--   File 148 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaSquare_Curve5`: Unit S4-ThetaSquare, file Curve5: the pull-back `D_e` as a divisor, and the curve-level square (T4c (C), T5)
--   * `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
--   * `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
--   * `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
--   * `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
--   * `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
--   * `S4.Def_RP_ThetaCube_Cst`: S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
--   * `S4.Def_RP_ThetaCube_Asm2`: S4-ThetaCube, file Asm2 (D-B4, part 6c): the pull-back of the cube divisor along `Φ3` and the assembly
--   * `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_ThetaCube_GrC`: S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b9.hex_6a.Def_RPLib_FX_Lisse2D_146
import Definitions.hex_e8.hex_dd.Def_RPLib_FX_Lisse2D_147

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 148

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaSquare_Curve5`: Unit S4-ThetaSquare, file Curve5: the pull-back `D_e` as a divisor, and the curve-level square (T4c (C), T5)
* `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
* `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
* `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `S4.Def_RP_ThetaCube_Cst`: S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
* `S4.Def_RP_ThetaCube_Asm2`: S4-ThetaCube, file Asm2 (D-B4, part 6c): the pull-back of the cube divisor along `Φ3` and the assembly
* `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_ThetaCube_GrC`: S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaSquare_Curve5 =====
section

/-!
# Unit S4-ThetaSquare, file Curve5: the pull-back `D_e` as a divisor, and the curve-level square (T4c (C), T5)

* `IsGoodFor P0 W0 e G`: the hypotheses under which `D_e = AJ^*(Θ translated by e)` is the reduced divisor `G`
  (`G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`, the class of `e` is `[W0 - G] - (g-2)[P0]`, `f_e` avoids `Θ`, and for
  each `v ∈ G` the class `W0 - G + 2[v]` has `ℓ = 1` and contains the divisor of an `X0` point);
* **`Dc_kpt_eq`**: then `D_e (q) = G (kPl q)` at every `K`-point `q` of `X1`; `Dc_generic`: `D_e (η) = 0`;
* `sub_mem_PrincK`: `e1 e2 = e3 e4` forces `G1 + G2 - G3 - G4 ∈ PrincK`;
* **`square_curve`** (the curve-level theorem of the square): for good `e1, e2, e3, e4` with `e1 e2 = e3 e4`, the cycle
  `D_{e1} + D_{e2} - D_{e3} - D_{e4}` on `X1` is the principal divisor `G1 + G2 - G3 - G4` (on `K`-points, and `0` at `η`).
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

section Curve5

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **`D_e` on `K`-points** (Milne III.6.7 at the closed points): `D_e (q) = G (kPl q)`. -/
theorem Dc_kpt_eq (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) {e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F} (h : IsGoodFor P0 W0 e G)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    Dc P0 e (q.left (IsLocalRing.closedPoint K)) = G (kPl q) := by
  by_cases hv : 1 ≤ G (kPl q)
  · obtain ⟨h2, yR, hy⟩ := h.ptX0 _ hv
    rw [Dc_eq_one hg P0 hW h.nonneg h.deg h.ell e h.cls h.avoid q hv h2 yR hy]
    have := h.red (kPl q)
    omega
  · have h0 : G (kPl q) = 0 := by
      have := Finsupp.le_def.1 h.nonneg (kPl q)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    rw [h0]
    exact Dc_eq_zero P0 hg e fun hm => hv ((mem_W_fe_iff hg P0 hW h.nonneg h.deg h.ell e h.cls q).1 hm)

end Curve5

end RamanujanPetersson.ThetaSquare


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

theorem formTh_apply (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
    (w : Fin g → AlgebraicCycle (Jac K F).left ℤ) : formTh K F g hdim w = iform (Jac K F) g hdim w :=
  rfl

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cube =====
section

/-!
# S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples

* general `cpull` facts: `avoid_zero`, `cpull_zero`, `avoid_neg`, `cpull_neg`, `avoid_sub`, `cpull_sub`,
  `avoid_nsmul`, `cpull_nsmul`;
* `div_mem_numKer`: principal divisors of `J` lie in `numKer` of the intersection form;
* **`mem_numKer_of_cpull_div`**: if `n • Z = div h` on any `P` and `L : J ⟶ P` avoids `Z`, then `L^* Z ∈ numKer`
  (the interface for the J^3 cube: `P = J^3`, `L = (α, β, γ)`);
* `cubeC c p q r`: the seven-term cube combination (hom-group law `*`).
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

/-- Principal divisors of `J` are numerically trivial. -/
theorem div_mem_numKer (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
    (u : (Jac K F).left.functionField) :
    JacDivisors.div (Jac K F).left u ∈ DegPoly.numKer (formTh K F g hdim) := by
  refine DegPoly.mem_numKer.mpr fun w i => ?_
  by_cases hu : u = 0
  · rw [hu, JacDivisors.div_zero]
    exact (formTh K F g hdim).map_update_zero w i
  · rw [formTh_apply]
    exact iform_update_div (Jac K F) (fun x => inferInstance) g hdim w i hu

/-- **Interface for the cube on `J^3`**: if a positive multiple of `Z` is principal on `P` and `L : J ⟶ P`
avoids `Z`, then `L^* Z` is numerically trivial on `J`. -/
theorem mem_numKer_of_cpull_div (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
    {P : Scheme.{u}} [IsIntegral P] [IsLocallyNoetherian P]
    [∀ y : P, UniqueFactorizationMonoid (P.presheaf.stalk y)]
    (L : (Jac K F).left ⟶ P) {Z : AlgebraicCycle P ℤ} (hZ : Z ∈ weilDivisors P) (hA : Avoid L Z)
    {n : ℕ} (hn : 0 < n) {h : P.functionField} (hh : h ≠ 0) (hZh : JacDivisors.div P h = n • Z) :
    cpull L Z ∈ DegPoly.numKer (formTh K F g hdim) := by
  refine mem_numKer_of_nsmul _ hn ?_
  rw [← cpull_nsmul L hZ hA n, ← hZh, cpull_div L hh (by rw [hZh]; exact avoid_nsmul L hA n)]
  exact div_mem_numKer g hdim _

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

/-- **The cube divisor pulled back along `(α, β, ga)`.** -/
theorem cpull_cubeZ (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (α β ga : Jac K F ⟶ Jac K F)
    (h123 : Avoid ((α * β * ga) ≫ transl (Jac K F) x0).left (Theta P0))
    (h12 : Avoid ((α * β) ≫ transl (Jac K F) x0).left (Theta P0))
    (h13 : Avoid ((α * ga) ≫ transl (Jac K F) x0).left (Theta P0))
    (h23 : Avoid ((β * ga) ≫ transl (Jac K F) x0).left (Theta P0))
    (h1 : Avoid (α ≫ transl (Jac K F) x0).left (Theta P0))
    (h2 : Avoid (β ≫ transl (Jac K F) x0).left (Theta P0))
    (h3 : Avoid (ga ≫ transl (Jac K F) x0).left (Theta P0)) :
    Avoid (cubeMap α β ga).left (cubeZ P0 x0) ∧
      cpull (cubeMap α β ga).left (cubeZ P0 x0) =
        cubeC (fun φ => cpull (φ ≫ transl (Jac K F) x0).left (Theta P0)) α β ga := by
  obtain ⟨a1, e1⟩ := cpull_pbTh P0 hg x0 (q1 K F * q2 K F * q3 K F) α β ga _
    (by rw [comp_mul, comp_mul, cubeMap_q1, cubeMap_q2, cubeMap_q3]) h123
  obtain ⟨a2, e2⟩ := cpull_pbTh P0 hg x0 (q1 K F * q2 K F) α β ga _
    (by rw [comp_mul, cubeMap_q1, cubeMap_q2]) h12
  obtain ⟨a3, e3⟩ := cpull_pbTh P0 hg x0 (q1 K F * q3 K F) α β ga _
    (by rw [comp_mul, cubeMap_q1, cubeMap_q3]) h13
  obtain ⟨a4, e4⟩ := cpull_pbTh P0 hg x0 (q2 K F * q3 K F) α β ga _
    (by rw [comp_mul, cubeMap_q2, cubeMap_q3]) h23
  obtain ⟨a5, e5⟩ := cpull_pbTh P0 hg x0 (q1 K F) α β ga _ (cubeMap_q1 α β ga) h1
  obtain ⟨a6, e6⟩ := cpull_pbTh P0 hg x0 (q2 K F) α β ga _ (cubeMap_q2 α β ga) h2
  obtain ⟨a7, e7⟩ := cpull_pbTh P0 hg x0 (q3 K F) α β ga _ (cubeMap_q3 α β ga) h3
  refine ⟨avoid_cube7 _ a1 a2 a3 a4 a5 a6 a7, ?_⟩
  rw [cubeZ, cpull_cube7 _ (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _)
    (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) a1 a2 a3 a4 a5 a6 a7,
    e1, e2, e3, e4, e5, e6, e7, cubeC]

/-- The cube identity for homomorphisms, with one translate `x0 ∉ W`. -/
theorem cpull_cubeZ_hom (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hx0 : pt (Jac K F) x0 ∉ W P0) (α β ga : Jac K F ⟶ Jac K F) [IsMonHom α] [IsMonHom β] [IsMonHom ga] :
    Avoid (cubeMap α β ga).left (cubeZ P0 x0) ∧
      cpull (cubeMap α β ga).left (cubeZ P0 x0) =
        cubeC (fun φ => cpull (φ ≫ transl (Jac K F) x0).left (Theta P0)) α β ga :=
  have ha := MonObj.one_comp (X := 𝟙_ (Over (Spec (.of K)))) α
  have hb := MonObj.one_comp (X := 𝟙_ (Over (Spec (.of K)))) β
  have hc := MonObj.one_comp (X := 𝟙_ (Over (Spec (.of K)))) ga
  cpull_cubeZ P0 hg x0 α β ga
    (avoid_of_one_comp P0 x0 hx0 _ (one_comp_mul _ _ (one_comp_mul _ _ ha hb) hc))
    (avoid_of_one_comp P0 x0 hx0 _ (one_comp_mul _ _ ha hb))
    (avoid_of_one_comp P0 x0 hx0 _ (one_comp_mul _ _ ha hc))
    (avoid_of_one_comp P0 x0 hx0 _ (one_comp_mul _ _ hb hc))
    (avoid_of_one_comp P0 x0 hx0 _ ha) (avoid_of_one_comp P0 x0 hx0 _ hb) (avoid_of_one_comp P0 x0 hx0 _ hc)

end Theta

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

/-- **A combination with vanishing values lies in `L(H - Σ pts)`.** -/
theorem comb_mem_LFK (hg : 0 < genusFK K F) {ι κ : Type*} [Fintype ι] (h : ι → F) (H : Places.Divisor K F)
    (hH : ∀ l, h l ∈ LFK K F H) (s : Finset κ) (pt : κ → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (hH0 : ∀ a ∈ s, H (kPl (pt a)) = 0) (hinj : ∀ a ∈ s, ∀ b ∈ s, kPl (pt a) = kPl (pt b) → a = b)
    (c : ι → K) (hc : ∀ a ∈ s, ∑ l, algebraMap K F (c l) * cval K F (pt a) (phiX K F (h l)) = 0) :
    ∑ l, c l • h l ∈ LFK K F (H - ∑ a ∈ s, Finsupp.single (kPl (pt a)) 1) := by
  classical
  have hL : ∑ l, c l • h l ∈ LFK K F H := Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hH l)
  by_cases hφ : ∑ l, c l • h l = 0
  · rw [hφ]; exact Submodule.zero_mem _
  rw [mem_LFK hφ] at hL ⊢
  rw [Finsupp.le_def] at hL ⊢
  intro P
  have hLP := hL P
  rw [Finsupp.zero_apply, Finsupp.add_apply, PlacesK.div_apply] at hLP
  rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.sub_apply, PlacesK.div_apply, Finsupp.finsetSum_apply]
  by_cases hP : ∃ a ∈ s, kPl (pt a) = P
  · obtain ⟨a, ha, rfl⟩ := hP
    rw [Finset.sum_eq_single a (fun b hb hba => by
        rw [Finsupp.single_apply, if_neg]; exact fun e => hba (hinj b hb a ha e))
      (fun h' => absurd ha h'), Finsupp.single_apply, if_pos rfl, hH0 a ha]
    have hreg : ∀ l, 0 ≤ (kPl (pt a)).ord (h l) := fun l => ord_nonneg_of_mem_LFK (hH l) (hH0 a ha)
    have e : ∑ l, c l • h l =
        ∑ l, algebraMap K F (c l) * (h l - cval K F (pt a) (phiX K F (h l))) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hc a ha, sub_zero, Algebra.smul_def]
    have hv := ord_pos_sum (kPl (pt a)) Finset.univ
      (fun l => algebraMap K F (c l) * (h l - cval K F (pt a) (phiX K F (h l)))) (fun l _ => by
      by_cases hc0 : c l = 0
      · left; rw [hc0, map_zero, zero_mul]
      by_cases hd : h l - cval K F (pt a) (phiX K F (h l)) = 0
      · left; rw [hd, mul_zero]
      right
      rw [PlacesK.ord_const_mul (K := K) (F := F) (IntermediateField.algebraMap_mem _ (c l))
        ((_root_.map_ne_zero (algebraMap K F)).mpr hc0) hd]
      exact ord_sub_cval_pos hg (pt a) (h l) (hreg l) hd)
    rw [← e] at hv
    rcases hv with hv | hv
    · exact absurd hv hφ
    · omega
  · have hZ : ∑ b ∈ s, (Finsupp.single (kPl (pt b)) (1 : ℤ) : Places.Divisor K F) P = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [Finsupp.single_apply, if_neg]; exact fun e => hP ⟨b, hb, e⟩
    rw [hZ, sub_zero]
    exact hLP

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

/-- **The cube divisor pulled back along any `f : X1 ⟶ J^3`.** -/
theorem cpull_cubeZ_X1 (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (f : X1O K F ⟶ Jac K F ⊗ (Jac K F ⊗ Jac K F))
    (h123 : Avoid (((f ≫ q1 K F) * (f ≫ q2 K F) * (f ≫ q3 K F)) ≫ transl (Jac K F) x0).left (Theta P0))
    (h12 : Avoid (((f ≫ q1 K F) * (f ≫ q2 K F)) ≫ transl (Jac K F) x0).left (Theta P0))
    (h13 : Avoid (((f ≫ q1 K F) * (f ≫ q3 K F)) ≫ transl (Jac K F) x0).left (Theta P0))
    (h23 : Avoid (((f ≫ q2 K F) * (f ≫ q3 K F)) ≫ transl (Jac K F) x0).left (Theta P0))
    (h1 : Avoid ((f ≫ q1 K F) ≫ transl (Jac K F) x0).left (Theta P0))
    (h2 : Avoid ((f ≫ q2 K F) ≫ transl (Jac K F) x0).left (Theta P0))
    (h3 : Avoid ((f ≫ q3 K F) ≫ transl (Jac K F) x0).left (Theta P0)) :
    Avoid f.left (cubeZ P0 x0) ∧
      cpull f.left (cubeZ P0 x0) =
        cubeC (fun φ : X1O K F ⟶ Jac K F => cpull (φ ≫ transl (Jac K F) x0).left (Theta P0))
          (f ≫ q1 K F) (f ≫ q2 K F) (f ≫ q3 K F) := by
  obtain ⟨a1, e1⟩ := cpull_pbTh_X1 P0 hg x0 (q1 K F * q2 K F * q3 K F) f _ (by rw [comp_mul, comp_mul]) h123
  obtain ⟨a2, e2⟩ := cpull_pbTh_X1 P0 hg x0 (q1 K F * q2 K F) f _ (by rw [comp_mul]) h12
  obtain ⟨a3, e3⟩ := cpull_pbTh_X1 P0 hg x0 (q1 K F * q3 K F) f _ (by rw [comp_mul]) h13
  obtain ⟨a4, e4⟩ := cpull_pbTh_X1 P0 hg x0 (q2 K F * q3 K F) f _ (by rw [comp_mul]) h23
  obtain ⟨a5, e5⟩ := cpull_pbTh_X1 P0 hg x0 (q1 K F) f _ rfl h1
  obtain ⟨a6, e6⟩ := cpull_pbTh_X1 P0 hg x0 (q2 K F) f _ rfl h2
  obtain ⟨a7, e7⟩ := cpull_pbTh_X1 P0 hg x0 (q3 K F) f _ rfl h3
  refine ⟨avoid_cube7 _ a1 a2 a3 a4 a5 a6 a7, ?_⟩
  rw [cubeZ, cpull_cube7 _ (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _)
    (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) (pbTh_mem P0 x0 _) a1 a2 a3 a4 a5 a6 a7,
    e1, e2, e3, e4, e5, e6, e7, cubeC]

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

variable (P0 : Place K F)

/-- **The `Θ` side, `β i0 ∈ S`**: `D_{e_S} (p_{i0}) = G (p_{i0})`. -/
theorem cube_side_mem (hg : 0 < genusFK K F) {W0 G : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (n : ℕ)
    (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hS : β i0 ∈ S)
    (hgood : IsGoodFor P0 W0 ((p ≫ psiE P0 n β S i0) * x0) G) :
    Avoid ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0) ∧
      cpull ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0)
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) = G (kPl (p ≫ prj K F n i0)) := by
  rw [line_psiS_transl, if_pos hS]
  exact ⟨hgood.avoid, Dc_kpt_eq hg P0 hW hgood _⟩

/-- **The `Θ` side, `β i0 ∉ S`**: a constant map off `W`. -/
theorem cube_side_not_mem (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hS : β i0 ∉ S)
    (hW : pt (Jac K F) ((p ≫ psiE P0 n β S i0) * x0) ∉ W P0) :
    Avoid ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0) ∧
      cpull ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0) = 0 := by
  rw [line_psiS_transl, if_neg hS]
  exact cpull_const_Theta P0 hg _ hW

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

theorem constAlong_epsS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i : Fin n)
    (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : ConstAlong n i (epsS P0 n β S i x0) :=
  constAlong_mul (constAlong_psiE P0 n β S i) (constAlong_const n i x0)

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

/-- **The bad set is not everything** once `x0 ∈ Ogood`. -/
theorem bad_ne_univ (hg : 0 < genusFK K F) (hx0 : pt (Jac K F) x0 ∈ Ogood P0 cK c2) :
    bad P0 n β i x0 cK c2 A ≠ Set.univ :=
  ne_univ_of_compl _ (isClosed_badC P0 n β i x0 cK c2 A) (exists_not_mem_badC P0 n β i x0 cK c2 A hg hx0)

end Good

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

variable (P0 : Place K F)

/-- **A `K`-point off the bad set** (`x0 ∈ Ogood`). -/
theorem exists_not_mem_bad (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (i0 : Fin n)
    (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ} (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (hx0g : pt (Jac K F) x0 ∈ Ogood P0 cK c2) :
    ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p.left (IsLocalRing.closedPoint K) ∉ bad P0 n β i0 x0 cK c2 A := by
  have : JacobsonSpace (PP K F n).left := LocallyOfFiniteType.jacobsonSpace (PP K F n).hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (Set.nonempty_compl.mpr (bad_ne_univ P0 n β i0 x0 cK c2 A hg hx0g))
    (isClosed_bad P0 n β i0 x0 cK c2 A).isOpen_compl.isLocallyClosed
  obtain ⟨p, hp⟩ := exists_kpt_of_closed (K := K) (F := F) n hzc
  exact ⟨p, hp ▸ hz⟩

end NZS

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Pick =====
section

/-!
# S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `xM c3 : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)` (class `[W0 + Σ [p_i]] - (3g-2)[P0]`, `cls_xM`), onto on `K`-points;
* `badM`: the closed conditions "`x0 ∉ Ogood`", "`p_l = P0`", "`p_l = p_l'`" on `X1^g`, each missing a point;
* **`exists_m_x0`**: `g` distinct points `m_l ≠ P0` with `x0 := c_3 Φ_g(m) ∈ Ogood` of the class `cube_PP` needs.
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

section Pick

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

variable (cK c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

/-- **A generic choice of `m`** (D-C3, finding F1): `g` distinct `K`-points `m_l ≠ P0` of `X1` and `x0` of class
`[W0 + Σ [m_l]] - (3g-2)[P0]` in `Ogood`. -/
theorem exists_m_x0 (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F) :
    ∃ (m : Fin (genusFK K F) → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F),
      (∀ l, kPl (m l) ≠ P0) ∧ (∀ l l', kPl (m l) = kPl (m l') → l = l') ∧
      ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
        clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
          (2 * (genusFK K F : ℤ) + (genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) ∧
      pt (Jac K F) x0 ∈ Ogood P0 cK c2 := by
  obtain ⟨c3, hc3⟩ := exists_c3 P0 hW
  have hne := ne_univ_of_compl (badM P0 cK c2 c3) (isClosed_badM P0 cK c2 c3)
    (exists_not_mem_badM P0 cK c2 c3 hg hW hc2)
  have : JacobsonSpace (PP K F (genusFK K F)).left :=
    LocallyOfFiniteType.jacobsonSpace (PP K F (genusFK K F)).hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hne)
    (isClosed_iUnion_of_finite (isClosed_badM P0 cK c2 c3)).isOpen_compl.isLocallyClosed
  obtain ⟨p, rfl⟩ := exists_kpt_of_closed (K := K) (F := F) (genusFK K F) hzc
  have hc : ∀ c, p.left (IsLocalRing.closedPoint K) ∉ badM P0 cK c2 c3 c :=
    fun c h => hz (Set.mem_iUnion.mpr ⟨c, h⟩)
  refine ⟨fun l => p ≫ prj K F (genusFK K F) l, p ≫ xM P0 c3, fun l e => ?_, fun l l' e => ?_,
    cls_xM P0 hc3 p, ?_⟩
  · apply hc (Sum.inr (Sum.inl l))
    show (p ≫ prj K F (genusFK K F) l ≫ ajO P0).left (IsLocalRing.closedPoint K) = pt (Jac K F) 1
    rw [← Category.assoc, kPl_spec P0 (p ≫ prj K F (genusFK K F) l), e, ajK_self]
    rfl
  · by_contra hk
    apply hc (Sum.inr (Sum.inr (l, l')))
    show _ ∈ (if l = l' then ∅ else _)
    rw [if_neg hk]
    show (p ≫ ((prj K F (genusFK K F) l ≫ ajO P0) * (prj K F (genusFK K F) l' ≫ ajO P0)⁻¹)).left
      (IsLocalRing.closedPoint K) = pt (Jac K F) 1
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, ← Category.assoc,
      kPl_spec P0 (p ≫ prj K F (genusFK K F) l), kPl_spec P0 (p ≫ prj K F (genusFK K F) l'), e, mul_inv_cancel]
    rfl
  · have h := hc (Sum.inl ())
    exact not_not.mp h

end Pick

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cst =====
section

/-!
# S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
* `gff_eq_toStalk`, `gff_surjective` (on `Spec` of a field), `gff_sum`;
* `PsiX_stalkMap_val`, `PsiX_fpull_kff`: `PsiX` of the constant `c` pulled back to `X1` is `algebraMap K F c`;
* `fpull_phiX_val`: `phiX f` is regular at a `K`-point `q` with `0 ≤ ord f`, with value `kff c`, `cval q (phiX f) = c`;
* **`fpull_phiX_incB`**: at `q` with `kPl q = inl (ptP φ)`, `fpull q (phiX (incB r)) = kff (φ r)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR RamanujanPetersson.JacLaw
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Gff

end Gff

section Cst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Value of `phiX (incB r)` at a `K`-point over the finite place `ptP φ`.** -/
theorem fpull_phiX_incB (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (φ : Places.Rfin K F →ₐ[K] K) (hq : kPl q = Sum.inl (ptP φ)) (r : Places.Rfin K F) :
    RegAt (q.left (genericPoint _)) (phiX K F (incB K F r)) ∧
      fpull q.left (phiX K F (incB K F r)) = kff (φ r) := by
  have hf : 0 ≤ (kPl q).ord (incB K F r) := by
    rw [hq]
    exact ord_incB_nonneg _ r
  obtain ⟨hreg, c, hc1, hc2⟩ := fpull_phiX_val hg q _ hf
  refine ⟨hreg, hc1.trans (congrArg kff ?_)⟩
  have hinc : incB K F (r - algebraMap K (Places.Rfin K F) c) =
      incB K F r - cval K F q (phiX K F (incB K F r)) := by
    rw [hc2, map_sub, AlgHom.commutes]
  by_cases h0 : r - algebraMap K (Places.Rfin K F) c = 0
  · rw [sub_eq_zero.mp h0, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · have hne : incB K F r - cval K F q (phiX K F (incB K F r)) ≠ 0 := by
      rw [← hinc]
      exact fun h => h0 (incB_injective (by rw [h, map_zero]))
    have hpos := ord_sub_cval_pos hg q _ hf hne
    rw [← hinc, hq] at hpos
    change 0 < Places.ord (ptP φ) _ at hpos
    have h1 := apply_eq_zero_of_ord (φ := φ) h0 (by omega)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h1
    exact h1.symm

end Cst

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm2 =====
section

/-!
# S4-ThetaCube, file Asm2 (D-B4, part 6c): the pull-back of the cube divisor along `Φ3` and the assembly
* `cpull_PB`: `cpull` of `Φ3^* cubeZ` along any curve into `X1^n` is the signed sum of the seven `Θ` sides;
* **`cube_PP`**: `Φ3^* cubeZ` is the signed sum of the seven determinant divisors `dS` (by `eq_zero_of_lines`).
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

section Asm2

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`cpull` of `Φ3^* cubeZ` along any curve `L` into `X1^n`**: the signed sum over `S` of the `Θ` sides. -/
theorem cpull_PB (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    [IsDominant (Phi3 P0 n β).left] (L : X1O K F ⟶ PP K F n)
    (h012 : Avoid ((L ≫ psiS P0 n β {0, 1, 2}) ≫ transl (Jac K F) x0).left (Theta P0))
    (h01 : Avoid ((L ≫ psiS P0 n β {0, 1}) ≫ transl (Jac K F) x0).left (Theta P0))
    (h02 : Avoid ((L ≫ psiS P0 n β {0, 2}) ≫ transl (Jac K F) x0).left (Theta P0))
    (h12 : Avoid ((L ≫ psiS P0 n β {1, 2}) ≫ transl (Jac K F) x0).left (Theta P0))
    (h0 : Avoid ((L ≫ psiS P0 n β {0}) ≫ transl (Jac K F) x0).left (Theta P0))
    (h1 : Avoid ((L ≫ psiS P0 n β {1}) ≫ transl (Jac K F) x0).left (Theta P0))
    (h2 : Avoid ((L ≫ psiS P0 n β {2}) ≫ transl (Jac K F) x0).left (Theta P0)) :
    Avoid L.left (JacDivisors.pullback (Phi3 P0 n β).left (cubeZ P0 x0)) ∧
      cpull L.left (JacDivisors.pullback (Phi3 P0 n β).left (cubeZ P0 x0)) =
        cpull ((L ≫ psiS P0 n β {0, 1, 2}) ≫ transl (Jac K F) x0).left (Theta P0) -
          cpull ((L ≫ psiS P0 n β {0, 1}) ≫ transl (Jac K F) x0).left (Theta P0) -
          cpull ((L ≫ psiS P0 n β {0, 2}) ≫ transl (Jac K F) x0).left (Theta P0) -
          cpull ((L ≫ psiS P0 n β {1, 2}) ≫ transl (Jac K F) x0).left (Theta P0) +
          cpull ((L ≫ psiS P0 n β {0}) ≫ transl (Jac K F) x0).left (Theta P0) +
          cpull ((L ≫ psiS P0 n β {1}) ≫ transl (Jac K F) x0).left (Theta P0) +
          cpull ((L ≫ psiS P0 n β {2}) ≫ transl (Jac K F) x0).left (Theta P0) := by
  have e1 : (L ≫ Phi3 P0 n β) ≫ q1 K F = L ≫ psiS P0 n β {0} := by rw [Category.assoc, Phi3_q1]
  have e2 : (L ≫ Phi3 P0 n β) ≫ q2 K F = L ≫ psiS P0 n β {1} := by rw [Category.assoc, Phi3_q2]
  have e3 : (L ≫ Phi3 P0 n β) ≫ q3 K F = L ≫ psiS P0 n β {2} := by rw [Category.assoc, Phi3_q3]
  have hu : ∀ (a : Fin 3) (s : Finset (Fin 3)), a ∉ s →
      (L ≫ psiS P0 n β {a}) * (L ≫ psiS P0 n β s) = L ≫ psiS P0 n β (insert a s) := by
    intro a s ha
    rw [comp_psiS_mul P0 L β (Finset.disjoint_singleton_left.mpr ha), Finset.insert_eq]
  have e12 : ((L ≫ Phi3 P0 n β) ≫ q1 K F) * ((L ≫ Phi3 P0 n β) ≫ q2 K F) = L ≫ psiS P0 n β {0, 1} := by
    rw [e1, e2, hu 0 {1} (by decide)]
  have e13 : ((L ≫ Phi3 P0 n β) ≫ q1 K F) * ((L ≫ Phi3 P0 n β) ≫ q3 K F) = L ≫ psiS P0 n β {0, 2} := by
    rw [e1, e3, hu 0 {2} (by decide)]
  have e23 : ((L ≫ Phi3 P0 n β) ≫ q2 K F) * ((L ≫ Phi3 P0 n β) ≫ q3 K F) = L ≫ psiS P0 n β {1, 2} := by
    rw [e2, e3, hu 1 {2} (by decide)]
  have e123 : ((L ≫ Phi3 P0 n β) ≫ q1 K F) * ((L ≫ Phi3 P0 n β) ≫ q2 K F) * ((L ≫ Phi3 P0 n β) ≫ q3 K F) =
      L ≫ psiS P0 n β {0, 1, 2} := by
    rw [_root_.mul_assoc, e23, e1, hu 0 {1, 2} (by decide)]
  obtain ⟨hA, hc⟩ := cpull_cubeZ_X1 P0 hg x0 (L ≫ Phi3 P0 n β) (by rw [e123]; exact h012) (by rw [e12]; exact h01)
    (by rw [e13]; exact h02) (by rw [e23]; exact h12) (by rw [e1]; exact h0) (by rw [e2]; exact h1)
    (by rw [e3]; exact h2)
  refine ⟨avoid_pullback L.left (Phi3 P0 n β).left (cubeZ_mem P0 x0) hA, ?_⟩
  rw [← cpull_comp L.left (Phi3 P0 n β).left (cubeZ_mem P0 x0) hA]
  refine hc.trans ?_
  simp only [cubeC]
  rw [e123, e12, e13, e23, e1, e2, e3]

end Asm2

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

variable (P0 : Place K F) (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
  (hx0 : pt (Jac K F) x0 ∉ W P0) (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
  (π : Jac K F ⟶ Jac K F) [IsMonHom π]

/-- `c' G := (polyEnd π G ≫ τ_{x0})^* Θ`. -/
noncomputable def cc (G : ℤ[X]) : AlgebraicCycle (Jac K F).left ℤ :=
  cpull (IsogDegB.polyEnd π G ≫ transl (Jac K F) x0).left (Theta P0)

include hg hx0 in
theorem cD_eq (G : ℤ[X]) : cD P0 x0 π G = cc P0 x0 π G + cc P0 x0 π (-G) := by
  rw [cD, (cpull_DTh P0 hg x0 hx0 _).2, cc, cc, polyEnd_neg]

include hg hx0 in
theorem iform_cD (φ : Jac K F ⟶ Jac K F) [IsMonHom φ] :
    iform (Jac K F) g hdim (fun _ => cpull φ.left (DTh P0 x0)) =
      (degree φ.left : ℤ) * iform (Jac K F) g hdim (fun _ => DTh P0 x0) := by
  have h := iform_cpull_comp (Jac K F) g hdim φ 1 (DTh_mem P0 x0) (DTh_nonneg P0 hg x0 hx0)
    (by rw [transl_one, Category.comp_id]; exact (cpull_DTh P0 hg x0 hx0 φ).1)
  rwa [transl_one, Category.comp_id] at h

include hg hx0 in
theorem hzero_D : cD P0 x0 π 0 ∈ DegPoly.numKer (formTh K F g hdim) := by
  have h := cpull_eq_zero_of_eq_one (IsogDegB.polyEnd π 0) (polyEnd_zero π) 1 (DTh_mem P0 x0)
    (by rw [transl_one, Category.comp_id]; exact (cpull_DTh P0 hg x0 hx0 _).1)
  rw [transl_one, Category.comp_id] at h
  rw [cD, h]
  exact zero_mem _

include hg hx0 in
/-- `(D'^g) > 0`: expand `(A + B)^g`; every mixed term is an intersection number of effective divisors. -/
theorem iform_DTh_pos (hg' : ∃ x : (Jac K F).left, (g : ℕ∞) ≤ Order.height x) :
    0 < iform (Jac K F) g hdim (fun _ => DTh P0 x0) := by
  have hT := theta_mem_weilDivisors P0 hg
  have hA1 := avoid_one_transl P0 x0 hx0
  have hA2 := avoid_negJ_transl P0 x0 hx0
  have hW1 := pullback_mem_weilDivisors (transl (Jac K F) x0).left (Theta P0)
  have hW2 := pullback_mem_weilDivisors (negJ K F ≫ transl (Jac K F) x0).left (Theta P0)
  have h01 : ∀ z, 0 ≤ JacDivisors.pullback (transl (Jac K F) x0).left (Theta P0) z := by
    rw [← cpull_eq_pullback _ hT hA1]
    exact fun z => cpull_nonneg _ hT hA1 z fun w _ _ => Theta_nonneg P0 w
  have h02 : ∀ z, 0 ≤ JacDivisors.pullback (negJ K F ≫ transl (Jac K F) x0).left (Theta P0) z := by
    rw [← cpull_eq_pullback _ hT hA2]
    exact fun z => cpull_nonneg _ hT hA2 z fun w _ _ => Theta_nonneg P0 w
  rw [← formTh_apply, show (fun _ : Fin g => DTh P0 x0) =
      (fun _ => JacDivisors.pullback (transl (Jac K F) x0).left (Theta P0)) +
        (fun _ => JacDivisors.pullback (negJ K F ≫ transl (Jac K F) x0).left (Theta P0)) from rfl,
    MultilinearMap.map_add_univ]
  refine Finset.sum_pos' (fun s _ => ?_) ⟨Finset.univ, Finset.mem_univ _, ?_⟩
  · rw [formTh_apply, iform_eq_inumZ (Jac K F) (fun x => inferInstance) g hdim _
      (fun i => by unfold Finset.piecewise; split_ifs; exacts [hW1, hW2])
      (fun i z => by unfold Finset.piecewise; split_ifs; exacts [h01 z, h02 z]), inumZ]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · rw [Finset.piecewise_univ, formTh_apply, ← cpull_eq_pullback _ hT hA1,
      iform_cpull_transl (Jac K F) g hdim x0 hT (fun z => Theta_nonneg P0 z) hA1]
    exact iform_Theta_pos P0 hg g hdim hg'

include hg hx0 in
theorem hsym_D (G : ℤ[X]) : cD P0 x0 π (-G) - cD P0 x0 π G ∈ DegPoly.numKer (formTh K F g hdim) := by
  rw [cD, cD, polyEnd_neg, cpull_inv_DTh P0 hg x0 hx0, sub_self]
  exact zero_mem _

/-- The geometric input: a positive multiple of the cube divisor on `J^3` is principal. -/
def CubePrincipal : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ h : (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left.functionField, h ≠ 0 ∧
    JacDivisors.div _ h = n • cubeZ P0 x0

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrC =====
section

/-!
# S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
* `eq_zero_of_pullback_surj`: pull-back along a dominant surjection from `X1^n` is injective on Weil divisors;
* `div_sq_eq`: `div (f ^ 2) = div f + div f`;
* **`cubePrincipal_gram`**: `h := Π_S det (grJ S) ^ (±1)` has `div h = 2 • cubeZ` (`Φ3^# h = Π_S det_k ^ (±2)`,
  `cube_PP`), so `CubePrincipal P0 x0`.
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

section GrC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Pull-back along a dominant surjection from `X1^n` is injective on Weil divisors.** -/
theorem eq_zero_of_pullback_surj {n : ℕ} {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    [∀ z : (PP K F n).left, UniqueFactorizationMonoid ((PP K F n).left.presheaf.stalk z)]
    (Φ : (PP K F n).left ⟶ Y) [IsDominant Φ] (hsurj : Function.Surjective Φ)
    {E : AlgebraicCycle Y ℤ} (hE : E ∈ weilDivisors Y) (h0 : JacDivisors.pullback Φ E = 0) : E = 0 :=
  eq_zero_of_surj Φ hsurj hE fun i p hA' => by
    rw [cpull_comp _ Φ hE hA', h0, cpull_zero]
    rfl

end GrC

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_Val2 =====
section

/-!
# S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`

Generic:
* `ptOf_comp_xMap`, `symPt_comp_symMap`, `ptSet_comp_symMap`: the support of `y ∘ symMap f` is `(supp y) ∘ f`;
* `thetaK`, `psiJ_kpt`: `psiJ (kpt y) = [Z(y|S_g)] - [Θ]`; `cls_of_kpt`, `cls_mor`, `cls_mor_hom`: classes of `a` and `a ≫ mor φ hφ`.

For `J = J_{F-bar}` over `k-bar`:
* `PhiR_eq_pow`: `Φ b = (σ⁻¹ b)^q` on `Rfin`; `ptP_comp_PhiR`: the place of `χ ∘ Φ` is `σ_*` of the place of `χ`;
* `comp_PhiR_injective`, `Zdiv_image_PhiR`, `Zdiv_ptSet_PhiS`: `Z(y ∘ Φ_S) = σ_* Z(y)`;
* `cTheta = σ_*[Θ] - [Θ] ∈ Pic⁰`; **`jacPicEquiv_piJ0`**: `[a ≫ π_J⁰] = σ_*[a] + cTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory IsDedekindDomain
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR
open RamanujanPetersson.PicDescent

universe u

section SymPt

end SymPt

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **Values of `π_J⁰`**: a `K`-point `a` of `J` over `D(u0) ∩ D(Φ u0)` has `[a ≫ π_J⁰] = σ_*[a] + cTheta`. -/
theorem jacPicEquiv_piJ0 (a : 𝟙_ (Over (Spec (.of (kbar Fq Ω)))) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω))
    (z : BRing (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) →ₐ[kbar Fq Ω] kbar Fq Ω)
    (ha : a.left (IsLocalRing.closedPoint (kbar Fq Ω)) =
      jX0 (kbar Fq Ω) (Fbar Fq F Ω) (kpt (z.comp (IsScalarTower.toAlgHom (kbar Fq Ω)
        (LawRing (kbar Fq Ω) (Fbar Fq F Ω)) (BRing (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω)))))))) :
    ((Multiplicative.toAdd (jacPicEquiv _ _ (a ≫ piJ0 Fq F Ω hk)) : Pic0K _ _) : PicK _ _) =
      sigPic Fq F Ω hk ((Multiplicative.toAdd (jacPicEquiv _ _ a) : Pic0K _ _) : PicK _ _) +
        cTheta Fq F Ω hk :=
  cls_mor_hom _ (PhiS_u0_ne Fq F Ω hk) (sigPic Fq F Ω hk)
    (fun y => by rw [Zdiv_ptSet_PhiS, sigPic_mk]) a z ha

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Val3 =====
section

/-!
# S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`

Generic: `cls_mul` (classes of products of `K`-points add), `comp_mul_toUnit` (`a ≫ (ψ * (toUnit ≫ c)) = (a ≫ ψ) * c`).
For `J = J_{F-bar}`: `cPt` (the point of class `-cTheta`), `cls_cPt`, **`piJ`**, **`jacPicEquiv_piJ`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **`π_J`**: the `q`-Frobenius of `J = J_{F-bar}` over `k-bar`: `π_J⁰` followed by translation by `cPt`. -/
noncomputable def piJ : Jac (kbar Fq Ω) (Fbar Fq F Ω) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω) :=
  piJ0 Fq F Ω hk * (toUnit _ ≫ cPt Fq F Ω hk)

end Spec

end RamanujanPetersson.JacFrob


end


