-- Prove2me | Definitions.hex_c3.hex_8d.Def_RPLib_FX_Lisse2D_184
-- name    : RPLib_FX_Lisse2D_184
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:20:44.577194+00:00
-- url     : https://prove2.me/theorems/c38d28ba-63a6-5595-8e13-31ab70bae326
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 184
-- statement:
--   File 184 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacLaw_InstBase`: S4-JacLaw, file O10e (part Base): points below points of `D(numA _)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_6f.hex_aa.Def_RPLib_FX_Lisse2D_115

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 184

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacLaw_InstBase`: S4-JacLaw, file O10e (part Base): points below points of `D(numA _)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_A =====
section

/-!
# S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`

* `Pic Fq F := Divisor Fq F ⧸ princ Fq F`, `degPic`, `Pic0 Fq F := ker degPic`.
* `exists_deg_one` (**F. K. Schmidt**, from S3-ZetaSB's `delta_eq_one`): with full constant field there is a
  divisor of degree `1`.
* `finite_Pic0`, `card_Pic0_eq_hcl`: `Pic⁰` is finite and its order is the number of classes of any degree
  `N ≥ 2g - 1`; `card_Pic0_mul`: `A_N (q - 1) = h (q ^ (N + 1 - g) - 1)` with `h = #Pic⁰`.
* `prod_eq_of_newton` (abstract power-series lemma) and **`classNumber_eq_prod`**: for EVERY multiset `c ⊆ ℂ` with
  `N_m = 1 + q^m - Σ_i c_i^m` for all `m ≥ 1`, `#Pic⁰(F) = Π_i (1 - c_i)`, i.e. `h = L(1)`.
* `classNumber_zeta`: the same together with S3-ZetaSB's `zeta_shape` (`#c ≤ 2g`, `‖c_i‖ ≤ √q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places RR ZetaSB

section PS

open PowerSeries

end PS

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **F. K. Schmidt**: with full constant field there is a divisor of degree `1`. -/
theorem exists_deg_one (hk : constField Fq F = ⊥) : ∃ D : Divisor Fq F, Divisor.deg D = 1 := by
  obtain ⟨-, D, hD⟩ := delta_mem Fq F
  exact ⟨D, by rw [hD, delta_eq_one Fq F hk, Nat.cast_one]⟩

end Pic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CoreA_ZInt =====
section

/-!
# S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function

For a function field `F / Fq` with full constant field, `q = #Fq`, `g = genusF Fq F`, `A_n = numEff Fq F n`, and
ANY multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`):
* `prod_eq_zeta_F` (Z1): `Π_i (1 - c_i X) = (1 - X)(1 - q X) Σ_n A_n X^n` in `ℂ⟦X⟧`;
* `exists_int_poly` (Z1): `Π_i (1 - c_i X)` has integer coefficients;
* `numEff_top'` (Z2): `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` (`g ≥ 1`, `h = #Pic⁰`), from Riemann-Roch:
  a class of degree `2g - 2` has `ℓ = g` if it is canonical and `ℓ = g - 1` otherwise;
* **`card_eq_two_genus`** (Z2): if moreover `#c ≤ 2g`, then `#c = 2g`, `Π_i c_i = q^g`, and `Π_i (1 - c_i X)` is the
  image of an integer polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.CoreA

open Places RR ZetaSB PicDescent

section PS

open PowerSeries

end PS

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

open PowerSeries in
/-- Z1, concrete: `Π (1 - c_i X) = (1 - X)(1 - q X) Z(X)` with `Z(X) = Σ A_n X^n`. -/
theorem prod_eq_zeta_F (hk : constField Fq F = ⊥) (c : Multiset ℂ)
    (hc : ∀ m : ℕ, 1 ≤ m →
      (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) :
    (c.map fun r => 1 - C r * X).prod = (1 - C 1 * X) * ((1 - C (Fintype.card Fq : ℂ) * X) *
      PowerSeries.mk fun k => (numEff Fq F k : ℂ)) := by
  refine prod_eq_zeta (fun k => (numEff Fq F k : ℂ)) (fun j => (numPoints Fq F j : ℂ)) _ c
    (by simp [numEff_zero]) ?_ (fun k => hc (k + 1) (Nat.succ_pos k))
  intro k
  have h := newton_delta' Fq F k
  simp only [delta_eq_one Fq F hk, one_mul] at h
  have h' := congrArg (Nat.cast : ℕ → ℂ) h
  push_cast at h'
  linear_combination h'

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_Kummer_Frob =====
section

/-!
# S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

* `geomFrobH1_mem_curveH1par`: the geometric Frobenius preserves `H¹_par`.
* `piBar_toBar`, `divN_frobF`, `psiAt_frobF`: the arithmetic Frobenius `π` on `Pic(X̄)` and `[div(a)/N]`.
* `frobLift_Fc`: an arithmetic Frobenius lift `φ ∈ π₁(U)` restricts to `frobF` on every constant level `F_m`.
* `Psi_frob`: `Ψ(φ α) = π Ψ(α)`.
* `exists_kummerPicEquiv_frob` (**K5e**): `Φ : H¹_par ≃+ Pic⁰(X̄)[N]` with `Φ[kchar α] = Ψ α` and
  `π (Φ (F x)) = q • Φ x` for the geometric Frobenius `F` (the `μ_N⁻¹` twist, review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section ParFrob

end ParFrob

section DivFrob

end DivFrob

section FrobPic

end FrobPic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

section PsiFrob

variable {N : ℕ} [NeZero N]

include hk hq he in
theorem Psi_rad_map_inv {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ) {α : (maxUnram (Rfin Fq F) F)ˣ}
    (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N) :
    Psi hk N α = piBar (AlgebraicClosure F) hk
      (Psi hk N (Units.map ((φ⁻¹ : Pi1 (Rfin Fq F) F) : maxUnram (Rfin Fq F) F →* maxUnram (Rfin Fq F) F) α)) := by
  have hPsi := Psi_frob hk hq he hφ (rad_map φ⁻¹ hα)
  rw [units_map_aut_inv] at hPsi
  exact hPsi

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_JacLaw_Law =====
section

/-!
# S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities

* `eq_of_ptSet_eq`: reduced points of `Sym^n` with the same support are equal.
* `back_mr`, `back_rm` (supports, two swap steps each): `r(a, m(a,b)) = b` and `m(a, r(a,c)) = c`.
* Generic source `T` (reduced, f.g.): `mOut D3 D2 c0 c1 φa φb : Sym^g → T[1/u3][1/u2]` with points
  `ν2(ν3(a + b + c0) + c1)`, and `rOut D3 D2 c0 c1 φa φc` with points `ν3(a + ν2(c + c1) + c0)` (the inverse
  `l(c,b)` of the other translation is `rOut` with `φa := φb` and its own data); point lemmas `pts_mOut`, `pts_rOut`.
* Composite identities at points: `r_mOut`, `l_mOut`, `m_rOut`, `m_lOut`.
* `LawData K F`: padding tuples and six choice data (roles m, r, l at levels 3 and 2, same `Hn` per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

end NuData

section Maps

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]

/-- The point of `T` below a point of the target of `rOut`. -/
noncomputable def rBase {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3))
    (D2 : NuData K F (genusFK K F + r2)) (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K))
    (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)) (φa φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (x : Localization.Away (padMap (rSum D2 c1 φa φc) c0 rfl D3.good) →ₐ[K] K) : T →ₐ[K] K :=
  baseAway _ (baseAway _ x)

variable {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3)) (D2 : NuData K F (genusFK K F + r2))
  (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))

open Classical in
theorem pts_rOut (φa φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (x : Localization.Away (padMap (rSum D2 c1 φa φc) c0 rfl D3.good) →ₐ[K] K) :
    ∃ (y2 : SymRing K (Places.Rfin K F) (genusFK K F + r2) →ₐ[K] K)
      (y3 : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r3) →ₐ[K] K), y2 D2.good ≠ 0 ∧
      y3 D3.good ≠ 0 ∧ ptSet y2 = ptSet ((rBase D3 D2 c0 c1 φa φc x).comp φc) ∪ Finset.univ.image c1 ∧
      ptSet y3 = ptSet ((rBase D3 D2 c0 c1 φa φc x).comp φa) ∪ D2.nuF y2 ∪ Finset.univ.image c0 ∧
      ptSet (x.comp (rOut D3 D2 c0 c1 φa φc)) = D3.nuF y3 := by
  refine ⟨(baseAway _ (baseAway _ x)).comp (padMap φc c1 rfl),
    (baseAway _ x).comp (padMap (rSum D2 c1 φa φc) c0 rfl),
    D2.good_base (padMap φc c1 rfl) (baseAway _ x),
    D3.good_base (padMap (rSum D2 c1 φa φc) c0 rfl) x, ?_, ?_,
    D3.ptSet_nuStep (padMap (rSum D2 c1 φa φc) c0 rfl) x⟩
  · rw [comp_padMap, ptSet_padPt]
    rfl
  · rw [comp_padMap, ptSet_padPt]
    show ptSet ((baseAway _ x).comp (sumMap ((IsScalarTower.toAlgHom K T
      (Localization.Away (padMap φc c1 rfl D2.good))).comp φa) (rIn D2 c1 φc))) ∪ Finset.univ.image c0 = _
    rw [comp_sumMap, ptSet_sumPt]
    exact congrArg (fun s => ptSet ((rBase D3 D2 c0 c1 φa φc x).comp φa) ∪ s ∪ Finset.univ.image c0)
      (D2.ptSet_nuStep (padMap φc c1 rfl) (baseAway _ x))

end Maps

section Comp

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]
  {T' : Type*} [CommRing T'] [Algebra K T'] [IsReduced T'] [Algebra.FiniteType K T']
  {r3 r2 : ℕ} {D3 D3' : NuData K F (genusFK K F + genusFK K F + r3)} {D2 D2' : NuData K F (genusFK K F + r2)}
  {c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)} {c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)}

/-- `r(a, m(a,b)) = b` at points (`D3', D2'` the `r` data). -/
theorem r_mOut (h3 : D3'.Hn = D3.Hn) (h2 : D2'.Hn = D2.Hn) {φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T}
    {ψa ψc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T'}
    (x : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K)
    (x' : Localization.Away (padMap (rSum D2' c1 ψa ψc) c0 rfl D3'.good) →ₐ[K] K)
    (ha : (rBase D3' D2' c0 c1 ψa ψc x').comp ψa = (mBase D3 D2 c0 c1 φa φb x).comp φa)
    (hc : (rBase D3' D2' c0 c1 ψa ψc x').comp ψc = x.comp (mOut D3 D2 c0 c1 φa φb)) :
    x'.comp (rOut D3' D2' c0 c1 ψa ψc) = (mBase D3 D2 c0 c1 φa φb x).comp φb := by
  classical
  obtain ⟨y3, y2, hy3, hy2, e3, e2, em⟩ := pts_mOut D3 D2 c0 c1 φa φb x
  obtain ⟨y2', y3', hy2', hy3', e2', e3', er⟩ := pts_rOut D3' D2' c0 c1 ψa ψc x'
  rw [ha] at e3'
  rw [hc, em] at e2'
  have key := NuData.back_mr rfl rfl h3 h2 hy3 hy2 hy2' hy3' (card_ptSet_le _) (card_ptSet_le _)
    (card_image_tuple c0) (card_image_tuple c1) e3 e2 e2' e3'
  exact eq_of_ptSet_eq (by rw [er, key]) (by rw [er, NuData.card_nuF hy3'])

/-- `l(m(a,b), b) = a` at points (`l(c,b) = rOut` with first argument `b`; `D3', D2'` the `l` data). -/
theorem l_mOut (h3 : D3'.Hn = D3.Hn) (h2 : D2'.Hn = D2.Hn) {φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T}
    {ψb ψc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T'}
    (x : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K)
    (x' : Localization.Away (padMap (rSum D2' c1 ψb ψc) c0 rfl D3'.good) →ₐ[K] K)
    (hb : (rBase D3' D2' c0 c1 ψb ψc x').comp ψb = (mBase D3 D2 c0 c1 φa φb x).comp φb)
    (hc : (rBase D3' D2' c0 c1 ψb ψc x').comp ψc = x.comp (mOut D3 D2 c0 c1 φa φb)) :
    x'.comp (rOut D3' D2' c0 c1 ψb ψc) = (mBase D3 D2 c0 c1 φa φb x).comp φa := by
  classical
  obtain ⟨y3, y2, hy3, hy2, e3, e2, em⟩ := pts_mOut D3 D2 c0 c1 φa φb x
  obtain ⟨y2', y3', hy2', hy3', e2', e3', er⟩ := pts_rOut D3' D2' c0 c1 ψb ψc x'
  rw [hb] at e3'
  rw [hc, em] at e2'
  rw [Finset.union_comm (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa))] at e3
  have key := NuData.back_mr rfl rfl h3 h2 hy3 hy2 hy2' hy3' (card_ptSet_le _) (card_ptSet_le _)
    (card_image_tuple c0) (card_image_tuple c1) e3 e2 e2' e3'
  exact eq_of_ptSet_eq (by rw [er, key]) (by rw [er, NuData.card_nuF hy3'])

/-- `m(a, r(a,c)) = c` at points (`D3, D2` the `r` data, `D3', D2'` the `m` data). -/
theorem m_rOut (h3 : D3'.Hn = D3.Hn) (h2 : D2'.Hn = D2.Hn) {ψa ψc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T}
    {φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T'}
    (x' : Localization.Away (padMap (rSum D2 c1 ψa ψc) c0 rfl D3.good) →ₐ[K] K)
    (x : Localization.Away (padMap (mIn D3' c0 φa φb) c1 rfl D2'.good) →ₐ[K] K)
    (ha : (mBase D3' D2' c0 c1 φa φb x).comp φa = (rBase D3 D2 c0 c1 ψa ψc x').comp ψa)
    (hb : (mBase D3' D2' c0 c1 φa φb x).comp φb = x'.comp (rOut D3 D2 c0 c1 ψa ψc)) :
    x.comp (mOut D3' D2' c0 c1 φa φb) = (rBase D3 D2 c0 c1 ψa ψc x').comp ψc := by
  classical
  obtain ⟨y2, y3, hy2, hy3, e2, e3, er⟩ := pts_rOut D3 D2 c0 c1 ψa ψc x'
  obtain ⟨y3', y2', hy3', hy2', e3', e2', em⟩ := pts_mOut D3' D2' c0 c1 φa φb x
  rw [ha, hb, er] at e3'
  have key := NuData.back_rm rfl rfl h3 h2 hy2 hy3 hy3' hy2' (card_ptSet_le _) (card_ptSet_le _)
    (card_image_tuple c0) (card_image_tuple c1) e2 e3 e3' e2'
  exact eq_of_ptSet_eq (by rw [em, key]) (by rw [em, NuData.card_nuF hy2'])

/-- `m(l(c,b), b) = c` at points (`D3, D2` the `l` data, `D3', D2'` the `m` data). -/
theorem m_lOut (h3 : D3'.Hn = D3.Hn) (h2 : D2'.Hn = D2.Hn) {ψb ψc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T}
    {φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T'}
    (x' : Localization.Away (padMap (rSum D2 c1 ψb ψc) c0 rfl D3.good) →ₐ[K] K)
    (x : Localization.Away (padMap (mIn D3' c0 φa φb) c1 rfl D2'.good) →ₐ[K] K)
    (ha : (mBase D3' D2' c0 c1 φa φb x).comp φa = x'.comp (rOut D3 D2 c0 c1 ψb ψc))
    (hb : (mBase D3' D2' c0 c1 φa φb x).comp φb = (rBase D3 D2 c0 c1 ψb ψc x').comp ψb) :
    x.comp (mOut D3' D2' c0 c1 φa φb) = (rBase D3 D2 c0 c1 ψb ψc x').comp ψc := by
  classical
  obtain ⟨y2, y3, hy2, hy3, e2, e3, er⟩ := pts_rOut D3 D2 c0 c1 ψb ψc x'
  obtain ⟨y3', y2', hy3', hy2', e3', e2', em⟩ := pts_mOut D3' D2' c0 c1 φa φb x
  rw [ha, hb, er, Finset.union_comm (D3.nuF y3)] at e3'
  have key := NuData.back_rm rfl rfl h3 h2 hy2 hy3 hy3' hy2' (card_ptSet_le _) (card_ptSet_le _)
    (card_image_tuple c0) (card_image_tuple c1) e2 e3 e3' e2'
  exact eq_of_ptSet_eq (by rw [em, key]) (by rw [em, NuData.card_nuF hy2'])

end Comp

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

end NestC

section TT

end TT

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace LawData

variable (L : LawData K F)

/-- `r(a,c)` on `T0[1/v2][1/v3]`. -/
noncomputable abbrev rOutL := rOut (T := T0 K F) L.Dr3 L.Dr2 L.c0 L.c1 (iL K F) (iR K F)
/-- `l(c,b) = ν3(b + ν2(c + c1) + c0)`. -/
noncomputable abbrev lOutL := rOut (T := T0 K F) L.Dl3 L.Dl2 L.c0 L.c1 (iR K F) (iL K F)

noncomputable abbrev rU := tgtW L.rOutL
noncomputable abbrev lU := tgtW L.lOutL

noncomputable abbrev ωr : T0 K F := numA L.rU
noncomputable abbrev ρr := nestC L.rOutL
noncomputable abbrev ωl : T0 K F := numA L.lU
noncomputable abbrev lal := nestC L.lOutL

/-- The point of `T0` below a point of `T0[1/u3][1/u2]` (`m`), resp. of the `r`, `l` targets. -/
noncomputable abbrev mB (y : Localization.Away L.mU →ₐ[K] K) :=
  mBase (T := T0 K F) L.Dm3 L.Dm2 L.c0 L.c1 (iL K F) (iR K F) y

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_InstBase =====
section

/-!
# S4-JacLaw, file O10e (part Base): points below points of `D(numA _)`

`mB_L mB_R rB_L rB_R lB_L lB_R` (`nestK_base` at `T0`, `iL`, `iR`: the base of `x ∘ nestK` is `pL x`, `pR x`)
and `m_nest r_nest l_nest` (`x ∘ μm = (x ∘ nestK) ∘ mOutL`, etc.).
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace LawData

variable (L : LawData K F)

section Base

variable (xr : Localization.Away L.ωr →ₐ[K] K) (xl : Localization.Away L.ωl →ₐ[K] K)

theorem r_nest : xr.comp L.ρr = (xr.comp (nestK (K := K) L.rU)).comp L.rOutL :=
  (AlgHom.comp_assoc _ _ _).symm
theorem l_nest : xl.comp L.lal = (xl.comp (nestK (K := K) L.lU)).comp L.lOutL :=
  (AlgHom.comp_assoc _ _ _).symm

end Base

end LawData

end Inst

end RamanujanPetersson.JacLaw


end


