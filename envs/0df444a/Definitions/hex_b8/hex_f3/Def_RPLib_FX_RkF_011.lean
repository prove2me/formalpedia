-- Prove2me | Definitions.hex_b8.hex_f3.Def_RPLib_FX_RkF_011
-- name    : RPLib_FX_RkF_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:45:04.540495+00:00
-- url     : https://prove2.me/theorems/b8f39d49-29d4-5756-83f8-87ab40cf2c79
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 011
-- statement:
--   File 011 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_Tower2`: S4-Lefschetz, L7b4: the limit cone complex over `O`
--   * `S4.Def_RP_Lefschetz_Tower3`: S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`
--   * `S4.Def_RP_Lefschetz_Tower4`: S4-Lefschetz, L7 Tower4: the limit complex over the fraction field and rationality of `L`
--   * `S4.Def_RP_Lefschetz_OCone`: S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)
--   * `S4.Def_RP_FrobScalar_Grp`: S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)
--   * `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
--   * `S4.Def_RP_WeightDrop_H2T`: S4-Degeneration, WD-H2T: annihilating polynomials for `Frob | H²` of a `ConeHyp` tower over `E` (K5, step (iii))
--   * `S4.Def_RP_RankinFamily_H2`: S4-RankinFamily, file H2: `Frob | H²_c` from the geometric coinvariants, levels (K10)
--   * `S4.Def_RP_RankinFamily_Fix`: S4-RankinFamily, file Fix: a power of Frobenius fixes the geometric invariants of `(V ⊗ V^∨)^{⊗a}` (K8c in K10)
--   * `S4.Def_RP_RankinFamily_H2Cv`: S4-RankinFamily, file H2Cv: `Frob | H²_c` on a curve from the geometric coinvariants (K10)
--   * `S4.Def_RP_RankinFamily_H2Ad`: S4-RankinFamily, file H2Ad: `H²_c(U, (F ⊗ F^∨)^{⊗k})` is pure of weight 2 (K8c in K10)
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_EtArith_B1_InstA2`: S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`
--   * `S4.Def_RP_FibBound_B_Mv`: S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`
--   * `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
--   * `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
--   * `S4.Def_RP_RankinFamily_PureR`: S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_05.hex_b3.Def_RPLib_FX_RkF_001
import Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
import Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
import Definitions.hex_14.hex_ed.Def_RPLib_FX_RkF_004
import Definitions.hex_d1.hex_90.Def_RPLib_FX_RkF_005
import Definitions.hex_9b.hex_75.Def_RPLib_FX_RkF_006
import Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 011

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_Tower2`: S4-Lefschetz, L7b4: the limit cone complex over `O`
* `S4.Def_RP_Lefschetz_Tower3`: S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`
* `S4.Def_RP_Lefschetz_Tower4`: S4-Lefschetz, L7 Tower4: the limit complex over the fraction field and rationality of `L`
* `S4.Def_RP_Lefschetz_OCone`: S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)
* `S4.Def_RP_FrobScalar_Grp`: S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)
* `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
* `S4.Def_RP_WeightDrop_H2T`: S4-Degeneration, WD-H2T: annihilating polynomials for `Frob | H²` of a `ConeHyp` tower over `E` (K5, step (iii))
* `S4.Def_RP_RankinFamily_H2`: S4-RankinFamily, file H2: `Frob | H²_c` from the geometric coinvariants, levels (K10)
* `S4.Def_RP_RankinFamily_Fix`: S4-RankinFamily, file Fix: a power of Frobenius fixes the geometric invariants of `(V ⊗ V^∨)^{⊗a}` (K8c in K10)
* `S4.Def_RP_RankinFamily_H2Cv`: S4-RankinFamily, file H2Cv: `Frob | H²_c` on a curve from the geometric coinvariants (K10)
* `S4.Def_RP_RankinFamily_H2Ad`: S4-RankinFamily, file H2Ad: `H²_c(U, (F ⊗ F^∨)^{⊗k})` is pure of weight 2 (K8c in K10)
* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_EtArith_B1_InstA2`: S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`
* `S4.Def_RP_FibBound_B_Mv`: S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`
* `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
* `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
* `S4.Def_RP_RankinFamily_PureR`: S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_Tower2 =====
section

/-!
# S4-Lefschetz, L7b4: the limit cone complex over `O`

Under `ConeHyp`, the matrices of `d⁰, d¹` and of the Frobenius maps (`ρ ψ`, `frob1`, `frob2`) in the compatible bases
`B0, B1, B2` form compatible systems; their limits over `O` (`D0inf`, `D1inf`, `F0inf`, `F1inf`, `F2inf`) satisfy
* `D1inf * D0inf = 0`, `F1inf * D0inf = D0inf * F0inf`, `F2inf * D1inf = D1inf * F1inf`;
* `π_(n+1) (tr (F_i inf ^ m)) = tr (F_i ^ m | K^i_(n+1))` (`trace_F0`, `trace_F1`, `trace_F2`);
* `D0inf` is injective (`D0inf_inj`, `S` nonempty).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx Module

section Ext

end Ext

section Mats

variable {O : Type} [CommRing O] {T : CoeffTower O} {l : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} {F : RepTower T G r}
  {Γ : Subgroup G} {S : Type} {I : S → Subgroup G} (H : ConeHyp F Γ I l)

theorem ConeHyp.D1_compat (n : ℕ) : H.D1 n = (H.D1 (n + 1)).map (T.t (n + 1)) :=
  toMatrix_compat (T.t (n + 1)) (p1 F Γ S (n + 1)) (p2 F Γ I (n + 1)) (H.B1 (n + 1)) (H.B1 n) (H.B2 (n + 1))
    (H.B2 n) (H.B1_compat n) (H.B2_compat n) _ _
    (fun x => K2red_cx1 (redV T r (n + 1)) (F.compat (n + 1)) Γ I (F.isOpen_ker (n + 2)) (F.isOpen_ker (n + 1)) x)

/-- The limit of `d¹` over `O`. -/
def ConeHyp.D1inf : Matrix (Fin (rk2 F Γ I)) (Fin (rk1 F Γ S)) O := limMat T H.D1 H.D1_compat

theorem ConeHyp.D1_mul_D0 : H.D1inf * H.D0inf = 0 := by
  refine tower_mat_ext T _ _ fun n => ?_
  rw [Matrix.map_mul, ConeHyp.D1inf, ConeHyp.D0inf, π_limMat, π_limMat, ConeHyp.D1, ConeHyp.D0,
    ← LinearMap.toMatrix_comp, cx1_comp_cx0, map_zero]
  ext i j
  simp

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

theorem ConeHyp.F2_compat (n : ℕ) : H.F2 ψ t h hI n = (H.F2 ψ t h hI (n + 1)).map (T.t (n + 1)) :=
  toMatrix_compat (T.t (n + 1)) (p2 F Γ I (n + 1)) (p2 F Γ I (n + 1)) (H.B2 (n + 1)) (H.B2 n) (H.B2 (n + 1))
    (H.B2 n) (H.B2_compat n) (H.B2_compat n) _ _
    (fun x => K2red_frob2 (redV T r (n + 1)) (F.compat (n + 1)) Γ I ψ t h hI x)

/-- The limit of `frob2` over `O`. -/
def ConeHyp.F2inf : Matrix (Fin (rk2 F Γ I)) (Fin (rk2 F Γ I)) O :=
  limMat T (H.F2 ψ t h hI) (H.F2_compat ψ t h hI)

theorem ConeHyp.F1_mul_D0 : H.F1inf ψ t h * H.D0inf = H.D0inf * F0inf F ψ := by
  refine tower_mat_ext T _ _ fun n => ?_
  rw [Matrix.map_mul, Matrix.map_mul, ConeHyp.F1inf, ConeHyp.D0inf, F0inf, π_limMat, π_limMat, π_limMat,
    ConeHyp.F1, ConeHyp.D0, F0, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
    cx0_frob (F.ρ (n + 1)) Γ ψ t h (F.isOpen_ker (n + 1))]

theorem ConeHyp.F2_mul_D1 : H.F2inf ψ t h hI * H.D1inf = H.D1inf * H.F1inf ψ t h := by
  refine tower_mat_ext T _ _ fun n => ?_
  rw [Matrix.map_mul, Matrix.map_mul, ConeHyp.F2inf, ConeHyp.D1inf, ConeHyp.F1inf, π_limMat, π_limMat, π_limMat,
    ConeHyp.F2, ConeHyp.D1, ConeHyp.F1, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
    cx1_frob (F.ρ (n + 1)) Γ I ψ t h (F.isOpen_ker (n + 1)) hI]

theorem ConeHyp.trace_F2 (n m : ℕ) :
    T.π (n + 1) (Matrix.trace (H.F2inf ψ t h hI ^ m)) =
      LinearMap.trace (T.Λ (n + 1)) _ (frob2 (F.ρ (n + 1)) Γ I ψ t h hI ^ m) := by
  rw [ConeHyp.F2inf, π_trace_pow_limMat, LinearMap.trace_eq_matrix_trace (T.Λ (n + 1)) (H.B2 n),
    ← LinearMap.toMatrix_pow]
  rfl

end Mats

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Tower3 =====
section

/-!
# S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`

For matrices over a field `E` forming a three-term complex `E^r0 -D0-> E^r1 -D1-> E^r2` (`D1 D0 = 0`, `D0` injective)
with a compatible endomorphism `(F0, F1, F2)`:
* `H1E = ker d¹ / im d⁰`, `H2E = coker d¹`, `frobH1`, `frobH2` the induced endomorphisms;
* `euler_E`: `tr F0^m - tr F1^m + tr F2^m = tr(F^m | H²) - tr(F^m | H¹)` for all `m`;
* `rationality` (char 0): a power series `L` with `L(0) = 1` and `L' = L · Σ_k N_(k+1) X^k`,
  `N_m = tr F0^m - tr F1^m + tr F2^m`, satisfies `L · det(1 - F X | H²) = det(1 - F X | H¹)`; such an `L` exists
  (`exists_L`). So `L = det(1 - F X | H¹) / det(1 - F X | H²)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open LinearMap (trace)

section Pow

end Pow

section Field

variable {E : Type*} [Field E] {r0 r1 r2 : ℕ}

variable (D0 : Matrix (Fin r1) (Fin r0) E) (D1 : Matrix (Fin r2) (Fin r1) E) (hD : D1 * D0 = 0)

variable {D0 D1} {F0 : Matrix (Fin r0) (Fin r0) E} {F1 : Matrix (Fin r1) (Fin r1) E}
  {F2 : Matrix (Fin r2) (Fin r2) E} (hF1 : F1 * D0 = D0 * F0) (hF2 : F2 * D1 = D1 * F1)

/-- **Rationality**: `L(X) · det(1 - F X | H²) = det(1 - F X | H¹)` for the series `L` with `L(0) = 1` and
`L' = L · Σ_k N_(k+1) X^k`. -/
theorem rationality [CharZero E] (hinj : Function.Injective (Matrix.toLin' D0)) (L : PowerSeries E)
    (hL0 : PowerSeries.constantCoeff L = 1) (hL : PowerSeries.derivative E L = L * lefSeries F0 F1 F2) :
    L * (detH2 hF2 : PowerSeries E) = (detH1 hD hF1 hF2 : PowerSeries E) :=
  (rat_core _ _ _ (lefSeries_eq hD hF1 hF2 hinj)).1 L hL0 hL

include hD hF1 hF2 in
/-- The series `L` exists: `L = det(1 - F X | H¹) / det(1 - F X | H²)`. -/
theorem exists_L [CharZero E] (hinj : Function.Injective (Matrix.toLin' D0)) :
    ∃ L : PowerSeries E, PowerSeries.constantCoeff L = 1 ∧
      PowerSeries.derivative E L = L * lefSeries F0 F1 F2 :=
  (rat_core _ _ _ (lefSeries_eq hD hF1 hF2 hinj)).2

end Field

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Tower4 =====
section

/-!
# S4-Lefschetz, L7 Tower4: the limit complex over the fraction field and rationality of `L`

For a tower satisfying `ConeHyp` and an `O`-field of fractions `E`, the limit matrices `D0inf, D1inf, F0inf, F1inf,
F2inf` mapped to `E` form a three-term complex with injective `d⁰` and a compatible Frobenius. With
`Ninf m = tr F0^m - tr F1^m + tr F2^m` (over `O`; its reduction at level `n + 1` is the alternating trace sum of the
level-`n + 1` cone complex), every power series `L` over `E` with `L(0) = 1` and `L' = L · Σ_k Ninf(k+1) X^k` satisfies
`L · det(1 - F X | H²) = det(1 - F X | H¹)` (`ConeHyp.rationality_E`), and the same holds for any `N : ℕ → O` whose
reductions agree with the level trace sums (`ConeHyp.rationality_of_levels`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx Module

section Clear

end Clear

section Tower

variable {O : Type} [CommRing O] {T : CoeffTower O} {l : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} {F : RepTower T G r}
  {Γ : Subgroup G} {S : Type} {I : S → Subgroup G} (H : ConeHyp F Γ I l)
  (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E]

/-- `d¹` of the limit complex over `E`. -/
def ConeHyp.D1E : Matrix (Fin (rk2 F Γ I)) (Fin (rk1 F Γ S)) E := H.D1inf.map (algebraMap O E)

theorem ConeHyp.D1E_mul_D0E : H.D1E E * H.D0E E = 0 := by
  rw [ConeHyp.D1E, ConeHyp.D0E, ← Matrix.map_mul, H.D1_mul_D0]
  ext i j
  simp

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

/-- Frobenius on `K²` over `E`. -/
def ConeHyp.F2E : Matrix (Fin (rk2 F Γ I)) (Fin (rk2 F Γ I)) E := (H.F2inf ψ t h hI).map (algebraMap O E)

theorem ConeHyp.F1E_mul_D0E : H.F1E E ψ t h * H.D0E E = H.D0E E * F0E F E ψ := by
  rw [ConeHyp.F1E, ConeHyp.D0E, F0E, ← Matrix.map_mul, ← Matrix.map_mul, H.F1_mul_D0]

theorem ConeHyp.F2E_mul_D1E : H.F2E E ψ t h hI * H.D1E E = H.D1E E * H.F1E E ψ t h := by
  rw [ConeHyp.F2E, ConeHyp.D1E, ConeHyp.F1E, ← Matrix.map_mul, ← Matrix.map_mul, H.F2_mul_D1]

/-- `N_m = tr F0^m - tr F1^m + tr F2^m` for the limit matrices over `O`. -/
def ConeHyp.Ninf (m : ℕ) : O :=
  Matrix.trace (F0inf F ψ ^ m) - Matrix.trace (H.F1inf ψ t h ^ m) + Matrix.trace (H.F2inf ψ t h hI ^ m)

/-- The reduction of `Ninf m` at level `n + 1` is the alternating trace sum of the level-`n + 1` cone complex. -/
theorem ConeHyp.π_Ninf (n m : ℕ) : T.π (n + 1) (H.Ninf ψ t h hI m) =
    LinearMap.trace (T.Λ (n + 1)) _ (F.ρ (n + 1) ψ ^ m) -
      LinearMap.trace (T.Λ (n + 1)) _ (frob1 (F.ρ (n + 1)) Γ ψ t h ^ m) +
      LinearMap.trace (T.Λ (n + 1)) _ (frob2 (F.ρ (n + 1)) Γ I ψ t h hI ^ m) := by
  rw [ConeHyp.Ninf, map_add, map_sub, trace_F0, H.trace_F1, H.trace_F2]

theorem ConeHyp.lefSeries_E : lefSeries (F0E F E ψ) (H.F1E E ψ t h) (H.F2E E ψ t h hI) =
    PowerSeries.mk fun k => algebraMap O E (H.Ninf ψ t h hI (k + 1)) := by
  ext k
  simp only [lefSeries, PowerSeries.coeff_mk, ConeHyp.Ninf, map_add, map_sub, AddMonoidHom.map_trace,
    Matrix.map_pow, F0E, ConeHyp.F1E, ConeHyp.F2E]

/-- **Rationality over `E`**: `L · det(1 - F X | H²) = det(1 - F X | H¹)` for the `E`-cohomology of the limit
complex, whenever `L(0) = 1` and `L' = L · Σ_k Ninf(k+1) X^k`. -/
theorem ConeHyp.rationality_E [Nonempty S] [CharZero E] (L : PowerSeries E) (hL0 : PowerSeries.constantCoeff L = 1)
    (hL : PowerSeries.derivative E L = L * PowerSeries.mk fun k => algebraMap O E (H.Ninf ψ t h hI (k + 1))) :
    L * (detH2 (H.F2E_mul_D1E E ψ t h hI) : PowerSeries E) =
      (detH1 (H.D1E_mul_D0E E) (H.F1E_mul_D0E E ψ t h) (H.F2E_mul_D1E E ψ t h hI) : PowerSeries E) :=
  rationality (H.D1E_mul_D0E E) (H.F1E_mul_D0E E ψ t h) (H.F2E_mul_D1E E ψ t h hI) (H.D0E_inj E) L hL0
    (by rw [H.lefSeries_E]; exact hL)

/-- The series exists. -/
theorem ConeHyp.exists_L_E [Nonempty S] [CharZero E] : ∃ L : PowerSeries E, PowerSeries.constantCoeff L = 1 ∧
    PowerSeries.derivative E L = L * PowerSeries.mk fun k => algebraMap O E (H.Ninf ψ t h hI (k + 1)) := by
  rw [← H.lefSeries_E]
  exact exists_L (H.D1E_mul_D0E E) (H.F1E_mul_D0E E ψ t h) (H.F2E_mul_D1E E ψ t h hI) (H.D0E_inj E)

end Tower

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_OCone =====
section

/-!
# S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)

* `exists_exact_nilp`: in a finite local ring, a generator `ϖ` of the maximal ideal has an exact nilpotency index.
* `OTower T l`: a good tower whose levels `Λ(n+1)` have principal maximal ideal and are free of finite rank over
  some `ℤ/l^N` (for the `l`-adic tower `O/l^n` of a DVR `O` finite free over `ℤ_l`, see `Def_RP_Lefschetz_OInst`).
* `coneHyp_O`: for a function field `K/𝔽_q` with full constant field and `l ∤ q`, every `RepTower` over such a
  tower on `π₁(U)` satisfies `ConeHyp` for `Γ = π₁^geo` and the boundary inertia groups (`cone_free_O`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue

section OCone

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **`ConeHyp` for a lisse sheaf over an `OTower`** (`l ∤ q`): `H² = 0` for `π₁^geo` and `π₁^geo ⊓ I_s` over `ℤ`,
and free finite cone terms at every level (`cone_free_O`). -/
theorem coneHyp_O (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l)
    {r : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) r) :
    ConeHyp F (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia l := by
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have key : ∀ n, (Module.Free (T.Λ (n + 1))
        (K1 F (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) (n + 1)) ∧
      Module.Finite (T.Λ (n + 1))
        (K1 F (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) (n + 1))) ∧
      (Module.Free (T.Λ (n + 1))
          (K2 F (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (n + 1)) ∧
        Module.Finite (T.Λ (n + 1))
          (K2 F (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (n + 1))) := by
    intro n
    haveI := hT.good.loc n
    haveI := hT.good.fin (n + 1)
    obtain ⟨ϖ, hϖ⟩ := hT.unif n
    obtain ⟨a, ha, ha'⟩ := exists_exact_nilp hϖ
    obtain ⟨N, hN, alg, hfree, hfin⟩ := hT.zfree n
    letI := alg
    obtain ⟨Mf, _hM, hMU, Gf, _, _, π, τ, hπM, hπ, hτ⟩ :=
      exists_level (Rfin Fq K) K (F.ρ (n + 1)) (F.isOpen_ker (n + 1))
    have h := cone_free_O Fq K hq he l N hN hlq hϖ ha ha' _hM hMU π hπM hπ τ
    rw [hτ] at h
    exact h
  exact
    { good := hT.good
      hall := fun N => CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0)
        hPicU ℤ N
      hallI := fun N s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s ℤ N
      free1 := fun n => (key n).1.1
      fin1 := fun n => (key n).1.2
      free2 := fun n => (key n).2.1
      fin2 := fun n => (key n).2.2 }

end OCone

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_FrobScalar_Grp =====
section

/-!
# S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)

`scal` (scalars in `GL_n(K)`), Schur `eq_smul_one_of_commute`, `conjPerm` (normaliser → `Perm H`, so `Aut` of a
finite group is finite), the similitude facts (`similitude_of_normalizes`: the normaliser of an irreducible
`G ≤ O(B)/Sp(B)` is in `GO(B)/GSp(B)`), and **`frob_scalar`**: `G` irreducible, finite or `SL_n ≤ G` or
`G = isoSub B` / `isoSub B ⊓ detOne` ⇒ uniform `M > 0`, `φ ^ M = scal u * g`, `g ∈ G`, for `φ` normalising `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix

noncomputable section

namespace RamanujanPetersson.FrobScalar

open RamanujanPetersson.AlgGrpB

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

section Scal

end Scal

section Schur

end Schur

section ConjPerm

end ConjPerm

section Cases

variable [IsAlgClosed K]

/-- (A6) the normaliser of an irreducible `G ≤ O(B)` / `Sp(B)` consists of similitudes: `φᵀ B φ = c • B`. -/
theorem similitude_of_normalizes {B : Matrix n n K} (hu : IsUnit B.det)
    {G : Subgroup (Matrix.GeneralLinearGroup n K)} (hGB : G ≤ isoSub B)
    (hG : ∀ W : Submodule K (n → K), (∀ g ∈ G, ∀ v ∈ W, (g : Matrix n n K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {φ : Matrix.GeneralLinearGroup n K} (hφ : φ ∈ Subgroup.normalizer (G : Set (Matrix.GeneralLinearGroup n K))) :
    ∃ c : K, (φ : Matrix n n K)ᵀ * B * φ = c • B := by
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute hG (X := B⁻¹ * ((φ : Matrix n n K)ᵀ * B * φ))
    (fun g hg => commute_of_inv_forms hu (mem_isoSub.1 (hGB hg)) (conj_form_inv hGB hφ hg))
  refine ⟨c, ?_⟩
  calc (φ : Matrix n n K)ᵀ * B * φ = B * (B⁻¹ * ((φ : Matrix n n K)ᵀ * B * φ)) :=
        (Matrix.mul_nonsing_inv_cancel_left (A := B) _ hu).symm
    _ = c • B := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

/-- K8c, orthogonal / symplectic case: `φ = scal u * g` with `g ∈ isoSub B`. -/
theorem frob_scalar_iso {B : Matrix n n K} (hu : IsUnit B.det)
    {G : Subgroup (Matrix.GeneralLinearGroup n K)} (hGB : G ≤ isoSub B)
    (hG : ∀ W : Submodule K (n → K), (∀ g ∈ G, ∀ v ∈ W, (g : Matrix n n K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {φ : Matrix.GeneralLinearGroup n K} (hφ : φ ∈ Subgroup.normalizer (G : Set (Matrix.GeneralLinearGroup n K))) :
    ∃ u : Kˣ, ∃ g ∈ isoSub B, φ = scal u * g :=
  let ⟨_, hc⟩ := similitude_of_normalizes hu hGB hG hφ
  exists_iso_of_similitude hu hc

/-- **K8c** (Katz pp.22-23): `G` irreducible and finite, or `SL_n ≤ G`, or `G = Sp(B)/O(B)/SO(B)` (`B` nondegenerate)
⇒ a uniform `M > 0` with `φ ^ M = scal u * g`, `g ∈ G`, for every `φ` normalising `G`. -/
theorem frob_scalar {G : Subgroup (Matrix.GeneralLinearGroup n K)}
    (hG : ∀ W : Submodule K (n → K), (∀ g ∈ G, ∀ v ∈ W, (g : Matrix n n K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hcase : Finite G ∨ detOne ≤ G ∨
      ∃ B : Matrix n n K, B.Nondegenerate ∧ (G = isoSub B ∨ G = isoSub B ⊓ detOne)) :
    ∃ M : ℕ, 0 < M ∧ ∀ φ ∈ Subgroup.normalizer (G : Set (Matrix.GeneralLinearGroup n K)), ∃ u : Kˣ, ∃ g ∈ G, φ ^ M = scal u * g := by
  rcases hcase with hfin | hSL | ⟨B, hnd, hB⟩
  · refine ⟨Nat.card (Equiv.Perm G), Nat.card_pos, fun φ hφ => ?_⟩
    obtain ⟨u, hu⟩ := frob_scalar_finite hG hφ
    exact ⟨u, 1, G.one_mem, by rw [hu, mul_one]⟩
  · refine ⟨1, one_pos, fun φ _ => ?_⟩
    rw [pow_one]
    exact frob_scalar_sl hSL φ
  · have hu : IsUnit B.det := isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hnd)
    have hGB : G ≤ isoSub B := by
      rcases hB with h | h
      · exact h.le
      · exact h ▸ inf_le_left
    refine ⟨2, two_pos, fun φ hφ => ?_⟩
    obtain ⟨u, g, hg, rfl⟩ := frob_scalar_iso hu hGB hG hφ
    refine ⟨u ^ 2, g ^ 2, ?_, pow_scal_mul u g 2⟩
    rcases hB with h | h
    · rw [h]; exact (isoSub B).pow_mem hg 2
    · rw [h]; exact sq_mem_of_mem_isoSub hu hg

end Cases

end RamanujanPetersson.FrobScalar

end

end

-- ===== S4.Def_RP_Lefschetz_OTrace =====
section

/-!
# S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`

The `ZlTrace` results for a coefficient tower `T` over `O` with `OTower T l` (levels local with principal maximal
ideal, free finite over some `ℤ/l^N`; e.g. the `l`-adic tower `O/l^n` of `O = O_λ`, `Def_RP_Lefschetz_OInst`):
* `IsPtSumO … m n rr x`: `x = Σ_{u ∈ U(𝔽_{q^m})} Tr(F_u⁻¹ | M_(n+1))` for valid point data of auxiliary degree `rr`;
* `trace_level_O`: at each level the alternating trace of `F^m` on the cone complex equals every such point sum
  (`lefschetz_main_O`); `lefschetz_O`: the same for `Ninf m ∈ O`; `eq_Ninf_O`: uniqueness;
* `rationality_O`: if `N_m ∈ O` are the `λ`-adic point sums, every `L ∈ E⟦t⟧` with `L(0) = 1` and
  `L' = L · Σ_k N_(k+1) t^k` satisfies `L · det(1 - F t | H²_c) = det(1 - F t | H¹_c)` over `E`; `exists_L_O`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue

section OTrace

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- The series `L = exp Σ_m N_m t^m / m` exists in `E⟦t⟧` (`N_m = Ninf m`). -/
theorem exists_L_O (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (φ : Pi1 (Rfin Fq K) K)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] [CharZero E] :
    ∃ L : PowerSeries E, PowerSeries.constantCoeff L = 1 ∧
      PowerSeries.derivative E L = L * PowerSeries.mk fun k => algebraMap O E
        ((coneHyp_O Fq K hq he l hlq hT F).Ninf φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
          (trueCompat (bdryInf Fq K) φ⁻¹) (k + 1)) := by
  have := nonempty_bdryS (Fq := Fq) (F := K)
  exact (coneHyp_O Fq K hq he l hlq hT F).exists_L_E E _ _ _ _

end OTrace

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_H2T =====
section

/-!
# S4-Degeneration, WD-H2T: annihilating polynomials for `Frob | H²` of a `ConeHyp` tower over `E` (K5, step (iii))

If a polynomial `P` over `O` satisfies, at every level `n + 1`, `P(frob2)(K²) ⊆ im d¹` (e.g. from
`aeval_frob2_mem_range`), then `w D1inf = 0 → w P(F2inf) = 0` over `O` (**`ConeHyp.vecMul_aeval_F2inf_eq_zero`**),
the same over `E` (**`ConeHyp.vecMul_aeval_F2E_eq_zero`**), and every `ι`-eigenvalue of `frobH2` on the
`E`-cohomology `H²` of the limit complex is a root of `P` (**`ConeHyp.isRoot_of_isEigL_frobH2E`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Lefschetz Rankin CurveCoh PerfectCx Polynomial
open scoped Matrix

variable {O : Type} [CommRing O] {T : CoeffTower O} {l : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} {F : RepTower T G r}
  {Γ : Subgroup G} {S : Type} {I : S → Subgroup G} (H : ConeHyp F Γ I l) [Γ.Normal]
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

/-- The level-`n + 1` reduction of `P(F2inf)` is the matrix of `P(frob2)`. -/
theorem ConeHyp.map_aeval_F2inf (P : O[X]) (n : ℕ) :
    (aeval (H.F2inf ψ t h hI) P).map (T.π (n + 1)) =
      LinearMap.toMatrix (H.B2 n) (H.B2 n) (aeval (frob2 (F.ρ (n + 1)) Γ I ψ t h hI) (P.map (T.π (n + 1)))) := by
  rw [map_aeval, ConeHyp.F2inf, π_limMat, ConeHyp.F2]
  exact Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv (H.B2 n)) _ _

/-- **From the levels to `O`**: `w D1inf = 0 → w P(F2inf) = 0`. -/
theorem ConeHyp.vecMul_aeval_F2inf_eq_zero (P : O[X])
    (hlev : ∀ n v, aeval (frob2 (F.ρ (n + 1)) Γ I ψ t h hI) (P.map (T.π (n + 1))) v ∈
      LinearMap.range (cx1 (F.ρ (n + 1)) Γ I (F.isOpen_ker (n + 1))))
    (w : Fin (rk2 F Γ I) → O) (hw : w ᵥ* H.D1inf = 0) : w ᵥ* aeval (H.F2inf ψ t h hI) P = 0 := by
  funext j
  refine tower_ext_succ T _ _ fun n => ?_
  rw [Pi.zero_apply, map_zero, RingHom.map_vecMul, ConeHyp.map_aeval_F2inf H ψ t h hI P n]
  have hwn : (T.π (n + 1) ∘ w) ᵥ* H.D1 n = 0 := by
    funext i
    rw [← π_limMat T H.D1 H.D1_compat n, ← ConeHyp.D1inf, ← RingHom.map_vecMul, hw, Pi.zero_apply, map_zero,
      Pi.zero_apply]
  obtain ⟨y, hy⟩ := hlev n (H.B2 n j)
  have hcol : (fun i => LinearMap.toMatrix (H.B2 n) (H.B2 n)
      (aeval (frob2 (F.ρ (n + 1)) Γ I ψ t h hI) (P.map (T.π (n + 1)))) i j) =
      H.D1 n *ᵥ (H.B1 n).repr y := by
    funext i
    rw [LinearMap.toMatrix_apply, ← hy, ConeHyp.D1, LinearMap.toMatrix_mulVec_repr]
  change (T.π (n + 1) ∘ w) ⬝ᵥ (fun i => _) = 0
  rw [hcol, Matrix.dotProduct_mulVec, hwn, zero_dotProduct]

variable (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E]

/-- **From `O` to `E`**: `w D1E = 0 → w P(F2E) = 0`. -/
theorem ConeHyp.vecMul_aeval_F2E_eq_zero (P : O[X])
    (hO : ∀ w : Fin (rk2 F Γ I) → O, w ᵥ* H.D1inf = 0 → w ᵥ* aeval (H.F2inf ψ t h hI) P = 0)
    (w : Fin (rk2 F Γ I) → E) (hw : w ᵥ* H.D1E E = 0) :
    w ᵥ* aeval (H.F2E E ψ t h hI) (P.map (algebraMap O E)) = 0 := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) w
  choose w' hw' using hc
  have hcomp : (⇑(algebraMap O E) ∘ w') = algebraMap O E (c : O) • w := funext fun i => by
    rw [Function.comp_apply, hw' i, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
  have hw0 : w' ᵥ* H.D1inf = 0 := by
    funext j
    apply IsFractionRing.injective O E
    rw [RingHom.map_vecMul, hcomp, Matrix.smul_vecMul, ← ConeHyp.D1E, hw, smul_zero]
    simp
  have h1 := hO w' hw0
  have hc0 : algebraMap O E (c : O) ≠ 0 := (IsLocalization.map_units E c).ne_zero
  have h2 : (algebraMap O E (c : O) • w) ᵥ* aeval (H.F2E E ψ t h hI) (P.map (algebraMap O E)) = 0 := by
    funext j
    rw [← hcomp, ConeHyp.F2E, ← map_aeval, ← RingHom.map_vecMul, h1]
    simp
  funext j
  have h3 := congrFun h2 j
  rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h3
  rw [Pi.zero_apply]
  exact h3.resolve_left hc0

/-- **Eigenvalues of `Frob | H²` over `E`**: if `P(frob2)(K²) ⊆ im d¹` at every level, every `ι`-eigenvalue of
`frobH2` on `H²` is a root of `P`. -/
theorem ConeHyp.isRoot_of_isEigL_frobH2E {K : Type*} [Field K] (ι : E →+* K) (P : O[X])
    (hlev : ∀ n v, aeval (frob2 (F.ρ (n + 1)) Γ I ψ t h hI) (P.map (T.π (n + 1))) v ∈
      LinearMap.range (cx1 (F.ρ (n + 1)) Γ I (F.isOpen_ker (n + 1)))) {μ : K}
    (hμ : IsEigL ι (frobH2 (H.F2E_mul_D1E E ψ t h hI)) μ) : ((P.map (algebraMap O E)).map ι).IsRoot μ :=
  isRoot_of_isEigL_frobH2 ι _ (ConeHyp.vecMul_aeval_F2E_eq_zero H ψ t h hI E P
    (ConeHyp.vecMul_aeval_F2inf_eq_zero H ψ t h hI P hlev)) hμ

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_H2 =====
section

/-!
# S4-RankinFamily, file H2: `Frob | H²_c` from the geometric coinvariants, levels (K10)

The annihilating-polynomial theorems of S4-Degeneration (`WD-H2L`) with a weaker hypothesis: it is enough that
`P(c • ρ(ψx))` maps the module into the kernel of the projection to the `Γ`-coinvariants (`aeval_frob2_mem_range_of_mk`).
For a tower `F` this follows at every level from the limit over `O`: every column of `P(c • F0inf F ψx)` lies in
`augSpan F Γ`, the span of the vectors `F0inf F γ v - v`, `γ ∈ Γ` (**`mk_comp_aeval_eq_zero`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open CurveCoh PerfectCx Lefschetz Rankin WeightDrop

section Level

end Level

section Red

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : ℕ} (F : RepTower T G r)

/-- **Reduction of the hypothesis over `O` to every level.** -/
theorem mk_comp_aeval_eq_zero (Γ : Subgroup G) (ψx : G) (c : ℕ) (P : O[X])
    (hP : ∀ j, (fun i => aeval ((c : O) • F0inf F ψx) P i j) ∈ augSpan F Γ) (n : ℕ) :
    Representation.Coinvariants.mk ((F.ρ (n + 1)).comp Γ.subtype) ∘ₗ
      aeval ((c : T.Λ (n + 1)) • F.ρ (n + 1) ψx) (P.map (T.π (n + 1))) = 0 := by
  have e1 : LinearMap.toMatrixAlgEquiv (B0 T r n) ((c : T.Λ (n + 1)) • F.ρ (n + 1) ψx) = c • F0 F ψx n := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]; rfl
  have key : LinearMap.toMatrixAlgEquiv (B0 T r n) (aeval ((c : T.Λ (n + 1)) • F.ρ (n + 1) ψx)
      (P.map (T.π (n + 1)))) = aeval (c • F0 F ψx n) (P.map (T.π (n + 1))) := by
    rw [← e1]; exact (Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv (B0 T r n)).toAlgHom _ _).symm
  have hA : ((c : O) • F0inf F ψx).map (T.π (n + 1)) = c • F0 F ψx n := by
    rw [Nat.cast_smul_eq_nsmul, ← RingHom.mapMatrix_apply, map_nsmul, RingHom.mapMatrix_apply, F0inf, π_limMat]
  have hM : LinearMap.toMatrix' (aeval ((c : T.Λ (n + 1)) • F.ρ (n + 1) ψx) (P.map (T.π (n + 1)))) =
      (aeval ((c : O) • F0inf F ψx) P).map (T.π (n + 1)) := by
    rw [WeightDrop.map_aeval, hA, ← key, ← LinearMap.toMatrix_eq_toMatrix']
    rfl
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.comp_apply,
    LinearMap.single_apply, LinearMap.zero_apply]
  have hcol : aeval ((c : T.Λ (n + 1)) • F.ρ (n + 1) ψx) (P.map (T.π (n + 1))) (Pi.single j 1) =
      piV T r (n + 1) (fun i => aeval ((c : O) • F0inf F ψx) P i j) := by
    funext i
    rw [← LinearMap.toMatrix'_apply, hM]
    rfl
  rw [hcol]
  exact mk_piV_eq_zero F Γ n (hP j)

end Red

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Fix =====
section

/-!
# S4-RankinFamily, file Fix: a power of Frobenius fixes the geometric invariants of `(V ⊗ V^∨)^{⊗a}` (K8c in K10)

`adK a g` is `g ∈ GL_d(K)` acting on `(V ⊗ V^∨)^{⊗a}` (a matrix of size `(d * d) ^ a`); scalars act trivially
(`adK_scal_mul`) and `g ↦ adK a g` is regular (`isRegMat_adK`). **`exists_pow_fix`**: if the Zariski closure of
`H ≤ GL_d(K)` satisfies `GeomMono`, there is `M > 0` such that for every `φ` normalising `H` and every `a`, every row
vector `w` fixed by `adK a H` is fixed by `adK a (φ ^ M)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open AlgGrpA FrobScalar WeightDrop
open scoped Matrix

attribute [local instance] zarTop

section Norm

end Norm

section AdK

variable {K : Type*} [Field K] {d : ℕ}

/-- **K8c for K10**: a uniform power of every element normalising `H` fixes the `H`-invariant row vectors of every
`(V ⊗ V^∨)^{⊗a}`. -/
theorem exists_pow_fix [IsAlgClosed K] {H : Subgroup (Matrix.GeneralLinearGroup (Fin d) K)}
    (hG : GeomMono (zclosure H)) :
    ∃ M : ℕ, 0 < M ∧ ∀ φ : Matrix.GeneralLinearGroup (Fin d) K, (∀ g ∈ H, φ * g * φ⁻¹ ∈ H) →
      (∀ g ∈ H, φ⁻¹ * g * φ ∈ H) → ∀ (a : ℕ) (w : Fin ((d * d) ^ a) → K), (∀ g ∈ H, w ᵥ* adK a g = w) →
        w ᵥ* adK a (φ ^ M) = w := by
  obtain ⟨M, hM, hfr⟩ := frob_scalar hG.irr hG.alt
  refine ⟨M, hM, fun φ h h' a w hw => ?_⟩
  obtain ⟨u, g, hg, hφ⟩ := hfr φ (mem_normalizer_zclosure h h')
  rw [hφ, adK_scal_mul]
  exact row_fixed_on_closure (isRegMat_adK a) w hw g hg

end AdK

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_H2Cv =====
section

/-!
# S4-RankinFamily, file H2Cv: `Frob | H²_c` on a curve from the geometric coinvariants (K10)

One finite level `ρ` over `Λ` on `U = Spec Rfin`, a Frobenius lift `φ` with `φ⁻¹ = ψx γ0` (`γ0` geometric): if
`P(q • ρ ψx)` vanishes on the geometric coinvariants, `P(frob2)` maps `H²` cocycles into coboundaries
(**`aeval_frob2_mem_range_curve_of_mk`**; the `E`-version `isRoot_of_isEigL_frobH2E_coinv` is in file H2Ad).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz Rankin WeightDrop

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **One level on a curve** (as `WeightDrop.aeval_frob2_mem_range_curve`, hypothesis on coinvariants). -/
theorem aeval_frob2_mem_range_curve_of_mk (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Λ : Type} [CommRing Λ] [Finite Λ] {N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) {r : ℕ}
    (ρ : Representation Λ (Pi1 (Rfin Fq K) K) (Fin r → Λ)) (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq K) K)))
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {ψx : Pi1 (Rfin Fq K) K}
    (γ0 : pi1geo (Rfin Fq K) K (Fintype.card Fq)) (hψ : φ⁻¹ = ψx * γ0) (P : Λ[X])
    (hP : Representation.Coinvariants.mk (ρ.comp (pi1geo (Rfin Fq K) K (Fintype.card Fq)).subtype) ∘ₗ
      aeval ((Fintype.card Fq : Λ) • ρ ψx) P = 0)
    (v : (s : BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) →
      Z1 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s)) :
    aeval (frob2 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
        (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹)) P v ∈
      LinearMap.range (cx1 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia hρ) := by
  classical
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  haveI := nonempty_bdryS (Fq := Fq) (F := K)
  obtain ⟨Mf, hM, hMU, Gf, _, _, π, τ, hπM, hπ, hτ⟩ := Lefschetz.exists_level (Rfin Fq K) K ρ hρ
  subst hτ
  letI : Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) := Fintype.ofFinite _
  letI : ∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π) :=
    fun s => Fintype.ofFinite _
  obtain ⟨Hr, hTW⟩ := exists_resHyp_tw hq he hl0 N (picDivX Fq K l hlq N) hM hMU π hπM hπ (bdryInf Fq K)
    (bdryData_B _ _ _ _) hΛ
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU Λ N
  have hallI : ∀ s, H2All Λ (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l N :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s Λ N
  exact aeval_frob2_mem_range_of_mk _ _ _ _ _ _ hρ _ (Hr.h2Equiv hπ τ hΛ hall hallI)
    (Hr.h2Equiv_frob hπ τ hΛ hall hallI φ⁻¹ _ _ (trueCompat (bdryInf Fq K) φ⁻¹) _ (trueTw_hD π _ φ⁻¹)
      (trueTw_ht _ φ⁻¹) (hTW φ hφ)) γ0 hψ P hP v

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_H2Ad =====
section

/-!
# S4-RankinFamily, file H2Ad: `H²_c(U, (F ⊗ F^∨)^{⊗k})` is pure of weight 2 (K8c in K10)

`F` a lisse `O`-tower on a curve `U = Spec Rfin` over `𝔽_q`, `Ω ⊇ O` an algebraically closed field, and the Zariski
closure in `GL_d(Ω)` of the geometric monodromy of `F` satisfies `GeomMono`. Then every `ι`-eigenvalue of Frobenius on
`H²` of the cone of `(F ⊗ F^∨)^{⊗k}` has absolute value `q` (**`norm_eigMs_frobH2_adPow`**; Katz p.24: "`H²_c` is pure
of weight 2", because a power of Frobenius acts trivially on the geometric coinvariants).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz Rankin WeightDrop SpaceFillB AlgGrpA

section Tower

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} (F : RepTower T G d)

/-- **A power of `ψ` is trivial modulo `augSpan`** on `(F ⊗ F^∨)^{⊗k}`, after a denominator. -/
theorem exists_pow_sub_one_mem_augSpan (Γ : Subgroup G) [Γ.Normal] (ψ : G) (E : Type*) [Field E] [Algebra O E]
    [IsFractionRing O E] (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω]
    (hΩ : Function.Injective (algebraMap O Ω)) (hmono : GeomMono (zclosure (Γ.map (glΩ F Ω)))) :
    ∃ M : ℕ, 0 < M ∧ ∀ k, ∃ c : O, c ≠ 0 ∧
      ∀ j, (fun i => (c • (F0inf (adPow F k) ψ ^ M - 1)) i j) ∈ augSpan (adPow F k) Γ := by
  obtain ⟨M, hM, hfix⟩ := exists_pow_fix hmono
  refine ⟨M, hM, fun k => ?_⟩
  refine exists_smul_col_mem_span E (fun γ : G => F0inf (adPow F k) γ) (Γ : Set G) hΩ _ fun w hw => ?_
  have h1 : ∀ g ∈ Γ.map (glΩ F Ω), glΩ F Ω ψ * g * (glΩ F Ω ψ)⁻¹ ∈ Γ.map (glΩ F Ω) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨ψ * γ * ψ⁻¹, (inferInstance : Γ.Normal).conj_mem γ hγ ψ, by simp⟩
  have h2 : ∀ g ∈ Γ.map (glΩ F Ω), (glΩ F Ω ψ)⁻¹ * g * glΩ F Ω ψ ∈ Γ.map (glΩ F Ω) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨ψ⁻¹ * γ * ψ, by simpa using (inferInstance : Γ.Normal).conj_mem γ hγ ψ⁻¹, by simp⟩
  have h3 := hfix (glΩ F Ω ψ) h1 h2 k w (by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [adK_glΩ]
    exact hw γ hγ)
  rw [← map_pow, adK_glΩ] at h3
  have hpow : ∀ m : ℕ, F0inf (adPow F k) (ψ ^ m) = F0inf (adPow F k) ψ ^ m := fun m => by
    rw [← towerGL_val, ← towerGL_val, map_pow, Units.val_pow_eq_pow_val]
  rw [hpow] at h3
  rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, Matrix.vecMul_sub, h3, Matrix.vecMul_one,
    sub_self]

end Tower

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`Frob | H²` on a curve from the coinvariants**: if the columns of `P(q • F0inf F ψx)` lie in the span of the
`F0inf F γ v - v` (`γ` geometric), `φ⁻¹ = ψx γ0`, every `ι`-eigenvalue of `frobH2` is a root of `P`. -/
theorem isRoot_of_isEigL_frobH2E_coinv (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {r : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) r)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {ψx : Pi1 (Rfin Fq K) K}
    (γ0 : pi1geo (Rfin Fq K) K (Fintype.card Fq)) (hψ : φ⁻¹ = ψx * γ0) (P : O[X])
    (hP : ∀ j, (fun i => aeval ((Fintype.card Fq : O) • F0inf F ψx) P i j) ∈
      augSpan F (pi1geo (Rfin Fq K) K (Fintype.card Fq)))
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] {L : Type} [Field L] (ι : E →+* L) {μ : L}
    (hμ : IsEigL ι (frobH2 ((coneHyp_O Fq K hq he l hlq hT F).F2E_mul_D1E E φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
      (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹))) μ) :
    ((P.map (algebraMap O E)).map ι).IsRoot μ := by
  refine ConeHyp.isRoot_of_isEigL_frobH2E (coneHyp_O Fq K hq he l hlq hT F) φ⁻¹ _ _
    (trueCompat (bdryInf Fq K) φ⁻¹) E ι P (fun n v => ?_) hμ
  haveI := hT.good.fin (n + 1)
  obtain ⟨N, -, alg, -, -⟩ := hT.zfree n
  have hΛ : ((l ^ N : ℕ) : T.Λ (n + 1)) = 0 := by
    letI := alg
    rw [← map_natCast (algebraMap (ZMod (l ^ N)) (T.Λ (n + 1))), ZMod.natCast_self, map_zero]
  exact aeval_frob2_mem_range_curve_of_mk Fq K hq he l hlq hΛ (F.ρ (n + 1)) (F.isOpen_ker (n + 1)) hφ γ0 hψ _
    (mk_comp_aeval_eq_zero F _ ψx _ P hP n) v

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`H²_c` of `(F ⊗ F^∨)^{⊗k}` is pure of weight 2** (`ι`-eigenvalues of absolute value `q`) under `GeomMono`. -/
theorem norm_eigMs_frobH2_adPow (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] (hΩ : Function.Injective (algebraMap O Ω))
    (hmono : GeomMono (zclosure ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map (glΩ F Ω)))) (k : ℕ) :
    ∀ γ ∈ eigMs ι (frobH2 ((coneHyp_O Fq K hq he l hlq hT (adPow F k)).F2E_mul_D1E E φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹))),
      ‖γ‖ = (Fintype.card Fq : ℝ) := by
  intro γ hγ
  obtain ⟨M, hM, h⟩ := exists_pow_sub_one_mem_augSpan F (pi1geo (Rfin Fq K) K (Fintype.card Fq)) φ⁻¹ E Ω hΩ hmono
  obtain ⟨c, hc, hcol⟩ := h k
  have hroot := isRoot_of_isEigL_frobH2E_coinv Fq K hq he l hlq hT (adPow F k) hφ (ψx := φ⁻¹) 1 (by simp)
    (C c * (X ^ M - C ((Fintype.card Fq : O) ^ M))) (fun j => by
      rw [aeval_smul_pow_sub]
      exact Submodule.smul_mem _ ((Fintype.card Fq : O) ^ M) (hcol j)) E ι (isEigL_of_mem_eigMs ι hγ)
  have hc' : ι (algebraMap O E c) ≠ 0 := fun h0 => hc (IsFractionRing.injective O E (by
    rw [map_zero]; exact (map_eq_zero ι).1 h0))
  have h1 : γ ^ M = (Fintype.card Fq : ℂ) ^ M := by
    have h2 : ι (algebraMap O E c) * (γ ^ M - (Fintype.card Fq : ℂ) ^ M) = 0 := by
      simpa [Polynomial.IsRoot, Polynomial.map_map] using hroot
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hc')
  have h3 := congrArg norm h1
  rw [norm_pow, norm_pow, Complex.norm_natCast] at h3
  exact (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) hM.ne').1 h3

end Curve

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B3_EmbU =====
section

/-!
# S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified

`L0 ∈ unramSet A K`, `ψ0 : integralClosure A L0 → L̄` compatible with `A → B → L` (`hψ0`).
`Lpsi ψ0 = L(ψ0(O_{L0}))`:
* `normal_Lpsi` (roots of `minpoly A y` lie in `range ψ0`), `isSeparable_Lpsi` (SepT, needs the
  Dedekind localization `Rp` of `A` at `P = ker (A → B)`), `finiteDimensional_Lpsi` (`A` noetherian);
* `psiL`, `psiB`: `ψ0` into `Lpsi ψ0` and into `integralClosure B (Lpsi ψ0)`;
* **`isUnramifiedSub_Lpsi`**: inertia of `Gal(Lpsi/L)` is trivial (lift to `Gal(L0/K)`, which lands in
  an inertia group of `L0`, trivial);
* **`mem_unramSet_Lpsi`**: `Lpsi ψ0 ∈ unramSet B L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section EmbU

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]

variable (ψ0 : integralClosure A L0 →+* AlgebraicClosure L)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) =
    algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))

include hψ0

theorem normal_Lpsi : Normal L (Lpsi L0 ψ0) := by
  refine IntermediateField.normal_iff_forall_map_le.2 fun σ => ?_
  show (IntermediateField.adjoin L (Set.range ψ0)).map σ ≤ IntermediateField.adjoin L (Set.range ψ0)
  rw [IntermediateField.adjoin_map]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  obtain ⟨y', hy'⟩ := algHom_mem_range L0 ψ0 hψ0 σ y
  rw [← hy']
  exact IntermediateField.subset_adjoin L _ ⟨y', rfl⟩

end EmbU

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B1_InstA2 =====
section

/-!
# S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`

S4-EtPi1Geo's comparison `cmp` (dimension-free) instantiated at `A' = 𝔽_q[X][Y]`, `AK = k[X][Y]` (`k`
algebraically closed and algebraic over the finite field `𝔽_q`), `F2 = FractionRing 𝔽_q[X][Y]`, `FK` any fraction
field of `k[X][Y]`. The algebras are local (`alg1`, `algPK2`, `algPF2`, `algRF2`, `algKF2`); the field hypotheses
of `cmp` are `hgen_A2`, `hcl_A2`, `isAlgebraic_A2`, `hq_A1`, the ring one `isIntegral_A2` (Mathlib's
`Algebra.IsIntegral R[X] S[X]` twice). Exports **`cmpA2`**, **`iotaA2`**, **`cmpA2_apply`**, the restriction lemma
**`iotaA2_algebraMap`**, `iotaA2_CC` (constants go to `kA2`), `iotaA2_X`, `iotaA2_CX` (the two variables are
fixed), `kA2_isConst`, `kA2_surj`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open Polynomial IntermediateField CurveCoh EtPi1Geo

noncomputable section

section A2

end A2

section CmpA2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X][X] FK] [IsFractionRing k[X][X] FK]

/-- **The field identification for `A²`**: `maxUnram k[X][Y] FK ≃+* maxUnram 𝔽_q[X][Y] F2`. -/
def iotaA2 : maxUnram k[X][X] FK ≃+* maxUnram Fq[X][X] (F2 Fq) :=
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  (iota p Fq[X][X] (F2 Fq) FK k[X][X] (hgen_A2 Fq k FK p)).toRingEquiv

/-- **`cmpA2_apply`**: `cmpA2 g = ι ∘ g ∘ ι⁻¹`. -/
theorem cmpA2_apply (σ : Pi1 k[X][X] FK) (x : maxUnram Fq[X][X] (F2 Fq)) :
    (cmpA2 p Fq k FK σ : Pi1 Fq[X][X] (F2 Fq)) x = iotaA2 p Fq k FK (σ ((iotaA2 p Fq k FK).symm x)) := by
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  exact cmp_apply p Fq[X][X] (F2 Fq) FK k[X][X] (Fintype.card Fq) (hgen_A2 Fq k FK p) (hq_A1 Fq p)
    (hcl_A2 k FK p) σ x

omit [IsAlgClosed k] in
/-- **Restriction lemma**: `ι` is `phiA2` on `FK`. -/
theorem iotaA2_algebraMap (c : FK) :
    (iotaA2 p Fq k FK (algebraMap FK (maxUnram k[X][X] FK) c) : AlgebraicClosure (F2 Fq)) = phiA2 p Fq k FK c := by
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  exact iota_algebraMap p Fq[X][X] (F2 Fq) FK k[X][X] (hgen_A2 Fq k FK p) c

end CmpA2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_FibBound_B_Mv =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`

* `polyMv : K[X][X] ≃+* A2 K` (inner variable to `X₀`, outer variable to `X₁`); `algPolyFK2` makes
  `FK2 K = Frac (A2 K)` a fraction field of `K[X][X]`; `maxUnram_mv`: the two models have the same `K_U`;
* for `K` algebraically closed and algebraic over the finite field `𝔽_q`: `iotaMv : K_U(A2 K) ≃ K_U(𝔽_q[X][X])`
  (B1's `iotaA2`), `jMv : 𝔽_q[X][X] → A2 K`, `iotaMv_symm_alg`;
* **`geoC : π₁(A2 K) ≃ₜ* π₁^geo(𝔽_q[X][X])`**, conjugation by `iotaMv` (`geoC_apply`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtPi1Geo

section GenInst

end GenInst

section Model

end Model

section Cmp

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
  [Algebra Fq K] [Algebra.IsAlgebraic Fq K]

/-- `K_U(A2 K) ≃ K_U(𝔽_q[X][X])`. -/
def iotaMv : maxUnram (A2 K) (FK2 K) ≃+* maxUnram Fq[X][X] (F2 Fq) :=
  letI := algPolyFK2 K
  haveI := isFractionRing_poly K
  (IntermediateField.equivOfEq (maxUnram_mv K)).toRingEquiv.trans (iotaA2 p Fq K (FK2 K))

/-- `geoC δ = ι ∘ δ ∘ ι⁻¹`. -/
theorem geoC_apply (δ : Pi1 (A2 K) (FK2 K)) (x : maxUnram Fq[X][X] (F2 Fq)) :
    (geoC p Fq K δ : Pi1 Fq[X][X] (F2 Fq)) x = iotaMv p Fq K (δ ((iotaMv p Fq K).symm x)) := by
  let := algPolyFK2 K
  have := isFractionRing_poly K
  exact cmpA2_apply p Fq K (FK2 K) (pi1Congr (maxUnram_mv K) δ) x

/-- `iotaA2⁻¹` on `𝔽_q[X][X]` (as B3's `iotaA2_symm_alg`, with shallow imports). -/
theorem iotaA2_symm_base (FK : Type) [Field FK] [Algebra K[X][X] FK] [IsFractionRing K[X][X] FK] (a : Fq[X][X]) :
    (iotaA2 p Fq K FK).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a) =
      algebraMap FK (maxUnram K[X][X] FK) (algebraMap K[X][X] FK (mapPK2 Fq K a)) := by
  rw [RingEquiv.symm_apply_eq, algMUgen_apply]
  apply Subtype.ext
  rw [iotaA2_algebraMap]
  let := algRF2 Fq K FK
  have := isAlgebraic_A2 Fq K FK p
  rw [← algRF2_alg Fq K FK a]
  exact ((phiFK (F2 Fq) FK).commutes _).symm

/-- `ι⁻¹` on `𝔽_q[X][X]` is `jMv`. -/
theorem iotaMv_symm_alg (a : Fq[X][X]) :
    (iotaMv p Fq K).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a) =
      algebraMap (A2 K) (maxUnram (A2 K) (FK2 K)) (jMv Fq K a) := by
  let := algPolyFK2 K
  have := isFractionRing_poly K
  have h := iotaA2_symm_base p Fq K (FK2 K) a
  have h1 : (iotaMv p Fq K).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a) =
      (IntermediateField.equivOfEq (maxUnram_mv K)).symm
        ((iotaA2 p Fq K (FK2 K)).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a)) := rfl
  rw [h1, h]
  rfl

end Cmp

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_SpaceFill_A_CnDVR =====
section

/-!
# S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`

* `isDVR_FCn`: `𝔽_q[x,y]_(FCn)` is a DVR (`n ≥ 1`), via Mathlib's `IsDiscreteValuationRing.TFAE`
  (principal maximal ideal);
* `exists_wC`, `wC`, `hwC`: a pro-chart pull point `w_C : O(A²)^∼ → O(C_n)^∼` (B3 `exists_pullPt`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 FibBoundB Polynomial

/-- The `B_n`-algebra structure on `K_U(B_n)` (instance search does not find it for a `FractionRing`, as for
`algMU_F2` in Def_RP_FibBound_B_Mv.lean). -/
instance (priority := high) algMU_BCn (Fq : Type) [Field Fq] [Fintype Fq] (n : ℕ) :
    Algebra (BCn Fq n) (maxUnram (BCn Fq n) (LCn Fq n)) :=
  algMUgen (BCn Fq n) (LCn Fq n)

section DVR

  -- from Def_RP_EtArith_B3_EmbW.lean

end DVR

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_FibBound_B_LineA =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step LineA: the slope line over a finite field

`𝔽_q ⊂ k' ⊂ K`, `k'` finite, `K` algebraically closed and algebraic over `𝔽_q`, `s ∈ k'`.
* `lineAr Fq k' s : 𝔽_q[X][X] → k'[t]`, inner variable to `s·t`, outer variable to `t`; `slopeHom_jMv`: over `K` it is
  `slopeHom K s`;
* `isIntegral_iotaA1`: `iotaA1` sends `K[t]` to elements integral over `k'[t]`;
* **`wLine`**: a pull point `wg` of the line over `K` gives one over `k'` (`isPullPt_wLine`), by `transW` along `iotaMv`
  and `iotaA1`;
* **`iStar_wLine`**: on `π₁(𝔸¹_K) ≃ π₁^geo(𝔸¹_{k'})` (`cmpA1`) the map `i_*` of `wLine` is `geoC ∘ i_*` of `wg`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtArithB3 EtPi1Geo

section LineAr

end LineAr

section Over

variable (p : ℕ) [Fact p.Prime] (Fq k' K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k'] [Fintype k']
  [CharP k' p] [Field K] [IsAlgClosed K] [Algebra Fq k'] [Algebra Fq K] [Algebra k' K] [IsScalarTower Fq k' K]
  [Algebra.IsAlgebraic Fq K] [Algebra.IsAlgebraic k' K]

/-- **The pull point over `k'`** obtained from a pull point `wg` over `K`. -/
def wLine (wg : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) :
    proChart Fq[X][X] (F2 Fq) Fq[X][X] →+* proChart k'[X] (RatFunc k') k'[X] :=
  transW wg (iotaMv p Fq K) (jMv Fq K) (iotaMv_symm_alg p Fq K) (iotaA1 p k' K (RatFunc K))
    (isIntegral_iotaA1 p k' K)

variable (s : k') [Algebra (A2 K) K[X]] (h1 : algebraMap (A2 K) K[X] = slopeHom K (algebraMap k' K s))
  [Algebra Fq[X][X] k'[X]] (h2 : algebraMap Fq[X][X] k'[X] = lineAr Fq k' s)
  (wg : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hwg : IsPullPt wg)

include h1 h2 hwg in
theorem isPullPt_wLine : IsPullPt (wLine p Fq k' K wg) :=
  isPullPt_transW wg hwg _ _ _ _ _ fun a => by
    rw [h1, h2, slopeHom_jMv, iotaA1_base]

end Over

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_RankinFamily_PureR =====
section

/-!
# S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)

* `K8aA2 F ι' p e`: pointwise K8a on `A²` (at every Frobenius `σ` of every point of degree `m ≥ 1`, in any field
  `Ω` with a `FrobFam`, `F(σ⁻¹)` is K8a-dual with `Q = q^m`);
* `exists_isFrobLift_Cr`: `C_r` (chart `Rfin`) has a Frobenius lift;
* **`pure_Cr`**: if the geometric monodromy of `F|C_r` is that of `F` (Katz's Corollary 7, `hgeo`), `GeomMono` on
  `A²` and `K8aA2` give `‖β‖² = q^{d0}` for every eigenvalue `β` of `(F|C_r)(σ0⁻¹)` at a point of degree `d0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillA SpaceFillB EtArithB1 EtArithB3 AlgGrpA

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] {e : ℕ}

theorem exists_isFrobLift_Cr (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (r : ℕ) [hr : Fact (0 < r)] :
    ∃ φ : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r), IsFrobLift (Rfin Fq (LCn Fq r)) (LCn Fq r) (Fintype.card Fq) φ := by
  haveI : CharP (LCn Fq r) p := charP_LCn Fq p r
  obtain ⟨F₀, hF₀⟩ := exists_frob_deg1 (FrobFam.ofCharP (AlgebraicClosure (LCn Fq r)) p)
    (algebraMap Fq (AlgebraicClosure (LCn Fq r))) hq he hr.out
  have h1 := isFrobPt_toRfin Fq r _ _ F₀ hF₀
  refine ⟨cgC Fq r F₀, ?_⟩
  rw [hq]
  exact isFrobLift_of_isFrobPt he _ h1

end

end RankinFamily
end RamanujanPetersson


end


