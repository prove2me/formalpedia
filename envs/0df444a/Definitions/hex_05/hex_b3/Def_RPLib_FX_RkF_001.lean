-- Prove2me | Definitions.hex_05.hex_b3.Def_RPLib_FX_RkF_001
-- name    : RPLib_FX_RkF_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:15:05.62566+00:00
-- url     : https://prove2.me/theorems/05b3cdc0-40f7-54c2-9645-8c5eac527bb0
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 001
-- statement:
--   File 001 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_Coeffs_Tower`: S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)
--   * `S4.Def_RP_Degeneration_K8b`: S4-Degeneration, K8b: positive traces of `G ⊗ G^∨` (Katz p.22)
--   * `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
--   * `S4.Def_RP_Lefschetz_RedK`: S4-Lefschetz, L7b1: reduction of the cone complex along a semilinear equivariant map
--   * `S4.Def_RP_Lefschetz_Lim1`: S4-Lefschetz, L7a: compatible bases along a coefficient tower, and limit matrices
--   * `S4.Def_RP_Lefschetz_Tower1`: S4-Lefschetz, L7b3: the cone complex along a coefficient tower, compatible bases
--   * `S4.Def_RP_Lefschetz_Tower2`: S4-Lefschetz, L7b4: the limit cone complex over `O`
--   * `S4.Def_RP_Lefschetz_Tower3`: S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`
--   * `S4.Def_RP_Lefschetz_Tower4`: S4-Lefschetz, L7 Tower4: the limit complex over the fraction field and rationality of `L`
--   * `S4.Def_RP_Lefschetz_OCone`: S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)
--   * `S4.Def_RP_AlgGrpA_Semi`: S4-AlgGrpA, file Semi: identity component of a Noetherian semitopological group
--   * `S4.Def_RP_AlgGrpA_Zar`: S4-AlgGrpA, file Zar: the Zariski topology on `GL_n(K)`
--   * `S4.Def_RP_AlgGrpA_Reg`: S4-AlgGrpA, file Reg: regular functions on `GL_n(K)` and (A1)
--   * `S4.Def_RP_AlgGrpA_IdComp`: S4-AlgGrpA, file IdComp: Zariski closures and identity components in `GL_n(K)`
--   * `S4.Def_RP_AlgGrpB_Orth`: S4-AlgGrpB, file Orth: `Lie` of a subset of `O(B)` / `Sp(B)` (spike API (A2), O5a)
--   * `S4.Def_RP_AlgGrpB_Form`: S4-AlgGrpB, file Form: bilinear-form toolkit for the generation of `Sp(B)` / `SO(B)` (O5b)
--   * `S4.Def_RP_AlgGrpB_SOBase`: S4-AlgGrpB, file SOBase: base cases of the `SO(B)` induction (O5b-SO part 4)
--   * `S4.Def_RP_Coeffs_Lisse`: S4-Coeffs Def_RP_Coeffs_Lisse: lisse `O`-sheaves over a coefficient tower (review END-2, R19)
--   * `S4.Def_RP_FrobScalar_Grp`: S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)
--   * `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
--   * `S4.Def_RP_RankinFamily_Hyp`: S4-RankinFamily, file Hyp: the monodromy hypothesis of K10
--   * `S4.Def_RP_Rankin_Eig`: S4-Rankin, R6a: eigenvalues after a field embedding `ι : E →+* K`
--   * `S4.Def_RP_WeightDrop_Mat`: S4-Degeneration, WD-Mat: linear algebra for the Weight Drop Lemma (K5)
--   * `S4.Def_RP_WeightDrop_Ten`: S4-Degeneration, WD-Ten: tensor powers of a representation tower (K5, step (ii))
--   * `S4.Def_RP_RankinFamily_Ad`: S4-RankinFamily, file Ad: the tower `F ⊗ F^∨` (K10)
--   * `S4.Def_RP_WeightDrop_H2L`: S4-Degeneration, WD-H2L: an annihilating polynomial for `Frob | H²` at one level (K5, step (iii))
--   * `S4.Def_RP_WeightDrop_H2E`: S4-Degeneration, WD-H2E: annihilating polynomials for `Frob | H²` over a field (K5, step (iii))
--   * `S4.Def_RP_RankinFamily_H2`: S4-RankinFamily, file H2: `Frob | H²_c` from the geometric coinvariants, levels (K10)
--   * `S4.Def_RP_RankinFamily_Fix`: S4-RankinFamily, file Fix: a power of Frobenius fixes the geometric invariants of `(V ⊗ V^∨)^{⊗a}` (K8c in K10)
--   * `S4.Def_RP_Rankin_PosCoef`: S4-Rankin, R1: the Positive Coefficient Lemma (Katz, "L-functions and monodromy: four lectures on Weil II", p.24)
--   * `S4.Def_RP_Rankin_Growth`: S4-Rankin, R2: coefficient growth of power series over `ℂ`
--   * `S4.Def_RP_Rankin_Euler`: S4-Rankin, R3: one Euler factor and its domination by the `L`-function
--   * `S4.Def_RP_Rankin_Stalk`: S4-Rankin, R4: Rankin squaring, stalk weights and purity (S4_DESIGN 4.2)
--   * `S4.Def_RP_WeightDrop_Core`: S4-Degeneration, WD-Core: the analytic core of the weight drop (K5)
--   * `S4.Def_RP_WeightDrop_PtB`: S4-Degeneration, WD-PtB: the point-sum bound for tensor powers (K5, step (iii))
--   * `S4.Def_RP_SpaceFill_B_Pink`: S4-SpaceFill-B, file Pink: Pink's lemma (Katz, Exponential sums and differential equations, 8.18.3)
--   * `S4.Def_RP_SpaceFill_B_PinkO`: S4-SpaceFill-B, file PinkO: Pink's lemma in `GL_r(O)` for a coefficient tower `O = lim Λ_n`
--   * `S4.Def_RP_SpaceFill_B_Tower`: S4-SpaceFill-B, file Tower: the `O`-adic representation of a `RepTower`
--   * `S4.Def_RP_RankinFamily_Pt`: S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)
--   * `S4.Def_RP_WeightDrop_Eul`: S4-Degeneration, WD-Eul: the Euler trace identity as power sums over `ℂ` (K5, step (iii))
--   * `S4.Def_RP_RankinFamily_H2Ad`: S4-RankinFamily, file H2Ad: `H²_c(U, (F ⊗ F^∨)^{⊗k})` is pure of weight 2 (K8c in K10)
--   * `S4.Def_RP_Rankin_Bridge`: S4-Rankin, R7: from the rationality `L · det(1 - F X | H²) = det(1 - F X | H¹)` over `E` to growth over `ℂ`
--   * `S4.Def_RP_RankinFamily_Pure`: S4-RankinFamily, file Pure: K8a duality turns "one absolute value" into weight `Q` (K10)
--   * `S4.Def_RP_RankinFamily_Main`: S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)
--   * `S4.Def_RP_RankinFamily_PureC`: S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)
--   * `S4.Def_RP_SpaceFill_B_Cor7`: S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**
--   * `S4.Def_RP_RankinFamily_ChartF`: S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)
--   * `S4.Def_RP_RankinFamily_A2`: S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_d9.hex_1d.Def_RPLib_FX_Degen_002
import Definitions.hex_9f.hex_c6.Def_RPLib_FX_Lisse2D_060

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 001

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_Coeffs_Tower`: S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)
* `S4.Def_RP_Degeneration_K8b`: S4-Degeneration, K8b: positive traces of `G ⊗ G^∨` (Katz p.22)
* `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
* `S4.Def_RP_Lefschetz_RedK`: S4-Lefschetz, L7b1: reduction of the cone complex along a semilinear equivariant map
* `S4.Def_RP_Lefschetz_Lim1`: S4-Lefschetz, L7a: compatible bases along a coefficient tower, and limit matrices
* `S4.Def_RP_Lefschetz_Tower1`: S4-Lefschetz, L7b3: the cone complex along a coefficient tower, compatible bases
* `S4.Def_RP_Lefschetz_Tower2`: S4-Lefschetz, L7b4: the limit cone complex over `O`
* `S4.Def_RP_Lefschetz_Tower3`: S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`
* `S4.Def_RP_Lefschetz_Tower4`: S4-Lefschetz, L7 Tower4: the limit complex over the fraction field and rationality of `L`
* `S4.Def_RP_Lefschetz_OCone`: S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)
* `S4.Def_RP_AlgGrpA_Semi`: S4-AlgGrpA, file Semi: identity component of a Noetherian semitopological group
* `S4.Def_RP_AlgGrpA_Zar`: S4-AlgGrpA, file Zar: the Zariski topology on `GL_n(K)`
* `S4.Def_RP_AlgGrpA_Reg`: S4-AlgGrpA, file Reg: regular functions on `GL_n(K)` and (A1)
* `S4.Def_RP_AlgGrpA_IdComp`: S4-AlgGrpA, file IdComp: Zariski closures and identity components in `GL_n(K)`
* `S4.Def_RP_AlgGrpB_Orth`: S4-AlgGrpB, file Orth: `Lie` of a subset of `O(B)` / `Sp(B)` (spike API (A2), O5a)
* `S4.Def_RP_AlgGrpB_Form`: S4-AlgGrpB, file Form: bilinear-form toolkit for the generation of `Sp(B)` / `SO(B)` (O5b)
* `S4.Def_RP_AlgGrpB_SOBase`: S4-AlgGrpB, file SOBase: base cases of the `SO(B)` induction (O5b-SO part 4)
* `S4.Def_RP_Coeffs_Lisse`: S4-Coeffs Def_RP_Coeffs_Lisse: lisse `O`-sheaves over a coefficient tower (review END-2, R19)
* `S4.Def_RP_FrobScalar_Grp`: S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)
* `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
* `S4.Def_RP_RankinFamily_Hyp`: S4-RankinFamily, file Hyp: the monodromy hypothesis of K10
* `S4.Def_RP_Rankin_Eig`: S4-Rankin, R6a: eigenvalues after a field embedding `ι : E →+* K`
* `S4.Def_RP_WeightDrop_Mat`: S4-Degeneration, WD-Mat: linear algebra for the Weight Drop Lemma (K5)
* `S4.Def_RP_WeightDrop_Ten`: S4-Degeneration, WD-Ten: tensor powers of a representation tower (K5, step (ii))
* `S4.Def_RP_RankinFamily_Ad`: S4-RankinFamily, file Ad: the tower `F ⊗ F^∨` (K10)
* `S4.Def_RP_WeightDrop_H2L`: S4-Degeneration, WD-H2L: an annihilating polynomial for `Frob | H²` at one level (K5, step (iii))
* `S4.Def_RP_WeightDrop_H2E`: S4-Degeneration, WD-H2E: annihilating polynomials for `Frob | H²` over a field (K5, step (iii))
* `S4.Def_RP_RankinFamily_H2`: S4-RankinFamily, file H2: `Frob | H²_c` from the geometric coinvariants, levels (K10)
* `S4.Def_RP_RankinFamily_Fix`: S4-RankinFamily, file Fix: a power of Frobenius fixes the geometric invariants of `(V ⊗ V^∨)^{⊗a}` (K8c in K10)
* `S4.Def_RP_Rankin_PosCoef`: S4-Rankin, R1: the Positive Coefficient Lemma (Katz, "L-functions and monodromy: four lectures on Weil II", p.24)
* `S4.Def_RP_Rankin_Growth`: S4-Rankin, R2: coefficient growth of power series over `ℂ`
* `S4.Def_RP_Rankin_Euler`: S4-Rankin, R3: one Euler factor and its domination by the `L`-function
* `S4.Def_RP_Rankin_Stalk`: S4-Rankin, R4: Rankin squaring, stalk weights and purity (S4_DESIGN 4.2)
* `S4.Def_RP_WeightDrop_Core`: S4-Degeneration, WD-Core: the analytic core of the weight drop (K5)
* `S4.Def_RP_WeightDrop_PtB`: S4-Degeneration, WD-PtB: the point-sum bound for tensor powers (K5, step (iii))
* `S4.Def_RP_SpaceFill_B_Pink`: S4-SpaceFill-B, file Pink: Pink's lemma (Katz, Exponential sums and differential equations, 8.18.3)
* `S4.Def_RP_SpaceFill_B_PinkO`: S4-SpaceFill-B, file PinkO: Pink's lemma in `GL_r(O)` for a coefficient tower `O = lim Λ_n`
* `S4.Def_RP_SpaceFill_B_Tower`: S4-SpaceFill-B, file Tower: the `O`-adic representation of a `RepTower`
* `S4.Def_RP_RankinFamily_Pt`: S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)
* `S4.Def_RP_WeightDrop_Eul`: S4-Degeneration, WD-Eul: the Euler trace identity as power sums over `ℂ` (K5, step (iii))
* `S4.Def_RP_RankinFamily_H2Ad`: S4-RankinFamily, file H2Ad: `H²_c(U, (F ⊗ F^∨)^{⊗k})` is pure of weight 2 (K8c in K10)
* `S4.Def_RP_Rankin_Bridge`: S4-Rankin, R7: from the rationality `L · det(1 - F X | H²) = det(1 - F X | H¹)` over `E` to growth over `ℂ`
* `S4.Def_RP_RankinFamily_Pure`: S4-RankinFamily, file Pure: K8a duality turns "one absolute value" into weight `Q` (K10)
* `S4.Def_RP_RankinFamily_Main`: S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)
* `S4.Def_RP_RankinFamily_PureC`: S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)
* `S4.Def_RP_SpaceFill_B_Cor7`: S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**
* `S4.Def_RP_RankinFamily_ChartF`: S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)
* `S4.Def_RP_RankinFamily_A2`: S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)
-/

set_option autoImplicit false

-- ===== S3.ExpSum =====
section

/-!
# Exponential polynomials: uniqueness, growth and sign lemmas

Unit S3-ExpSum of the Ramanujan-Petersson project. Import Mathlib only.

For `s : Finset ℂ` and `c : ℂ → ℂ` the exponential polynomial is `m ↦ ∑ z ∈ s, c z * z ^ m`.

* (a) `expSum_coeff_eq_zero` (the exact statement of S4_DESIGN.md §6 (III)),
  `expSum_coeff_eq_zero_of_ne_zero` (0 allowed in `s`), arithmetic-progression form
  `expSum_ap_coeff_eq_zero` (grouped coefficients).
* (b) `norm_le_of_expSum_isBigO`, its converse `expSum_comp_isBigO`, the iff `expSum_isBigO_iff`,
  arithmetic-progression form `norm_le_of_expSum_isBigO_ap` (grouped coefficients; the ungrouped
  single-residue form is false, see `sanity_ap_cancel`).
* (c) multisets: `powerSum_eq_sum_count`, `count_eq_of_powerSum_eq`, `multiset_eq_of_powerSum_eq`,
  signed integer form `count_sub_eq_of_trace_identity` (`n(λ) - e(λ) = h1(λ) - h2(λ)`).
* (d) sign forms: `coeff_eq_zero_of_nonneg(_ap)`, `sign_form(_ap)`, `sign_form_int`,
  `multiset_norm_le_of_powerSum_isBigO(_ap)`, and the N4 matching conclusion
  `multiset_norm_le_of_trace_identity(_ap)` (S4_DESIGN.md §6 (IV), both k ≥ 3 and k = 2).

Method: the isolation polynomial `∏_{w ∈ s, w ≠ z₀} (X - w)` (the Vandermonde argument in
polynomial form) turns a finite combination of shifts of the sequence into `c z₀ P(z₀) z₀ ^ m`.
-/

set_option autoImplicit false

open Filter Asymptotics Polynomial

namespace RamanujanPetersson.ExpSum

/-! ### The isolation polynomial -/

/-! ### (a) Vanishing -/

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

/-- **(d)** for a multiset: `O(R ^ m)` power sums force every element to have modulus `≤ R`. -/
theorem multiset_norm_le_of_powerSum_isBigO (A : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : (fun m : ℕ => (A.map (· ^ m)).sum) =O[atTop] (fun m : ℕ => R ^ m)) :
    ∀ x ∈ A, ‖x‖ ≤ R :=
  multiset_norm_le_of_powerSum_isBigO_ap A hR one_pos (by simpa only [one_mul] using h)

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


end

-- ===== S4.Def_RP_Coeffs_Tower =====
section

/-!
# S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)

* `CoeffTower O`: an inverse system of rings `Λ n` (transition maps `t n : Λ (n+1) → Λ n`) together with
  projections `π n : O → Λ n` exhibiting `O` as its inverse limit (`ext` + `exists_lim`). This replaces
  `compatSeq l → ℤ_[l]` of `Def_RP_Lisse`.
* `lim`, `limHom`: the limit of a compatible sequence.
* instances: `zl l` (`ℤ/l^n → ℤ_[l]`, literally `compatSeq`/`toZl`), `adic I` for `[IsAdicComplete I O]`
  (`O ⧸ I^n → O`), `localField K` (`𝒪[K] ⧸ 𝓂[K]^n → 𝒪[K]` for any non-archimedean local field `K`, e.g. a finite
  extension `E_λ` of `ℚ_l`).
* completeness transfer: `isAdicComplete_of_basis` (finite free algebras over a complete ring), the cofinality lemma
  `isAdicComplete_of_le_of_pow_le`, and `isAdicComplete_maximalIdeal` for DVRs.
-/

set_option autoImplicit false

namespace RamanujanPetersson

namespace CoeffTower

variable {O : Type} [CommRing O] (T : CoeffTower O)

/-- The limit of a compatible sequence. -/
noncomputable def lim (s : ∀ n, T.Λ n) (hs : ∀ n, T.t n (s (n + 1)) = s n) : O :=
  Classical.choose (T.exists_lim s hs)

theorem π_lim (s : ∀ n, T.Λ n) (hs : ∀ n, T.t n (s (n + 1)) = s n) (n : ℕ) :
    T.π n (T.lim s hs) = s n :=
  Classical.choose_spec (T.exists_lim s hs) n

end CoeffTower

/-! ## The `ℤ_[l]` tower (the old `compatSeq → ℤ_[l]` of `Def_RP_Lisse`) -/

/-! ## Adic towers -/

section Adic

end Adic

/-! ## Non-archimedean local fields: `O_λ = 𝒪[E_λ]`, `λ = 𝓂[E_λ]` -/

end RamanujanPetersson


end

-- ===== S4.Def_RP_Degeneration_K8b =====
section

/-!
# S4-Degeneration, K8b: positive traces of `G ⊗ G^∨` (Katz p.22)

Pointwise (multiset/matrix) form. Let `M` be the Frobenius of `G = G_{F,ψ,f}` at a closed point of degree `d`
(after `ι`, a complex matrix), `M'` the Frobenius of `G_{F,ψ̄,f}` there and `Q = q^d`. K8a gives
`charpoly M' = charpoly (Q • M⁻¹)` (`G_ψ̄ ≅ G_ψ(1)^∨`) and the conjugate-trace identity
`tr M'^k = conj (tr M^k)`. Then the Frobenius `M ⊗ (M⁻¹)ᵀ` of `G ⊗ G^∨` has power sums
`|tr M^k|² / Q^k`: real and `≥ 0` (**`k8b_hreal`**, the `hreal` hypothesis of `Rankin.rankin_stalk`), and its trace
is `|tr M|² / Q` (**`trace_kron_dual`**).
-/

set_option autoImplicit false

open Polynomial Matrix ComplexConjugate

namespace RamanujanPetersson
namespace Degeneration

section K8b

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The trace of `G ⊗ G^∨` at the point is `|tr M|² / Q`. -/
theorem trace_kron_dual (M M' : Matrix n n ℂ) {Q : ℝ} (hQ : 0 < Q)
    (hdual : M'.charpoly = ((Q : ℂ) • M⁻¹).charpoly)
    (hconj : ∀ k, 1 ≤ k → (M' ^ k).trace = conj ((M ^ k).trace)) :
    (kroneckerMap (· * ·) M (M⁻¹)ᵀ).trace = ((Complex.normSq M.trace / Q : ℝ) : ℂ) := by
  have h := trace_dual_pow M M' hQ.ne' hdual hconj 1 le_rfl
  simp only [pow_one] at h
  rw [trace_kronecker, h, ← mul_assoc, Complex.mul_conj]
  push_cast
  ring

end K8b

end Degeneration
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_FrobCong =====
section

/-!
# S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`

Generic (any topological group `G`, normal `Γ`, boundary subgroups `I`):
* `twistc_comp`, `bdryCompat_comp`, `frobH1c_comp`: the composite of two cone Frobenii is the cone Frobenius of the
  product, with correcting elements `s ↦ ψ'⁻¹ h_s ψ' · h'_{τ s}`;
* `frobH1c_inner`: an element `γ0 ∈ Γ` (with `τ = id`, `h = γ0⁻¹`) acts trivially on `H¹_c`;
  `frobH1c_mul_geo`: `F(ψ γ0) = F(ψ)` (correcting elements `γ0⁻¹ h_s`);
* `hpow`, `bdryCompat_pow`, `frobH1c_pow`: `F(ψ, τ, h)^m = F(ψ^m, τ^[m], hpow m)`;
* `frobH1c_congr_h`: `F(ψ, τ, h)` only depends on `h_s` modulo `I (τ s)` on the right;
* `frobH2c_comp`, `frobH2c_geo`, `frobH2c_pow`, `frobH2c_mul_geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) [hΓ : Γ.Normal]
  {S : Type} (I : S → Subgroup G)

/-! ## Composition -/

/-! ## Inner twists act trivially -/

/-! ## Powers -/

/-! ## Changing the correcting elements inside the inertia -/

/-! ## `H²_c` -/

theorem frobH2c_comp (ψ ψ' : G) (χ χ' : k) :
    frobH2c ρ Γ ψ χ ∘ₗ frobH2c ρ Γ ψ' χ' = frobH2c ρ Γ (ψ * ψ') (χ * χ') := by
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply, frobH2c_mk, map_smul, smul_smul, map_mul, Module.End.mul_apply]
  rw [mul_comm χ χ']

theorem frobH2c_geo (γ0 : Γ) : frobH2c ρ Γ (γ0 : G) 1 = LinearMap.id := by
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply, frobH2c_mk, one_smul, LinearMap.id_apply]
  exact Representation.Coinvariants.mk_self_apply (ρ.comp Γ.subtype) γ0 x

theorem frobH2c_mul_geo (ψ : G) (χ : k) (γ0 : Γ) : frobH2c ρ Γ (ψ * γ0) χ = frobH2c ρ Γ ψ χ := by
  calc frobH2c ρ Γ (ψ * γ0) χ = frobH2c ρ Γ (ψ * γ0) (χ * 1) := by rw [mul_one]
    _ = frobH2c ρ Γ ψ χ ∘ₗ frobH2c ρ Γ (γ0 : G) 1 := (frobH2c_comp ρ Γ ψ γ0 χ 1).symm
    _ = frobH2c ρ Γ ψ χ := by rw [frobH2c_geo, LinearMap.comp_id]

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_RedK =====
section

/-!
# S4-Lefschetz, L7b1: reduction of the cone complex along a semilinear equivariant map

For a ring hom `f : k → k'` and an `f`-semilinear `G`-equivariant `q : M → M'` (e.g. reduction `ℤ/l^(n+1) → ℤ/l^n`):
* `zRep`: a `k`-representation viewed over `ℤ` (same cocycles: `mem_Z1_zRep`), so the exactness results of S4-PD
  (`z1Map_surjective_of_all`, `lift_of_values`, stated for one coefficient ring) apply to semilinear maps;
* `z1Red`, `K1red`, `K2red`: the induced semilinear maps on `Z¹` and on the cone terms `K¹ = Z¹(Γ) × M^S`,
  `K² = Π_s Z¹(Γ ⊓ I_s)`; onto (`*_surjective`) and with kernel `t • K` when `ker q = t • M` (`*_ker`), given
  `H2All ℤ` for `Γ` and `Γ ⊓ I_s`;
* compatibility with `d⁰, d¹` and the Frobenius maps (`K1red_cx0`, `K2red_cx1`, `K1red_frob1`, `K2red_frob2`);
* `finrank_eq_of_red`: a reduction onto with kernel `ker t • V` between free finite modules preserves the rank.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

section ZRep

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M)

/-- A `k`-representation viewed over `ℤ`. -/
def zRep : Representation ℤ G M where
  toFun g := (ρ g).toAddMonoidHom.toIntLinearMap
  map_one' := LinearMap.ext fun m => show ρ 1 m = m by rw [map_one]; rfl
  map_mul' x y := LinearMap.ext fun m => show ρ (x * y) m = ρ x (ρ y m) by rw [map_mul]; rfl

theorem zRep_apply (g : G) (m : M) : zRep ρ g m = ρ g m := rfl

theorem mem_Z1_zRep (Γ : Subgroup G) (c : Γ → M) : c ∈ Z1 (zRep ρ) Γ ↔ c ∈ Z1 ρ Γ := Iff.rfl

theorem zRep_ker : (zRep ρ).ker = ρ.ker := by
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    refine LinearMap.ext fun m => ?_
    have := LinearMap.congr_fun h m
    exact this
  · intro h
    refine LinearMap.ext fun m => ?_
    show ρ g m = m
    rw [h]
    rfl

theorem isOpen_zRep_ker (hρ : IsOpen (ρ.ker : Set G)) : IsOpen ((zRep ρ).ker : Set G) := by
  rw [zRep_ker]
  exact hρ

/-- The range of `t •` as a subrepresentation of `zRep ρ`. -/
def tSub (t : k) : Subrepresentation (zRep ρ) where
  toSubmodule := LinearMap.range (DistribSMul.toAddMonoidHom M t).toIntLinearMap
  apply_mem_toSubmodule g v hv := by
    obtain ⟨b, rfl⟩ := hv
    exact ⟨ρ g b, show t • ρ g b = ρ g (t • b) by rw [map_smul]⟩

end ZRep

section Red

variable {k k' : Type} [CommRing k] [CommRing k'] {f : k →+* k'}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {M' : Type} [AddCommGroup M'] [Module k' M']
  {ρ : Representation k G M} {ρ' : Representation k' G M'}
  (q : M →ₛₗ[f] M') (hq : ∀ (g : G) (m : M), q (ρ g m) = ρ' g (q m))

/-- Reduction of cocycles along a semilinear equivariant map. -/
def z1Red (Γ : Subgroup G) : Z1 ρ Γ →ₛₗ[f] Z1 ρ' Γ where
  toFun c := ⟨fun g => q ((c : Γ → M) g), (mem_Z1 ρ' Γ _).2 ⟨((mem_Z1 ρ Γ _).1 c.2).1.comp q, fun g h => by
    simp only [((mem_Z1 ρ Γ _).1 c.2).2 g h, map_add, hq]⟩⟩
  map_add' c d := Subtype.ext (funext fun g => by
    show q ((c : Γ → M) g + (d : Γ → M) g) = q ((c : Γ → M) g) + q ((d : Γ → M) g)
    exact map_add q _ _)
  map_smul' a c := Subtype.ext (funext fun g => by
    show q (a • (c : Γ → M) g) = f a • q ((c : Γ → M) g)
    exact q.map_smulₛₗ a _)

theorem z1Red_apply (Γ : Subgroup G) (c : Z1 ρ Γ) (g : Γ) :
    (z1Red q hq Γ c : Γ → M') g = q ((c : Γ → M) g) := rfl

/-- Reduction of cocycles is onto (`H2All` over `ℤ`). -/
theorem z1Red_surjective {l N : ℕ} (Γ : Subgroup G) (hall : H2All ℤ G Γ l N) [Finite M]
    (hM : ∀ m : M, (l ^ N) • m = 0) (hρ : IsOpen (ρ.ker : Set G)) (hs : Function.Surjective q) :
    Function.Surjective (z1Red q hq Γ) := fun z => by
  obtain ⟨c, hc⟩ := z1Map_surjective_of_all (zRep ρ) (zRep ρ') Γ hall hM (isOpen_zRep_ker ρ hρ)
    q.toAddMonoidHom.toIntLinearMap (fun g m => hq g m) hs ⟨(z : Γ → M'), (mem_Z1_zRep ρ' Γ _).2 z.2⟩
  exact ⟨⟨(c : Γ → M), (mem_Z1_zRep ρ Γ _).1 c.2⟩, Subtype.ext (congrArg Subtype.val hc)⟩

/-- The kernel of the reduction of cocycles is `t • Z¹` when `ker q = t • M` (`H2All` over `ℤ`). -/
theorem z1Red_ker {l N : ℕ} (Γ : Subgroup G) (hall : H2All ℤ G Γ l N) [Finite M]
    (hM : ∀ m : M, (l ^ N) • m = 0) (hρ : IsOpen (ρ.ker : Set G)) (t : k)
    (hk : ∀ m, q m = 0 → ∃ m', m = t • m') (c : Z1 ρ Γ) (hc : z1Red q hq Γ c = 0) :
    ∃ d : Z1 ρ Γ, c = t • d := by
  have hv : ∀ g, (c : Γ → M) g ∈ (tSub ρ t).toSubmodule := fun g => by
    have h0 : q ((c : Γ → M) g) = 0 := congrFun (congrArg Subtype.val hc) g
    obtain ⟨m', hm'⟩ := hk _ h0
    exact ⟨m', hm'.symm⟩
  obtain ⟨d, hd⟩ := lift_of_values (zRep ρ) (zRep ρ) Γ hall hM (isOpen_zRep_ker ρ hρ)
    (DistribSMul.toAddMonoidHom M t).toIntLinearMap (fun g m => (map_smul (ρ g) t m).symm)
    (tSub ρ t) (fun m => ⟨m, rfl⟩) (fun w hw => hw) ⟨(c : Γ → M), (mem_Z1_zRep ρ Γ _).2 c.2⟩ hv
  exact ⟨⟨(d : Γ → M), (mem_Z1_zRep ρ Γ _).1 d.2⟩, Subtype.ext (funext fun g => (hd g).symm)⟩

variable {S : Type} (Γ : Subgroup G) (I : S → Subgroup G)

/-- Reduction on `K¹ = Z¹(Γ) × M^S`. -/
def K1red : Z1 ρ Γ × (S → M) →ₛₗ[f] Z1 ρ' Γ × (S → M') where
  toFun p := (z1Red q hq Γ p.1, fun s => q (p.2 s))
  map_add' p p' := Prod.ext (map_add (z1Red q hq Γ) p.1 p'.1) (funext fun s => map_add q (p.2 s) (p'.2 s))
  map_smul' a p := Prod.ext ((z1Red q hq Γ).map_smulₛₗ a p.1) (funext fun s => q.map_smulₛₗ a (p.2 s))

theorem K1red_apply (p : Z1 ρ Γ × (S → M)) : K1red q hq Γ p = (z1Red q hq Γ p.1, fun s => q (p.2 s)) := rfl

/-- Reduction on `K² = Π_s Z¹(Γ ⊓ I_s)`. -/
def K2red : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₛₗ[f] ((s : S) → Z1 ρ' (Γ ⊓ I s)) where
  toFun e s := z1Red q hq (Γ ⊓ I s) (e s)
  map_add' e e' := funext fun s => map_add (z1Red q hq (Γ ⊓ I s)) (e s) (e' s)
  map_smul' a e := funext fun s => (z1Red q hq (Γ ⊓ I s)).map_smulₛₗ a (e s)

theorem K2red_apply (e : (s : S) → Z1 ρ (Γ ⊓ I s)) (s : S) : K2red q hq Γ I e s = z1Red q hq (Γ ⊓ I s) (e s) := rfl

variable {l N : ℕ} [Finite M] (hM : ∀ m : M, (l ^ N) • m = 0) (hρ : IsOpen (ρ.ker : Set G))

include hM hρ in
theorem K1red_surjective (hall : H2All ℤ G Γ l N) (hs : Function.Surjective q) :
    Function.Surjective (K1red q hq Γ (S := S)) := fun p => by
  obtain ⟨c, hc⟩ := z1Red_surjective q hq Γ hall hM hρ hs p.1
  choose b hb using fun s => hs (p.2 s)
  exact ⟨(c, b), Prod.ext hc (funext hb)⟩

include hM hρ in
theorem K1red_ker (hall : H2All ℤ G Γ l N) (t : k) (hk : ∀ m, q m = 0 → ∃ m', m = t • m')
    (p : Z1 ρ Γ × (S → M)) (hp : K1red q hq Γ p = 0) : ∃ p', p = t • p' := by
  obtain ⟨d, hd⟩ := z1Red_ker q hq Γ hall hM hρ t hk p.1 (congrArg Prod.fst hp)
  choose b hb using fun s => hk (p.2 s) (congrFun (congrArg Prod.snd hp) s)
  exact ⟨(d, b), Prod.ext hd (funext hb)⟩

include hM hρ in
theorem K2red_surjective (hallI : ∀ s, H2All ℤ G (Γ ⊓ I s) l N) (hs : Function.Surjective q) :
    Function.Surjective (K2red q hq Γ I) := fun e => by
  choose c hc using fun s => z1Red_surjective q hq (Γ ⊓ I s) (hallI s) hM hρ hs (e s)
  exact ⟨c, funext hc⟩

include hM hρ in
theorem K2red_ker (hallI : ∀ s, H2All ℤ G (Γ ⊓ I s) l N) (t : k) (hk : ∀ m, q m = 0 → ∃ m', m = t • m')
    (e : (s : S) → Z1 ρ (Γ ⊓ I s)) (he : K2red q hq Γ I e = 0) : ∃ e', e = t • e' := by
  choose d hd using fun s => z1Red_ker q hq (Γ ⊓ I s) (hallI s) hM hρ t hk (e s) (congrFun he s)
  exact ⟨d, funext hd⟩

end Red

section Nat

variable {k k' : Type} [CommRing k] [CommRing k'] {f : k →+* k'}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {M' : Type} [AddCommGroup M'] [Module k' M']
  {ρ : Representation k G M} {ρ' : Representation k' G M'}
  (q : M →ₛₗ[f] M') (hq : ∀ (g : G) (m : M), q (ρ g m) = ρ' g (q m))
  (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hρ : IsOpen (ρ.ker : Set G)) (hρ' : IsOpen (ρ'.ker : Set G))

theorem K1red_cx0 (m : M) : K1red q hq Γ (cx0 ρ Γ S hρ m) = cx0 ρ' Γ S hρ' (q m) :=
  Prod.ext (Subtype.ext (funext fun g => by
    show q (ρ g m - m) = ρ' g (q m) - q m
    rw [map_sub, hq])) rfl

theorem K2red_cx1 (p : Z1 ρ Γ × (S → M)) : K2red q hq Γ I (cx1 ρ Γ I hρ p) = cx1 ρ' Γ I hρ' (K1red q hq Γ p) :=
  funext fun s => Subtype.ext (funext fun g => by
    show q ((p.1 : Γ → M) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ - (ρ g (p.2 s) - p.2 s)) =
      q ((p.1 : Γ → M) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩) - (ρ' g (q (p.2 s)) - q (p.2 s))
    rw [map_sub, map_sub, hq])

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ)

theorem K1red_frob1 (p : Z1 ρ Γ × (S → M)) :
    K1red q hq Γ (frob1 ρ Γ ψ t h p) = frob1 ρ' Γ ψ t h (K1red q hq Γ p) :=
  Prod.ext (Subtype.ext (funext fun g => hq ψ _)) (funext fun s => by
    show q (ρ ψ (ρ (h s : G) (p.2 (t s)) - (p.1 : Γ → M) (h s))) =
      ρ' ψ (ρ' (h s : G) (q (p.2 (t s))) - q ((p.1 : Γ → M) (h s)))
    simp only [map_sub, hq])

theorem K2red_frob2 (hI : BdryCompat Γ I ψ t h) (e : (s : S) → Z1 ρ (Γ ⊓ I s)) :
    K2red q hq Γ I (frob2 ρ Γ I ψ t h hI e) = frob2 ρ' Γ I ψ t h hI (K2red q hq Γ I e) :=
  funext fun _ => Subtype.ext (funext fun _ => hq _ _)

end Nat

section Rank

variable {R R' V V' : Type*} [CommRing R] [CommRing R'] [Nontrivial R] [Nontrivial R'] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R' V'] [Module.Free R V] [Module.Finite R V]

/-- A reduction onto with kernel `ker t • V` maps a basis to a basis, so it preserves the rank. -/
theorem finrank_eq_of_red (t : R →+* R') (ht : Function.Surjective t) (p : V →ₛₗ[t] V')
    (hp : Function.Surjective p) (hker : ∀ v, p v = 0 → v ∈ (RingHom.ker t) • (⊤ : Submodule R V)) :
    Module.finrank R' V' = Module.finrank R V := by
  classical
  let b := Module.finBasis R V
  have hli : LinearIndependent R' (fun i => p (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    choose A hA using fun j => ht (a j)
    have hx : p (∑ j, A j • b j) = 0 := by
      simp only [map_sum, LinearMap.map_smulₛₗ, hA]
      exact ha
    have hle : (RingHom.ker t) • (⊤ : Submodule R V) ≤ Submodule.comap (b.coord i) (RingHom.ker t) :=
      Submodule.smul_le.2 fun r hr v _ => by
        show b.coord i (r • v) ∈ RingHom.ker t
        rw [LinearMap.map_smul, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hr
    have hc : b.coord i (∑ j, A j • b j) ∈ RingHom.ker t := hle (hker _ hx)
    rw [Module.Basis.coord_apply, b.repr_sum_self] at hc
    rw [← hA i]
    exact hc
  have hsp : ⊤ ≤ Submodule.span R' (Set.range fun i => p (b i)) := fun y _ => by
    obtain ⟨x, rfl⟩ := hp y
    rw [← b.sum_repr x, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [LinearMap.map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end Rank

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Lim1 =====
section

/-!
# S4-Lefschetz, L7a: compatible bases along a coefficient tower, and limit matrices

For a coefficient tower `T` (`Λ n → Λ (n-1)` surjective, `Λ n` local for `n ≥ 1`) and an inverse system of finite free
`Λ n`-modules `V n` with surjective reductions `p n : V (n+1) → V n` (semilinear over `T.t n`, kernel `ker (T.t n) • V`):
* `exists_basis_lift`: a basis downstairs lifts to a basis upstairs (Nakayama + Orzech).
* `cbasis`: compatible bases `b n` of `V (n+1)` (`p (n+1) (b (n+1) i) = b n i`).
* `toMatrix_compat`: matrices of compatible maps reduce to each other.
* `limMat`: the limit matrix over `O` of a compatible system of matrices; `π_limMat`, `π_trace_pow_limMat`.
-/

set_option autoImplicit false

open Module

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section Lift

variable {R R' V V' : Type*} [CommRing R] [CommRing R'] [AddCommGroup V] [Module R V] [AddCommGroup V']
  [Module R' V']

/-- **Bases lift along a surjective reduction** (`R` local, kernel of the reduction `ker t • V`, `V` free of rank `r`). -/
theorem exists_basis_lift [IsLocalRing R] [Nontrivial R'] [Module.Free R V] [Module.Finite R V] (t : R →+* R')
    (ht : Function.Surjective t) (p : V →ₛₗ[t] V') (hp : Function.Surjective p)
    (hker : ∀ v, p v = 0 → v ∈ (RingHom.ker t) • (⊤ : Submodule R V)) {r : ℕ} (hr : Module.finrank R V = r)
    (b' : Basis (Fin r) R' V') : ∃ b : Basis (Fin r) R V, ∀ i, p (b i) = b' i := by
  classical
  choose v hv using fun i => hp (b' i)
  have hI : RingHom.ker t ≤ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top t)
  have hspan : (⊤ : Submodule R V) ≤ Submodule.span R (Set.range v) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top) hI fun x _ => ?_
    choose d hd using fun i => ht (b'.repr (p x) i)
    have hy : p (∑ i, d i • v i) = p x := by
      rw [map_sum]
      conv_rhs => rw [← b'.sum_repr (p x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, hv, hd]
    have hk : x - ∑ i, d i • v i ∈ (RingHom.ker t) • (⊤ : Submodule R V) :=
      hker _ (by rw [map_sub, hy, sub_self])
    have hmem : ∑ i, d i • v i ∈ Submodule.span R (Set.range v) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := Submodule.add_mem_sup hmem hk
    rwa [add_sub_cancel] at this
  set w : (Fin r → R) →ₗ[R] V := (Pi.basisFun R (Fin r)).constr R v with hw
  have hwapp : ∀ c, w c = ∑ i, c i • v i := fun c => by
    rw [hw, Basis.constr_apply_fintype, Pi.basisFun_equivFun]
    rfl
  have hsurj : Function.Surjective w := fun x => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hspan Submodule.mem_top)
    exact ⟨c, (hwapp c).trans hc⟩
  have hinj : Function.Injective w := by
    let bV := Module.finBasisOfFinrankEq R V hr
    have hg := OrzechProperty.injective_of_surjective_endomorphism (bV.equivFun.toLinearMap ∘ₗ w)
      (bV.equivFun.surjective.comp hsurj)
    exact fun x y hxy => hg (by simp only [LinearMap.coe_comp, Function.comp_apply, hxy])
  refine ⟨(Pi.basisFun R (Fin r)).map (LinearEquiv.ofBijective w (show Function.Bijective w from
    ⟨hinj, hsurj⟩)), fun i => ?_⟩
  rw [Basis.map_apply, LinearEquiv.ofBijective_apply, hw, Basis.constr_basis, hv]

/-- Coordinates reduce along a compatible pair of bases. -/
theorem repr_compat {ι : Type*} [Fintype ι] (t : R →+* R') (p : V →ₛₗ[t] V') (b : Basis ι R V) (b' : Basis ι R' V')
    (hb : ∀ i, p (b i) = b' i) (x : V) (i : ι) : b'.repr (p x) i = t (b.repr x i) := by
  classical
  conv_lhs => rw [← b.sum_repr x, map_sum]
  have : ∑ j, p (b.repr x j • b j) = ∑ j, t (b.repr x j) • b' j :=
    Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smulₛₗ, hb]
  rw [this, b'.repr_sum_self]

/-- **Matrices of compatible maps reduce to each other.** -/
theorem toMatrix_compat {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W']
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (t : R →+* R')
    (pV : V →ₛₗ[t] V') (pW : W →ₛₗ[t] W') (bV : Basis ι R V) (bV' : Basis ι R' V') (bW : Basis κ R W)
    (bW' : Basis κ R' W') (hV : ∀ i, pV (bV i) = bV' i) (hW : ∀ i, pW (bW i) = bW' i) (f : V →ₗ[R] W)
    (f' : V' →ₗ[R'] W') (hf : ∀ x, pW (f x) = f' (pV x)) :
    LinearMap.toMatrix bV' bW' f' = (LinearMap.toMatrix bV bW f).map t := by
  ext k i
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← hV, ← hf]
  exact repr_compat t pW bW bW' hW _ k

end Lift

section Tower

variable {O : Type} [CommRing O] (T : CoeffTower O)

/-- **Compatible bases** along the tower, at levels `n + 1` (`b 0` is the given basis at level `1`). -/
def cbasis (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module (T.Λ n) (V n)] {r : ℕ}
    (p : ∀ n, V (n + 1) →ₛₗ[T.t n] V n)
    (hstep : ∀ n (bn : Basis (Fin r) (T.Λ (n + 1)) (V (n + 1))),
      ∃ b' : Basis (Fin r) (T.Λ (n + 2)) (V (n + 2)), ∀ i, p (n + 1) (b' i) = bn i)
    (b1 : Basis (Fin r) (T.Λ 1) (V 1)) : ∀ n, Basis (Fin r) (T.Λ (n + 1)) (V (n + 1))
  | 0 => b1
  | n + 1 => Classical.choose (hstep n (cbasis V p hstep b1 n))

theorem cbasis_compat (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module (T.Λ n) (V n)] {r : ℕ}
    (p : ∀ n, V (n + 1) →ₛₗ[T.t n] V n)
    (hstep : ∀ n (bn : Basis (Fin r) (T.Λ (n + 1)) (V (n + 1))),
      ∃ b' : Basis (Fin r) (T.Λ (n + 2)) (V (n + 2)), ∀ i, p (n + 1) (b' i) = bn i)
    (b1 : Basis (Fin r) (T.Λ 1) (V 1)) (n : ℕ) (i : Fin r) :
    p (n + 1) (cbasis T V p hstep b1 (n + 1) i) = cbasis T V p hstep b1 n i :=
  Classical.choose_spec (hstep n (cbasis T V p hstep b1 n)) i

/-- The step hypothesis of `cbasis` from local rings, surjective reductions and constant rank. -/
theorem hstep_of (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module (T.Λ n) (V n)] {r : ℕ}
    (p : ∀ n, V (n + 1) →ₛₗ[T.t n] V n) (hloc : ∀ n, IsLocalRing (T.Λ (n + 1)))
    (hsurj : ∀ n, Function.Surjective (T.t n)) (hp : ∀ n, Function.Surjective (p n))
    (hker : ∀ n v, p n v = 0 → v ∈ (RingHom.ker (T.t n)) • (⊤ : Submodule (T.Λ (n + 1)) (V (n + 1))))
    (hfree : ∀ n, Module.Free (T.Λ (n + 1)) (V (n + 1))) (hfin : ∀ n, Module.Finite (T.Λ (n + 1)) (V (n + 1)))
    (hr : ∀ n, Module.finrank (T.Λ (n + 1)) (V (n + 1)) = r) (n : ℕ) (bn : Basis (Fin r) (T.Λ (n + 1)) (V (n + 1))) :
    ∃ b' : Basis (Fin r) (T.Λ (n + 2)) (V (n + 2)), ∀ i, p (n + 1) (b' i) = bn i := by
  haveI := hloc (n + 1)
  haveI := hloc n
  haveI := hfree (n + 1)
  haveI := hfin (n + 1)
  exact exists_basis_lift (T.t (n + 1)) (hsurj (n + 1)) (p (n + 1)) (hp (n + 1)) (hker (n + 1)) (hr (n + 1)) bn

/-- The limit entries of a compatible system of matrices `A n` over `Λ (n + 1)`. -/
def limSeq {ι κ : Type*} (A : ∀ n, Matrix ι κ (T.Λ (n + 1))) (i : ι) (j : κ) : ∀ n, T.Λ n
  | 0 => T.t 0 (A 0 i j)
  | n + 1 => A n i j

theorem limSeq_compat {ι κ : Type*} (A : ∀ n, Matrix ι κ (T.Λ (n + 1)))
    (hA : ∀ n, A n = (A (n + 1)).map (T.t (n + 1))) (i : ι) (j : κ) (n : ℕ) :
    T.t n (limSeq T A i j (n + 1)) = limSeq T A i j n := by
  rcases n with _ | n
  · rfl
  · show T.t (n + 1) (A (n + 1) i j) = A n i j
    rw [hA n, Matrix.map_apply]

/-- **The limit matrix** over `O` of a compatible system of matrices. -/
def limMat {ι κ : Type*} (A : ∀ n, Matrix ι κ (T.Λ (n + 1))) (hA : ∀ n, A n = (A (n + 1)).map (T.t (n + 1))) :
    Matrix ι κ O :=
  Matrix.of fun i j => T.lim (limSeq T A i j) (limSeq_compat T A hA i j)

theorem π_limMat {ι κ : Type*} (A : ∀ n, Matrix ι κ (T.Λ (n + 1)))
    (hA : ∀ n, A n = (A (n + 1)).map (T.t (n + 1))) (n : ℕ) :
    (limMat T A hA).map (T.π (n + 1)) = A n := by
  ext i j
  rw [Matrix.map_apply, limMat, Matrix.of_apply, CoeffTower.π_lim]
  rfl

theorem π_trace_pow_limMat {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ∀ n, Matrix ι ι (T.Λ (n + 1)))
    (hA : ∀ n, A n = (A (n + 1)).map (T.t (n + 1))) (n m : ℕ) :
    T.π (n + 1) (Matrix.trace (limMat T A hA ^ m)) = Matrix.trace (A n ^ m) := by
  rw [← π_limMat T A hA n, ← Matrix.map_pow]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

end Tower

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Tower1 =====
section

/-!
# S4-Lefschetz, L7b3: the cone complex along a coefficient tower, compatible bases

For a coefficient tower `T` (`GoodTower`: `Λ(n+1)` finite local, reductions onto with principal kernel, `l`-power
torsion; e.g. `ℤ/l^n`, `O/λ^n`) and a compatible system `F` of representations `ρ n` of `G` on `Λ(n)^r`
(`RepTower`), the cone terms `K¹_n = Z¹(Γ; Λ(n)^r) × (Λ(n)^r)^S` and `K²_n = Π_s Z¹(Γ ⊓ I_s; Λ(n)^r)` form inverse
systems (`p1`, `p2`: onto, kernel `ker t • K`, given `H2All ℤ`). Under `ConeHyp` (also: free finite at every level)
the ranks are constant (`finrank_K1`, `finrank_K2`) and there are compatible bases `B1`, `B2` (`B1_compat`,
`B2_compat`); `B0` is the standard basis of `Λ(n)^r` (`B0_compat`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx Module

section Tower

variable {O : Type} [CommRing O] (T : CoeffTower O)

/-- Coordinatewise reduction `Λ(n+1)^r → Λ(n)^r`. -/
def redV (r n : ℕ) : (Fin r → T.Λ (n + 1)) →ₛₗ[T.t n] (Fin r → T.Λ n) where
  toFun v i := T.t n (v i)
  map_add' v w := funext fun i => map_add (T.t n) (v i) (w i)
  map_smul' a v := funext fun i => map_mul (T.t n) a (v i)

theorem redV_apply (r n : ℕ) (v : Fin r → T.Λ (n + 1)) (i : Fin r) : redV T r n v i = T.t n (v i) := rfl

/-- Ring-theoretic hypotheses on the tower (`ℤ/l^n`, `O/λ^n`). -/
structure GoodTower (l : ℕ) : Prop where
  loc : ∀ n, IsLocalRing (T.Λ (n + 1))
  fin : ∀ n, Finite (T.Λ n)
  surj : ∀ n, Function.Surjective (T.t n)
  kerP : ∀ n, ∃ ϖ, T.t n ϖ = 0 ∧ ∀ x, T.t n x = 0 → ∃ y, x = ϖ * y
  tors : ∀ n, ∃ N, ((l ^ N : ℕ) : T.Λ n) = 0

variable {T} {l : ℕ}

theorem GoodTower.redV_surj (hT : GoodTower T l) (r n : ℕ) : Function.Surjective (redV T r n) := fun v => by
  choose w hw using fun i => hT.surj n (v i)
  exact ⟨w, funext hw⟩

theorem GoodTower.redV_ker (hT : GoodTower T l) (r n : ℕ) :
    ∃ ϖ, T.t n ϖ = 0 ∧ ∀ v, redV T r n v = 0 → ∃ v', v = ϖ • v' := by
  obtain ⟨ϖ, hϖ, hk⟩ := hT.kerP n
  refine ⟨ϖ, hϖ, fun v hv => ?_⟩
  choose w hw using fun i => hk (v i) (congrFun hv i)
  exact ⟨w, funext hw⟩

theorem GoodTower.nsmul_eq_zero (hT : GoodTower T l) (r n : ℕ) : ∃ N, ∀ v : Fin r → T.Λ n, (l ^ N) • v = 0 := by
  obtain ⟨N, hN⟩ := hT.tors n
  exact ⟨N, fun v => by rw [← Nat.cast_smul_eq_nsmul (T.Λ n), hN, zero_smul]⟩

variable (T) in
/-- A compatible system of representations `ρ n` of `G` on `Λ(n)^r`, with open kernels. -/
structure RepTower (G : Type) [Group G] [TopologicalSpace G] (r : ℕ) where
  ρ : ∀ n, Representation (T.Λ n) G (Fin r → T.Λ n)
  isOpen_ker : ∀ n, IsOpen ((ρ n).ker : Set G)
  compat : ∀ n (g : G) (v : Fin r → T.Λ (n + 1)), redV T r n (ρ (n + 1) g v) = ρ n g (redV T r n v)

section Cone

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} (F : RepTower T G r)
  (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable (S) in
/-- `K¹_n = Z¹(Γ; Λ(n)^r) × (Λ(n)^r)^S`. -/
abbrev K1 (n : ℕ) : Type := Z1 (F.ρ n) Γ × (S → Fin r → T.Λ n)

/-- `K²_n = Π_s Z¹(Γ ⊓ I_s; Λ(n)^r)`. -/
abbrev K2 (n : ℕ) : Type := (s : S) → Z1 (F.ρ n) (Γ ⊓ I s)

variable (S) in
/-- The reduction `K¹_(n+1) → K¹_n`. -/
def p1 (n : ℕ) : K1 F Γ S (n + 1) →ₛₗ[T.t n] K1 F Γ S n := K1red (redV T r n) (F.compat n) Γ

/-- The reduction `K²_(n+1) → K²_n`. -/
def p2 (n : ℕ) : K2 F Γ I (n + 1) →ₛₗ[T.t n] K2 F Γ I n := K2red (redV T r n) (F.compat n) Γ I

/-- Hypotheses for the limit: a good tower, `H² = 0` over `ℤ` for `Γ` and `Γ ⊓ I_s`, free finite cone terms. -/
structure ConeHyp (l : ℕ) : Prop where
  good : GoodTower T l
  hall : ∀ N, H2All ℤ G Γ l N
  hallI : ∀ N s, H2All ℤ G (Γ ⊓ I s) l N
  free1 : ∀ n, Module.Free (T.Λ (n + 1)) (K1 F Γ S (n + 1))
  fin1 : ∀ n, Module.Finite (T.Λ (n + 1)) (K1 F Γ S (n + 1))
  free2 : ∀ n, Module.Free (T.Λ (n + 1)) (K2 F Γ I (n + 1))
  fin2 : ∀ n, Module.Finite (T.Λ (n + 1)) (K2 F Γ I (n + 1))

variable {F Γ I}

theorem ConeHyp.p1_surj (H : ConeHyp F Γ I l) (n : ℕ) : Function.Surjective (p1 F Γ S n) := by
  haveI := H.good.fin (n + 1)
  obtain ⟨N, hN⟩ := H.good.nsmul_eq_zero r (n + 1)
  exact K1red_surjective (redV T r n) (F.compat n) Γ hN (F.isOpen_ker (n + 1)) (H.hall N) (H.good.redV_surj r n)

theorem ConeHyp.p2_surj (H : ConeHyp F Γ I l) (n : ℕ) : Function.Surjective (p2 F Γ I n) := by
  haveI := H.good.fin (n + 1)
  obtain ⟨N, hN⟩ := H.good.nsmul_eq_zero r (n + 1)
  exact K2red_surjective (redV T r n) (F.compat n) Γ I hN (F.isOpen_ker (n + 1)) (H.hallI N) (H.good.redV_surj r n)

theorem ConeHyp.p1_ker (H : ConeHyp F Γ I l) (n : ℕ) (v : K1 F Γ S (n + 1)) (hv : p1 F Γ S n v = 0) :
    v ∈ (RingHom.ker (T.t n)) • (⊤ : Submodule (T.Λ (n + 1)) (K1 F Γ S (n + 1))) := by
  haveI := H.good.fin (n + 1)
  obtain ⟨N, hN⟩ := H.good.nsmul_eq_zero r (n + 1)
  obtain ⟨ϖ, hϖ, hk⟩ := H.good.redV_ker r n
  obtain ⟨v', rfl⟩ := K1red_ker (redV T r n) (F.compat n) Γ hN (F.isOpen_ker (n + 1)) (H.hall N) ϖ hk v hv
  exact Submodule.smul_mem_smul (RingHom.mem_ker.2 hϖ) Submodule.mem_top

theorem ConeHyp.p2_ker (H : ConeHyp F Γ I l) (n : ℕ) (v : K2 F Γ I (n + 1)) (hv : p2 F Γ I n v = 0) :
    v ∈ (RingHom.ker (T.t n)) • (⊤ : Submodule (T.Λ (n + 1)) (K2 F Γ I (n + 1))) := by
  haveI := H.good.fin (n + 1)
  obtain ⟨N, hN⟩ := H.good.nsmul_eq_zero r (n + 1)
  obtain ⟨ϖ, hϖ, hk⟩ := H.good.redV_ker r n
  obtain ⟨v', rfl⟩ := K2red_ker (redV T r n) (F.compat n) Γ I hN (F.isOpen_ker (n + 1)) (H.hallI N) ϖ hk v hv
  exact Submodule.smul_mem_smul (RingHom.mem_ker.2 hϖ) Submodule.mem_top

theorem ConeHyp.finrank_K1 (H : ConeHyp F Γ I l) (n : ℕ) :
    finrank (T.Λ (n + 1)) (K1 F Γ S (n + 1)) = finrank (T.Λ 1) (K1 F Γ S 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    haveI := H.good.loc n
    haveI := H.good.loc (n + 1)
    haveI := H.free1 (n + 1)
    haveI := H.fin1 (n + 1)
    rw [← ih]
    exact (finrank_eq_of_red (T.t (n + 1)) (H.good.surj (n + 1)) (p1 F Γ S (n + 1)) (H.p1_surj (n + 1))
      (H.p1_ker (n + 1))).symm

theorem ConeHyp.finrank_K2 (H : ConeHyp F Γ I l) (n : ℕ) :
    finrank (T.Λ (n + 1)) (K2 F Γ I (n + 1)) = finrank (T.Λ 1) (K2 F Γ I 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    haveI := H.good.loc n
    haveI := H.good.loc (n + 1)
    haveI := H.free2 (n + 1)
    haveI := H.fin2 (n + 1)
    rw [← ih]
    exact (finrank_eq_of_red (T.t (n + 1)) (H.good.surj (n + 1)) (p2 F Γ I (n + 1)) (H.p2_surj (n + 1))
      (H.p2_ker (n + 1))).symm

variable (F Γ I S) in
/-- The rank of `K¹`. -/
abbrev rk1 : ℕ := finrank (T.Λ 1) (K1 F Γ S 1)

variable (F Γ I) in
/-- The rank of `K²`. -/
abbrev rk2 : ℕ := finrank (T.Λ 1) (K2 F Γ I 1)

theorem ConeHyp.hstep1 (H : ConeHyp F Γ I l) : ∀ n (bn : Basis (Fin (rk1 F Γ S)) (T.Λ (n + 1)) (K1 F Γ S (n + 1))),
    ∃ b' : Basis (Fin (rk1 F Γ S)) (T.Λ (n + 2)) (K1 F Γ S (n + 2)), ∀ i, p1 F Γ S (n + 1) (b' i) = bn i :=
  hstep_of T (K1 F Γ S) (p1 F Γ S) H.good.loc H.good.surj H.p1_surj H.p1_ker H.free1 H.fin1 H.finrank_K1

theorem ConeHyp.hstep2 (H : ConeHyp F Γ I l) : ∀ n (bn : Basis (Fin (rk2 F Γ I)) (T.Λ (n + 1)) (K2 F Γ I (n + 1))),
    ∃ b' : Basis (Fin (rk2 F Γ I)) (T.Λ (n + 2)) (K2 F Γ I (n + 2)), ∀ i, p2 F Γ I (n + 1) (b' i) = bn i :=
  hstep_of T (K2 F Γ I) (p2 F Γ I) H.good.loc H.good.surj H.p2_surj H.p2_ker H.free2 H.fin2 H.finrank_K2

/-- A basis of `K¹_1`. -/
def ConeHyp.b1 (H : ConeHyp F Γ I l) : Basis (Fin (rk1 F Γ S)) (T.Λ 1) (K1 F Γ S 1) :=
  haveI : IsLocalRing (T.Λ 1) := H.good.loc 0
  haveI : Module.Free (T.Λ 1) (K1 F Γ S 1) := H.free1 0
  haveI : Module.Finite (T.Λ 1) (K1 F Γ S 1) := H.fin1 0
  Module.finBasisOfFinrankEq (T.Λ 1) (K1 F Γ S 1) rfl

/-- A basis of `K²_1`. -/
def ConeHyp.b2 (H : ConeHyp F Γ I l) : Basis (Fin (rk2 F Γ I)) (T.Λ 1) (K2 F Γ I 1) :=
  haveI : IsLocalRing (T.Λ 1) := H.good.loc 0
  haveI : Module.Free (T.Λ 1) (K2 F Γ I 1) := H.free2 0
  haveI : Module.Finite (T.Λ 1) (K2 F Γ I 1) := H.fin2 0
  Module.finBasisOfFinrankEq (T.Λ 1) (K2 F Γ I 1) rfl

/-- Compatible bases of `K¹_(n+1)`. -/
def ConeHyp.B1 (H : ConeHyp F Γ I l) : ∀ n, Basis (Fin (rk1 F Γ S)) (T.Λ (n + 1)) (K1 F Γ S (n + 1)) :=
  cbasis T (K1 F Γ S) (p1 F Γ S) H.hstep1 H.b1

/-- Compatible bases of `K²_(n+1)`. -/
def ConeHyp.B2 (H : ConeHyp F Γ I l) : ∀ n, Basis (Fin (rk2 F Γ I)) (T.Λ (n + 1)) (K2 F Γ I (n + 1)) :=
  cbasis T (K2 F Γ I) (p2 F Γ I) H.hstep2 H.b2

theorem ConeHyp.B1_compat (H : ConeHyp F Γ I l) (n : ℕ) (i : Fin (rk1 F Γ S)) :
    p1 F Γ S (n + 1) (H.B1 (n + 1) i) = H.B1 n i :=
  cbasis_compat T (K1 F Γ S) (p1 F Γ S) H.hstep1 H.b1 n i

theorem ConeHyp.B2_compat (H : ConeHyp F Γ I l) (n : ℕ) (i : Fin (rk2 F Γ I)) :
    p2 F Γ I (n + 1) (H.B2 (n + 1) i) = H.B2 n i :=
  cbasis_compat T (K2 F Γ I) (p2 F Γ I) H.hstep2 H.b2 n i

end Cone

variable (T) in
/-- The standard basis of `Λ(n+1)^r`. -/
abbrev B0 (r n : ℕ) : Basis (Fin r) (T.Λ (n + 1)) (Fin r → T.Λ (n + 1)) := Pi.basisFun (T.Λ (n + 1)) (Fin r)

theorem B0_compat (r n : ℕ) (i : Fin r) : redV T r (n + 1) (B0 T r (n + 1) i) = B0 T r n i := by
  classical
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  funext j
  rw [redV_apply]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

end Tower

end

end Lefschetz
end RamanujanPetersson


end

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

variable {O : Type} [CommRing O] (T : CoeffTower O)

theorem tower_ext_succ (x y : O) (h : ∀ n, T.π (n + 1) x = T.π (n + 1) y) : x = y :=
  T.ext x y fun n => by
    rcases n with _ | n
    · rw [← T.t_π 0 x, ← T.t_π 0 y, h 0]
    · exact h n

theorem tower_mat_ext {ι κ : Type*} (A B : Matrix ι κ O)
    (h : ∀ n, A.map (T.π (n + 1)) = B.map (T.π (n + 1))) : A = B := by
  ext i j
  exact tower_ext_succ T _ _ fun n => congrFun (congrFun (h n) i) j

end Ext

section Mats

variable {O : Type} [CommRing O] {T : CoeffTower O} {l : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} {F : RepTower T G r}
  {Γ : Subgroup G} {S : Type} {I : S → Subgroup G} (H : ConeHyp F Γ I l)

/-- `d⁰` at level `n + 1` in the bases `B0`, `B1`. -/
def ConeHyp.D0 (n : ℕ) : Matrix (Fin (rk1 F Γ S)) (Fin r) (T.Λ (n + 1)) :=
  LinearMap.toMatrix (B0 T r n) (H.B1 n) (cx0 (F.ρ (n + 1)) Γ S (F.isOpen_ker (n + 1)))

/-- `d¹` at level `n + 1` in the bases `B1`, `B2`. -/
def ConeHyp.D1 (n : ℕ) : Matrix (Fin (rk2 F Γ I)) (Fin (rk1 F Γ S)) (T.Λ (n + 1)) :=
  LinearMap.toMatrix (H.B1 n) (H.B2 n) (cx1 (F.ρ (n + 1)) Γ I (F.isOpen_ker (n + 1)))

theorem ConeHyp.D0_compat (n : ℕ) : H.D0 n = (H.D0 (n + 1)).map (T.t (n + 1)) :=
  toMatrix_compat (T.t (n + 1)) (redV T r (n + 1)) (p1 F Γ S (n + 1)) (B0 T r (n + 1)) (B0 T r n) (H.B1 (n + 1))
    (H.B1 n) (B0_compat r n) (H.B1_compat n) _ _
    (fun x => K1red_cx0 (redV T r (n + 1)) (F.compat (n + 1)) Γ (F.isOpen_ker (n + 2)) (F.isOpen_ker (n + 1)) x)

/-- The limit of `d⁰` over `O`. -/
def ConeHyp.D0inf : Matrix (Fin (rk1 F Γ S)) (Fin r) O := limMat T H.D0 H.D0_compat

theorem ConeHyp.D0inf_inj [Nonempty S] (v : Fin r → O) (hv : Matrix.mulVec H.D0inf v = 0) : v = 0 := by
  funext i
  refine tower_ext_succ T _ _ fun n => ?_
  set w : Fin r → T.Λ (n + 1) := fun j => T.π (n + 1) (v j) with hw
  have h1 : Matrix.mulVec (H.D0 n) w = 0 := by
    funext k
    have := RingHom.map_mulVec (T.π (n + 1)) H.D0inf v k
    rw [hv, Pi.zero_apply, map_zero, ConeHyp.D0inf, π_limMat] at this
    exact this.symm
  have h2 : (B0 T r n).repr w = Finsupp.equivFunOnFinite.symm w := by
    ext j
    rw [Pi.basisFun_repr]
    rfl
  have h3 := LinearMap.toMatrix_mulVec_repr (B0 T r n) (H.B1 n) (cx0 (F.ρ (n + 1)) Γ S (F.isOpen_ker (n + 1))) w
  have h4 : ⇑((B0 T r n).repr w) = w := funext fun j => Pi.basisFun_repr _ _ _ _
  rw [h4] at h3
  rw [← ConeHyp.D0, h1] at h3
  have h5 : cx0 (F.ρ (n + 1)) Γ S (F.isOpen_ker (n + 1)) w = 0 := by
    have h6 : (H.B1 n).repr (cx0 (F.ρ (n + 1)) Γ S (F.isOpen_ker (n + 1)) w) = 0 := by
      ext k
      exact (congrFun h3 k).symm
    simpa using h6
  have h7 : w = 0 := cx0_injective (F.ρ (n + 1)) Γ S (F.isOpen_ker (n + 1)) (by rw [h5, map_zero])
  have := congrFun h7 i
  rw [Pi.zero_apply, map_zero]
  exact this

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

variable (F) in
/-- `ρ ψ` at level `n + 1` in the standard basis. -/
def F0 (n : ℕ) : Matrix (Fin r) (Fin r) (T.Λ (n + 1)) := LinearMap.toMatrix (B0 T r n) (B0 T r n) (F.ρ (n + 1) ψ)

/-- `frob1` at level `n + 1` in the basis `B1`. -/
def ConeHyp.F1 (n : ℕ) : Matrix (Fin (rk1 F Γ S)) (Fin (rk1 F Γ S)) (T.Λ (n + 1)) :=
  LinearMap.toMatrix (H.B1 n) (H.B1 n) (frob1 (F.ρ (n + 1)) Γ ψ t h)

/-- `frob2` at level `n + 1` in the basis `B2`. -/
def ConeHyp.F2 (n : ℕ) : Matrix (Fin (rk2 F Γ I)) (Fin (rk2 F Γ I)) (T.Λ (n + 1)) :=
  LinearMap.toMatrix (H.B2 n) (H.B2 n) (frob2 (F.ρ (n + 1)) Γ I ψ t h hI)

theorem F0_compat (n : ℕ) : F0 F ψ n = (F0 F ψ (n + 1)).map (T.t (n + 1)) :=
  toMatrix_compat (T.t (n + 1)) (redV T r (n + 1)) (redV T r (n + 1)) (B0 T r (n + 1)) (B0 T r n) (B0 T r (n + 1))
    (B0 T r n) (B0_compat r n) (B0_compat r n) _ _ (fun x => F.compat (n + 1) ψ x)

theorem ConeHyp.F1_compat (n : ℕ) : H.F1 ψ t h n = (H.F1 ψ t h (n + 1)).map (T.t (n + 1)) :=
  toMatrix_compat (T.t (n + 1)) (p1 F Γ S (n + 1)) (p1 F Γ S (n + 1)) (H.B1 (n + 1)) (H.B1 n) (H.B1 (n + 1))
    (H.B1 n) (H.B1_compat n) (H.B1_compat n) _ _
    (fun x => K1red_frob1 (redV T r (n + 1)) (F.compat (n + 1)) Γ ψ t h x)

variable (F) in
/-- The limit of `ρ ψ` over `O`. -/
def F0inf : Matrix (Fin r) (Fin r) O := limMat T (F0 F ψ) (F0_compat ψ)

/-- The limit of `frob1` over `O`. -/
def ConeHyp.F1inf : Matrix (Fin (rk1 F Γ S)) (Fin (rk1 F Γ S)) O := limMat T (H.F1 ψ t h) (H.F1_compat ψ t h)

theorem trace_F0 (n m : ℕ) :
    T.π (n + 1) (Matrix.trace (F0inf F ψ ^ m)) = LinearMap.trace (T.Λ (n + 1)) _ (F.ρ (n + 1) ψ ^ m) := by
  rw [F0inf, π_trace_pow_limMat, LinearMap.trace_eq_matrix_trace (T.Λ (n + 1)) (B0 T r n),
    ← LinearMap.toMatrix_pow]
  rfl

theorem ConeHyp.trace_F1 (n m : ℕ) :
    T.π (n + 1) (Matrix.trace (H.F1inf ψ t h ^ m)) =
      LinearMap.trace (T.Λ (n + 1)) _ (frob1 (F.ρ (n + 1)) Γ ψ t h ^ m) := by
  rw [ConeHyp.F1inf, π_trace_pow_limMat, LinearMap.trace_eq_matrix_trace (T.Λ (n + 1)) (H.B1 n),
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

variable {R : Type*} [CommRing R]

theorem comm_pow {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (d : V →ₗ[R] W)
    (f : V →ₗ[R] V) (g : W →ₗ[R] W) (h : ∀ x, g (d x) = d (f x)) (m : ℕ) :
    ∀ x, (g ^ m) (d x) = d ((f ^ m) x) := by
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [pow_succ', Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply]

variable {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup K2] [Module R K2] {d0 : K0 →ₗ[R] K1} {d1 : K1 →ₗ[R] K2} (hd : ∀ x, d1 (d0 x) = 0)
  {f0 : K0 →ₗ[R] K0} {f1 : K1 →ₗ[R] K1} {f2 : K2 →ₗ[R] K2}

theorem mapH2_pow (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) (m : ℕ) :
    mapH2 (comm_pow d1 f1 f2 h1 m) = mapH2 h1 ^ m := by
  rw [mapH2, mapH2, ← Submodule.mapQ_pow]

theorem mapH1_pow (h0 : ∀ x, f1 (d0 x) = d0 (f0 x)) (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) (m : ℕ) :
    mapH1 hd (comm_pow d0 f0 f1 h0 m) (comm_pow d1 f1 f2 h1 m) = mapH1 hd h0 h1 ^ m := by
  rw [mapH1, mapH1, ← Submodule.mapQ_pow]
  congr 1
  unfold fZ
  rw [Module.End.pow_restrict]

end Pow

section Field

variable {E : Type*} [Field E] {r0 r1 r2 : ℕ}

theorem trace_toLin'' {r : ℕ} (M : Matrix (Fin r) (Fin r) E) : trace E (Fin r → E) (Matrix.toLin' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin r)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem toLin'_comm {a b : ℕ} {D : Matrix (Fin b) (Fin a) E} {A : Matrix (Fin a) (Fin a) E}
    {B : Matrix (Fin b) (Fin b) E} (h : B * D = D * A) :
    ∀ x, Matrix.toLin' B (Matrix.toLin' D x) = Matrix.toLin' D (Matrix.toLin' A x) := fun x => by
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h, Matrix.toLin'_mul, LinearMap.comp_apply]

variable (D0 : Matrix (Fin r1) (Fin r0) E) (D1 : Matrix (Fin r2) (Fin r1) E) (hD : D1 * D0 = 0)

include hD in
theorem toLin'_hd : ∀ x, Matrix.toLin' D1 (Matrix.toLin' D0 x) = 0 := fun x => by
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hD, map_zero, LinearMap.zero_apply]

/-- `H¹ = ker d¹ / im d⁰` over `E`. -/
abbrev H1E : Type _ := Hc1 (Matrix.toLin' D0) (Matrix.toLin' D1) (toLin'_hd D0 D1 hD)

/-- `H² = coker d¹` over `E`. -/
abbrev H2E : Type _ := (Fin r2 → E) ⧸ LinearMap.range (Matrix.toLin' D1)

variable {D0 D1} {F0 : Matrix (Fin r0) (Fin r0) E} {F1 : Matrix (Fin r1) (Fin r1) E}
  {F2 : Matrix (Fin r2) (Fin r2) E} (hF1 : F1 * D0 = D0 * F0) (hF2 : F2 * D1 = D1 * F1)

/-- Frobenius on `H¹`. -/
def frobH1 : H1E D0 D1 hD →ₗ[E] H1E D0 D1 hD := mapH1 (toLin'_hd D0 D1 hD) (toLin'_comm hF1) (toLin'_comm hF2)

/-- Frobenius on `H²`. -/
def frobH2 : H2E D1 →ₗ[E] H2E D1 := mapH2 (toLin'_comm hF2)

/-- **The trace formula over `E`**: `Σ (-1)^i tr(F^m | K^i) = tr(F^m | H²) - tr(F^m | H¹)`. -/
theorem euler_E (hinj : Function.Injective (Matrix.toLin' D0)) (m : ℕ) :
    Matrix.trace (F0 ^ m) - Matrix.trace (F1 ^ m) + Matrix.trace (F2 ^ m) =
      trace E _ (frobH2 hF2 ^ m) - trace E _ (frobH1 hD hF1 hF2 ^ m) := by
  have := euler3 (toLin'_hd D0 D1 hD) hinj
    (comm_pow (Matrix.toLin' D0) _ _ (toLin'_comm hF1) m) (comm_pow (Matrix.toLin' D1) _ _ (toLin'_comm hF2) m)
  rw [frobH2, frobH1, ← mapH2_pow, ← mapH1_pow, ← this, ← Matrix.toLin'_pow, ← Matrix.toLin'_pow,
    ← Matrix.toLin'_pow, trace_toLin'', trace_toLin'', trace_toLin'']

/-- `det(1 - F X | H¹)`. -/
def detH1 : E[X] :=
  (LinearMap.toMatrix (Module.finBasis E (H1E D0 D1 hD)) (Module.finBasis E (H1E D0 D1 hD))
    (frobH1 hD hF1 hF2)).charpolyRev

/-- `det(1 - F X | H²)`. -/
def detH2 : E[X] :=
  (LinearMap.toMatrix (Module.finBasis E (H2E D1)) (Module.finBasis E (H2E D1)) (frobH2 hF2)).charpolyRev

variable (F0 F1 F2) in
/-- `Σ_k N_(k+1) X^k` with `N_m = tr F0^m - tr F1^m + tr F2^m`. -/
def lefSeries : PowerSeries E :=
  PowerSeries.mk fun k => Matrix.trace (F0 ^ (k + 1)) - Matrix.trace (F1 ^ (k + 1)) + Matrix.trace (F2 ^ (k + 1))

theorem trace_pow_toMatrix {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V] (f : V →ₗ[E] V)
    (k : ℕ) : Matrix.trace (LinearMap.toMatrix (Module.finBasis E V) (Module.finBasis E V) f ^ k) =
      trace E V (f ^ k) := by
  rw [LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace]

theorem lefSeries_eq (hinj : Function.Injective (Matrix.toLin' D0)) :
    lefSeries F0 F1 F2 = PowerSeries.mk (fun k => Matrix.trace (LinearMap.toMatrix (Module.finBasis E (H2E D1))
      (Module.finBasis E (H2E D1)) (frobH2 hF2) ^ (k + 1))) -
      PowerSeries.mk (fun k => Matrix.trace (LinearMap.toMatrix (Module.finBasis E (H1E D0 D1 hD))
        (Module.finBasis E (H1E D0 D1 hD)) (frobH1 hD hF1 hF2) ^ (k + 1))) := by
  ext k
  rw [lefSeries, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, trace_pow_toMatrix,
    trace_pow_toMatrix, euler_E hD hF1 hF2 hinj]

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

variable {O : Type} [CommRing O] {E : Type*} [Field E] [Algebra O E] [IsFractionRing O E]

/-- Injectivity of a matrix over `O` passes to the fraction field (clearing denominators). -/
theorem toLin'_map_injective {a b : ℕ} (D : Matrix (Fin b) (Fin a) O)
    (hD : ∀ v : Fin a → O, D.mulVec v = 0 → v = 0) :
    Function.Injective (Matrix.toLin' (D.map (algebraMap O E))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) v
  choose w hw using hc
  have hcomp : (⇑(algebraMap O E) ∘ w) = (c : O) • v := funext fun i => hw i
  have hDw : D.mulVec w = 0 := by
    funext k
    apply IsFractionRing.injective O E
    rw [RingHom.map_mulVec, Pi.zero_apply, map_zero, hcomp, Matrix.mulVec_smul, ← Matrix.toLin'_apply, hv,
      smul_zero, Pi.zero_apply]
  have hw0 := hD w hDw
  funext i
  have h1 := hw i
  rw [hw0, Pi.zero_apply, map_zero, Algebra.smul_def] at h1
  have hc0 : algebraMap O E (c : O) ≠ 0 := (IsLocalization.map_units E c).ne_zero
  exact (mul_eq_zero.1 h1.symm).resolve_left hc0

end Clear

section Tower

variable {O : Type} [CommRing O] {T : CoeffTower O} {l : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ} {F : RepTower T G r}
  {Γ : Subgroup G} {S : Type} {I : S → Subgroup G} (H : ConeHyp F Γ I l)
  (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E]

/-- `d⁰` of the limit complex over `E`. -/
def ConeHyp.D0E : Matrix (Fin (rk1 F Γ S)) (Fin r) E := H.D0inf.map (algebraMap O E)

theorem ConeHyp.D0E_inj [Nonempty S] : Function.Injective (Matrix.toLin' (H.D0E E)) :=
  toLin'_map_injective H.D0inf H.D0inf_inj

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

variable (F) in
/-- Frobenius on `K⁰` over `E`. -/
def F0E : Matrix (Fin r) (Fin r) E := (F0inf F ψ).map (algebraMap O E)

/-- Frobenius on `K¹` over `E`. -/
def ConeHyp.F1E : Matrix (Fin (rk1 F Γ S)) (Fin (rk1 F Γ S)) E := (H.F1inf ψ t h).map (algebraMap O E)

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

/-- A good tower whose levels `Λ(n+1)` have principal maximal ideal and are free of finite rank over some `ℤ/l^N`. -/
structure OTower {O : Type} [CommRing O] (T : CoeffTower O) (l : ℕ) : Prop where
  good : GoodTower T l
  unif : ∀ n, ∃ ϖ : T.Λ (n + 1), @IsLocalRing.maximalIdeal _ _ (good.loc n) = Ideal.span {ϖ}
  zfree : ∀ n, ∃ N, 0 < N ∧ ∃ _ : Algebra (ZMod (l ^ N)) (T.Λ (n + 1)),
    Module.Free (ZMod (l ^ N)) (T.Λ (n + 1)) ∧ Module.Finite (ZMod (l ^ N)) (T.Λ (n + 1))

section OCone

end OCone

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_AlgGrpA_Semi =====
section

/-!
# S4-AlgGrpA, file Semi: identity component of a Noetherian semitopological group

A group `X` with a topology in which left translations, right translations and inversion are
continuous (no joint continuity: this is the situation of the Zariski topology on the points of
a linear algebraic group). We prove:
* the closure of a subgroup is a subgroup (`closureSubgroup`);
* the closure of `S * T` is irreducible for irreducible `S`, `T`;
* the irreducible component `G0 X` of `1` contains every irreducible set through `1`, and is a
  normal, closed, irreducible subgroup (`idComp X`), of finite index when `X` is Noetherian, and
  open; it lies in every closed subgroup of finite index;
* `Finite X ↔ idComp X = ⊥` for Noetherian T1 spaces.
-/

set_option autoImplicit false

namespace RamanujanPetersson.AlgGrpA

/-- Left translations, right translations and inversion are continuous. -/
class SemiTopGroup (X : Type*) [Group X] [TopologicalSpace X] : Prop where
  cont_mul_left : ∀ a : X, Continuous (fun x : X => a * x)
  cont_mul_right : ∀ a : X, Continuous (fun x : X => x * a)
  cont_inv : Continuous (fun x : X => x⁻¹)

namespace SemiTopGroup

variable {X : Type*} [Group X] [TopologicalSpace X] [SemiTopGroup X]

theorem cont_conj (g : X) : Continuous (fun x : X => g * x * g⁻¹) :=
  (cont_mul_right g⁻¹).comp (cont_mul_left g)

/-! ### Closure of a subgroup -/

theorem mul_mem_closure {H : Subgroup X} {x y : X} (hx : x ∈ closure (H : Set X))
    (hy : y ∈ closure (H : Set X)) : x * y ∈ closure (H : Set X) := by
  have h1 : ∀ h ∈ (H : Set X), h * y ∈ closure (H : Set X) := by
    intro h hh
    have hsub : (H : Set X) ⊆ (fun z => h * z) ⁻¹' closure (H : Set X) :=
      fun z hz => subset_closure (H.mul_mem hh hz)
    exact closure_minimal hsub (isClosed_closure.preimage (cont_mul_left h)) hy
  have hsub : (H : Set X) ⊆ (fun z => z * y) ⁻¹' closure (H : Set X) := fun z hz => h1 z hz
  exact closure_minimal hsub (isClosed_closure.preimage (cont_mul_right y)) hx

theorem inv_mem_closure {H : Subgroup X} {x : X} (hx : x ∈ closure (H : Set X)) :
    x⁻¹ ∈ closure (H : Set X) := by
  have hsub : (H : Set X) ⊆ (fun z => z⁻¹) ⁻¹' closure (H : Set X) :=
    fun z hz => subset_closure (H.inv_mem hz)
  exact closure_minimal hsub (isClosed_closure.preimage cont_inv) hx

/-- The closure of a subgroup, as a subgroup. -/
def closureSubgroup (H : Subgroup X) : Subgroup X where
  carrier := closure (H : Set X)
  mul_mem' := mul_mem_closure
  one_mem' := subset_closure H.one_mem
  inv_mem' := inv_mem_closure

theorem coe_closureSubgroup (H : Subgroup X) :
    ((closureSubgroup H : Subgroup X) : Set X) = closure (H : Set X) := rfl

/-! ### Products of irreducible sets -/

/-! ### The identity component -/

end SemiTopGroup

end RamanujanPetersson.AlgGrpA


end

-- ===== S4.Def_RP_AlgGrpA_Zar =====
section

/-!
# S4-AlgGrpA, file Zar: the Zariski topology on `GL_n(K)`

`GL_n` is the closed subvariety `{(A, B) | A B = 1}` of affine `2 n^2`-space, so its coordinate
functions are the entries of `g` and of `g⁻¹` (`crd`). The Zariski topology `zarTop` on the points
`GL n K` (any field `K`) is induced from `Spec K[Var n]`; it is given as an `abbrev`, to be used as a
local instance (`attribute [local instance] RamanujanPetersson.AlgGrpA.zarTop`), so that it never
clashes with other topologies on `GL n K`.

Main results: closed sets are exactly the zero sets `zeroS S` of sets of polynomials, the closure of
`Z` is `zeroS (vanI Z)`, the space is Noetherian and T1, maps given by polynomials in the coordinates
are continuous, and translations and inversion make `GL n K` a `SemiTopGroup`.
-/

set_option autoImplicit false

open MvPolynomial

noncomputable section

namespace RamanujanPetersson.AlgGrpA

/-- Coordinate variables of `GL_n`: entries of `g` (left summand) and of `g⁻¹` (right summand). -/
abbrev Var (n : Type*) := (n × n) ⊕ (n × n)

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- Coordinates of `g ∈ GL_n(K)`: the entries of `g` and of `g⁻¹`. -/
def crd (g : Matrix.GeneralLinearGroup n K) : Var n → K :=
  Sum.elim (fun ij => (g : Matrix n n K) ij.1 ij.2)
    (fun ij => ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) ij.1 ij.2)

@[simp] theorem crd_inl (g : Matrix.GeneralLinearGroup n K) (ij : n × n) :
    crd g (Sum.inl ij) = (g : Matrix n n K) ij.1 ij.2 := rfl

@[simp] theorem crd_inr (g : Matrix.GeneralLinearGroup n K) (ij : n × n) :
    crd g (Sum.inr ij) = ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) ij.1 ij.2 := rfl

/-- The `K`-point of `Spec K[Var n]` attached to `g`. -/
def toSpec (g : Matrix.GeneralLinearGroup n K) : PrimeSpectrum (MvPolynomial (Var n) K) :=
  ⟨RingHom.ker (MvPolynomial.eval (crd g)), RingHom.ker_isPrime _⟩

/-- The Zariski topology on `GL_n(K)`. -/
abbrev zarTop : TopologicalSpace (Matrix.GeneralLinearGroup n K) :=
  TopologicalSpace.induced toSpec inferInstance

attribute [local instance] zarTop

/-- The zero set in `GL_n(K)` of a set of polynomials in the coordinates. -/
def zeroS (S : Set (MvPolynomial (Var n) K)) : Set (Matrix.GeneralLinearGroup n K) :=
  {g | ∀ p ∈ S, eval (crd g) p = 0}

theorem mem_zeroS {S : Set (MvPolynomial (Var n) K)} {g : Matrix.GeneralLinearGroup n K} :
    g ∈ zeroS S ↔ ∀ p ∈ S, eval (crd g) p = 0 := Iff.rfl

theorem preimage_zeroLocus (S : Set (MvPolynomial (Var n) K)) :
    toSpec ⁻¹' PrimeSpectrum.zeroLocus S = zeroS (n := n) S := by
  ext g
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, toSpec, Set.subset_def,
    SetLike.mem_coe, RingHom.mem_ker, mem_zeroS]

theorem isClosed_iff {Z : Set (Matrix.GeneralLinearGroup n K)} :
    IsClosed Z ↔ ∃ S : Set (MvPolynomial (Var n) K), Z = zeroS S := by
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).mp ht
    exact ⟨S, preimage_zeroLocus S⟩
  · rintro ⟨S, rfl⟩
    exact ⟨_, PrimeSpectrum.isClosed_zeroLocus S, preimage_zeroLocus S⟩

theorem isClosed_zeroS (S : Set (MvPolynomial (Var n) K)) : IsClosed (zeroS (n := n) S) :=
  isClosed_iff.2 ⟨S, rfl⟩

instance noetherianSpace : TopologicalSpace.NoetherianSpace (Matrix.GeneralLinearGroup n K) :=
  Topology.IsInducing.noetherianSpace (i := toSpec) ⟨rfl⟩

instance t1Space : T1Space (Matrix.GeneralLinearGroup n K) := by
  refine ⟨fun g => isClosed_iff.2 ⟨Set.range (fun ij : n × n =>
    X (Sum.inl ij) - C ((g : Matrix n n K) ij.1 ij.2)), ?_⟩⟩
  ext h
  simp only [Set.mem_singleton_iff, mem_zeroS, Set.forall_mem_range, map_sub, eval_X, eval_C,
    crd_inl, sub_eq_zero]
  constructor
  · rintro rfl ij
    rfl
  · intro H
    exact Units.ext (Matrix.ext fun i j => H (i, j))

/-- A map whose coordinates are polynomials in the coordinates is continuous. -/
theorem continuous_of_poly {m : Type*} [Fintype m] [DecidableEq m]
    (φ : Matrix.GeneralLinearGroup n K → Matrix.GeneralLinearGroup m K)
    (q : Var m → MvPolynomial (Var n) K) (hq : ∀ g v, crd (φ g) v = eval (crd g) (q v)) :
    Continuous φ := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨S, rfl⟩ := isClosed_iff.1 hZ
  refine isClosed_iff.2 ⟨(bind₁ q) '' S, ?_⟩
  have key : ∀ g p, eval (crd (φ g)) p = eval (crd g) (bind₁ q p) := by
    intro g p
    have h1 : (fun v => crd (φ g) v) = fun v => eval (crd g) (q v) := funext (hq g)
    change eval (crd (φ g)) p = eval₂Hom (RingHom.id K) (crd g) (bind₁ q p)
    rw [eval₂Hom_bind₁]
    change eval (crd (φ g)) p = eval (fun i => eval (crd g) (q i)) p
    rw [← h1]
  ext g
  simp only [Set.mem_preimage, mem_zeroS, Set.forall_mem_image, key]

theorem continuous_mul_left (a : Matrix.GeneralLinearGroup n K) :
    Continuous (fun g : Matrix.GeneralLinearGroup n K => a * g) := by
  refine continuous_of_poly _ (Sum.elim
    (fun ij => ∑ k, C ((a : Matrix n n K) ij.1 k) * X (Sum.inl (k, ij.2)))
    (fun ij => ∑ k, X (Sum.inr (ij.1, k)) *
      C (((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) k ij.2))) ?_
  rintro g (⟨i, j⟩ | ⟨i, j⟩)
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, mul_inv_rev]

theorem continuous_mul_right (a : Matrix.GeneralLinearGroup n K) :
    Continuous (fun g : Matrix.GeneralLinearGroup n K => g * a) := by
  refine continuous_of_poly _ (Sum.elim
    (fun ij => ∑ k, X (Sum.inl (ij.1, k)) * C ((a : Matrix n n K) k ij.2))
    (fun ij => ∑ k, C (((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) ij.1 k) *
      X (Sum.inr (k, ij.2)))) ?_
  rintro g (⟨i, j⟩ | ⟨i, j⟩)
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, mul_inv_rev]

theorem continuous_inv' : Continuous (fun g : Matrix.GeneralLinearGroup n K => g⁻¹) := by
  refine continuous_of_poly _ (fun v => X v.swap) ?_
  rintro g (⟨i, j⟩ | ⟨i, j⟩)
  · simp
  · simp

instance semiTopGroup : SemiTopGroup (Matrix.GeneralLinearGroup n K) where
  cont_mul_left := continuous_mul_left
  cont_mul_right := continuous_mul_right
  cont_inv := continuous_inv'

end RamanujanPetersson.AlgGrpA

end


end

-- ===== S4.Def_RP_AlgGrpA_Reg =====
section

/-!
# S4-AlgGrpA, file Reg: regular functions on `GL_n(K)` and (A1)

Regular functions are the polynomials in the coordinates `crd` (entries of `g` and `g⁻¹`); they form
the subalgebra `regFun`. Regular matrix-valued maps (`IsRegMat`) are closed under products,
Kronecker products and transposes, and contain `g` and `g⁻¹`; this covers every tensor construction
`V^{⊗a} ⊗ (V^∨)^{⊗b}`.

(A1): a polynomial identity that holds on a set `H` holds on its Zariski closure; hence a regular
representation has the same invariant vectors and the same commutant on `H` and on its closure.
Regular maps are continuous, so kernels of regular homomorphisms are closed.
-/

set_option autoImplicit false

open MvPolynomial

noncomputable section

namespace RamanujanPetersson.AlgGrpA

attribute [local instance] zarTop

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- Polynomials in the coordinates, as functions on `GL_n(K)`. -/
def polyFun : MvPolynomial (Var n) K →ₐ[K] (Matrix.GeneralLinearGroup n K → K) :=
  AlgHom.pi (fun g => aeval (crd g))

theorem polyFun_apply (p : MvPolynomial (Var n) K) (g : Matrix.GeneralLinearGroup n K) :
    polyFun p g = eval (crd g) p := rfl

/-- The algebra of regular functions on `GL_n(K)`. -/
def regFun : Subalgebra K (Matrix.GeneralLinearGroup n K → K) := (polyFun (n := n) (K := K)).range

/-- `f` is a regular function: a polynomial in the entries of `g` and of `g⁻¹`. -/
def IsRegFun (f : Matrix.GeneralLinearGroup n K → K) : Prop := f ∈ regFun

theorem isRegFun_iff {f : Matrix.GeneralLinearGroup n K → K} :
    IsRegFun f ↔ ∃ p : MvPolynomial (Var n) K, ∀ g, f g = eval (crd g) p := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 h
    exact ⟨p, fun g => by rw [← hp]; rfl⟩
  · rintro ⟨p, hp⟩
    exact (AlgHom.mem_range _).2 ⟨p, funext fun g => by rw [polyFun_apply]; exact (hp g).symm⟩

namespace IsRegFun

variable {f f₁ f₂ : Matrix.GeneralLinearGroup n K → K}

theorem const (c : K) : IsRegFun (fun _ : Matrix.GeneralLinearGroup n K => c) :=
  isRegFun_iff.2 ⟨C c, fun g => by simp⟩

theorem entry (i j : n) : IsRegFun (fun g : Matrix.GeneralLinearGroup n K => (g : Matrix n n K) i j) :=
  isRegFun_iff.2 ⟨X (Sum.inl (i, j)), fun g => by simp⟩

theorem invEntry (i j : n) : IsRegFun (fun g : Matrix.GeneralLinearGroup n K =>
    ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j) :=
  isRegFun_iff.2 ⟨X (Sum.inr (i, j)), fun g => by simp⟩

theorem mul (h₁ : IsRegFun f₁) (h₂ : IsRegFun f₂) : IsRegFun (fun g => f₁ g * f₂ g) :=
  Subalgebra.mul_mem _ h₁ h₂

theorem sub (h₁ : IsRegFun f₁) (h₂ : IsRegFun f₂) : IsRegFun (fun g => f₁ g - f₂ g) :=
  Subalgebra.sub_mem _ h₁ h₂

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Matrix.GeneralLinearGroup n K → K}
    (h : ∀ i ∈ s, IsRegFun (F i)) : IsRegFun (fun g => ∑ i ∈ s, F i g) := by
  have e : (fun g => ∑ i ∈ s, F i g) = ∑ i ∈ s, F i := by
    funext g
    simp [Finset.sum_apply]
  unfold IsRegFun
  rw [e]
  exact sum_mem h

theorem prod {ι : Type*} (s : Finset ι) {F : ι → Matrix.GeneralLinearGroup n K → K}
    (h : ∀ i ∈ s, IsRegFun (F i)) : IsRegFun (fun g => ∏ i ∈ s, F i g) := by
  have e : (fun g => ∏ i ∈ s, F i g) = ∏ i ∈ s, F i := by
    funext g
    simp [Finset.prod_apply]
  unfold IsRegFun
  rw [e]
  exact prod_mem h

/-- The zero set of a regular function is Zariski closed. -/
theorem isClosed_zero (hf : IsRegFun f) : IsClosed {g | f g = 0} := by
  obtain ⟨p, hp⟩ := isRegFun_iff.1 hf
  have : {g | f g = 0} = zeroS {p} := by
    ext g
    simp [mem_zeroS, hp]
  rw [this]
  exact isClosed_zeroS _

theorem isClosed_eq (h₁ : IsRegFun f₁) (h₂ : IsRegFun f₂) : IsClosed {g | f₁ g = f₂ g} := by
  have := (h₁.sub h₂).isClosed_zero
  simpa [sub_eq_zero] using this

end IsRegFun

/-- `ρ` is regular: every matrix entry is a regular function. -/
def IsRegMat {m m' : Type*} (ρ : Matrix.GeneralLinearGroup n K → Matrix m m' K) : Prop :=
  ∀ i j, IsRegFun (fun g => ρ g i j)

namespace IsRegMat

variable {m m' m'' : Type*}

theorem transpose {ρ : Matrix.GeneralLinearGroup n K → Matrix m m' K} (h : IsRegMat ρ) :
    IsRegMat (fun g => (ρ g).transpose) := fun i j => h j i

theorem mulVec [Fintype m'] {ρ : Matrix.GeneralLinearGroup n K → Matrix m m' K} (h : IsRegMat ρ)
    (v : m' → K) (i : m) : IsRegFun (fun g => Matrix.mulVec (ρ g) v i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact IsRegFun.sum _ fun k _ => (h i k).mul (IsRegFun.const (v k))

end IsRegMat

/-! ### (A1): identities pass to the Zariski closure -/

section A1

variable {H : Set (Matrix.GeneralLinearGroup n K)}

theorem regFun_eq_on_closure {f₁ f₂ : Matrix.GeneralLinearGroup n K → K} (h₁ : IsRegFun f₁)
    (h₂ : IsRegFun f₂) (h : ∀ g ∈ H, f₁ g = f₂ g) : ∀ g ∈ closure H, f₁ g = f₂ g :=
  fun _ hg => closure_minimal (fun x hx => h x hx) (h₁.isClosed_eq h₂) hg

/-- (A1) Vectors fixed by a regular representation on `H` are fixed on its closure. -/
theorem fixed_on_closure {m : Type*} [Fintype m] {ρ : Matrix.GeneralLinearGroup n K → Matrix m m K}
    (hρ : IsRegMat ρ) (v : m → K) (h : ∀ g ∈ H, Matrix.mulVec (ρ g) v = v) :
    ∀ g ∈ closure H, Matrix.mulVec (ρ g) v = v := fun g hg => funext fun i =>
  regFun_eq_on_closure (hρ.mulVec v i) (IsRegFun.const (v i)) (fun x hx => by rw [h x hx]) g hg

end A1

/-! ### Regular maps -/

end RamanujanPetersson.AlgGrpA

end


end

-- ===== S4.Def_RP_AlgGrpA_IdComp =====
section

/-!
# S4-AlgGrpA, file IdComp: Zariski closures and identity components in `GL_n(K)`

* `zclosure H`: the Zariski closure of a subgroup `H ≤ GL_n(K)`, a Zariski closed subgroup.
* `idCompGL G`: the identity component of a subgroup `G` (for its subspace Zariski topology).
  For Zariski closed `G` it is closed, irreducible, normal and of finite index in `G`, open in
  `G`, contained in every closed subgroup of finite index of `G`, and it contains every
  irreducible subset of `G` through `1`; `G` is finite iff `idCompGL G = ⊥`, and `G` is connected
  (`idCompGL G = G`) iff `G` is irreducible.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.AlgGrpA

attribute [local instance] zarTop

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- The Zariski closure of a subgroup of `GL_n(K)`, as a subgroup. -/
def zclosure (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    Subgroup (Matrix.GeneralLinearGroup n K) :=
  SemiTopGroup.closureSubgroup H

theorem coe_zclosure (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    (zclosure H : Set (Matrix.GeneralLinearGroup n K)) = closure (H : Set _) := rfl

theorem le_zclosure (H : Subgroup (Matrix.GeneralLinearGroup n K)) : H ≤ zclosure H :=
  fun _ hx => subset_closure hx

theorem isClosed_zclosure (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    IsClosed (zclosure H : Set (Matrix.GeneralLinearGroup n K)) := isClosed_closure

instance noetherianSpace_subgroup (G : Subgroup (Matrix.GeneralLinearGroup n K)) :
    TopologicalSpace.NoetherianSpace G :=
  TopologicalSpace.NoetherianSpace.set (G : Set (Matrix.GeneralLinearGroup n K))

end RamanujanPetersson.AlgGrpA

end


end

-- ===== S4.Def_RP_AlgGrpB_Orth =====
section

/-!
# S4-AlgGrpB, file Orth: `Lie` of a subset of `O(B)` / `Sp(B)` (spike API (A2), O5a)

For a matrix `B` (symmetric: `O(B)`; alternating: `Sp(B)`), `isoSet B = {g | gᵀ B g = B}`.
If `Z ⊆ isoSet B` then every `X ∈ lieS Z` satisfies `Xᵀ B + B X = 0` (`lie_iso`): the polynomials
`(xᵀ B x - B)_{ij}` vanish on `Z`, and at the `K[ε]`-point `1 + ε X` they equal `ε (Xᵀ B + B X)_{ij}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MvPolynomial
open scoped Matrix

noncomputable section

namespace RamanujanPetersson.AlgGrpB

open RamanujanPetersson.AlgGrpA

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- `{g | gᵀ B g = B}`: `O(B)` for symmetric `B`, `Sp(B)` for alternating `B`. -/
def isoSet (B : Matrix n n K) : Set (Matrix.GeneralLinearGroup n K) :=
  {g | (g : Matrix n n K)ᵀ * B * g = B}

theorem mem_isoSet {B : Matrix n n K} {g : Matrix.GeneralLinearGroup n K} :
    g ∈ isoSet B ↔ (g : Matrix n n K)ᵀ * B * g = B := Iff.rfl

end RamanujanPetersson.AlgGrpB

end


end

-- ===== S4.Def_RP_AlgGrpB_Form =====
section

/-!
# S4-AlgGrpB, file Form: bilinear-form toolkit for the generation of `Sp(B)` / `SO(B)` (O5b)

`bf B x y = xᵀ B y`; `isoSub B` is the subgroup `{g | gᵀ B g = B}` of `GL_n(K)`; it preserves `bf B`
(`bf_iso`). `orthS B S` is the subspace of vectors `B`-orthogonal to a set `S` (`B(s, x) = 0`), and
`DecS B S` says that every vector is `s + w` with `s ∈ span S` and `w ∈ orthS B S`. A unipotent
`1 + c N` with `N² = 0` and `Nᵀ B + B N = 0` lies in `isoSet B` (`unip_mem_isoSet`). If `orthS B S = 0`,
`DecS B S` holds and `g` fixes `S` pointwise, then `g = 1` (`eq_one_of_fix`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix

noncomputable section

namespace RamanujanPetersson.AlgGrpB

open RamanujanPetersson.AlgGrpA

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

section Bf

end Bf

/-- `{g | gᵀ B g = B}` as a subgroup of `GL_n(K)`. -/
def isoSub (B : Matrix n n K) : Subgroup (Matrix.GeneralLinearGroup n K) where
  carrier := isoSet B
  one_mem' := by simp [isoSet]
  mul_mem' := by
    intro a b ha hb
    change ((a * b : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * B * _ = B
    rw [Units.val_mul, Matrix.transpose_mul]
    calc (b : Matrix n n K)ᵀ * (a : Matrix n n K)ᵀ * B * ((a : Matrix n n K) * b)
        = (b : Matrix n n K)ᵀ * ((a : Matrix n n K)ᵀ * B * a) * b := by simp only [Matrix.mul_assoc]
      _ = B := by rw [mem_isoSet.1 ha, mem_isoSet.1 hb]
  inv_mem' := by
    intro a ha
    change ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * B * _ = B
    have h1 : ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * a = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : (a : Matrix n n K) * ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    conv_lhs => rw [← mem_isoSet.1 ha]
    calc ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ *
          ((a : Matrix n n K)ᵀ * B * a) * ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)
        = (((a : Matrix n n K) * ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K))ᵀ * B) *
            ((a : Matrix n n K) * ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B := by rw [h2, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem mem_isoSub {B : Matrix n n K} {g : Matrix.GeneralLinearGroup n K} :
    g ∈ isoSub B ↔ (g : Matrix n n K)ᵀ * B * g = B := Iff.rfl

end RamanujanPetersson.AlgGrpB

end


end

-- ===== S4.Def_RP_AlgGrpB_SOBase =====
section

/-!
# S4-AlgGrpB, file SOBase: base cases of the `SO(B)` induction (O5b-SO part 4)

`detOne` is the determinant-one subgroup of `GL_n(K)`. `not_refl`: a determinant-one matrix cannot
agree with a reflection on a decomposing set `S` with `orthS B S = 0` (char 0). `aniso_base`
(`K` algebraically closed, char 0, `B` symmetric): if `W = orthS B S ≠ 0` has no nonzero isotropic
vector, then `W` is a line and every determinant-one isometry fixing `S` is `1`.
`exists_partner`: a nonzero isotropic `e ∈ W` has an isotropic partner `f ∈ W` with `B(e, f) = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix

noncomputable section

namespace RamanujanPetersson.AlgGrpB

open RamanujanPetersson.AlgGrpA

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- The determinant-one subgroup of `GL_n(K)`. -/
def detOne : Subgroup (Matrix.GeneralLinearGroup n K) where
  carrier := {g | (g : Matrix n n K).det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Units.val_mul, Matrix.det_mul, ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h := congrArg Matrix.det (show ((a⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *
      (a : Matrix n n K) = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    rwa [Matrix.det_mul, ha, mul_one, Matrix.det_one] at h

theorem mem_detOne {g : Matrix.GeneralLinearGroup n K} :
    g ∈ detOne ↔ (g : Matrix n n K).det = 1 := Iff.rfl

section Base

end Base

end RamanujanPetersson.AlgGrpB

end


end

-- ===== S4.Def_RP_Coeffs_Lisse =====
section

/-!
# S4-Coeffs Def_RP_Coeffs_Lisse: lisse `O`-sheaves over a coefficient tower (review END-2, R19)

* `LisseSys A T r`: compatible families of `GL_r(Λ n)` representations of Galois covers along cover maps, for a
  coefficient tower `T : CoeffTower O` (`O = ℤ_[l]`, `O_λ`, `ℤ_l[ζ_p]`, ...). Generalises `LisseZl`.
* `level n` (a `LisseOn` over `Λ n`), `charpolyAt`, `traceAt` and their compatibility; prime towers;
  `charpolyO`, `traceO` in `O` with `charpolyO_map` / `π_traceO` (reduction to level `n`).
* `const C ρ`: the lisse `O`-sheaf of a single representation `ρ : C.G →* GL_r(O)`, with
  `charpolyO_const` = the charpoly of `ρ(Frob)` over `O`.
* sanity: `LisseZl.toSys` and `charpolyO_toSys`: the `ℤ_[l]` charpoly of `Def_RP_Lisse` is the case `T = zl l`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

namespace LisseSys

end LisseSys

/-! ## A single representation over `O` -/

section Const

variable {A : Type} [CommRing A] [IsDomain A] {O : Type} [CommRing O] (T : CoeffTower O) {r : ℕ}

/-- Reduction `GL_r(O) → GL_r(Λ n)`. -/
noncomputable def CoeffTower.glπ (n : ℕ) : GL (Fin r) O →* GL (Fin r) (T.Λ n) :=
  Units.map ((T.π n).mapMatrix : Matrix (Fin r) (Fin r) O →+* Matrix (Fin r) (Fin r) (T.Λ n)).toMonoidHom

theorem CoeffTower.glπ_val (n : ℕ) (g : GL (Fin r) O) :
    ((T.glπ n g : GL (Fin r) (T.Λ n)) : Matrix (Fin r) (Fin r) (T.Λ n)) = (g : Matrix (Fin r) (Fin r) O).map (T.π n) :=
  rfl

end Const

/-! ## Sanity: the `ℤ_[l]` sheaves of `Def_RP_Lisse` are the case `T = zl l` -/

namespace LisseZl

end LisseZl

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

/-- The scalar matrices `c • 1` as a monoid hom `Kˣ →* GL_n(K)`. -/
def scal : Kˣ →* Matrix.GeneralLinearGroup n K where
  toFun c :=
    { val := (c : K) • 1
      inv := ((c⁻¹ : Kˣ) : K) • 1
      val_inv := by rw [smul_mul_smul_comm, Units.mul_inv, one_smul, Matrix.mul_one]
      inv_val := by rw [smul_mul_smul_comm, Units.inv_mul, one_smul, Matrix.mul_one] }
  map_one' := Units.ext (by
    change ((1 : Kˣ) : K) • (1 : Matrix n n K) = 1
    rw [Units.val_one, one_smul])
  map_mul' a b := Units.ext (by
    change ((a * b : Kˣ) : K) • (1 : Matrix n n K) = ((a : K) • (1 : Matrix n n K)) * ((b : K) • 1)
    rw [smul_mul_smul_comm, Matrix.mul_one, Units.val_mul])

theorem coe_scal (c : Kˣ) : ((scal c : Matrix.GeneralLinearGroup n K) : Matrix n n K) = (c : K) • 1 := rfl

theorem coe_scal_mul (c : Kˣ) (g : Matrix.GeneralLinearGroup n K) :
    ((scal c * g : Matrix.GeneralLinearGroup n K) : Matrix n n K) = (c : K) • (g : Matrix n n K) := by
  rw [Units.val_mul, coe_scal, smul_mul_assoc, Matrix.one_mul]

theorem scal_commute (c : Kˣ) (g : Matrix.GeneralLinearGroup n K) : Commute (scal c) g := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_scal, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]

theorem pow_scal_mul (c : Kˣ) (g : Matrix.GeneralLinearGroup n K) (k : ℕ) :
    (scal c * g) ^ k = scal (c ^ k) * g ^ k := by
  rw [(scal_commute c g).mul_pow, map_pow]

/-- A unit of `Matrix n n K` equal to `c • 1` is `scal u`. -/
theorem exists_scal_of_coe_eq {ψ : Matrix.GeneralLinearGroup n K} {c : K}
    (h : (ψ : Matrix n n K) = c • 1) : ∃ u : Kˣ, ψ = scal u := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Units.ext (Matrix.ext fun i => isEmptyElim i)⟩
  · have hc : c ≠ 0 := by
      rintro rfl
      have hu := Units.isUnit ψ
      rw [h, zero_smul] at hu
      exact not_isUnit_zero hu
    exact ⟨Units.mk0 c hc, Units.ext h⟩

end Scal

section Schur

variable [IsAlgClosed K]

/-- **Schur** (A6): a matrix commuting with an irreducible `G ≤ GL_n(K)` is scalar. -/
theorem eq_smul_one_of_commute {G : Subgroup (Matrix.GeneralLinearGroup n K)}
    (hG : ∀ W : Submodule K (n → K), (∀ g ∈ G, ∀ v ∈ W, (g : Matrix n n K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {X : Matrix n n K} (hX : ∀ g ∈ G, (g : Matrix n n K) * X = X * g) : ∃ c : K, X = c • 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, Matrix.ext fun i => isEmptyElim i⟩
  · obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
    have hW : ∀ g ∈ G, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' X) c,
        (g : Matrix n n K) *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' X) c := by
      intro g hg v hv
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← hX g hg, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rcases hG _ hW with h | h
    · exact absurd h (Module.End.hasEigenvalue_iff.1 hc)
    · refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
      have hv : v ∈ Module.End.eigenspace (Matrix.toLin' X) c := by rw [h]; exact Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

end Schur

section ConjPerm

variable {Γ : Type*} [Group Γ]

/-- Conjugation by an element of the normaliser of `H`, as a permutation of `H` (so `Aut` of a finite `H` is finite). -/
def conjPerm (H : Subgroup Γ) : Subgroup.normalizer (H : Set Γ) →* Equiv.Perm H where
  toFun φ :=
    { toFun := fun h => ⟨(φ : Γ) * h * (φ : Γ)⁻¹, (Subgroup.mem_normalizer_iff.1 φ.2 h).1 h.2⟩
      invFun := fun h => ⟨(φ : Γ)⁻¹ * h * (φ : Γ), (Subgroup.mem_normalizer_iff''.1 φ.2 h).1 h.2⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }
  map_one' := by
    ext h
    simp
  map_mul' a b := by
    ext h
    simp [mul_assoc]

theorem conjPerm_apply (H : Subgroup Γ) (φ : Subgroup.normalizer (H : Set Γ)) (h : H) :
    ((conjPerm H φ h : H) : Γ) = (φ : Γ) * h * (φ : Γ)⁻¹ := rfl

/-- `φ ^ N` centralises `H` for `N = |Perm H|` and every `φ` normalising `H`. -/
theorem pow_card_perm_commute (H : Subgroup Γ) {φ : Γ} (hφ : φ ∈ Subgroup.normalizer (H : Set Γ)) {h : Γ} (hh : h ∈ H) :
    φ ^ Nat.card (Equiv.Perm H) * h = h * φ ^ Nat.card (Equiv.Perm H) := by
  have h1 : ((conjPerm H (⟨φ, hφ⟩ ^ Nat.card (Equiv.Perm H)) ⟨h, hh⟩ : H) : Γ) = h := by
    rw [map_pow, pow_card_eq_one']
    rfl
  rw [conjPerm_apply] at h1
  change φ ^ Nat.card (Equiv.Perm H) * h * (φ ^ Nat.card (Equiv.Perm H))⁻¹ = h at h1
  calc φ ^ Nat.card (Equiv.Perm H) * h
      = φ ^ Nat.card (Equiv.Perm H) * h * (φ ^ Nat.card (Equiv.Perm H))⁻¹ * φ ^ Nat.card (Equiv.Perm H) := by
        rw [inv_mul_cancel_right]
    _ = h * φ ^ Nat.card (Equiv.Perm H) := by rw [h1]

end ConjPerm

section Cases

variable [IsAlgClosed K]

/-- K8c, finite case: `φ ^ N` is scalar, `N = |Perm G|`. -/
theorem frob_scalar_finite {G : Subgroup (Matrix.GeneralLinearGroup n K)}
    (hG : ∀ W : Submodule K (n → K), (∀ g ∈ G, ∀ v ∈ W, (g : Matrix n n K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {φ : Matrix.GeneralLinearGroup n K} (hφ : φ ∈ Subgroup.normalizer (G : Set (Matrix.GeneralLinearGroup n K))) :
    ∃ u : Kˣ, φ ^ Nat.card (Equiv.Perm G) = scal u := by
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute hG
    (X := ((φ ^ Nat.card (Equiv.Perm G) : Matrix.GeneralLinearGroup n K) : Matrix n n K))
    (fun g hg => by rw [← Units.val_mul, ← Units.val_mul, pow_card_perm_commute G hφ hg])
  exact exists_scal_of_coe_eq hc

/-- K8c, `SL_n ≤ G`: `φ = scal u * g` with `g ∈ G` (`det g = 1`). -/
theorem frob_scalar_sl {G : Subgroup (Matrix.GeneralLinearGroup n K)} (hSL : detOne ≤ G)
    (φ : Matrix.GeneralLinearGroup n K) : ∃ u : Kˣ, ∃ g ∈ G, φ = scal u * g := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn | hn
  · have : IsEmpty n := Fintype.card_eq_zero_iff.1 hn
    exact ⟨1, φ, hSL (mem_detOne.2 Matrix.det_isEmpty), by rw [map_one, one_mul]⟩
  · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq ((φ : Matrix n n K).det) hn
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hl
      exact (Matrix.isUnits_det_units φ).ne_zero hl.symm
    refine ⟨Units.mk0 l hl0, scal (Units.mk0 l hl0)⁻¹ * φ, hSL ?_, ?_⟩
    · rw [mem_detOne, coe_scal_mul, Matrix.det_smul, ← hl, ← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0,
        inv_mul_cancel₀ hl0, one_pow]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- `φ` normalising `G ≤ isoSub B` makes `φᵀ B φ` a `G`-invariant form. -/
theorem conj_form_inv {B : Matrix n n K} {G : Subgroup (Matrix.GeneralLinearGroup n K)} (hGB : G ≤ isoSub B)
    {φ : Matrix.GeneralLinearGroup n K} (hφ : φ ∈ Subgroup.normalizer (G : Set (Matrix.GeneralLinearGroup n K)))
    {g : Matrix.GeneralLinearGroup n K} (hg : g ∈ G) :
    (g : Matrix n n K)ᵀ * ((φ : Matrix n n K)ᵀ * B * φ) * g = (φ : Matrix n n K)ᵀ * B * φ := by
  have hh := mem_isoSub.1 (hGB ((Subgroup.mem_normalizer_iff.1 hφ g).1 hg))
  have e : (φ : Matrix n n K) * g = ((φ * g * φ⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * φ := by
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  calc (g : Matrix n n K)ᵀ * ((φ : Matrix n n K)ᵀ * B * (φ : Matrix n n K)) * (g : Matrix n n K)
      = ((φ : Matrix n n K) * (g : Matrix n n K))ᵀ * B * ((φ : Matrix n n K) * (g : Matrix n n K)) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (φ : Matrix n n K)ᵀ * (((φ * g * φ⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * B *
          ((φ * g * φ⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)) * (φ : Matrix n n K) := by
        rw [e, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (φ : Matrix n n K)ᵀ * B * (φ : Matrix n n K) := by rw [hh]

/-- A similitude `φᵀ B φ = c • B` is `scal u * g` with `g ∈ isoSub B`. -/
theorem exists_iso_of_similitude {B : Matrix n n K} (hu : IsUnit B.det) {φ : Matrix.GeneralLinearGroup n K}
    {c : K} (hc : (φ : Matrix n n K)ᵀ * B * φ = c • B) : ∃ u : Kˣ, ∃ g ∈ isoSub B, φ = scal u * g := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, φ, mem_isoSub.2 (Matrix.ext fun i => isEmptyElim i), by rw [map_one, one_mul]⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have hd := congrArg Matrix.det hc
      rw [zero_smul, Matrix.det_zero, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      have h1 := Matrix.isUnits_det_units φ
      exact ((h1.mul hu).mul h1).ne_zero hd
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hc0 (by rw [← hl]; ring)
    refine ⟨Units.mk0 l hl0, scal (Units.mk0 l hl0)⁻¹ * φ, ?_, ?_⟩
    · have e : ((scal (Units.mk0 l hl0)⁻¹ * φ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * B *
          ((scal (Units.mk0 l hl0)⁻¹ * φ : Matrix.GeneralLinearGroup n K) : Matrix n n K) =
          ((((Units.mk0 l hl0)⁻¹ : Kˣ) : K) * (((Units.mk0 l hl0)⁻¹ : Kˣ) : K)) •
            ((φ : Matrix n n K)ᵀ * B * φ) := by
        rw [coe_scal_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mem_isoSub, e, hc, smul_smul, ← hl, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [show l⁻¹ * l⁻¹ * l ^ 2 = 1 by field_simp, one_smul]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- `g ∈ O(B)` ⇒ `g ^ 2 ∈ SO(B)`. -/
theorem sq_mem_of_mem_isoSub {B : Matrix n n K} (hu : IsUnit B.det) {g : Matrix.GeneralLinearGroup n K}
    (hg : g ∈ isoSub B) : g ^ 2 ∈ isoSub B ⊓ detOne := by
  refine Subgroup.mem_inf.2 ⟨(isoSub B).pow_mem hg 2, ?_⟩
  have h := congrArg Matrix.det (mem_isoSub.1 hg)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  rw [mem_detOne, Units.val_pow_eq_pow_val, Matrix.det_pow]
  apply mul_right_cancel₀ hu.ne_zero
  linear_combination h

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

/-- `x` is the Frobenius trace sum `Σ_{u ∈ U(𝔽_{q^m})} Tr(F_u⁻¹ | M_(n+1))` for some valid point data of auxiliary
degree `rr`, over any coefficient tower. -/
def IsPtSumO {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    (m n rr : ℕ) (x : T.Λ (n + 1)) : Prop :=
  ∃ (hQ : 1 < p ^ (e * rr)) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (Fr : Ω →+* Ω)
    (_ : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m)) (ιS : kStar (Rfin Fq K) K hq rr →+* Ω)
    (S : Finset (Rfin Fq K →+* Ω)) (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K),
    (∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq rr)) ∧
      Fr.comp u = u)) ∧
    (∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ y, w (incStar (Rfin Fq K) K hq rr hQ y) = ιS y) ∧
    x = ∑ u ∈ S, LinearMap.trace (T.Λ (n + 1)) _ (F.ρ (n + 1) (Fu u)⁻¹)

end OTrace

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Hyp =====
section

/-!
# S4-RankinFamily, file Hyp: the monodromy hypothesis of K10

`GeomMono G` for a subgroup `G ≤ GL_n(K)` (the geometric monodromy group `Ggeom`, a Zariski closure): `G` acts
irreducibly on `K^n`, and `G` is finite, or contains `SL_n` (`detOne`), or is the full isometry group `isoSub B` of a
nondegenerate form (`Sp`, `O`) or its determinant-one part (`SO`). These are the notions and the output of S4-Larsen
(`Larsen.larsen_alternative`) and exactly the input of S4-FrobScalar (`FrobScalar.frob_scalar`). For the family sheaf
`G` of Route K it is the statement of Katz, pp. 26-28; S4-RankinFamily takes it as a hypothesis.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace RankinFamily

open AlgGrpB
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- **The monodromy hypothesis**: `G ≤ GL_n(K)` is irreducible and is finite, or contains `SL_n`, or is `Sp(B)`,
`O(B)` or `SO(B)` for a nondegenerate form `B`. -/
structure GeomMono (G : Subgroup (Matrix.GeneralLinearGroup n K)) : Prop where
  irr : ∀ W : Submodule K (n → K), (∀ g ∈ G, ∀ v ∈ W, (g : Matrix n n K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
  alt : Finite G ∨ detOne ≤ G ∨ ∃ B : Matrix n n K, B.Nondegenerate ∧ (G = isoSub B ∨ G = isoSub B ⊓ detOne)

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_Rankin_Eig =====
section

/-!
# S4-Rankin, R6a: eigenvalues after a field embedding `ι : E →+* K`

The `L`-function identities of `S4-Lefschetz` live over `E = Frac O_λ`, which is not algebraically closed; absolute
values are taken after an embedding `ι : E →+* ℂ`. We call `μ ∈ K` an `ι`-eigenvalue of a matrix `A` over `E`
(`IsEigM ι A μ`) or of an endomorphism `f` of a finite-dimensional `E`-space (`IsEigL ι f μ`) if it is a root of
`ι(charpoly)`.
* `isEigM_iff` / `isEigM_iff_left`: right / left eigenvectors of `A.map ι`;
* `isEigM_pow`, `isEigM_smul`, **`isEigM_of_semiconj`** (`B P = P A`, `P R = 1`: eigenvalues of the induced map on a
  quotient are eigenvalues of `A`);
* the same for endomorphisms: `isEigL_iff_isEigM`, `isEigL_pow`, `isEigL_smul`, **`isEigL_of_comp`** (`T ∘ π = π ∘ f`
  with `π` surjective).
-/

set_option autoImplicit false

open Matrix

namespace RamanujanPetersson
namespace Rankin

noncomputable section

variable {E K : Type*} [Field E] [Field K] (ι : E →+* K)

section Mat

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `μ` is an `ι`-eigenvalue of `A`: a root of `ι(charpoly A)`. -/
def IsEigM (A : Matrix n n E) (μ : K) : Prop := ((A.charpoly).map ι).IsRoot μ

theorem root_charpoly_iff (B : Matrix n n K) (μ : K) :
    B.charpoly.IsRoot μ ↔ ∃ v : n → K, v ≠ 0 ∧ B *ᵥ v = μ • v := by
  have hc : LinearMap.charpoly (Matrix.toLin' B) = B.charpoly := by
    rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' B) (Pi.basisFun K n), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [← hc, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    have := Module.End.mem_eigenspace_iff.mp hv.1
    rwa [Matrix.toLin'_apply] at this
  · rintro ⟨v, hv0, hv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hv

theorem isEigM_iff (A : Matrix n n E) (μ : K) :
    IsEigM ι A μ ↔ ∃ v : n → K, v ≠ 0 ∧ A.map ι *ᵥ v = μ • v := by
  rw [IsEigM, ← Matrix.charpoly_map, root_charpoly_iff]

theorem mulVec_pow_of_eig {B : Matrix n n K} {v : n → K} {μ : K} (h : B *ᵥ v = μ • v) :
    ∀ d : ℕ, (B ^ d) *ᵥ v = μ ^ d • v
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, mulVec_pow_of_eig h d, Matrix.mulVec_smul, h, smul_smul, pow_succ', mul_comm]

end Mat

section Lin

variable {V Q : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup Q] [Module E Q]
  [FiniteDimensional E Q]

/-- `μ` is an `ι`-eigenvalue of `f`: a root of `ι(charpoly f)`. -/
def IsEigL (f : Module.End E V) (μ : K) : Prop := ((LinearMap.charpoly f).map ι).IsRoot μ

theorem isEigL_iff_isEigM {ιb : Type*} [Fintype ιb] [DecidableEq ιb] (b : Module.Basis ιb E V)
    (f : Module.End E V) (μ : K) : IsEigL ι f μ ↔ IsEigM ι (LinearMap.toMatrix b b f) μ := by
  rw [IsEigL, IsEigM, LinearMap.charpoly_toMatrix]

end Lin

end

end Rankin
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_Mat =====
section

/-!
# S4-Degeneration, WD-Mat: linear algebra for the Weight Drop Lemma (K5)

The Weight Drop Lemma (Weil II 1.8.1, Katz pp.17-18) is proved in the π₁ model over `E = Frac O_λ` with an embedding
`ι : E →+* K` (`K = ℂ`). This file holds the pure linear algebra it needs:
* **`isEigM_of_leftInv`** (`F J = J A`, `L J = 1`): `ι`-eigenvalues of `A` are `ι`-eigenvalues of `F` (restriction to an
  invariant subspace, the sub direction of `Rankin.isEigM_of_semiconj`), and **`isEigL_of_injective`** for
  endomorphisms (`f ∘ J = J ∘ A`, `J` injective);
* the Kronecker (tensor) power `kronPow A k : Matrix (Fin k → m) (Fin k → n) R` and `vecPow v k`, with
  `kronPow_mulVec_vecPow`, `kronPow_mul`, `kronPow_one`, `trace_kronPow` (`tr (A^{⊗k}) = (tr A)^k`), `kronPow_map`,
  `vecPow_smul`, `vecPow_ne_zero`, and **`isEigM_kronPow`** (`μ` eigenvalue of `A` ⟹ `μ^k` eigenvalue of `A^{⊗k}`).
-/

set_option autoImplicit false

open Matrix

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Rankin

section Sub

end Sub

section Kron

variable {R : Type*} [CommRing R] {m n p : Type*}

/-- The `k`-th Kronecker (tensor) power of a matrix, indexed by `Fin k → _`. -/
def kronPow (A : Matrix m n R) (k : ℕ) : Matrix (Fin k → m) (Fin k → n) R := fun i j => ∏ t, A (i t) (j t)

theorem kronPow_apply (A : Matrix m n R) (k : ℕ) (i : Fin k → m) (j : Fin k → n) :
    kronPow A k i j = ∏ t, A (i t) (j t) := rfl

theorem kronPow_mul [Fintype n] (A : Matrix m n R) (B : Matrix n p R) (k : ℕ) :
    kronPow (A * B) k = kronPow A k * kronPow B k := by
  ext i j
  simp only [Matrix.mul_apply, kronPow]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

theorem kronPow_one [DecidableEq n] (k : ℕ) : kronPow (1 : Matrix n n R) k = 1 := by
  ext i j
  simp only [kronPow, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc
      exact h (funext fun t => by_contra fun ht => hc ⟨t, ht⟩)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem trace_kronPow [Fintype n] (A : Matrix n n R) (k : ℕ) : Matrix.trace (kronPow A k) = Matrix.trace A ^ k := by
  simp only [Matrix.trace, Matrix.diag, kronPow]
  rw [← Fin.prod_const k (∑ x, A x x), Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem kronPow_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix m n R) (k : ℕ) :
    (kronPow A k).map f = kronPow (A.map f) k := by
  ext i j
  simp [kronPow, map_prod]

end Kron

section KronEig

end KronEig

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_Ten =====
section

/-!
# S4-Degeneration, WD-Ten: tensor powers of a representation tower (K5, step (ii))

`kp A k` is the Kronecker power `A^{⊗k}` reindexed to `Fin (a^k) × Fin (b^k)` (`finFunctionFinEquiv`):
multiplicative (`kp_mul`, `kp_one`), compatible with ring maps (`kp_map`), and `μ^k` is an eigenvalue of `kp A k`
when `μ` is one of `A` (`isEigM_kp`). `tensRep ρ k` is the `k`-th tensor power of a representation on `R^r`, and
`tensTower F k : RepTower T G (r^k)` the tensor-power tower, with `F0inf (tensTower F k) g = kp (F0inf F g) k`
(**`F0inf_tensTower`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Lefschetz Rankin
open scoped Matrix

section KP

variable {R : Type*} [CommRing R] {a b c : ℕ}

/-- The Kronecker power `A^{⊗k}` indexed by `Fin (a^k) × Fin (b^k)`. -/
def kp (A : Matrix (Fin a) (Fin b) R) (k : ℕ) : Matrix (Fin (a ^ k)) (Fin (b ^ k)) R :=
  (kronPow A k).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm

theorem kp_mul (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin b) (Fin c) R) (k : ℕ) :
    kp (A * B) k = kp A k * kp B k := by
  rw [kp, kp, kp, kronPow_mul, Matrix.submatrix_mul_equiv]

theorem kp_one (k : ℕ) : kp (1 : Matrix (Fin a) (Fin a) R) k = 1 := by
  rw [kp, kronPow_one, Matrix.submatrix_one_equiv]

theorem kp_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin a) (Fin b) R) (k : ℕ) :
    (kp A k).map f = kp (A.map f) k := by
  rw [kp, kp, ← Matrix.submatrix_map, kronPow_map]

theorem kp_eq_reindex (A : Matrix (Fin a) (Fin a) R) (k : ℕ) :
    kp A k = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (kronPow A k) := by
  rw [kp, Matrix.reindex_apply]

/-- `A ↦ A^{⊗k}` as a monoid hom on square matrices. -/
def kpHom (a k : ℕ) : Matrix (Fin a) (Fin a) R →* Matrix (Fin (a ^ k)) (Fin (a ^ k)) R where
  toFun A := kp A k
  map_one' := kp_one k
  map_mul' A B := kp_mul A B k

theorem kpHom_apply (k : ℕ) (A : Matrix (Fin a) (Fin a) R) : kpHom a k A = kp A k := rfl

end KP

section Rep

variable {R : Type} [CommRing R] {G : Type} [Group G] {r : ℕ}

/-- The `k`-th tensor power of a representation on `R^r`, on `R^(r^k)`. -/
def tensRep (ρ : Representation R G (Fin r → R)) (k : ℕ) : Representation R G (Fin (r ^ k) → R) :=
  (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := R) (n := Fin (r ^ k)))).comp
    ((kpHom r k).comp ((MonoidHomClass.toMonoidHom (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin r))).comp ρ))

theorem tensRep_apply (ρ : Representation R G (Fin r → R)) (k : ℕ) (g : G) :
    tensRep ρ k g = Matrix.toLin' (kp (LinearMap.toMatrix' (ρ g)) k) := rfl

theorem toMatrix'_tensRep (ρ : Representation R G (Fin r → R)) (k : ℕ) (g : G) :
    LinearMap.toMatrix' (tensRep ρ k g) = kp (LinearMap.toMatrix' (ρ g)) k := by
  rw [tensRep_apply, LinearMap.toMatrix'_toLin']

theorem ker_le_ker_tensRep (ρ : Representation R G (Fin r → R)) (k : ℕ) : ρ.ker ≤ (tensRep ρ k).ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [tensRep_apply, hg, Module.End.one_eq_id, LinearMap.toMatrix'_id, kp_one, Matrix.toLin'_one,
    Module.End.one_eq_id]

end Rep

section Tower

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : ℕ}

theorem redV_single (n : ℕ) (j : Fin r) :
    redV T r n (Pi.single j 1) = Pi.single j 1 := by
  funext i
  rw [redV_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

theorem toMatrix'_redV (F : RepTower T G r) (n : ℕ) (g : G) :
    (LinearMap.toMatrix' (F.ρ (n + 1) g)).map (T.t n) = LinearMap.toMatrix' (F.ρ n g) := by
  ext i j
  have := congrFun (F.compat n g (Pi.single j 1)) i
  rw [redV_apply, redV_single] at this
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, this]

/-- The tensor-power tower `F^{⊗k}` on `Λ(n)^(r^k)`. -/
def tensTower (F : RepTower T G r) (k : ℕ) : RepTower T G (r ^ k) where
  ρ n := tensRep (F.ρ n) k
  isOpen_ker n := Subgroup.isOpen_mono (ker_le_ker_tensRep (F.ρ n) k) (F.isOpen_ker n)
  compat n g v := by
    rw [tensRep_apply, tensRep_apply, ← toMatrix'_redV F n g, ← kp_map]
    funext i
    rw [redV_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

theorem tensTower_ρ (F : RepTower T G r) (k n : ℕ) : (tensTower F k).ρ n = tensRep (F.ρ n) k := rfl

theorem F0_tensTower (F : RepTower T G r) (k : ℕ) (g : G) (n : ℕ) :
    F0 (tensTower F k) g n = kp (F0 F g n) k := by
  rw [F0, F0, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_eq_toMatrix', tensTower_ρ, toMatrix'_tensRep]

/-- **Frobenius on the tensor-power tower**: `F0inf (F^{⊗k}) g = (F0inf F g)^{⊗k}`. -/
theorem F0inf_tensTower (F : RepTower T G r) (k : ℕ) (g : G) :
    F0inf (tensTower F k) g = kp (F0inf F g) k := by
  refine tower_mat_ext T _ _ fun n => ?_
  rw [kp_map, F0inf, F0inf, π_limMat, π_limMat, F0_tensTower]

end Tower

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Ad =====
section

/-!
# S4-RankinFamily, file Ad: the tower `F ⊗ F^∨` (K10)

`adM A B = A ⊗ Bᵀ` on `Fin (a * a)`; for `B = A⁻¹` this is `A` acting on `V ⊗ V^∨ = End V`. It is multiplicative
(`adM_mul`), compatible with ring maps (`adM_map`), has trace `tr A · tr B` (`trace_adM`), does not see scalars
(`adM_smul`) and has the eigenvalues `α β` (`isEigM_adM`). `adTower F : RepTower T G (r * r)` is the tower
`F ⊗ F^∨`, with **`F0inf_adTower`**: `F0inf (adTower F) g = adM (F0inf F g) (F0inf F g⁻¹)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Lefschetz Rankin WeightDrop
open scoped Matrix

section AdM

variable {R : Type*} [CommRing R] {a : ℕ}

/-- `A ⊗ Bᵀ` indexed by `Fin (a * a)`. -/
def adM (A B : Matrix (Fin a) (Fin a) R) : Matrix (Fin (a * a)) (Fin (a * a)) R :=
  (Matrix.kroneckerMap (· * ·) A Bᵀ).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem adM_mul (A A' B B' : Matrix (Fin a) (Fin a) R) : adM (A * A') (B' * B) = adM A B * adM A' B' := by
  rw [adM, adM, adM, Matrix.transpose_mul, Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]

theorem adM_one : adM (1 : Matrix (Fin a) (Fin a) R) 1 = 1 := by
  rw [adM, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem adM_map {S : Type*} [CommRing S] (f : R →+* S) (A B : Matrix (Fin a) (Fin a) R) :
    (adM A B).map f = adM (A.map f) (B.map f) := by
  ext i j
  simp [adM]

theorem adM_smul (c c' : R) (A B : Matrix (Fin a) (Fin a) R) : adM (c • A) (c' • B) = (c * c') • adM A B := by
  ext i j
  simp only [adM, Matrix.transpose_smul, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem adM_pow (A B : Matrix (Fin a) (Fin a) R) (k : ℕ) : adM A B ^ k = adM (A ^ k) (B ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, adM_one]
  | succ k ih => rw [pow_succ, ih, ← adM_mul, ← pow_succ, ← pow_succ']

theorem trace_adM (A B : Matrix (Fin a) (Fin a) R) : (adM A B).trace = A.trace * B.trace := by
  rw [← Matrix.trace_transpose B, ← Matrix.trace_kronecker]
  simp only [adM, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm fun j => Matrix.kroneckerMap (· * ·) A Bᵀ j j

theorem isEigM_adM {E K : Type*} [Field E] [Field K] (ι : E →+* K) {A B : Matrix (Fin a) (Fin a) E} {α β : K}
    (hA : IsEigM ι A α) (hB : IsEigM ι B β) : IsEigM ι (adM A B) (α * β) := by
  have hB' : IsEigM ι Bᵀ β := by rw [IsEigM, Matrix.charpoly_transpose]; exact hB
  rw [isEigM_iff] at hA hB' ⊢
  obtain ⟨v, hv0, hv⟩ := hA
  obtain ⟨w, hw0, hw⟩ := hB'
  refine ⟨fun i => v (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hw0
    have := congrFun h0 (finProdFinEquiv (x, y))
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at this
    exact mul_ne_zero hx hy this
  · funext i
    have h1 := congrFun hv (finProdFinEquiv.symm i).1
    have h2 := congrFun hw (finProdFinEquiv.symm i).2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [adM, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply, map_mul]
    calc ∑ x, ∑ y, ι (A (finProdFinEquiv.symm i).1 x) * ι (Bᵀ (finProdFinEquiv.symm i).2 y) * (v x * w y)
        = (∑ x, ι (A (finProdFinEquiv.symm i).1 x) * v x) * ∑ y, ι (Bᵀ (finProdFinEquiv.symm i).2 y) * w y := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [h1, h2]; ring

end AdM

section Rep

variable {R : Type} [CommRing R] {G : Type} [Group G] {r : ℕ}

/-- `V ⊗ V^∨` for a representation on `V = R^r`, on `R^(r * r)`. -/
def adRepF (ρ : Representation R G (Fin r → R)) : Representation R G (Fin (r * r) → R) where
  toFun g := Matrix.toLin' (adM (LinearMap.toMatrix' (ρ g)) (LinearMap.toMatrix' (ρ g⁻¹)))
  map_one' := by
    rw [inv_one, map_one, Module.End.one_eq_id, LinearMap.toMatrix'_id, adM_one, Matrix.toLin'_one,
      Module.End.one_eq_id]
  map_mul' g h := by
    rw [mul_inv_rev, map_mul ρ g h, map_mul ρ h⁻¹ g⁻¹, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_comp, adM_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp]

theorem adRepF_apply (ρ : Representation R G (Fin r → R)) (g : G) :
    adRepF ρ g = Matrix.toLin' (adM (LinearMap.toMatrix' (ρ g)) (LinearMap.toMatrix' (ρ g⁻¹))) := rfl

theorem ker_le_ker_adRepF (ρ : Representation R G (Fin r → R)) : ρ.ker ≤ (adRepF ρ).ker := by
  intro g hg
  have hg' := ρ.ker.inv_mem hg
  rw [MonoidHom.mem_ker] at hg hg' ⊢
  rw [adRepF_apply, hg, hg', Module.End.one_eq_id, LinearMap.toMatrix'_id, adM_one, Matrix.toLin'_one,
    Module.End.one_eq_id]

end Rep

section Tower

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : ℕ}

/-- The tower `F ⊗ F^∨` on `Λ(n)^(r * r)`. -/
def adTower (F : RepTower T G r) : RepTower T G (r * r) where
  ρ n := adRepF (F.ρ n)
  isOpen_ker n := Subgroup.isOpen_mono (ker_le_ker_adRepF (F.ρ n)) (F.isOpen_ker n)
  compat n g v := by
    rw [adRepF_apply, adRepF_apply, ← toMatrix'_redV F n g, ← toMatrix'_redV F n g⁻¹, ← adM_map]
    funext i
    rw [redV_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

theorem adTower_ρ (F : RepTower T G r) (n : ℕ) : (adTower F).ρ n = adRepF (F.ρ n) := rfl

theorem F0_adTower (F : RepTower T G r) (g : G) (n : ℕ) : F0 (adTower F) g n = adM (F0 F g n) (F0 F g⁻¹ n) := by
  rw [F0, F0, F0, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_eq_toMatrix', adTower_ρ, adRepF_apply, LinearMap.toMatrix'_toLin']

/-- **Frobenius on `F ⊗ F^∨`**: `F0inf (F ⊗ F^∨) g = F0inf F g ⊗ (F0inf F g⁻¹)ᵀ`. -/
theorem F0inf_adTower (F : RepTower T G r) (g : G) :
    F0inf (adTower F) g = adM (F0inf F g) (F0inf F g⁻¹) := by
  refine tower_mat_ext T _ _ fun n => ?_
  rw [adM_map, F0inf, F0inf, F0inf, π_limMat, π_limMat, π_limMat, F0_adTower]

end Tower

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_H2L =====
section

/-!
# S4-Degeneration, WD-H2L: an annihilating polynomial for `Frob | H²` at one level (K5, step (iii))

If the cone `H²` (`H2K`) is identified Frobenius-equivariantly with the coinvariants `H2c` (Frobenius `c • ρ(ψ)`),
`ψ = ψx * γ0` with `γ0 ∈ Γ`, and a polynomial `P` kills `c • ρ(ψx)`, then `P(frob2)` maps every `K²` element into
the image of `d¹` (**`aeval_frob2_mem_range`**). Polynomials pass through semiconjugacies (`aeval_semiconj`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open CurveCoh PerfectCx Lefschetz Polynomial

section Semi

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem pow_semiconj {f : Module.End R V} {g : Module.End R W} {π : V →ₗ[R] W} (hπ : g ∘ₗ π = π ∘ₗ f) (n : ℕ) :
    (g ^ n) ∘ₗ π = π ∘ₗ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.id_comp,
      LinearMap.comp_id]
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, hπ,
      ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

/-- Polynomials pass through a semiconjugacy `g ∘ π = π ∘ f`. -/
theorem aeval_semiconj {f : Module.End R V} {g : Module.End R W} {π : V →ₗ[R] W} (hπ : g ∘ₗ π = π ∘ₗ f)
    (P : R[X]) : aeval g P ∘ₗ π = π ∘ₗ aeval f P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, LinearMap.smul_comp,
      LinearMap.comp_smul, pow_semiconj hπ n]

end Semi

section Level

end Level

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_H2E =====
section

/-!
# S4-Degeneration, WD-H2E: annihilating polynomials for `Frob | H²` over a field (K5, step (iii))

For matrices over a field `E` with `F2 D1 = D1 F1`: if every row vector `w` with `w D1 = 0` also has
`w Q(F2) = 0`, then `Q(frobH2) = 0` on `H² = coker D1` (**`aeval_frobH2_eq_zero`**), and every `ι`-eigenvalue of
`frobH2` is a root of `Q` (**`isRoot_of_isEigL_frobH2`**). Generic: `isRoot_of_isEigL` (`Q(f) = 0` and an
`ι`-eigenvalue `μ` of `f` give `Q^ι(μ) = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Lefschetz Rankin Polynomial
open scoped Matrix

variable {E K : Type*} [Field E] [Field K] (ι : E →+* K)

section Map

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {n : Type*} [Fintype n] [DecidableEq n]

/-- Polynomial evaluation at a matrix commutes with an entrywise ring map. -/
theorem map_aeval (A : Matrix n n R) (Q : R[X]) : (aeval A Q).map f = aeval (A.map f) (Q.map f) := by
  rw [aeval_def, aeval_def, eval₂_map, ← RingHom.mapMatrix_apply, Polynomial.hom_eval₂]
  congr 1
  ext a i j
  simp [Matrix.algebraMap_matrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

end Map

section Eig

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem aeval_mulVec_of_eig {B : Matrix n n K} {v : n → K} {μ : K} (h : B *ᵥ v = μ • v) (Q : K[X]) :
    aeval B Q *ᵥ v = Q.eval μ • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial d a =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec, mulVec_pow_of_eig h d, smul_smul, eval_monomial]

theorem isRoot_of_isEigM {A : Matrix n n E} {Q : E[X]} (hQ : aeval A Q = 0) {μ : K} (h : IsEigM ι A μ) :
    (Q.map ι).IsRoot μ := by
  obtain ⟨v, hv0, hv⟩ := (isEigM_iff ι A μ).1 h
  have h1 := aeval_mulVec_of_eig hv (Q.map ι)
  rw [← map_aeval, hQ, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right hv0

variable {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- An annihilating polynomial `Q(f) = 0` vanishes at every `ι`-eigenvalue of `f`. -/
theorem isRoot_of_isEigL {f : Module.End E V} {Q : E[X]} (hQ : aeval f Q = 0) {μ : K} (h : IsEigL ι f μ) :
    (Q.map ι).IsRoot μ := by
  let b := Module.finBasis E V
  rw [isEigL_iff_isEigM ι b] at h
  refine isRoot_of_isEigM ι ?_ h
  have key := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) f Q
  rw [hQ, map_zero] at key
  exact key

end Eig

section H2

variable {r1 r2 : ℕ} {D1 : Matrix (Fin r2) (Fin r1) E} {F1 : Matrix (Fin r1) (Fin r1) E}
  {F2 : Matrix (Fin r2) (Fin r2) E} (hF2 : F2 * D1 = D1 * F1)

/-- Range containment over a field from the left kernels. -/
theorem mem_range_of_vecMul {X : Matrix (Fin r2) (Fin r2) E}
    (hX : ∀ w : Fin r2 → E, w ᵥ* D1 = 0 → w ᵥ* X = 0) (x : Fin r2 → E) :
    Matrix.toLin' X x ∈ LinearMap.range (Matrix.toLin' D1) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  set w : Fin r2 → E := fun i => φ (Pi.single i 1) with hw
  have hφw : ∀ z : Fin r2 → E, φ z = w ⬝ᵥ z := fun z => by
    rw [LinearMap.pi_apply_eq_sum_univ φ z, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm, hw]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hwD : w ᵥ* D1 = 0 := by
    funext j
    have := hφ _ (LinearMap.mem_range_self (Matrix.toLin' D1) (Pi.single j 1))
    rw [hφw, Matrix.toLin'_apply, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  rw [hφw, Matrix.toLin'_apply, Matrix.dotProduct_mulVec, hX w hwD, zero_dotProduct]

/-- **Annihilating polynomial for `Frob | H²`**: if `w D1 = 0 → w Q(F2) = 0`, then `Q(frobH2) = 0`. -/
theorem aeval_frobH2_eq_zero {Q : E[X]} (hQ : ∀ w : Fin r2 → E, w ᵥ* D1 = 0 → w ᵥ* aeval F2 Q = 0) :
    aeval (frobH2 hF2) Q = 0 := by
  have hs : frobH2 hF2 ∘ₗ (LinearMap.range (Matrix.toLin' D1)).mkQ =
      (LinearMap.range (Matrix.toLin' D1)).mkQ ∘ₗ Matrix.toLin' F2 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, frobH2, mapH2,
      Submodule.mapQ_apply]
  have h1 := aeval_semiconj hs Q
  have hT : aeval (Matrix.toLin' F2) Q = Matrix.toLin' (aeval F2 Q) :=
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := E) (n := Fin r2)) F2 Q
  rw [hT] at h1
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [← LinearMap.comp_apply, h1, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero]
  exact mem_range_of_vecMul hQ x

/-- Every `ι`-eigenvalue of `frobH2` is a root of `Q` when `w D1 = 0 → w Q(F2) = 0`. -/
theorem isRoot_of_isEigL_frobH2 {Q : E[X]} (hQ : ∀ w : Fin r2 → E, w ᵥ* D1 = 0 → w ᵥ* aeval F2 Q = 0) {μ : K}
    (h : IsEigL ι (frobH2 hF2) μ) : (Q.map ι).IsRoot μ :=
  isRoot_of_isEigL ι (aeval_frobH2_eq_zero hF2 hQ) h

end H2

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) [Γ.Normal] {S : Type}
  (I : S → Subgroup G) (ψ : G) (t : S → S) (h : S → Γ) (hρ : IsOpen (ρ.ker : Set G)) (hI : BdryCompat Γ I ψ t h)

/-- If `P(c • ρ(ψx))` is zero in the coinvariants, `P` kills the coinvariant Frobenius `frobH2c ψx c`. -/
theorem aeval_frobH2c_eq_zero_of_mk (ψx : G) (c : k) (P : k[X])
    (hP : Representation.Coinvariants.mk (ρ.comp Γ.subtype) ∘ₗ aeval (c • ρ ψx) P = 0) :
    aeval (frobH2c ρ Γ ψx c) P = 0 := by
  have hs : frobH2c ρ Γ ψx c ∘ₗ Representation.Coinvariants.mk (ρ.comp Γ.subtype) =
      Representation.Coinvariants.mk (ρ.comp Γ.subtype) ∘ₗ (c • ρ ψx) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, frobH2c_mk, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  have h0 := aeval_semiconj hs P
  rw [hP] at h0
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective (ρ.comp Γ.subtype) z
  rw [← LinearMap.comp_apply, h0, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **One level** (as `WeightDrop.aeval_frob2_mem_range`, hypothesis on coinvariants). -/
theorem aeval_frob2_mem_range_of_mk (e : H2K ρ Γ I hρ ≃ₗ[k] H2c ρ Γ) {c : k}
    (he : ∀ x, e (frobH2K ρ Γ I ψ t h hρ hI x) = frobH2c ρ Γ ψ c (e x)) {ψx : G} (γ0 : Γ) (hψ : ψ = ψx * γ0)
    (P : k[X]) (hP : Representation.Coinvariants.mk (ρ.comp Γ.subtype) ∘ₗ aeval (c • ρ ψx) P = 0)
    (v : (s : S) → Z1 ρ (Γ ⊓ I s)) :
    aeval (frob2 ρ Γ I ψ t h hI) P v ∈ LinearMap.range (cx1 ρ Γ I hρ) := by
  have hc : frobH2c ρ Γ ψ c = frobH2c ρ Γ ψx c := by rw [hψ, frobH2c_mul_geo]
  have hK0 : aeval (frobH2K ρ Γ I ψ t h hρ hI) P = 0 := by
    have hs : frobH2c ρ Γ ψ c ∘ₗ (e : H2K ρ Γ I hρ →ₗ[k] H2c ρ Γ) =
        (e : H2K ρ Γ I hρ →ₗ[k] H2c ρ Γ) ∘ₗ frobH2K ρ Γ I ψ t h hρ hI :=
      LinearMap.ext fun x => (he x).symm
    have h1 := aeval_semiconj hs P
    rw [hc, aeval_frobH2c_eq_zero_of_mk ρ Γ ψx c P hP, LinearMap.zero_comp] at h1
    refine LinearMap.ext fun x => ?_
    have h2 := LinearMap.congr_fun h1 x
    rw [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [LinearMap.zero_apply]
    exact e.injective (by rw [← h2, map_zero])
  have hs2 : frobH2K ρ Γ I ψ t h hρ hI ∘ₗ (LinearMap.range (cx1 ρ Γ I hρ)).mkQ =
      (LinearMap.range (cx1 ρ Γ I hρ)).mkQ ∘ₗ frob2 ρ Γ I ψ t h hI :=
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, frobH2K_mk]
  have h3 := LinearMap.congr_fun (aeval_semiconj hs2 P) v
  rw [hK0, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply] at h3
  exact (Submodule.Quotient.mk_eq_zero _).1 h3.symm

end Level

section Red

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : ℕ} (F : RepTower T G r)

/-- The span of the vectors `F0inf F γ v - v`, `γ ∈ Γ`: the kernel of `O^r → (O^r)_Γ`. -/
def augSpan (Γ : Subgroup G) : Submodule O (Fin r → O) :=
  Submodule.span O {x | ∃ γ ∈ Γ, ∃ v : Fin r → O, x = F0inf F γ *ᵥ v - v}

/-- Coordinatewise reduction `O^r → Λ(n)^r`. -/
def piV (T : CoeffTower O) (r n : ℕ) : (Fin r → O) →ₛₗ[T.π n] (Fin r → T.Λ n) where
  toFun v i := T.π n (v i)
  map_add' v w := funext fun i => map_add (T.π n) (v i) (w i)
  map_smul' a v := funext fun i => map_mul (T.π n) a (v i)

theorem piV_mulVec (n : ℕ) (g : G) (v : Fin r → O) :
    piV T r (n + 1) (F0inf F g *ᵥ v) = F.ρ (n + 1) g (piV T r (n + 1) v) := by
  have h1 : F.ρ (n + 1) g = Matrix.toLin' ((F0inf F g).map (T.π (n + 1))) := by
    rw [F0inf, π_limMat, F0, LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_toMatrix']
  rw [h1, Matrix.toLin'_apply]
  funext i
  exact RingHom.map_mulVec (T.π (n + 1)) _ _ i

/-- Vectors of `augSpan` die in the coinvariants of every level. -/
theorem mk_piV_eq_zero (Γ : Subgroup G) (n : ℕ) {x : Fin r → O} (hx : x ∈ augSpan F Γ) :
    Representation.Coinvariants.mk ((F.ρ (n + 1)).comp Γ.subtype) (piV T r (n + 1) x) = 0 := by
  have hle : augSpan F Γ ≤ LinearMap.ker
      ((Representation.Coinvariants.mk ((F.ρ (n + 1)).comp Γ.subtype)).comp (piV T r (n + 1))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, hγ, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, piV_mulVec, sub_eq_zero]
    exact Representation.Coinvariants.mk_self_apply ((F.ρ (n + 1)).comp Γ.subtype) ⟨γ, hγ⟩ _
  exact LinearMap.mem_ker.1 (hle hx)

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

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

theorem conj_mem_zclosure {H : Subgroup (Matrix.GeneralLinearGroup n K)} {φ : Matrix.GeneralLinearGroup n K}
    (h : ∀ g ∈ H, φ * g * φ⁻¹ ∈ H) {g : Matrix.GeneralLinearGroup n K} (hg : g ∈ zclosure H) :
    φ * g * φ⁻¹ ∈ zclosure H := by
  have hc : IsClosed ((fun x : Matrix.GeneralLinearGroup n K => φ * x * φ⁻¹) ⁻¹' (zclosure H : Set _)) :=
    (isClosed_zclosure H).preimage (SemiTopGroup.cont_conj φ)
  have hg' : g ∈ closure (H : Set (Matrix.GeneralLinearGroup n K)) := by
    rw [← coe_zclosure]; exact hg
  exact closure_minimal (fun x hx => show φ * x * φ⁻¹ ∈ zclosure H from le_zclosure H (h x hx)) hc hg'

/-- An element normalising `H` normalises its Zariski closure. -/
theorem mem_normalizer_zclosure {H : Subgroup (Matrix.GeneralLinearGroup n K)} {φ : Matrix.GeneralLinearGroup n K}
    (h : ∀ g ∈ H, φ * g * φ⁻¹ ∈ H) (h' : ∀ g ∈ H, φ⁻¹ * g * φ ∈ H) :
    φ ∈ Subgroup.normalizer (zclosure H : Set (Matrix.GeneralLinearGroup n K)) := by
  rw [Subgroup.mem_normalizer_iff]
  refine fun g => ⟨fun hg => conj_mem_zclosure h hg, fun hg => ?_⟩
  have h2 := conj_mem_zclosure (φ := φ⁻¹) (by simpa using h') hg
  simpa [mul_assoc] using h2

/-- Row vectors fixed by a regular `ρ` on `H` are fixed on its Zariski closure. -/
theorem row_fixed_on_closure {m : Type*} [Fintype m] {ρ : Matrix.GeneralLinearGroup n K → Matrix m m K}
    (hρ : IsRegMat ρ) {H : Subgroup (Matrix.GeneralLinearGroup n K)} (w : m → K) (h : ∀ g ∈ H, w ᵥ* ρ g = w) :
    ∀ g ∈ zclosure H, w ᵥ* ρ g = w := by
  intro g hg
  have hg' : g ∈ closure (H : Set (Matrix.GeneralLinearGroup n K)) := by
    rw [← coe_zclosure]; exact hg
  have := fixed_on_closure hρ.transpose w (H := (H : Set _))
    (fun x hx => by rw [Matrix.mulVec_transpose]; exact h x hx) g hg'
  rwa [Matrix.mulVec_transpose] at this

end Norm

section AdK

variable {K : Type*} [Field K] {d : ℕ}

/-- `GL(V)` acting on `(V ⊗ V^∨)^{⊗a}`, as matrices. -/
def adK (a : ℕ) (g : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin ((d * d) ^ a)) (Fin ((d * d) ^ a)) K :=
  kp (adM (g : Matrix (Fin d) (Fin d) K) ((g⁻¹ : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K)) a

theorem adK_scal_mul (a : ℕ) (u : Kˣ) (g : Matrix.GeneralLinearGroup (Fin d) K) : adK a (scal u * g) = adK a g := by
  have h1 : ((scal u * g : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) = (u : K) • g.1 :=
    coe_scal_mul u g
  have h2 : (((scal u * g)⁻¹ : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      ((u⁻¹ : Kˣ) : K) • (g⁻¹).1 := by
    rw [mul_inv_rev, ← map_inv scal u, ← (scal_commute u⁻¹ g⁻¹).eq]
    exact coe_scal_mul u⁻¹ g⁻¹
  rw [adK, adK, h1, h2, adM_smul, Units.mul_inv, one_smul]

theorem isRegMat_adK (a : ℕ) : IsRegMat (fun g : Matrix.GeneralLinearGroup (Fin d) K => adK a g) := by
  intro i j
  have e : (fun g : Matrix.GeneralLinearGroup (Fin d) K => adK a g i j) =
      fun g : Matrix.GeneralLinearGroup (Fin d) K => ∏ t : Fin a,
      ((g : Matrix (Fin d) (Fin d) K) (finProdFinEquiv.symm (finFunctionFinEquiv.symm i t)).1
          (finProdFinEquiv.symm (finFunctionFinEquiv.symm j t)).1 *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K)
          (finProdFinEquiv.symm (finFunctionFinEquiv.symm j t)).2
          (finProdFinEquiv.symm (finFunctionFinEquiv.symm i t)).2) := rfl
  rw [e]
  exact IsRegFun.prod _ fun t _ => (IsRegFun.entry _ _).mul (IsRegFun.invEntry _ _)

end AdK

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_Rankin_PosCoef =====
section

/-!
# S4-Rankin, R1: the Positive Coefficient Lemma (Katz, "L-functions and monodromy: four lectures on Weil II", p.24)

Power series `exp(Σ_m N_m X^m / m)` are handled in the logarithmic-derivative form used by `S4-Lefschetz`: the unique
series `Y` with `Y(0) = 1` and `Y' = Y · A`, `A = Σ_k N_(k+1) X^k`. Coefficients `N_m ≥ 0` for `m ≥ 1` is the same as
`A ≥ 0` coefficientwise.

Over a strictly ordered field `R` in which `1/(n+1) ≥ 0` (`HasInvNat R`: `hasInvNat_real`, and `hasInvNat_complex` for
`ℂ` with `open scoped ComplexOrder`, where `0 ≤ z` means that `z` is real and nonnegative):
* `coeff_succ_of_deriv`: `Y' = Y A` gives `Y_(n+1) (n+1) = Σ_(i+j=n) Y_i A_j`;
* `posCoef_nonneg` (Katz part 1): `A ≥ 0` coefficientwise implies `Y ≥ 0` coefficientwise;
* `posCoef_le` (Katz part 2): `Z' = Z B` with `0 ≤ B ≤ A` coefficientwise implies `0 ≤ Z ≤ Y` coefficientwise;
* `posCoef_sub_nonneg`: the same as `Y - Z ≥ 0`.
Over a field of characteristic `0`: `logDeriv_unique` (uniqueness of `Y`); `logDeriv_mul` (log-derivatives add).
-/

set_option autoImplicit false

open PowerSeries Finset.HasAntidiagonal

namespace RamanujanPetersson
namespace Rankin

noncomputable section

section General

variable {R : Type*} [CommRing R]

/-- The coefficient recursion of `Y' = Y · A`. -/
theorem coeff_succ_of_deriv {Y A : PowerSeries R} (h : derivative R Y = Y * A) (n : ℕ) :
    coeff (n + 1) Y * (n + 1) = ∑ p ∈ antidiagonal n, coeff p.1 Y * coeff p.2 A := by
  rw [← coeff_derivative, h, coeff_mul]

end General

section Ordered

variable {R : Type*} [Field R] [PartialOrder R] [IsStrictOrderedRing R]

theorem natCast_add_one_pos' (n : ℕ) : (0 : R) < (n : R) + 1 := by
  have h1 : (0 : R) ≤ (n : R) := Nat.cast_nonneg n
  have h2 : (0 : R) < 1 := zero_lt_one
  exact add_pos_of_nonneg_of_pos h1 h2

/-- `HasInvNat R`: the inverses `1/(n+1)` are `≥ 0` (true in `ℝ` and in `ℂ` with `ComplexOrder`). -/
def HasInvNat (R : Type*) [Field R] [PartialOrder R] : Prop := ∀ n : ℕ, 0 ≤ ((n : R) + 1)⁻¹

theorem eq_mul_inv_natCast (a : R) (n : ℕ) : a = a * ((n : R) + 1) * ((n : R) + 1)⁻¹ := by
  rw [mul_assoc, mul_inv_cancel₀ (natCast_add_one_pos' (R := R) n).ne', mul_one]

theorem le_of_mul_natCast_le (hinv : HasInvNat R) {a b : R} {n : ℕ} (h : a * ((n : R) + 1) ≤ b * ((n : R) + 1)) :
    a ≤ b := by
  rw [eq_mul_inv_natCast a n, eq_mul_inv_natCast b n]
  exact mul_le_mul_of_nonneg_right h (hinv n)

/-- **Positive Coefficient Lemma, part 1** (Katz p.24): if `Y(0) = 1`, `Y' = Y A` and every coefficient of `A` is
`≥ 0`, then every coefficient of `Y` is `≥ 0`. (In exponential form: `exp(F)` has coefficients `≥ 0` when `F` has.) -/
theorem posCoef_nonneg (hinv : HasInvNat R) {Y A : PowerSeries R} (h0 : constantCoeff Y = 1) (h : derivative R Y = Y * A)
    (hA : ∀ j, 0 ≤ coeff j A) : ∀ n, 0 ≤ coeff n Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, h0]; exact zero_le_one
    | succ n =>
      have key := coeff_succ_of_deriv h n
      have hs : 0 ≤ ∑ p ∈ antidiagonal n, coeff p.1 Y * coeff p.2 A := by
        refine Finset.sum_nonneg fun p hp => mul_nonneg (ih p.1 ?_) (hA _)
        have := mem_antidiagonal.mp hp
        omega
      rw [← key, ← zero_mul ((n : R) + 1)] at hs
      exact le_of_mul_natCast_le hinv hs

/-- **Positive Coefficient Lemma, part 2** (Katz p.24): if moreover `Z(0) = 1`, `Z' = Z B` and `0 ≤ B ≤ A`
coefficientwise, then `Z ≤ Y` coefficientwise. (In exponential form: `exp(F) - exp(G) ≥ 0` when `G ≥ 0` and
`F - G ≥ 0`.) -/
theorem posCoef_le (hinv : HasInvNat R) {Y Z A B : PowerSeries R} (hY0 : constantCoeff Y = 1) (hZ0 : constantCoeff Z = 1)
    (hY : derivative R Y = Y * A) (hZ : derivative R Z = Z * B) (hB : ∀ j, 0 ≤ coeff j B)
    (hBA : ∀ j, coeff j B ≤ coeff j A) : ∀ n, coeff n Z ≤ coeff n Y := by
  have hZn := posCoef_nonneg hinv hZ0 hZ hB
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hY0, hZ0]
    | succ n =>
      have kY := coeff_succ_of_deriv hY n
      have kZ := coeff_succ_of_deriv hZ n
      have hs : ∑ p ∈ antidiagonal n, coeff p.1 Z * coeff p.2 B ≤
          ∑ p ∈ antidiagonal n, coeff p.1 Y * coeff p.2 A := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := mem_antidiagonal.mp hp
        have h1 := ih p.1 (by omega)
        exact mul_le_mul h1 (hBA _) (hB _) (le_trans (hZn _) h1)
      rw [← kY, ← kZ] at hs
      exact le_of_mul_natCast_le hinv hs

end Ordered

open scoped ComplexOrder in
theorem hasInvNat_complex : HasInvNat ℂ := fun n => by
  have h : ((n : ℂ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ : ℝ) := by push_cast; rfl
  rw [h]
  exact Complex.zero_le_real.mpr (by positivity)

section Field

variable {E : Type*} [Field E]

/-- Logarithmic derivatives add: if `Y1' = Y1 A1` and `Y2' = Y2 A2` then `(Y1 Y2)' = (Y1 Y2)(A1 + A2)`. -/
theorem logDeriv_mul {Y1 Y2 A1 A2 : PowerSeries E} (hY1 : derivative E Y1 = Y1 * A1)
    (hY2 : derivative E Y2 = Y2 * A2) : derivative E (Y1 * Y2) = (Y1 * Y2) * (A1 + A2) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hY1, hY2]
  ring

end Field

end

end Rankin
end RamanujanPetersson


end

-- ===== S4.Def_RP_Rankin_Growth =====
section

/-!
# S4-Rankin, R2: coefficient growth of power series over `ℂ`

`GrowthLE a B` says `‖a n‖ ≤ C (n+1)^J B^n` for some `C`, `J`: the series `Σ a_n X^n` converges on `|X| < 1/B`.
* closure: `growthLE_of_norm_le` (domination), `growthLE_add`, `growthLE_mul` (Cauchy products), `growthLE_poly`
  (polynomials, `B > 0`), `growthLE_geom` (`Σ γ^n X^n` for `‖γ‖ ≤ B`), `growthLE_prod_geom`;
* `geom γ = Σ γ^n X^n`, `geom_mul : geom γ · (1 - γ X) = 1`;
* **`growthLE_of_mul_prod`**: if `L · Π_(γ ∈ S) (1 - γ X) = P` with `‖γ‖ ≤ B` on `S` and `P` of growth `≤ B` (e.g. a
  polynomial), then `L` has growth `≤ B` (a rational function whose poles lie on `|X| ≥ 1/B` converges on `|X| < 1/B`);
* converse for one eigenvalue: `norm_le_of_pow_le`: `‖α‖^k ≤ C (dk+1)^J B^(dk)` for all `k` forces `‖α‖ ≤ B^d`;
* `norm_le_norm_of_nonneg_of_le` (`ComplexOrder`): `0 ≤ z ≤ w` gives `‖z‖ ≤ ‖w‖`.
-/

set_option autoImplicit false

open PowerSeries Finset.HasAntidiagonal Filter Topology

namespace RamanujanPetersson
namespace Rankin

noncomputable section

/-- `GrowthLE a B`: `‖a n‖ ≤ C (n+1)^J B^n` for all `n`, for some `C` and `J`. -/
def GrowthLE (a : ℕ → ℂ) (B : ℝ) : Prop :=
  ∃ (C : ℝ) (J : ℕ), ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ J * B ^ n

theorem growth_const_nonneg {a : ℕ → ℂ} {B C : ℝ} {J : ℕ}
    (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ J * B ^ n) : 0 ≤ C := by
  have := h 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero] at this
  exact (norm_nonneg _).trans this

theorem growthLE_of_norm_le {a b : ℕ → ℂ} {B : ℝ} (h : ∀ n, ‖a n‖ ≤ ‖b n‖) (hb : GrowthLE b B) :
    GrowthLE a B := by
  obtain ⟨C, J, hC⟩ := hb
  exact ⟨C, J, fun n => (h n).trans (hC n)⟩

theorem growthLE_mul {f g : PowerSeries ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : GrowthLE (fun n => coeff n f) B)
    (hg : GrowthLE (fun n => coeff n g) B) : GrowthLE (fun n => coeff n (f * g)) B := by
  obtain ⟨C1, J1, h1⟩ := hf
  obtain ⟨C2, J2, h2⟩ := hg
  have hC1 := growth_const_nonneg h1
  have hC2 := growth_const_nonneg h2
  refine ⟨C1 * C2, J1 + J2 + 1, fun n => ?_⟩
  simp only
  rw [coeff_mul]
  have hterm : ∀ p ∈ antidiagonal n, ‖coeff p.1 f * coeff p.2 g‖ ≤
      C1 * C2 * ((n : ℝ) + 1) ^ (J1 + J2) * B ^ n := by
    intro p hp
    have hp' := mem_antidiagonal.mp hp
    rw [norm_mul]
    have hi : ((p.1 : ℝ) + 1) ^ J1 ≤ ((n : ℝ) + 1) ^ J1 := by
      apply pow_le_pow_left₀ (by positivity)
      have : (p.1 : ℝ) ≤ n := by exact_mod_cast (by omega : p.1 ≤ n)
      linarith
    have hj : ((p.2 : ℝ) + 1) ^ J2 ≤ ((n : ℝ) + 1) ^ J2 := by
      apply pow_le_pow_left₀ (by positivity)
      have : (p.2 : ℝ) ≤ n := by exact_mod_cast (by omega : p.2 ≤ n)
      linarith
    have hBn : B ^ n = B ^ p.1 * B ^ p.2 := by rw [← pow_add, hp']
    have hB1 : 0 ≤ B ^ p.1 := pow_nonneg hB _
    have hB2 : 0 ≤ B ^ p.2 := pow_nonneg hB _
    have hA1 : 0 ≤ C1 * ((p.1 : ℝ) + 1) ^ J1 * B ^ p.1 := mul_nonneg (mul_nonneg hC1 (by positivity)) hB1
    calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖
        ≤ (C1 * ((p.1 : ℝ) + 1) ^ J1 * B ^ p.1) * (C2 * ((p.2 : ℝ) + 1) ^ J2 * B ^ p.2) :=
          mul_le_mul (h1 _) (h2 _) (norm_nonneg _) hA1
      _ ≤ (C1 * ((n : ℝ) + 1) ^ J1 * B ^ p.1) * (C2 * ((n : ℝ) + 1) ^ J2 * B ^ p.2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hC1) hB1
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hC2) hB2
          · exact mul_nonneg (mul_nonneg hC2 (by positivity)) hB2
          · exact mul_nonneg (mul_nonneg hC1 (by positivity)) hB1
      _ = C1 * C2 * ((n : ℝ) + 1) ^ (J1 + J2) * B ^ n := by rw [hBn]; ring
  calc ‖∑ p ∈ antidiagonal n, coeff p.1 f * coeff p.2 g‖
      ≤ ∑ p ∈ antidiagonal n, ‖coeff p.1 f * coeff p.2 g‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ antidiagonal n, C1 * C2 * ((n : ℝ) + 1) ^ (J1 + J2) * B ^ n := Finset.sum_le_sum hterm
    _ = C1 * C2 * ((n : ℝ) + 1) ^ (J1 + J2 + 1) * B ^ n := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring

theorem growthLE_poly (P : Polynomial ℂ) {B : ℝ} (hB : 0 < B) :
    GrowthLE (fun n => coeff n (P : PowerSeries ℂ)) B := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ / B ^ i, 0, fun n => ?_⟩
  simp only
  rw [Polynomial.coeff_coe, pow_zero, mul_one]
  have hBn : 0 < B ^ n := pow_pos hB n
  by_cases hn : n ≤ P.natDegree
  · have hterm : ‖P.coeff n‖ / B ^ n ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ / B ^ i :=
      Finset.single_le_sum (f := fun i => ‖P.coeff i‖ / B ^ i) (fun i _ => by positivity)
        (Finset.mem_range.mpr (by omega))
    calc ‖P.coeff n‖ = ‖P.coeff n‖ / B ^ n * B ^ n := (div_mul_cancel₀ _ hBn.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hterm hBn.le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => by positivity) hBn.le

theorem growthLE_one {B : ℝ} (hB : 0 < B) : GrowthLE (fun n => coeff n (1 : PowerSeries ℂ)) B := by
  have := growthLE_poly 1 hB
  simpa only [Polynomial.coe_one] using this

/-- The geometric series `Σ_n γ^n X^n`. -/
def geom (γ : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => γ ^ n

theorem geom_mul (γ : ℂ) : geom γ * (1 - PowerSeries.C γ * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_one]
  cases n with
  | zero =>
    rw [← mul_assoc, coeff_zero_mul_X, geom, coeff_mk, pow_zero, sub_zero, if_pos rfl]
  | succ n =>
    rw [← mul_assoc, mul_comm (geom γ), mul_assoc, coeff_C_mul, coeff_succ_mul_X, geom, coeff_mk, coeff_mk,
      if_neg (Nat.succ_ne_zero n), pow_succ]
    ring

theorem growthLE_geom {γ : ℂ} {B : ℝ} (hγ : ‖γ‖ ≤ B) : GrowthLE (fun n => coeff n (geom γ)) B := by
  refine ⟨1, 0, fun n => ?_⟩
  simp only [geom, coeff_mk, norm_pow, pow_zero, mul_one, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hγ n

theorem growthLE_prod_geom (S : Multiset ℂ) {B : ℝ} (hB : 0 < B) (hS : ∀ γ ∈ S, ‖γ‖ ≤ B) :
    GrowthLE (fun n => coeff n (S.map geom).prod) B := by
  induction S using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using growthLE_one hB
  | cons γ S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact growthLE_mul hB.le (growthLE_geom (hS γ (Multiset.mem_cons_self γ S)))
      (ih fun g hg => hS g (Multiset.mem_cons_of_mem hg))

theorem prod_geom_mul (S : Multiset ℂ) :
    (S.map geom).prod * (S.map fun γ => 1 - PowerSeries.C γ * PowerSeries.X).prod = 1 := by
  rw [← Multiset.prod_map_mul]
  simp only [geom_mul, Multiset.map_const', Multiset.prod_replicate, one_pow]

/-- **Growth of a rational function**: if `L · Π_(γ ∈ S) (1 - γ X) = P` with `‖γ‖ ≤ B` for `γ ∈ S` and `P` of growth
`≤ B` (e.g. a polynomial, `growthLE_poly`), then `L` has growth `≤ B`. -/
theorem growthLE_of_mul_prod {L P : PowerSeries ℂ} (S : Multiset ℂ) {B : ℝ} (hB : 0 < B)
    (hS : ∀ γ ∈ S, ‖γ‖ ≤ B) (hP : GrowthLE (fun n => coeff n P) B)
    (h : L * (S.map fun γ => 1 - PowerSeries.C γ * PowerSeries.X).prod = P) :
    GrowthLE (fun n => coeff n L) B := by
  have hL : L = P * (S.map geom).prod := by
    rw [← h, mul_assoc, mul_comm _ (S.map geom).prod, prod_geom_mul, mul_one]
  rw [hL]
  exact growthLE_mul hB.le hP (growthLE_prod_geom S hB hS)

/-- **One eigenvalue from growth**: if `‖α‖^k ≤ C (dk+1)^J B^(dk)` for all `k` (`d ≥ 1`, `B > 0`), then
`‖α‖ ≤ B^d`. -/
theorem norm_le_of_pow_le {α : ℂ} {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B) {C : ℝ} {J : ℕ}
    (h : ∀ k : ℕ, ‖α‖ ^ k ≤ C * (((d * k : ℕ) : ℝ) + 1) ^ J * B ^ (d * k)) : ‖α‖ ≤ B ^ d := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have hBd : 0 < B ^ d := pow_pos hB d
  set ρ := ‖α‖ / B ^ d with hρ
  have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ hBd, one_mul]; exact hlt
  have hρ0 : 0 < ρ := by linarith
  have hC : 1 ≤ C := by
    have := h 0
    simpa using this
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ J / ρ ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt J hρ1).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun k : ℕ => C * (d : ℝ) ^ J * ρ * ((((k + 1 : ℕ) : ℝ)) ^ J / ρ ^ (k + 1))) atTop (𝓝 0) := by
    simpa using h0.const_mul (C * (d : ℝ) ^ J * ρ)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hαk : ‖α‖ ^ k = ρ ^ k * B ^ (d * k) := by
    rw [hρ, div_pow, pow_mul, div_mul_cancel₀ _ (pow_ne_zero _ hBd.ne')]
  have hk' := h k
  rw [hαk] at hk'
  have h1 : ρ ^ k ≤ C * (((d * k : ℕ) : ℝ) + 1) ^ J := le_of_mul_le_mul_right hk' (pow_pos hB _)
  have h2 : (((d * k : ℕ) : ℝ) + 1) ^ J ≤ ((d : ℝ) * ((k : ℝ) + 1)) ^ J := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith
  have h3 : ρ ^ k ≤ C * (d : ℝ) ^ J * ((k : ℝ) + 1) ^ J := by
    calc ρ ^ k ≤ C * (((d * k : ℕ) : ℝ) + 1) ^ J := h1
      _ ≤ C * ((d : ℝ) * ((k : ℝ) + 1)) ^ J := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = C * (d : ℝ) ^ J * ((k : ℝ) + 1) ^ J := by rw [mul_pow]; ring
  have hρk : 0 < ρ ^ k := pow_pos hρ0 k
  have heq : C * (d : ℝ) ^ J * ρ * ((((k + 1 : ℕ) : ℝ)) ^ J / ρ ^ (k + 1)) =
      C * (d : ℝ) ^ J * ((k : ℝ) + 1) ^ J / ρ ^ k := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [heq, div_lt_one hρk] at hk
  linarith

open scoped ComplexOrder in
/-- `0 ≤ z ≤ w` in `ℂ` (`ComplexOrder`: both real) gives `‖z‖ ≤ ‖w‖`. -/
theorem norm_le_norm_of_nonneg_of_le {z w : ℂ} (hz : 0 ≤ z) (hzw : z ≤ w) : ‖z‖ ≤ ‖w‖ := by
  have hw : 0 ≤ w := hz.trans hzw
  rw [← Complex.re_eq_norm.mpr hz, ← Complex.re_eq_norm.mpr hw]
  exact (Complex.le_def.mp hzw).1

end

end Rankin
end RamanujanPetersson


end

-- ===== S4.Def_RP_Rankin_Euler =====
section

/-!
# S4-Rankin, R3: one Euler factor and its domination by the `L`-function

For a closed point `x` of degree `d` whose Frobenius has eigenvalues `A` (a multiset over `ℂ`):
* `geomD α d = Σ_k α^k X^(dk) = 1/(1 - α X^d)` (`geomD_mul`), and its logarithmic derivative (`deriv_geomD`);
* `eulerF A d = Π_(α ∈ A) geomD α d = 1/det(1 - X^d Frob_x)`, with `eulerF(0) = 1` and
  `eulerF' = eulerF · Σ_k c_(k+1) X^k`, `c_m = eulerLog A d m = d · Σ_(α ∈ A) α^(m/d)` if `d ∣ m`, else `0`
  (`deriv_eulerF`): `c_m` is the contribution of `x` to the point sum `N_m = Σ_(deg y ∣ m) deg y · Tr(Frob_y^(m/deg y))`;
* **`euler_dom`** (domination of one Euler factor, Katz pp.24-25): if `L(0) = 1`, `L' = L · Σ_k N_(k+1) X^k`, the
  contribution of `x` is real with `0 ≤ c_m ≤ N_m` for `m ≥ 1` (`ComplexOrder`), and `L` has growth `≤ B`
  (e.g. by `growthLE_of_mul_prod`: `L · det(1 - F X | H²_c) = det(1 - F X | H¹_c)` with the `H²_c` eigenvalues of
  absolute value `≤ B`), then every `α ∈ A` has `‖α‖ ≤ B^d`.
-/

set_option autoImplicit false

open PowerSeries

namespace RamanujanPetersson
namespace Rankin

noncomputable section

/-- `Σ_k α^k X^(dk)`. -/
def geomD (α : ℂ) (d : ℕ) : PowerSeries ℂ := PowerSeries.mk fun n => if d ∣ n then α ^ (n / d) else 0

theorem coeff_geomD_mul (α : ℂ) {d : ℕ} (hd : 0 < d) (k : ℕ) : coeff (d * k) (geomD α d) = α ^ k := by
  rw [geomD, coeff_mk, if_pos (dvd_mul_right d k), Nat.mul_div_cancel_left k hd]

theorem constantCoeff_geomD (α : ℂ) (d : ℕ) : constantCoeff (geomD α d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, geomD, coeff_mk, if_pos (dvd_zero d), Nat.zero_div, pow_zero]

theorem geomD_mul (α : ℂ) {d : ℕ} (hd : 0 < d) :
    geomD α d * (1 - PowerSeries.C α * PowerSeries.X ^ d) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_one, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', geomD, coeff_mk,
    coeff_mk]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos (dvd_zero d), if_neg (by omega), if_pos rfl, Nat.zero_div, pow_zero, mul_zero, sub_zero]
  · rw [if_neg hn]
    by_cases hdn : d ≤ n
    · rw [if_pos hdn]
      obtain ⟨m, hm⟩ : ∃ m, n = m + d := ⟨n - d, by omega⟩
      subst hm
      rw [Nat.add_sub_cancel]
      by_cases hdm : d ∣ m
      · rw [if_pos ((Nat.dvd_add_self_right).mpr hdm), if_pos hdm, Nat.add_div_right m hd, pow_succ]
        ring
      · rw [if_neg (fun h => hdm ((Nat.dvd_add_self_right).mp h)), if_neg hdm, mul_zero, sub_zero]
    · rw [if_neg hdn, mul_zero, sub_zero, if_neg]
      intro h
      exact hdn (Nat.le_of_dvd (by omega) h)

theorem coeff_X_pow_pred_mul_geomD (α : ℂ) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    coeff j (PowerSeries.X ^ (d - 1) * geomD α d) = if d ∣ j + 1 then α ^ ((j + 1) / d - 1) else 0 := by
  rw [coeff_X_pow_mul', geomD, coeff_mk]
  by_cases h1 : d - 1 ≤ j
  · rw [if_pos h1]
    obtain ⟨m, hm⟩ : ∃ m, j = m + (d - 1) := ⟨j - (d - 1), by omega⟩
    subst hm
    have hj : m + (d - 1) + 1 = m + d := by omega
    rw [Nat.add_sub_cancel, hj]
    by_cases hdm : d ∣ m
    · rw [if_pos hdm, if_pos ((Nat.dvd_add_self_right).mpr hdm), Nat.add_div_right m hd, Nat.add_sub_cancel]
    · rw [if_neg hdm, if_neg (fun h => hdm ((Nat.dvd_add_self_right).mp h))]
  · rw [if_neg h1, if_neg]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

/-- The contribution `c_m` of a point of degree `d` with Frobenius eigenvalues `A` to `N_m`. -/
def eulerLog (A : Multiset ℂ) (d m : ℕ) : ℂ := if d ∣ m then (d : ℂ) * (A.map fun α => α ^ (m / d)).sum else 0

theorem eulerLog_zero (d m : ℕ) : eulerLog 0 d m = 0 := by
  rw [eulerLog]; split_ifs <;> simp

theorem eulerLog_cons (α : ℂ) (A : Multiset ℂ) (d m : ℕ) :
    eulerLog (α ::ₘ A) d m = eulerLog {α} d m + eulerLog A d m := by
  simp only [eulerLog]
  split_ifs
  · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
    ring
  · simp

theorem deriv_geomD (α : ℂ) {d : ℕ} (hd : 0 < d) :
    derivative ℂ (geomD α d) = geomD α d * PowerSeries.mk fun k => eulerLog {α} d (k + 1) := by
  set Y := geomD α d
  set P : PowerSeries ℂ := 1 - PowerSeries.C α * PowerSeries.X ^ d
  have hYP : Y * P = 1 := geomD_mul α hd
  have hDP : derivative ℂ P = -(PowerSeries.C α * ((d : PowerSeries ℂ) * PowerSeries.X ^ (d - 1))) := by
    simp only [P, map_sub, Derivation.leibniz, derivative_C, derivative_pow, derivative_X, smul_eq_mul,
      PowerSeries.derivative_one, mul_one, mul_zero, add_zero, zero_sub]
  have h0 : derivative ℂ (Y * P) = 0 := by rw [hYP, PowerSeries.derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDP] at h0
  have hY : derivative ℂ Y = Y * (PowerSeries.C (α * d) * (PowerSeries.X ^ (d - 1) * Y)) := by
    have e : derivative ℂ Y = (Y * P) * derivative ℂ Y := by rw [hYP, one_mul]
    rw [e]
    have hdc : (d : PowerSeries ℂ) = PowerSeries.C (d : ℂ) := by simp
    rw [hdc] at h0
    rw [map_mul]
    linear_combination Y * h0
  rw [hY]
  congr 1
  ext j
  rw [coeff_C_mul, coeff_X_pow_pred_mul_geomD α hd, coeff_mk, eulerLog]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  split_ifs with h
  · have hpos : 0 < (j + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) h) hd
    obtain ⟨t, ht⟩ : ∃ t, (j + 1) / d = t + 1 := ⟨(j + 1) / d - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel, pow_succ]
    ring
  · rw [mul_zero]

/-- The Euler factor `1/det(1 - X^d Frob_x) = Π_(α ∈ A) geomD α d`. -/
def eulerF (A : Multiset ℂ) (d : ℕ) : PowerSeries ℂ := (A.map fun α => geomD α d).prod

theorem constantCoeff_eulerF (A : Multiset ℂ) (d : ℕ) : constantCoeff (eulerF A d) = 1 := by
  rw [eulerF, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, constantCoeff_geomD, Multiset.map_const', Multiset.prod_replicate, one_pow]

theorem deriv_eulerF (A : Multiset ℂ) {d : ℕ} (hd : 0 < d) :
    derivative ℂ (eulerF A d) = eulerF A d * PowerSeries.mk fun k => eulerLog A d (k + 1) := by
  induction A using Multiset.induction_on with
  | empty =>
    simp only [eulerF, Multiset.map_zero, Multiset.prod_zero, PowerSeries.derivative_one, one_mul]
    ext k
    simp [eulerLog_zero]
  | cons α A ih =>
    have e : eulerF (α ::ₘ A) d = geomD α d * eulerF A d := by
      rw [eulerF, eulerF, Multiset.map_cons, Multiset.prod_cons]
    rw [e, logDeriv_mul (deriv_geomD α hd) ih]
    congr 1
    ext k
    rw [map_add, coeff_mk, coeff_mk, coeff_mk, eulerLog_cons]

theorem eulerF_mul_prod (A : Multiset ℂ) {d : ℕ} (hd : 0 < d) :
    eulerF A d * (A.map fun α => 1 - PowerSeries.C α * PowerSeries.X ^ d).prod = 1 := by
  rw [eulerF, ← Multiset.prod_map_mul]
  simp only [geomD_mul _ hd, Multiset.map_const', Multiset.prod_replicate, one_pow]

theorem growthLE_one_sub {α : ℂ} {d : ℕ} {B : ℝ} (hB : 0 < B) :
    GrowthLE (fun n => coeff n (1 - PowerSeries.C α * PowerSeries.X ^ d : PowerSeries ℂ)) B := by
  have h := growthLE_poly (1 - Polynomial.C α * Polynomial.X ^ d) hB
  have e : ((1 - Polynomial.C α * Polynomial.X ^ d : Polynomial ℂ) : PowerSeries ℂ) =
      1 - PowerSeries.C α * PowerSeries.X ^ d := by
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X]
  rwa [e] at h

theorem growthLE_prod_one_sub (A : Multiset ℂ) {d : ℕ} {B : ℝ} (hB : 0 < B) :
    GrowthLE (fun n => coeff n (A.map fun α => 1 - PowerSeries.C α * PowerSeries.X ^ d).prod) B := by
  induction A using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using growthLE_one hB
  | cons α A ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact growthLE_mul hB.le (growthLE_one_sub hB) ih

/-- If the Euler factor `eulerF A d` has growth `≤ B`, every `α ∈ A` has `‖α‖ ≤ B^d`. -/
theorem norm_le_of_growthLE_eulerF {A : Multiset ℂ} {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B)
    (h : GrowthLE (fun n => coeff n (eulerF A d)) B) : ∀ α ∈ A, ‖α‖ ≤ B ^ d := by
  intro α hα
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hα
  have e : eulerF (α ::ₘ A') d * (A'.map fun β => 1 - PowerSeries.C β * PowerSeries.X ^ d).prod = geomD α d := by
    rw [eulerF, Multiset.map_cons, Multiset.prod_cons, mul_assoc, ← eulerF, eulerF_mul_prod A' hd, mul_one]
  have hg : GrowthLE (fun n => coeff n (geomD α d)) B := by
    rw [← e]
    exact growthLE_mul hB.le h (growthLE_prod_one_sub A' hB)
  obtain ⟨C, J, hC⟩ := hg
  refine norm_le_of_pow_le hd hB (C := C) (J := J) fun k => ?_
  have := hC (d * k)
  simp only at this
  rwa [coeff_geomD_mul α hd, norm_pow] at this

open scoped ComplexOrder in
/-- **Domination of one Euler factor** (Katz pp.24-25, with the Positive Coefficient Lemma): let `L(0) = 1`,
`L' = L · Σ_k N_(k+1) X^k`, and let a point of degree `d` with Frobenius eigenvalues `A` contribute `c_m = eulerLog A d m`
to `N_m`, with `0 ≤ c_m ≤ N_m` (real) for `m ≥ 1`. If `L` has growth `≤ B` (`B > 0`), then `‖α‖ ≤ B^d` for `α ∈ A`. -/
theorem euler_dom {L : PowerSeries ℂ} {N : ℕ → ℂ} (hL0 : constantCoeff L = 1)
    (hL : derivative ℂ L = L * PowerSeries.mk fun k => N (k + 1)) (A : Multiset ℂ) {d : ℕ} (hd : 0 < d)
    (hc : ∀ m, 1 ≤ m → 0 ≤ eulerLog A d m) (hcN : ∀ m, 1 ≤ m → eulerLog A d m ≤ N m) {B : ℝ} (hB : 0 < B)
    (hLg : GrowthLE (fun n => coeff n L) B) : ∀ α ∈ A, ‖α‖ ≤ B ^ d := by
  have hZ := deriv_eulerF A hd
  have hZ0 := constantCoeff_eulerF A d
  have hBc : ∀ j, 0 ≤ coeff j (PowerSeries.mk fun k => eulerLog A d (k + 1)) := fun j => by
    rw [coeff_mk]; exact hc (j + 1) (by omega)
  have hBA : ∀ j, coeff j (PowerSeries.mk fun k => eulerLog A d (k + 1)) ≤
      coeff j (PowerSeries.mk fun k => N (k + 1)) := fun j => by
    rw [coeff_mk, coeff_mk]; exact hcN (j + 1) (by omega)
  have hle := posCoef_le hasInvNat_complex hL0 hZ0 hL hZ hBc hBA
  have hnn := posCoef_nonneg hasInvNat_complex hZ0 hZ hBc
  refine norm_le_of_growthLE_eulerF hd hB (growthLE_of_norm_le (fun n => ?_) hLg)
  exact norm_le_norm_of_nonneg_of_le (hnn n) (hle n)

end

end Rankin
end RamanujanPetersson


end

-- ===== S4.Def_RP_Rankin_Stalk =====
section

/-!
# S4-Rankin, R4: Rankin squaring, stalk weights and purity (S4_DESIGN 4.2)

Let `A` be the Frobenius eigenvalues of `M` at a closed point `x` of degree `d`.
* `tpow A n`: the eigenvalues on `M^{⊗n}` (all `n`-fold products), `powerSum_tpow` (traces multiply),
  `pow_mem_tpow`, `eulerLog_tpow`;
* **`eulerLog_tpow_nonneg`**: if `M` has `ι`-real traces at `x` (`Σ α^k` real for `k ≥ 1`), the contribution of `x` to
  the point sums of `L(U, M^{⊗2a})` is real and `≥ 0`, so (with the same at every point) `L(U, M^{⊗2a})` has
  coefficients `≥ 0` (`posCoef_nonneg`);
* `le_of_pow_le_mul` (letting `a → ∞`);
* **`rankin_stalk`**: if for every `a ≥ 1` the `L`-function of `M^{⊗2a}` (point sums `N_m` dominating the contribution of
  `x`) has growth `≤ K^a c`, then `‖α‖^2 ≤ K^d` for `α ∈ A`. For `M` of weight `≤ w` the `H²_c(M^{⊗2a})` eigenvalues have
  absolute value `≤ q^(aw+1)` (`K = q^w`, `c = q`; `growthLE_of_mul_prod`), so `x` has weights `≤ w`:
  `rankin_stalk_weight` (`‖α‖ ≤ q^(d w / 2)`);
* **`rankin_stalk_pure`** / `norm_sq_eq_of_det`: with `‖det(Frob_x)‖^2 = (K^d)^rank` (explicit determinant), `‖α‖^2 = K^d`
  for every `α ∈ A` (stalk purity).
-/

set_option autoImplicit false

open PowerSeries
open scoped ComplexOrder

namespace RamanujanPetersson
namespace Rankin

noncomputable section

/-- The eigenvalues of `Frob_x` on `M^{⊗n}`: all `n`-fold products of eigenvalues on `M`. -/
def tpow (A : Multiset ℂ) : ℕ → Multiset ℂ
  | 0 => {1}
  | n + 1 => A.bind fun a => (tpow A n).map fun b => a * b

theorem powerSum_tpow (A : Multiset ℂ) (k : ℕ) :
    ∀ n, ((tpow A n).map fun z => z ^ k).sum = ((A.map fun z => z ^ k).sum) ^ n
  | 0 => by simp [tpow]
  | n + 1 => by
    have ih := powerSum_tpow A k n
    rw [tpow, Multiset.map_bind, Multiset.sum_bind]
    have e : ∀ a, (((tpow A n).map fun b => a * b).map fun z => z ^ k).sum =
        a ^ k * ((A.map fun z => z ^ k).sum) ^ n := by
      intro a
      rw [Multiset.map_map]
      simp only [Function.comp_def, mul_pow]
      rw [Multiset.sum_map_mul_left, ih]
    simp only [e]
    rw [Multiset.sum_map_mul_right, pow_succ']

theorem pow_mem_tpow {A : Multiset ℂ} {α : ℂ} (hα : α ∈ A) : ∀ n, α ^ n ∈ tpow A n
  | 0 => by simp [tpow]
  | n + 1 => by
    rw [tpow, Multiset.mem_bind]
    exact ⟨α, hα, Multiset.mem_map.mpr ⟨α ^ n, pow_mem_tpow hα n, (pow_succ' α n).symm⟩⟩

theorem eulerLog_tpow (A : Multiset ℂ) (d m n : ℕ) :
    eulerLog (tpow A n) d m = if d ∣ m then (d : ℂ) * ((A.map fun z => z ^ (m / d)).sum) ^ n else 0 := by
  rw [eulerLog, powerSum_tpow]

/-- `ι`-real traces at `x` make the contribution of `x` to the point sums of `L(U, M^{⊗2a})` real and `≥ 0`. -/
theorem eulerLog_tpow_nonneg (A : Multiset ℂ) {d : ℕ}
    (hreal : ∀ k, 1 ≤ k → ∃ r : ℝ, (A.map fun z => z ^ k).sum = (r : ℂ)) (a m : ℕ) (hm : 1 ≤ m) :
    0 ≤ eulerLog (tpow A (2 * a)) d m := by
  rw [eulerLog_tpow]
  split_ifs with h
  · have hd : 0 < d := Nat.pos_of_dvd_of_pos h (by omega)
    have hk : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) h) hd
    obtain ⟨r, hr⟩ := hreal _ hk
    rw [hr]
    have e : (d : ℂ) * (r : ℂ) ^ (2 * a) = ((d * (r ^ 2) ^ a : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e]
    exact Complex.zero_le_real.mpr (mul_nonneg (Nat.cast_nonneg d) (by positivity))
  · exact le_refl 0

/-- Letting `a → ∞`: `x^a ≤ K^a c` for all `a ≥ 1` (`K > 0`) gives `x ≤ K`. -/
theorem le_of_pow_le_mul {x K c : ℝ} (hK : 0 < K) (h : ∀ a : ℕ, 1 ≤ a → x ^ a ≤ K ^ a * c) : x ≤ K := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have h1 : 1 < x / K := by rw [one_lt_div hK]; exact hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c h1
  have hxK : (x / K) ^ n ≤ (x / K) ^ (n + 1) := pow_le_pow_right₀ h1.le (Nat.le_succ n)
  have h2 := h (n + 1) (by omega)
  have hKn : 0 < K ^ (n + 1) := pow_pos hK _
  have h3 : (x / K) ^ (n + 1) ≤ c := by
    rw [div_pow, div_le_iff₀ hKn, mul_comm]
    exact h2
  linarith

/-- **Rankin's stalk lemma** (S4_DESIGN 4.2; Katz pp.24-26). Let `A` be the Frobenius eigenvalues of `M` at a point of
degree `d`, with `ι`-real traces. Suppose that for every `a ≥ 1` the `L`-function of `M^{⊗2a}` (in log-derivative form,
point sums `N_m`) dominates the contribution of this point (`eulerLog (tpow A (2a)) d m ≤ N m`; true when every other
point also contributes `≥ 0`, `eulerLog_tpow_nonneg`) and has growth `≤ K^a c`. Then `‖α‖^2 ≤ K^d` for `α ∈ A`. -/
theorem rankin_stalk (A : Multiset ℂ) {d : ℕ} (hd : 0 < d)
    (hreal : ∀ k, 1 ≤ k → ∃ r : ℝ, (A.map fun z => z ^ k).sum = (r : ℂ)) {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hL : ∀ a : ℕ, 1 ≤ a → ∃ (L : PowerSeries ℂ) (N : ℕ → ℂ), constantCoeff L = 1 ∧
      derivative ℂ L = L * PowerSeries.mk (fun k => N (k + 1)) ∧
      (∀ m, 1 ≤ m → eulerLog (tpow A (2 * a)) d m ≤ N m) ∧ GrowthLE (fun n => coeff n L) (K ^ a * c)) :
    ∀ α ∈ A, ‖α‖ ^ 2 ≤ K ^ d := by
  intro α hα
  have key : ∀ a : ℕ, 1 ≤ a → (‖α‖ ^ 2) ^ a ≤ (K ^ d) ^ a * c ^ d := by
    intro a ha
    obtain ⟨L, N, hL0, hLd, hN, hg⟩ := hL a ha
    have hB : 0 < K ^ a * c := mul_pos (pow_pos hK a) hc
    have h := euler_dom hL0 hLd (tpow A (2 * a)) hd (fun m hm => eulerLog_tpow_nonneg A hreal a m hm) hN hB hg
      (α ^ (2 * a)) (pow_mem_tpow hα _)
    rw [norm_pow, mul_pow, ← pow_mul] at h
    calc (‖α‖ ^ 2) ^ a = ‖α‖ ^ (2 * a) := by rw [← pow_mul]
      _ ≤ K ^ (a * d) * c ^ d := h
      _ = (K ^ d) ^ a * c ^ d := by rw [← pow_mul, mul_comm a d]
  exact le_of_pow_le_mul (pow_pos hK d) key

end

end Rankin
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_Core =====
section

/-!
# S4-Degeneration, WD-Core: the analytic core of the weight drop (K5)

* `trace_pow_eq_sum_roots_C`: `tr(A^m) = Σ_{γ ∈ roots charpoly A} γ^m` over `ℂ` (`m ≥ 1`).
* `kronPow_pow`, **`norm_le_of_mem_roots_kronPow`**: if every eigenvalue of `A` has norm `≤ B`, every eigenvalue
  of the Kronecker power `A^{⊗k}` has norm `≤ B^k` (power sums `tr((A^{⊗k})^m) = (tr A^m)^k`).
* **`weight_drop_core`**: if for every `k ≥ 1` the number `μ^k` lies in a multiset `H1` with
  `N_m = p_m(H2) - p_m(H1)`, `|N_m| ≤ C (q B^k)^m` and `H2 ≤ q B^k`, then `‖μ‖ ≤ B` (crude bound + amplification).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Polynomial Filter Asymptotics
open scoped Matrix

section Roots

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `tr(A^m)` is the `m`-th power sum of the eigenvalues over `ℂ`. -/
theorem trace_pow_eq_sum_roots_C (A : Matrix n n ℂ) (m : ℕ) (hm : 1 ≤ m) :
    (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  set l := A.charpoly.roots.toList with hl
  set D : Matrix (Fin l.length) (Fin l.length) ℂ := Matrix.diagonal fun i => l[i.1] with hD
  have hprod : (l.map fun a => X - C a).prod = (A.charpoly.roots.map fun a => X - C a).prod := by
    conv_rhs => rw [← Multiset.coe_toList A.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hchar : A.charpoly = D.charpoly := by
    rw [hD, Matrix.charpoly_diagonal,
      show (∏ i : Fin l.length, (X - C (l[i.1]))) = (l.map fun a => X - C a).prod from
        Fin.prod_univ_fun_getElem l (fun a => X - C a), hprod,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A) IsAlgClosed.card_roots_eq_natDegree]
  have hrev : A.charpolyRev = D.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hchar]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [CP4a.trace_pow_eq_of_charpolyRev_eq A D hrev k, hD, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply]
  rw [show (∑ i : Fin l.length, l[i.1] ^ (k + 1)) = (l.map fun a => a ^ (k + 1)).sum from
    Fin.sum_univ_fun_getElem l (fun a => a ^ (k + 1)), hl]
  conv_rhs => rw [← Multiset.coe_toList A.charpoly.roots]
  rw [Multiset.map_coe, Multiset.sum_coe]

end Roots

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_PtB =====
section

/-!
# S4-Degeneration, WD-PtB: the point-sum bound for tensor powers (K5, step (iii))

`ptN (tensTower F k) m = Σ_u Tr(F_u⁻¹)^k` (**`ptN_tens`**), and if every Frobenius at a point of `U(𝔽_{q^m})` has
`ι`-eigenvalues of absolute value `≤ B^m` (pointwise purity), then
`‖ι ptN (tensTower F k) m‖ ≤ #U(𝔽_{q^m}) · (d B^m)^k` (**`norm_ptN_tens_le`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz

theorem trace_kp {R : Type*} [CommRing R] {a : ℕ} (A : Matrix (Fin a) (Fin a) R) (k : ℕ) :
    Matrix.trace (kp A k) = Matrix.trace A ^ k := by
  rw [← trace_kronPow, kp_eq_reindex]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finFunctionFinEquiv.symm (fun j => kronPow A k j j)

theorem map_trace {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : Type*} [Fintype n]
    (A : Matrix n n R) : f (Matrix.trace A) = Matrix.trace (A.map f) := by
  simp only [Matrix.trace, Matrix.diag, map_sum, Matrix.map_apply]

section PtB

end PtB

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_SpaceFill_B_Pink =====
section

/-!
# S4-SpaceFill-B, file Pink: Pink's lemma (Katz, Exponential sums and differential equations, 8.18.3)

Let `A` be a ring (not necessarily commutative), `l` a natural number with `A / lA` finite, and `K` a subgroup of
`Aˣ`. Then there is `d` such that every subgroup `H ≤ K` with `H = K` modulo `l ^ d` satisfies `H = K` modulo
`l ^ n` for every `n` (`pink`). The usual proof uses that closed subgroups of `GL_r(ℤ_l)` are topologically finitely
generated; here only the finiteness of `A / lA` is used:

* `grSet φ l K m` is the set of classes `X mod l` with `1 + l ^ m X ∈ K`;
* for `m ≥ 2` the `l`-th power map gives `grSet φ l K m ⊆ grSet φ l K (m + 1)` (`grSet_mono_succ`), so this chain of
  subsets of a finite set is constant from some `m0` on;
* if `H = K` modulo `l ^ (m0 + 1)`, then `H` and `K` have the same `grSet` for all `m ≥ m0`, and successive
  approximation finishes the proof.

`φ : A → S` is the reduction modulo `l`, given by its fibres (`φ X = φ Y ↔ l ∣ X - Y`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.SpaceFillB

variable {A : Type*} [Ring A]

/-- `(1 + y) ^ n = 1 + n y + y ^ 2 Q` in any ring. -/
theorem one_add_pow_eq (y : A) (n : ℕ) : ∃ Q : A, (1 + y) ^ n = 1 + (n : A) * y + y * y * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(n : A) + Q * (1 + y), ?_⟩
    have h : (n : A) * y * y = y * y * (n : A) := by
      rw [mul_assoc, (Nat.cast_commute n (y * y)).eq]
    rw [pow_succ, hQ, Nat.cast_succ, mul_add (y * y), ← h]
    noncomm_ring

/-- The `l`-th power of `1 + l ^ m X` is `1 + l ^ (m + 1) X'` with `X' = X` modulo `l`, for `m ≥ 2`. -/
theorem one_add_pow_mul_pow (l m : ℕ) (hm : 2 ≤ m) (X : A) :
    ∃ Z : A, (1 + (l : A) ^ m * X) ^ l = 1 + (l : A) ^ (m + 1) * (X + (l : A) * Z) := by
  obtain ⟨Q, hQ⟩ := one_add_pow_eq ((l : A) ^ m * X) l
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(l : A) ^ c * (X * X * Q), ?_⟩
  have hc : X * (l : A) ^ (2 + c) = (l : A) ^ (2 + c) * X := ((Nat.cast_commute l X).pow_left _).eq.symm
  rw [hQ, mul_add, ← add_assoc]
  congr 1
  · rw [← mul_assoc, ← pow_succ']
  · calc (l : A) ^ (2 + c) * X * ((l : A) ^ (2 + c) * X) * Q
        = (l : A) ^ (2 + c) * (X * (l : A) ^ (2 + c)) * X * Q := by noncomm_ring
      _ = (l : A) ^ (2 + c) * (l : A) ^ (2 + c) * (X * X * Q) := by rw [hc]; noncomm_ring
      _ = (l : A) ^ (2 + c + 1) * ((l : A) * ((l : A) ^ c * (X * X * Q))) := by
        have e : (l : A) ^ (2 + c) * (l : A) ^ (2 + c) = (l : A) ^ (2 + c + 1) * ((l : A) * (l : A) ^ c) := by
          rw [← pow_succ', ← pow_add, ← pow_add]
          congr 1
          omega
        rw [e]
        simp only [mul_assoc]

/-- The classes `φ X` of the `X` with `1 + l ^ m X ∈ K`. -/
def grSet {S : Type*} (φ : A → S) (l : ℕ) (K : Subgroup Aˣ) (m : ℕ) : Set S :=
  {x | ∃ (X : A) (k : Aˣ), k ∈ K ∧ (k : A) = 1 + (l : A) ^ m * X ∧ φ X = x}

variable {S : Type*} {φ : A → S} {l : ℕ}

theorem grSet_mono_succ (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) {m : ℕ}
    (hm : 2 ≤ m) : grSet φ l K m ⊆ grSet φ l K (m + 1) := by
  rintro x ⟨X, k, hk, hkX, rfl⟩
  obtain ⟨Z, hZ⟩ := one_add_pow_mul_pow l m hm X
  exact ⟨X + (l : A) * Z, k ^ l, K.pow_mem hk l, by rw [Units.val_pow_eq_pow_val, hkX, hZ], (hφ _ _).2 ⟨Z, rfl⟩⟩

/-- The chain `grSet φ l K m` is constant from some `m0 ≥ 2` on. -/
theorem exists_grSet_const [Finite S] (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) :
    ∃ m0, 2 ≤ m0 ∧ ∀ m, m0 ≤ m → grSet φ l K m = grSet φ l K m0 := by
  obtain ⟨a, ha⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun m => grSet φ l K (m + 2), monotone_nat_of_le_succ fun m => grSet_mono_succ hφ K (Nat.le_add_left 2 m)⟩
  refine ⟨a + 2, Nat.le_add_left 2 a, fun m hm => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := ha (a + c) (Nat.le_add_right a c)
  have e : a + 2 + c = a + c + 2 := by omega
  rw [e]
  exact h.symm

/-- **Pink's lemma.** If `A / lA` is finite and `K ≤ Aˣ`, there is `d` such that any `H ≤ K` with the same image as `K`
modulo `l ^ d` has the same image as `K` modulo `l ^ n` for every `n`. -/
theorem pink [Finite S] (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) :
    ∃ d, ∀ H : Subgroup Aˣ, H ≤ K → (∀ k ∈ K, ∃ h ∈ H, ∃ Z : A, (k : A) = h + (l : A) ^ d * Z) →
      ∀ n, ∀ k ∈ K, ∃ h ∈ H, ∃ Z : A, (k : A) = h + (l : A) ^ n * Z := by
  obtain ⟨m0, hm0, hc⟩ := exists_grSet_const hφ K
  refine ⟨m0 + 1, fun H hHK hd => ?_⟩
  -- `H` has the same graded pieces as `K` from `m0` on
  have key : ∀ m, m0 ≤ m → grSet φ l K m ⊆ grSet φ l H m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rintro x ⟨X, k, hk, hkX, rfl⟩
      obtain ⟨h, hh, Z, hZ⟩ := hd k hk
      refine ⟨X - (l : A) * Z, h, hh, ?_, (hφ _ _).2 ⟨-Z, by rw [mul_neg, sub_eq_add_neg]⟩⟩
      rw [mul_sub, ← mul_assoc, ← pow_succ, ← add_sub_assoc, ← hkX, hZ, add_sub_cancel_right]
    | succ m hm ih =>
      rw [hc (m + 1) (hm.trans (Nat.le_succ m)), ← hc m hm]
      exact ih.trans (grSet_mono_succ hφ H (hm0.trans hm))
  intro n
  rcases le_total n (m0 + 1) with hn | hn
  · intro k hk
    obtain ⟨h, hh, Z, hZ⟩ := hd k hk
    refine ⟨h, hh, (l : A) ^ (m0 + 1 - n) * Z, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn, hZ]
  · induction n, hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih =>
      intro k hk
      obtain ⟨h, hh, Z, hZ⟩ := ih k hk
      have hmem : φ ((h⁻¹ : Aˣ) * Z) ∈ grSet φ l K n := by
        refine ⟨_, h⁻¹ * k, K.mul_mem (K.inv_mem (hHK hh)) hk, ?_, rfl⟩
        rw [Units.val_mul, hZ, mul_add, Units.inv_mul, ← mul_assoc, ← mul_assoc,
          ((Nat.cast_commute l ((h⁻¹ : Aˣ) : A)).pow_left n).eq]
      obtain ⟨Z', h', hh', hZ', hφ'⟩ := key n ((Nat.le_succ m0).trans hn) hmem
      obtain ⟨W, hW⟩ := (hφ _ _).1 hφ'.symm
      refine ⟨h * h', H.mul_mem hh hh', (h : A) * W, ?_⟩
      have hZ2 : Z = h * (Z' + (l : A) * W) := by rw [← hW, Units.mul_inv_cancel_left]
      have hcn : (h : A) * (l : A) ^ n = (l : A) ^ n * h := ((Nat.cast_commute l (h : A)).pow_left n).eq.symm
      have hcl : (h : A) * (l : A) = (l : A) * h := (Nat.cast_commute l (h : A)).eq.symm
      have e1 : (h : A) * (1 + (l : A) ^ n * Z') = h + (l : A) ^ n * (h * Z') := by
        rw [mul_add, mul_one, ← mul_assoc, hcn, mul_assoc]
      have e2 : (l : A) ^ (n + 1) * ((h : A) * W) = (l : A) ^ n * (h * ((l : A) * W)) := by
        rw [pow_succ, mul_assoc, ← mul_assoc (l : A), ← hcl, mul_assoc]
      rw [hZ, Units.val_mul, hZ', e1, e2, hZ2, mul_add (h : A), mul_add, add_assoc]

end RamanujanPetersson.SpaceFillB


end

-- ===== S4.Def_RP_SpaceFill_B_PinkO =====
section

/-!
# S4-SpaceFill-B, file PinkO: Pink's lemma in `GL_r(O)` for a coefficient tower `O = lim Λ_n`

* `PinkTower T l`: `O / lO` finite, the levels `Λ_n` finite and killed by a power of `l`, and the kernels of `O → Λ_n`
  cofinal with the `l ^ d O`. Examples: `pinkTower_zl` (`ℤ/l^n`), `pinkTower_ladic` (`O/l^n`, `O` finite free over
  `ℤ_l`, e.g. `ℤ_l[ζ_p]`: `pinkTower_zlZeta`), and any adic tower `O/I^n` with `I` and `lO` cofinal (`pinkTower_adic`),
  e.g. `O_λ/λ^n` (`pinkTower_max`).
* `exists_level_glπ`: for `K ≤ GL_r(O)` there is a level `n0` such that every `H ≤ K` with the same image as `K` in
  `GL_r(Λ_(n0))` has the same image as `K` in every `GL_r(Λ_n)`.
-/

set_option autoImplicit false

open scoped MatrixGroups

namespace RamanujanPetersson.SpaceFillB

open RamanujanPetersson Lefschetz

section Def

variable {O : Type} [CommRing O]

/-- The hypotheses on a coefficient tower used for Pink's lemma. -/
structure PinkTower (T : CoeffTower O) (l : ℕ) : Prop where
  finL : Finite (O ⧸ Ideal.span {(l : O)})
  fin : ∀ n, Finite (T.Λ n)
  cof : ∀ d, ∃ n, ∀ x, T.π n x = 0 → (l : O) ^ d ∣ x
  tors : ∀ n, ∃ N, ((l ^ N : ℕ) : T.Λ n) = 0

end Def

section GLr

variable {O : Type} [CommRing O] {T : CoeffTower O} {l r : ℕ}

theorem natCast_pow_mul_apply (d : ℕ) (Z : Matrix (Fin r) (Fin r) O) (i j : Fin r) :
    ((l : Matrix (Fin r) (Fin r) O) ^ d * Z) i j = (l : O) ^ d * Z i j := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]

/-- Entrywise divisibility by `l ^ d` of a matrix. -/
theorem exists_mat_of_dvd (d : ℕ) (M : Matrix (Fin r) (Fin r) O) (h : ∀ i j, (l : O) ^ d ∣ M i j) :
    ∃ Z : Matrix (Fin r) (Fin r) O, M = (l : Matrix (Fin r) (Fin r) O) ^ d * Z := by
  choose Z hZ using h
  refine ⟨Matrix.of Z, ?_⟩
  ext i j
  rw [natCast_pow_mul_apply, hZ, Matrix.of_apply]

/-- **Pink's lemma for `GL_r(O)`**: one level `n0` detects `H = K` at every level. -/
theorem exists_level_glπ (hT : PinkTower T l) (K : Subgroup (GL (Fin r) O)) :
    ∃ n0, ∀ H : Subgroup (GL (Fin r) O), H ≤ K → H.map (T.glπ n0) = K.map (T.glπ n0) →
      ∀ n, H.map (T.glπ n) = K.map (T.glπ n) := by
  have := hT.finL
  obtain ⟨d, hd⟩ := pink (A := Matrix (Fin r) (Fin r) O) (l := l)
    (φ := fun M => M.map (Ideal.Quotient.mk (Ideal.span {(l : O)}))) (fun X Y => by
      constructor
      · intro h
        obtain ⟨Z, hZ⟩ := exists_mat_of_dvd (l := l) 1 (X - Y) fun i j => by
          have hij := congrFun (congrFun h i) j
          rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hij
          rwa [pow_one, Matrix.sub_apply]
        refine ⟨Z, ?_⟩
        rw [pow_one] at hZ
        rw [← hZ, add_sub_cancel]
      · rintro ⟨Z, rfl⟩
        ext i j
        rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, Matrix.add_apply,
          add_sub_cancel_left, ← pow_one (l : Matrix (Fin r) (Fin r) O), natCast_pow_mul_apply, pow_one]
        exact dvd_mul_right _ _) K
  obtain ⟨n0, hn0⟩ := hT.cof d
  refine ⟨n0, fun H hHK h0 n => le_antisymm (Subgroup.map_mono hHK) ?_⟩
  obtain ⟨N, hN⟩ := hT.tors n
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨h, hh, Z, hZ⟩ := hd H hHK (fun k hk => by
    have hk0 : T.glπ n0 k ∈ H.map (T.glπ n0) := h0 ▸ Subgroup.mem_map_of_mem _ hk
    obtain ⟨h, hh, hhk⟩ := hk0
    obtain ⟨Z, hZ⟩ := exists_mat_of_dvd (l := l) d ((k : Matrix (Fin r) (Fin r) O) - (h : Matrix (Fin r) (Fin r) O)) fun i j => by
      refine hn0 _ ?_
      have hij : ((T.glπ n0 h : GL (Fin r) (T.Λ n0)) : Matrix (Fin r) (Fin r) (T.Λ n0)) i j =
          ((T.glπ n0 k : GL (Fin r) (T.Λ n0)) : Matrix (Fin r) (Fin r) (T.Λ n0)) i j :=
        congrArg (fun g : GL (Fin r) (T.Λ n0) => (g : Matrix (Fin r) (Fin r) (T.Λ n0)) i j) hhk
      rw [CoeffTower.glπ_val, CoeffTower.glπ_val, Matrix.map_apply, Matrix.map_apply] at hij
      rw [Matrix.sub_apply, map_sub, hij, sub_self]
    exact ⟨h, hh, Z, by rw [← hZ, add_sub_cancel]⟩) N k hk
  refine ⟨h, hh, Units.ext ?_⟩
  rw [CoeffTower.glπ_val, CoeffTower.glπ_val]
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, hZ, Matrix.add_apply, natCast_pow_mul_apply, map_add, map_mul, map_pow,
    map_natCast, ← Nat.cast_pow, hN, zero_mul, add_zero]

end GLr

end RamanujanPetersson.SpaceFillB


end

-- ===== S4.Def_RP_SpaceFill_B_Tower =====
section

/-!
# S4-SpaceFill-B, file Tower: the `O`-adic representation of a `RepTower`

For `F : RepTower T G r` (a compatible system of representations of `G` on `Λ_n^r` with open kernels):
* `levelGL F n : G →* GL_r(Λ_n)` and `towerGL F : G →* GL_r(O)`, the limit (its matrices are S4-Lefschetz's
  `F0inf F g`: `towerGL_val`); `glπ_towerGL : T.glπ n (towerGL F g) = levelGL F n g`;
* `compTower F i hi`: the pullback along a continuous `i : G' →* G`, with `towerGL_compTower`, `F0inf_compTower`;
* `map_towerGL_eq_of_levels`: for a compact `B ≤ G'` and `A ≤ G`, equality of the images of `i(B)` and `A` at
  every level gives equality in `GL_r(O)`;
* `exists_level_towerGL` (with Pink's lemma): equality at ONE level `n0`, which depends only on `F` and `A`, is enough.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped MatrixGroups

noncomputable section

namespace RamanujanPetersson.SpaceFillB

open RamanujanPetersson Lefschetz

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] {r : ℕ}

section Level

variable (F : RepTower T G r)

/-- The representation at level `n`, as a hom to `GL_r(Λ_n)`. -/
def levelGL (n : ℕ) : G →* GL (Fin r) (T.Λ n) :=
  (((LinearMap.toMatrixAlgEquiv' : ((Fin r → T.Λ n) →ₗ[T.Λ n] (Fin r → T.Λ n)) ≃ₐ[T.Λ n] _) : _ →* _).comp
    (F.ρ n)).toHomUnits

theorem levelGL_val (n : ℕ) (g : G) :
    ((levelGL F n g : GL (Fin r) (T.Λ n)) : Matrix (Fin r) (Fin r) (T.Λ n)) = LinearMap.toMatrix' (F.ρ n g) := rfl

theorem levelGL_eq_iff (n : ℕ) (g h : G) : levelGL F n g = levelGL F n h ↔ F.ρ n g = F.ρ n h := by
  rw [← Units.val_inj, levelGL_val, levelGL_val, EmbeddingLike.apply_eq_iff_eq]

theorem ker_levelGL (n : ℕ) : ((levelGL F n).ker : Set G) = (F.ρ n).ker := by
  ext g
  rw [SetLike.mem_coe, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_one (levelGL F n),
    levelGL_eq_iff, map_one]

theorem isOpen_ker_levelGL (n : ℕ) : IsOpen ((levelGL F n).ker : Set G) := by
  rw [ker_levelGL]
  exact F.isOpen_ker n

theorem levelGL_red (n : ℕ) (g : G) :
    ((levelGL F (n + 1) g : GL (Fin r) (T.Λ (n + 1))) : Matrix (Fin r) (Fin r) (T.Λ (n + 1))).map (T.t n) =
      (levelGL F n g : GL (Fin r) (T.Λ n)) := by
  rw [levelGL_val, levelGL_val]
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have hs : redV T r n (Pi.single j 1) = Pi.single j 1 := by
    funext j'
    rw [redV_apply]
    by_cases h : j' = j
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  have h := congrFun (F.compat n g (Pi.single j 1)) i
  rw [redV_apply, hs] at h
  exact h

end Level

section Limit

variable [IsTopologicalGroup G] (F : RepTower T G r)

theorem F0inf_map_succ (n : ℕ) (g : G) :
    (F0inf F g).map (T.π (n + 1)) = (levelGL F (n + 1) g : GL (Fin r) (T.Λ (n + 1))) := by
  rw [F0inf, π_limMat, levelGL_val, F0, LinearMap.toMatrix_eq_toMatrix']

/-- `F0inf F g` reduces to `ρ_n(g)` at every level `n`. -/
theorem F0inf_map (n : ℕ) (g : G) : (F0inf F g).map (T.π n) = (levelGL F n g : GL (Fin r) (T.Λ n)) := by
  rcases n with _ | n
  · rw [← levelGL_red F 0 g, ← F0inf_map_succ, Matrix.map_map]
    congr 1
    funext x
    exact (T.t_π 0 x).symm
  · exact F0inf_map_succ F n g

theorem F0inf_one : F0inf F (1 : G) = 1 :=
  tower_mat_ext T _ _ fun n => by
    rw [F0inf_map, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem F0inf_mul (g h : G) : F0inf F (g * h) = F0inf F g * F0inf F h :=
  tower_mat_ext T _ _ fun n => by
    rw [Matrix.map_mul, F0inf_map, F0inf_map, F0inf_map, map_mul, Units.val_mul]

/-- **The `O`-adic representation** `G →* GL_r(O)` of a compatible system. -/
def towerGL : G →* GL (Fin r) O :=
  MonoidHom.toHomUnits { toFun := F0inf F, map_one' := F0inf_one F, map_mul' := F0inf_mul F }

theorem towerGL_val (g : G) : ((towerGL F g : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) = F0inf F g := rfl

theorem glπ_towerGL (n : ℕ) (g : G) : T.glπ n (towerGL F g) = levelGL F n g :=
  Units.ext (by rw [CoeffTower.glπ_val, towerGL_val, F0inf_map])

theorem towerGL_eq_iff (g h : G) : towerGL F g = towerGL F h ↔ ∀ n, levelGL F n g = levelGL F n h := by
  constructor
  · intro H n
    rw [← glπ_towerGL, ← glπ_towerGL, H]
  · intro H
    refine Units.ext (tower_mat_ext T _ _ fun n => ?_)
    rw [towerGL_val, towerGL_val, F0inf_map, F0inf_map, H]

theorem map_glπ_map_towerGL (n : ℕ) (A : Subgroup G) :
    (A.map (towerGL F)).map (T.glπ n) = A.map (levelGL F n) := by
  rw [Subgroup.map_map]
  congr 1
  ext1 g
  exact glπ_towerGL F n g

end Limit

section Comp

variable [IsTopologicalGroup G] {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The pullback of a compatible system along a continuous homomorphism. -/
def compTower (F : RepTower T G r) (i : G' →* G) (hi : Continuous i) : RepTower T G' r where
  ρ n := (F.ρ n).comp i
  isOpen_ker n := (F.isOpen_ker n).preimage hi
  compat n g v := F.compat n (i g) v

variable (F : RepTower T G r) (i : G' →* G) (hi : Continuous i)

theorem levelGL_compTower (n : ℕ) : levelGL (compTower F i hi) n = (levelGL F n).comp i := by
  ext1 g
  exact Units.ext rfl

theorem towerGL_compTower : towerGL (compTower F i hi) = (towerGL F).comp i := by
  ext1 g
  exact Units.ext (tower_mat_ext T _ _ fun n => by
    rw [towerGL_val, MonoidHom.comp_apply, towerGL_val, F0inf_map, F0inf_map, levelGL_compTower,
      MonoidHom.comp_apply])

theorem F0inf_compTower (g : G') : F0inf (compTower F i hi) g = F0inf F (i g) :=
  congrArg Units.val (DFunLike.congr_fun (towerGL_compTower F i hi) g)

include hi in
/-- Equality of the images at every level gives equality in `GL_r(O)`, for a compact `B`. -/
theorem map_towerGL_eq_of_levels [T2Space G'] {B : Subgroup G'} {A : Subgroup G} (hB : IsCompact (B : Set G'))
    (hBA : ∀ b ∈ B, i b ∈ A)
    (h : ∀ n, B.map ((levelGL F n).comp i) = A.map (levelGL F n)) :
    B.map ((towerGL F).comp i) = A.map (towerGL F) := by
  have hcl : ∀ n (c : GL (Fin r) (T.Λ n)), IsClosed {b : G' | levelGL F n (i b) = c} := fun n c => by
    rcases ({b : G' | levelGL F n (i b) = c}).eq_empty_or_nonempty with he | ⟨b0, hb0⟩
    · rw [he]
      exact isClosed_empty
    · have hK : IsClosed ((levelGL F n).ker : Set G) := Subgroup.isClosed_of_isOpen _ (isOpen_ker_levelGL F n)
      have hf : Continuous fun b : G' => (i b0)⁻¹ * i b := continuous_const.mul hi
      convert hK.preimage hf using 1
      ext b
      have hb0' : levelGL F n (i b0) = c := hb0
      show levelGL F n (i b) = c ↔ levelGL F n ((i b0)⁻¹ * i b) = 1
      rw [map_mul, map_inv, inv_mul_eq_one, hb0', eq_comm]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨i b, hBA b hb, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (B : Set G') ∩ {b : G' | levelGL F n (i b) = levelGL F n a}) (fun n => ?_) (fun n => ?_)
      (hB.inter_right (hcl 0 _)) (fun n => hB.isClosed.inter (hcl n _))
    · obtain ⟨b, hb⟩ := hne
      rw [Set.mem_iInter] at hb
      exact ⟨b, (hb 0).1, (towerGL_eq_iff F _ _).2 fun n => (hb n).2⟩
    · rintro b ⟨hb, hbn⟩
      refine ⟨hb, Units.ext ?_⟩
      rw [← levelGL_red F n (i b), ← levelGL_red F n a]
      exact congrArg (fun M : GL (Fin r) (T.Λ (n + 1)) => (M : Matrix (Fin r) (Fin r) (T.Λ (n + 1))).map (T.t n)) hbn
    · have ha' : levelGL F n a ∈ B.map ((levelGL F n).comp i) := h n ▸ Subgroup.mem_map_of_mem _ ha
      obtain ⟨b, hb, hba⟩ := ha'
      exact ⟨b, hb, hba⟩

include hi in
/-- **One level is enough** (Pink's lemma): for `A ≤ G` there is a level `n0` such that for every compact `B` mapping
into `A` whose image in `GL_r(Λ_(n0))` is that of `A`, the images in `GL_r(O)` are equal. -/
theorem map_towerGL_eq_of_level [T2Space G'] {A : Subgroup G} {n0 : ℕ}
    (hn0 : ∀ H : Subgroup (GL (Fin r) O), H ≤ A.map (towerGL F) → H.map (T.glπ n0) = (A.map (towerGL F)).map (T.glπ n0) →
      ∀ n, H.map (T.glπ n) = (A.map (towerGL F)).map (T.glπ n))
    {B : Subgroup G'} (hB : IsCompact (B : Set G')) (hBA : ∀ b ∈ B, i b ∈ A)
    (h : B.map ((levelGL F n0).comp i) = A.map (levelGL F n0)) :
    B.map ((towerGL F).comp i) = A.map (towerGL F) := by
  have key : ∀ n, (B.map ((towerGL F).comp i)).map (T.glπ n) = B.map ((levelGL F n).comp i) := fun n => by
    rw [← towerGL_compTower F i hi, map_glπ_map_towerGL, levelGL_compTower]
  refine map_towerGL_eq_of_levels F i hi hB hBA fun n => ?_
  have := hn0 (B.map ((towerGL F).comp i)) ?_ (by rw [key, map_glπ_map_towerGL, h]) n
  · rwa [key, map_glπ_map_towerGL] at this
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨i b, hBA b hb, rfl⟩

end Comp

/-- The level `n0` of `map_towerGL_eq_of_level` exists for every `A` (Pink's lemma). -/
theorem exists_level_towerGL [IsTopologicalGroup G] {l : ℕ} (hT : PinkTower T l) (F : RepTower T G r)
    (A : Subgroup G) : ∃ n0, ∀ {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
      (i : G' →* G), Continuous i → ∀ B : Subgroup G', IsCompact (B : Set G') → (∀ b ∈ B, i b ∈ A) →
        B.map ((levelGL F n0).comp i) = A.map (levelGL F n0) → B.map ((towerGL F).comp i) = A.map (towerGL F) := by
  obtain ⟨n0, hn0⟩ := exists_level_glπ hT (A.map (towerGL F))
  exact ⟨n0, fun i hi B hB hBA h => map_towerGL_eq_of_level F i hi hn0 hB hBA h⟩

end RamanujanPetersson.SpaceFillB

end


end

-- ===== S4.Def_RP_RankinFamily_Pt =====
section

/-!
# S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)

`PosTr F ι'`: at every Frobenius `σ` of every point of `U(𝔽_{q^m})`, the trace `ι'(tr F(σ⁻¹)) · ι'(tr F(σ))` of
`F ⊗ F^∨` is real and `≥ 0` (Katz p.22, K8b of S4-Degeneration). Then the canonical point sum of
`(F ⊗ F^∨)^{⊗2a}` in degree `m` is `≥` the contribution of any one point `u0` of degree `d0 ∣ m`
(**`le_ptN_adPow`**), and `≥ 0` (**`ptN_adPow_nonneg`**). Frobenius at `u0` in degree `d0 k` is `σ0^k`
(`isFrobPt_pow`, `mem_ptSet_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Matrix ComplexOrder

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz WeightDrop SpaceFillB

section Conj

variable {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ}
  (F : RepTower T G d)

theorem trace_F0inf_conj (τ g : G) : (F0inf F (τ * g * τ⁻¹)).trace = (F0inf F g).trace := by
  rw [F0inf_mul, F0inf_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← F0inf_mul, inv_mul_cancel, F0inf_one,
    Matrix.one_mul]

theorem F0inf_pow (g : G) (k : ℕ) : F0inf F (g ^ k) = F0inf F g ^ k := by
  rw [← towerGL_val, ← towerGL_val, map_pow, Units.val_pow_eq_pow_val]

end Conj

section Pt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

theorem ofReal_pow_two_mul_nonneg {r : ℝ} (a : ℕ) : 0 ≤ ((r : ℂ)) ^ (2 * a) := by
  rw [← Complex.ofReal_pow]
  exact Complex.zero_le_real.2 (by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) a)

end Pt

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_Eul =====
section

/-!
# S4-Degeneration, WD-Eul: the Euler trace identity as power sums over `ℂ` (K5, step (iii))

For an endomorphism `f` of a finite-dimensional `E`-space and `ι : E →+* ℂ`, `eigMs ι f` is the multiset of roots of
`(charpoly f)^ι`; `ι(tr f^m)` is its `m`-th power sum (`ι_trace_pow`), and every `ι`-eigenvalue lies in it
(`mem_eigMs`). For the three-term complex of `S4-Lefschetz` Tower3 with injective `d⁰`:
`ι(tr F0^m - tr F1^m + tr F2^m) = p_m(eigMs frobH2) - p_m(eigMs frobH1)` (**`euler_powerSum`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Lefschetz Rankin Polynomial LinearMap

variable {E : Type*} [Field E] (ι : E →+* ℂ)

section Ms

variable {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- The `ι`-eigenvalues of `f` with multiplicity. -/
def eigMs (f : Module.End E V) : Multiset ℂ := ((LinearMap.charpoly f).map ι).roots

theorem mem_eigMs {f : Module.End E V} {μ : ℂ} (h : IsEigL ι f μ) : μ ∈ eigMs ι f :=
  (mem_roots (map_monic_ne_zero (LinearMap.charpoly_monic f))).2 h

theorem isEigL_of_mem_eigMs {f : Module.End E V} {μ : ℂ} (h : μ ∈ eigMs ι f) : IsEigL ι f μ :=
  (mem_roots (map_monic_ne_zero (LinearMap.charpoly_monic f))).1 h

end Ms

section Cx

end Cx

end

end WeightDrop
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

/-- The representation over a field `Ω ⊇ O`. -/
def glΩ (Ω : Type*) [Field Ω] [Algebra O Ω] : G →* Matrix.GeneralLinearGroup (Fin d) Ω :=
  (Matrix.GeneralLinearGroup.map (algebraMap O Ω)).comp (towerGL F)

theorem glΩ_val (Ω : Type*) [Field Ω] [Algebra O Ω] (g : G) :
    (glΩ F Ω g : Matrix (Fin d) (Fin d) Ω) = (F0inf F g).map (algebraMap O Ω) := rfl

/-- The tower `(F ⊗ F^∨)^{⊗k}`. -/
abbrev adPow (k : ℕ) : RepTower T G ((d * d) ^ k) := tensTower (adTower F) k

theorem F0inf_adPow (k : ℕ) (g : G) : F0inf (adPow F k) g = kp (adM (F0inf F g) (F0inf F g⁻¹)) k := by
  rw [F0inf_tensTower, F0inf_adTower]

theorem adK_glΩ (Ω : Type*) [Field Ω] [Algebra O Ω] (k : ℕ) (g : G) :
    adK k (glΩ F Ω g) = (F0inf (adPow F k) g).map (algebraMap O Ω) := by
  rw [F0inf_adPow, kp_map, adM_map, adK, ← map_inv, glΩ_val, glΩ_val]

/-- The annihilating polynomial `c (X^M - q^M)`. -/
theorem aeval_smul_pow_sub {r : ℕ} (A : Matrix (Fin r) (Fin r) O) (c : O) (q M : ℕ) :
    aeval ((q : O) • A) (C c * (X ^ M - C ((q : O) ^ M))) = (q : O) ^ M • (c • (A ^ M - 1)) := by
  rw [map_mul, map_sub, map_pow, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, _root_.smul_pow, ← smul_sub, smul_mul_assoc, one_mul, smul_comm]

end Tower

section Curve

end Curve

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_Rankin_Bridge =====
section

/-!
# S4-Rankin, R7: from the rationality `L · det(1 - F X | H²) = det(1 - F X | H¹)` over `E` to growth over `ℂ`

S4-Lefschetz proves `L * (A2.charpolyRev) = A1.charpolyRev` over `E = Frac O_λ` (`rationality`, `rat_core`; `detH2`,
`detH1` are `charpolyRev` of the Frobenius matrices) for the series with `L(0) = 1`, `L' = L · Σ N_(k+1) X^k`.
After an embedding `ι : E →+* ℂ`:
* `charpolyRev_map`, **`charpolyRev_eq_prod`** (over `ℂ`: `det(1 - B X) = Π_(γ ∈ roots) (1 - γ X)`), `coe_prod_one_sub`;
* `map_derivative`, `map_ode`, `constantCoeff_map_eq_one`, **`map_rat`**;
* **`growthLE_of_rat`**: if every `ι`-eigenvalue of `A2` (Frobenius on `H²`) has norm `≤ B`, the coefficients of
  `ι(L)` have growth `≤ B`;
* **`euler_dom_of_rat`**: the Euler factor domination `euler_dom` with the growth hypothesis replaced by this.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Rankin

noncomputable section

open scoped ComplexOrder

theorem reverse_X_sub_C' (a : ℂ) :
    (Polynomial.X - Polynomial.C a : Polynomial ℂ).reverse = 1 - Polynomial.C a * Polynomial.X := by
  have hX : (Polynomial.X : Polynomial ℂ).reverse = 1 := by
    have := Polynomial.reverse_X_mul (Polynomial.C (1 : ℂ))
    rwa [Polynomial.reverse_C, Polynomial.C_1, mul_one] at this
  have h1 : (Polynomial.X - Polynomial.C a : Polynomial ℂ) = Polynomial.X + Polynomial.C (-a) := by
    rw [Polynomial.C_neg, sub_eq_add_neg]
  rw [h1, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one, hX, Polynomial.C_neg, neg_mul,
    ← sub_eq_add_neg]

theorem reverse_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun a => Polynomial.X - Polynomial.C a).prod).reverse =
      (s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
      ih, reverse_X_sub_C']

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℂ`: `det(1 - B X) = Π_(γ ∈ roots of charpoly B) (1 - γ X)`. -/
theorem charpolyRev_eq_prod (B : Matrix n n ℂ) :
    B.charpolyRev = (B.charpoly.roots.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  have h := (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic B)
  rw [← Matrix.reverse_charpoly]
  conv_lhs => rw [h]
  exact reverse_prod_X_sub_C _

theorem charpolyRev_map {E K : Type*} [Field E] [Field K] (ι : E →+* K) (A : Matrix n n E) :
    A.charpolyRev.map ι = (A.map ι).charpolyRev := by
  unfold Matrix.charpolyRev
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

theorem coe_prod_one_sub (s : Multiset ℂ) :
    (((s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod : Polynomial ℂ) : PowerSeries ℂ) =
      (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, ih, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X]

section Map

variable {E : Type*} [Field E] (ι : E →+* ℂ)

theorem map_derivative (L : PowerSeries E) :
    PowerSeries.derivative ℂ (PowerSeries.map ι L) = PowerSeries.map ι (PowerSeries.derivative E L) := by
  ext k
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

theorem map_ode {L : PowerSeries E} {N : ℕ → E}
    (hL : PowerSeries.derivative E L = L * PowerSeries.mk fun k => N (k + 1)) :
    PowerSeries.derivative ℂ (PowerSeries.map ι L) =
      PowerSeries.map ι L * PowerSeries.mk fun k => ι (N (k + 1)) := by
  rw [map_derivative, hL, map_mul]
  congr 1

theorem constantCoeff_map_eq_one {L : PowerSeries E} (hL0 : PowerSeries.constantCoeff L = 1) :
    PowerSeries.constantCoeff (PowerSeries.map ι L) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, map_one]

variable {n1 n2 : Type*} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]

/-- The rationality identity after `ι`, with `det(1 - F X | H²)` split into linear factors over `ℂ`. -/
theorem map_rat (A1 : Matrix n1 n1 E) (A2 : Matrix n2 n2 E) {L : PowerSeries E}
    (h : L * (A2.charpolyRev : PowerSeries E) = A1.charpolyRev) :
    PowerSeries.map ι L * ((A2.map ι).charpoly.roots.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod =
      ((A1.map ι).charpolyRev : PowerSeries ℂ) := by
  have h' := congrArg (PowerSeries.map ι) h
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, charpolyRev_map, charpolyRev_map,
    charpolyRev_eq_prod (A2.map ι), coe_prod_one_sub] at h'
  exact h'

theorem isEigM_of_mem_roots (A : Matrix n n E) {γ : ℂ} (hγ : γ ∈ (A.map ι).charpoly.roots) : IsEigM ι A γ := by
  unfold IsEigM
  rw [← Matrix.charpoly_map]
  exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hγ

/-- **Growth from rationality**: if `L · det(1 - A2 X) = det(1 - A1 X)` over `E` and every `ι`-eigenvalue of `A2`
(Frobenius on `H²_c`) has norm `≤ B`, then the coefficients of `ι(L)` have growth `≤ B`. -/
theorem growthLE_of_rat (A1 : Matrix n1 n1 E) (A2 : Matrix n2 n2 E) {L : PowerSeries E}
    (h : L * (A2.charpolyRev : PowerSeries E) = A1.charpolyRev) {B : ℝ} (hB : 0 < B)
    (hA2 : ∀ γ : ℂ, IsEigM ι A2 γ → ‖γ‖ ≤ B) :
    GrowthLE (fun k => PowerSeries.coeff k (PowerSeries.map ι L)) B :=
  growthLE_of_mul_prod _ hB (fun γ hγ => hA2 γ (isEigM_of_mem_roots ι A2 hγ)) (growthLE_poly _ hB)
    (map_rat ι A1 A2 h)

end Map

end

end Rankin
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Pure =====
section

/-!
# S4-RankinFamily, file Pure: K8a duality turns "one absolute value" into weight `Q` (K10)

A matrix `M ∈ GL_n(ℂ)` (a geometric Frobenius pushed to `ℂ`) with **K8a data** (`K8aMat M Q`: a matrix `M'` with
`charpoly M' = charpoly (Q • M⁻¹)` and `tr M'^k = conj (tr M^k)`, S4-Degeneration):
* `tr M · tr M⁻¹` is real and `≥ 0` (**`trace_mul_trace_inv_nonneg`**, from `trace_kron_dual`);
* if all eigenvalues of `M` have the same absolute value, each has `‖α‖² = Q` (**`norm_sq_eq_of_k8a`**), by
  comparing the growth of the power sums of `M` and `M⁻¹` (`ExpSum.multiset_norm_le_of_powerSum_isBigO`).
Also the small eigenvalue facts `isEigM_id_iff`, `isEigM_id_inv` used by file Main.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Filter Asymptotics
open scoped Matrix ComplexConjugate

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Rankin WeightDrop Degeneration

section Eig

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem isEigM_id_iff (A : Matrix n n ℂ) (μ : ℂ) : IsEigM (RingHom.id ℂ) A μ ↔ μ ∈ A.charpoly.roots := by
  rw [IsEigM, Polynomial.map_id, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero]

theorem isEigM_id_inv {A B : Matrix n n ℂ} (hBA : B * A = 1) {β : ℂ} (h : IsEigM (RingHom.id ℂ) A β) :
    β ≠ 0 ∧ IsEigM (RingHom.id ℂ) B β⁻¹ := by
  rw [isEigM_iff] at h
  obtain ⟨v, hv0, hv⟩ := h
  rw [show A.map (RingHom.id ℂ) = A from Matrix.map_id' A] at hv
  have h1 : β • (B *ᵥ v) = v := by
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hβ : β ≠ 0 := fun h0 => hv0 (by rw [← h1, h0, zero_smul])
  refine ⟨hβ, (isEigM_iff _ _ _).2 ⟨v, hv0, ?_⟩⟩
  rw [show B.map (RingHom.id ℂ) = B from Matrix.map_id' B]
  calc B *ᵥ v = β⁻¹ • (β • (B *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
    _ = β⁻¹ • v := by rw [h1]

/-- Roots of `charpoly A` and of `charpoly B` for `B A = 1` are inverse to each other. -/
theorem inv_mem_roots {A B : Matrix n n ℂ} (hBA : B * A = 1) {β : ℂ} (h : β ∈ A.charpoly.roots) :
    β ≠ 0 ∧ β⁻¹ ∈ B.charpoly.roots := by
  obtain ⟨h0, h1⟩ := isEigM_id_inv hBA ((isEigM_id_iff A β).2 h)
  exact ⟨h0, (isEigM_id_iff B _).1 h1⟩

end Eig

section Pure

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **K8a data** of `M` with weight constant `Q` (S4-Degeneration's `k8b_hreal` / `trace_kron_dual` input). -/
def K8aMat (M : Matrix n n ℂ) (Q : ℝ) : Prop :=
  ∃ M' : Matrix n n ℂ, M'.charpoly = ((Q : ℂ) • M⁻¹).charpoly ∧
    ∀ k, 1 ≤ k → (M' ^ k).trace = conj ((M ^ k).trace)

theorem trace_mul_trace_inv_nonneg {M : Matrix n n ℂ} {Q : ℝ} (hQ : 0 < Q) (h : K8aMat M Q) :
    ∃ r : ℝ, 0 ≤ r ∧ M.trace * (M⁻¹).trace = (r : ℂ) := by
  obtain ⟨M', hdual, hconj⟩ := h
  refine ⟨Complex.normSq M.trace / Q, div_nonneg (Complex.normSq_nonneg _) hQ.le, ?_⟩
  rw [← trace_kron_dual M M' hQ hdual hconj, Matrix.trace_kronecker, Matrix.trace_transpose]

theorem norm_powerSum_le (A : Multiset ℂ) {c : ℝ} (hc : ∀ x ∈ A, ‖x‖ ≤ c) (m : ℕ) :
    ‖(A.map (· ^ m)).sum‖ ≤ (Multiset.card A : ℝ) * c ^ m := by
  calc ‖(A.map (· ^ m)).sum‖ ≤ ((A.map (· ^ m)).map norm).sum := norm_multiset_sum_le _
    _ ≤ Multiset.card ((A.map (· ^ m)).map norm) • c ^ m := by
        refine Multiset.sum_le_card_nsmul _ _ fun y hy => ?_
        rw [Multiset.map_map] at hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        rw [Function.comp_apply, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hc x hx) m
    _ = (Multiset.card A : ℝ) * c ^ m := by rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul]

theorem isBigO_of_norm_powerSum_le (A : Multiset ℂ) {c : ℝ} (hc : 0 ≤ c) (C : ℝ)
    (h : ∀ m, 1 ≤ m → ‖(A.map (· ^ m)).sum‖ ≤ C * c ^ m) :
    (fun m : ℕ => (A.map (· ^ m)).sum) =O[atTop] (fun m : ℕ => c ^ m) := by
  refine IsBigO.of_bound C (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  rw [Real.norm_of_nonneg (pow_nonneg hc m)]
  exact h m hm

/-- **Weight from K8a**: if all eigenvalues of an invertible `M` with K8a data have the same absolute value,
each has `‖α‖² = Q`. -/
theorem norm_sq_eq_of_k8a {M : Matrix n n ℂ} {Q : ℝ} (hQ : 0 < Q) (h : K8aMat M Q) (hM : IsUnit M.det)
    (hsame : ∀ α ∈ M.charpoly.roots, ∀ β ∈ M.charpoly.roots, ‖α‖ ≤ ‖β‖) :
    ∀ α ∈ M.charpoly.roots, ‖α‖ ^ 2 = Q := by
  obtain ⟨M', hdual, hconj⟩ := h
  have hMi : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hiM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  intro α hα
  set R := ‖α‖ with hR
  have hα0 := (inv_mem_roots hMi hα).1
  have hRpos : 0 < R := norm_pos_iff.2 hα0
  have hA : ∀ x ∈ M.charpoly.roots, ‖x‖ = R := fun x hx => le_antisymm (hsame x hx α hα) (hsame α hα x hx)
  have hB : ∀ γ ∈ (M⁻¹).charpoly.roots, ‖γ‖ = R⁻¹ := by
    intro γ hγ
    obtain ⟨hγ0, hγ'⟩ := inv_mem_roots hiM hγ
    rw [← hA _ hγ', norm_inv, inv_inv]
  -- traces of powers of `M⁻¹` through the dual
  have htr : ∀ m, 1 ≤ m → ((M⁻¹).charpoly.roots.map (· ^ m)).sum =
      conj ((M.charpoly.roots.map (· ^ m)).sum) * ((Q⁻¹ : ℝ) : ℂ) ^ m := by
    intro m hm
    rw [← trace_pow_eq_sum_roots_C _ m hm, ← trace_pow_eq_sum_roots_C _ m hm, ← Matrix.trace_transpose,
      Matrix.transpose_pow, trace_dual_pow M M' hQ.ne' hdual hconj m hm]
  have hnorm : ∀ m, 1 ≤ m → ‖((M⁻¹).charpoly.roots.map (· ^ m)).sum‖ =
      ‖(M.charpoly.roots.map (· ^ m)).sum‖ * (Q⁻¹) ^ m := by
    intro m hm
    rw [htr m hm, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hQ.le)]
  -- `Q ≤ R²`: the power sums of `M⁻¹` grow at most like `(R / Q)^m`
  have h1 : ∀ γ ∈ (M⁻¹).charpoly.roots, ‖γ‖ ≤ R / Q := by
    refine ExpSum.multiset_norm_le_of_powerSum_isBigO _ (div_nonneg hRpos.le hQ.le)
      (isBigO_of_norm_powerSum_le _ (div_nonneg hRpos.le hQ.le) (Multiset.card M.charpoly.roots : ℝ) fun m hm => ?_)
    rw [hnorm m hm, div_pow, div_eq_mul_inv, ← inv_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_powerSum_le _ (fun x hx => (hA x hx).le) m)
      (pow_nonneg (inv_nonneg.2 hQ.le) m)
  -- `R² ≤ Q`: the power sums of `M` grow at most like `(Q / R)^m`
  have h2 : ∀ x ∈ M.charpoly.roots, ‖x‖ ≤ Q / R := by
    refine ExpSum.multiset_norm_le_of_powerSum_isBigO _ (div_nonneg hQ.le hRpos.le)
      (isBigO_of_norm_powerSum_le _ (div_nonneg hQ.le hRpos.le) (Multiset.card (M⁻¹).charpoly.roots : ℝ)
        fun m hm => ?_)
    have e := hnorm m hm
    have hQm : (0 : ℝ) < Q ^ m := pow_pos hQ m
    have e2 : ‖(M.charpoly.roots.map (· ^ m)).sum‖ = ‖((M⁻¹).charpoly.roots.map (· ^ m)).sum‖ * Q ^ m := by
      rw [e, mul_assoc, ← mul_pow, inv_mul_cancel₀ hQ.ne', one_pow, mul_one]
    rw [e2, div_pow, div_eq_mul_inv, ← inv_pow, mul_comm (Q ^ m), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hQm.le
    have := norm_powerSum_le _ (fun γ hγ => (hB γ hγ).le) m
    rwa [inv_pow] at this ⊢
  have hβ := (inv_mem_roots hMi hα).2
  have i1 := h1 _ hβ
  have i2 := h2 α hα
  rw [norm_inv, ← hR] at i1
  rw [← hR] at i2
  have a1 : Q ≤ R ^ 2 := by
    rw [inv_le_comm₀ hRpos (div_pos hRpos hQ), inv_div, div_le_iff₀ hRpos] at i1
    nlinarith
  have a2 : R ^ 2 ≤ Q := by
    rw [le_div_iff₀ hRpos] at i2
    nlinarith
  exact le_antisymm a2 a1

end Pure

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Main =====
section

/-!
# S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)

Katz pp. 23-26 on a curve `U = Spec Rfin` over `𝔽_q`: `F` a lisse `O`-tower, `GeomMono` for the Zariski closure of
its geometric monodromy in `GL_d(Ω)` (so `H²_c((F ⊗ F^∨)^{⊗2a})` is pure of weight 2, `H2Ad`), and real nonnegative
traces of `F ⊗ F^∨` at all Frobenii (`PosTr`, K8b). Then for a Frobenius `σ0` at a point of degree `d0`, Rankin's
argument (Positive Coefficient Lemma, domination of one Euler factor by `L(U, (F ⊗ F^∨)^{⊗2a})^{d0}`, `a → ∞`) gives
`‖α / β‖ ≤ 1` for all eigenvalues `α, β` of `F(σ0⁻¹)`: **`rankin_curve`**, all eigenvalues have the same absolute
value.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial PowerSeries
open scoped Matrix ComplexOrder

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz Rankin WeightDrop SpaceFillB AlgGrpA

section Series

theorem growthLE_pow {f : PowerSeries ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : GrowthLE (fun n => coeff n f) B) (j : ℕ) :
    GrowthLE (fun n => coeff n (f ^ (j + 1))) B := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [pow_succ]; exact growthLE_mul hB ih hf

end Series

section Curve

end Curve

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_PureC =====
section

/-!
# S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)

On a curve `U = Spec Rfin` over `𝔽_q`: if `F(σ⁻¹)` satisfies K8a (`K8aMat`, Q = q^m) at every Frobenius `σ` of
every point of degree `m` (`K8aCurve`), then the traces of `F ⊗ F^∨` are real and nonnegative (`posTr_of_k8a`), and
with `GeomMono` Rankin's argument (`rankin_curve`) gives **`pure_curve`**: `‖α‖² = q^{d0}` for every eigenvalue
`α` of `F(σ0⁻¹)` at a point of degree `d0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillB AlgGrpA

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

theorem map_F0inf_inv_mul {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (ι' : O →+* ℂ) (σ : Pi1 (Rfin Fq K) K) :
    (F0inf F σ).map ι' * (F0inf F σ⁻¹).map ι' = 1 := by
  rw [← Matrix.map_mul, ← F0inf_mul, mul_inv_cancel, F0inf_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem map_F0inf_inv_inv {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (ι' : O →+* ℂ) (σ : Pi1 (Rfin Fq K) K) :
    ((F0inf F σ⁻¹).map ι')⁻¹ = (F0inf F σ).map ι' :=
  Matrix.inv_eq_left_inv (map_F0inf_inv_mul Fq K F ι' σ)

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_SpaceFill_B_Cor7 =====
section

/-!
# S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**

For a lisse `O`-sheaf `F` on `A²` over `𝔽_q` (a `RepTower T (Pi1 𝔽_q[x][y] (F2 𝔽_q)) d`, `PinkTower T l`) and
`F|C_r = resCn F hr`, its pullback along `i : C_r → A²`, `C_r : y^(q^r) - y = x (x^(q^r) - x)`:
there are `r0` and `N > 0` such that for every `r ≥ r0` with `N ∣ r`
* `spaceFill_geo_eq_tower`: `F|C_r` and `F` have the same geometric monodromy group in `GL_d(O)`;
* `Ggeom_resCn`: the same Zariski closures `Ggeom` in `GL_d(E)`, for every field `E` over `O`;
* `katz_cor7`: if moreover `F(π₁(A²)) ⊆ Ggeom(F)` then `F|C_r(π₁(C_r)) ⊆ Ggeom(F|C_r)`.
"`r` large and divisible" is Gabber's correction to the statement of 1999.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped MatrixGroups

noncomputable section

namespace RamanujanPetersson.SpaceFillB

open RamanujanPetersson Lefschetz GalCover CurveCoh AlgGrpA Polynomial

section Geo

variable {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
  {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The image of `GL_d(O)` in `GL_d(E)`. -/
def glE (d : ℕ) (O : Type) [CommRing O] (E : Type*) [Field E] [Algebra O E] : GL (Fin d) O →* GL (Fin d) E :=
  Matrix.GeneralLinearGroup.map (algebraMap O E)

theorem glE_val (E : Type*) [Field E] [Algebra O E] (g : GL (Fin d) O) :
    ((glE d O E g : GL (Fin d) E) : Matrix (Fin d) (Fin d) E) = (g : Matrix (Fin d) (Fin d) O).map (algebraMap O E) := rfl

/-- The **geometric monodromy group** `Ggeom(F) ≤ GL_d(E)`: the Zariski closure of the image of `π₁^geo`. -/
def Ggeom (E : Type*) [Field E] [Algebra O E] (F : RepTower T (Pi1 A K) d) (q : ℕ) : Subgroup (GL (Fin d) E) :=
  zclosure (((pi1geo A K q).map (towerGL F)).map (glE d O E))

end Geo

section Cn

end Cn

end RamanujanPetersson.SpaceFillB

end


end

-- ===== S4.Def_RP_RankinFamily_ChartF =====
section

/-!
# S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)

* `pi1Congr_symm_apply'`: `(pi1Congr h).symm σ = pi1Congr h.symm σ`;
* `isFrobPt_toBCn` / `isFrobPt_toRfin`: Frobenius points move between the charts `B_r` and `Rfin 𝔽_q L_r` along
  `eRfin` and `cgC`;
* `resC F`: `F` restricted to `C_r` on the chart `Rfin 𝔽_q L_r` (`F0inf_resC`);
* `map_glΩ_resC`, `map_glΩ_eq_of_map_towerGL_eq`: the geometric monodromy images agree.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz SpaceFillB

section Congr

end Congr

section Tower

variable {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}

theorem map_glΩ_eq_of_map_towerGL_eq {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (F : RepTower T G d) (F' : RepTower T G' d)
    (H : Subgroup G) (H' : Subgroup G') (h : H.map (towerGL F) = H'.map (towerGL F'))
    (Ω : Type) [Field Ω] [Algebra O Ω] : H.map (glΩ F Ω) = H'.map (glΩ F' Ω) := by
  rw [glΩ, glΩ, ← Subgroup.map_map, ← Subgroup.map_map, h]

end Tower

section Res

end Res

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_A2 =====
section

/-!
# S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)

* `charpoly_F0inf_eq_of_conj`: elements conjugate at every level of the tower have one characteristic polynomial;
* `pow_mem_roots_charpoly`: `α` an eigenvalue of `M` gives `α^k` one of `M^k`;
* `mem_ptSet_Cr`: a point of `A²` over `𝔽_{q^r}` (in `L̄_r`) gives a point of `C_r` (chart `Rfin`) of degree `r`;
* **`pure_A2`** (Katz pp. 23-26 with the space-filling curves): under `GeomMono` (the one named hypothesis on the
  geometric monodromy) and pointwise K8a on `A²`, every eigenvalue `α` of `F(σ⁻¹)` at a Frobenius `σ` of a point of
  degree `m` has `‖α‖² = q^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillB AlgGrpA Rankin

theorem charpoly_F0inf_eq_of_conj {O : Type} [CommRing O] {T : CoeffTower O} {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ} (F : RepTower T G d) (g h : G)
    (hc : ∀ n, ∃ c : Matrix.GeneralLinearGroup (Fin d) (T.Λ n), c * levelGL F n g * c⁻¹ = levelGL F n h) :
    (F0inf F g).charpoly = (F0inf F h).charpoly := by
  ext i
  refine T.ext _ _ fun n => ?_
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map, F0inf_map,
    F0inf_map]
  obtain ⟨c, hc⟩ := hc n
  rw [← hc, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem pow_mem_roots_charpoly {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {α : ℂ}
    (hα : α ∈ M.charpoly.roots) (k : ℕ) : α ^ k ∈ (M ^ k).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] at hα ⊢
  obtain ⟨v, hv, hMv⟩ := (root_charpoly_iff M α).1 hα
  refine (root_charpoly_iff (M ^ k) (α ^ k)).2 ⟨v, hv, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

end

end RankinFamily
end RamanujanPetersson


end


