-- Prove2me | Definitions.hex_2b.hex_b3.Def_RPLib_FX_Lisse2D_106
-- name    : RPLib_FX_Lisse2D_106
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:27:44.645078+00:00
-- url     : https://prove2.me/theorems/2bb30b9f-6ad6-5e17-aa31-ba9924621906
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 106
-- statement:
--   File 106 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
--   * `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4f.hex_ce.Def_RPLib_FX_Lisse2D_104

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 106

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
* `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
-/

set_option autoImplicit false

-- ===== S3.RR_B =====
section

/-!
# Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem

Abstract setting of part A (`RamanujanPetersson.RR.Data` with `Data.Axioms`).  Following
Stichtenoth ch. 1.4-1.5 (with `Fq`-dimensions and `Fq`-degrees; `ℓ 0 = [k : Fq]` for the full
constant field `k`, so the classical statements are the case `ℓ 0 = 1`):

* `ell_eq_zero_of_degD_neg`, `defect_le` (Riemann's bound), `gamma = max_D (deg D - ℓ D)`;
* `rI_adeles`: `[A : A(D) + F] = q ^ iota D` with `iota D = ℓ D - deg D + γ`; `genus = iota 0`;
* Weil differentials `Omega D` (linear forms on the adeles vanishing on `A(D) + F`), the `F`-action
  `wsmul`, `finrank_Omega : dim Ω(D) = iota D`, one-dimensionality over `F`
  (`exists_eq_wsmul`, `exists_weilDiff_ne_zero`), the divisor of a differential (`exists_divisor`);
* `riemannRoch`: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` for a canonical divisor `W`, and the
  corollaries `ell_canonical`, `degD_canonical`, `ell_eq_of_large_degD`, `ell_le_degD_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

section General

/-! ### Definitions -/

/-! ### Weil differentials -/

end General

/-! ### Results under the axioms -/

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] [Fintype Fq] {d : Data Fq F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- **Riemann-Roch**: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` (`ℓ 0 = 1` for constant field `Fq`). -/
theorem riemannRoch (hd : d.Axioms) {W : ι →₀ ℤ} (hW : d.IsCanonical W) (D : ι →₀ ℤ) :
    (d.ell D : ℤ) - d.ell (W - D) = d.degD D + d.ell 0 - d.genus := by
  have h1 := iota_eq_ell hd hW D
  have h2 := iota_eq hd D
  have h3 := genus_eq hd
  rw [h1] at h2
  linarith

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_Good =====
section

/-!
# S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`

`NuData K F d` fixes, for `N = d + g`: an effective divisor `Hn` at infinity of degree `N`, a basis `h` of
`V_N = L(Hn) ∩ B`, test elements `χ`, an index `l0`, functionals `lam P'` killing `L(Hn - P')`, a divisor `H` at infinity
with elements `e_1..e_N ∈ L(H)`, and `w0 ∈ B`. The element `good ∈ Sym^d(B)` is the product of the
kernel coordinate `l0`, the `lam` values, `Δ_1` and the resultant of `Δ_{X - w0}` with its derivative.
At a point `y` of `Sym^d` with `y good ≠ 0`, the section `s = sec y` (the kernel line of `L(Hn - A)`)
has exact pole divisor `Hn` and `N` simple zeros, among them the `d` distinct points of `A`
(`zero_spec`, `map_det`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

end Abs

section Good

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

/-- `Δ_1` for `L_w`, an element of `Sym^d(B)`. -/
noncomputable def pres (w : Places.Rfin K F) : SymRing K (Places.Rfin K F) d :=
  famPres (kerVec K D.χ D.h) D.h (D.hhL w) (D.α w) (D.β w) (D.he w)

/-- `Δ_{X - w}`, a polynomial over `Sym^d(B)`. -/
noncomputable def det (w : Places.Rfin K F) : (SymRing K (Places.Rfin K F) d)[X] :=
  famDet (kerVec K D.χ D.h) D.h (D.hhL w) (D.α w) (D.β w) (D.he w) w (D.hw w)

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Sections through a closed point** (input of `exists_role`). -/
theorem exists_secP (φ0 : Rfin K F →ₐ[K] K) : ∃ g : Rfin K F, g ≠ 0 ∧ φ0 g = 0 ∧ ∃ a : K[X], a ≠ 0 ∧ ∃ N : ℕ,
    ∀ Λ : Finset K, (∀ c ∈ Λ, a.eval c ≠ 0) → N ≤ Λ.card →
      ExactPoleH (secOf g Λ) (poleDiv (K := K) (incB K F (secOf g Λ))) ∧
        ∀ φ, Places.cnt (ptP φ) (secOf g Λ) ≤ 1 := by
  obtain ⟨g, hg0, hφ0, hg1⟩ := exists_simple φ0
  exact ⟨g, hg0, hφ0, exists_secOf hg0 hg1⟩

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Stab =====
section

/-!
# Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)

* `ell_add_single_le`: `ℓ(D + P) ≤ ℓ(D) + 1`;
* `card_le_ell`, `exists_ell_zero`, `exists_ell_one`: for `deg B = 0` and `ℓ(B) = 0` there is a `g`-set `C` of
  distinct points with `ℓ(B + Zdiv C) = 1` (greedy choice, as in `JacLaw_GenNS`, twisted by `B`);
* `exists_eq_of_ell_one`: if `ℓ(D) = 1`, the class of `D` contains exactly one effective divisor;
* **`mem_PrincK_of_stab`**: if `deg B = 0` and `Zdiv S + B` is equivalent to an effective divisor for every
  `(g-1)`-set `S`, then `B` is principal (each point `P` of `C` lies on the unique effective `D'' ~ B + Zdiv C`,
  so `D'' = Zdiv C`).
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

section Stab

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Trivial stabiliser, divisor form**: if `deg B = 0` and `Zdiv S + B` is equivalent to an effective divisor for
every `(g-1)`-set `S` of distinct points, then `B` is principal. -/
theorem mem_PrincK_of_stab (hg : 0 < genusFK K F) (B : Places.Divisor K F) (hd : B.deg = 0)
    (hstab : ∀ S : Finset (Rfin K F →ₐ[K] K), S.card = n0 K F →
      ∃ E : Places.Divisor K F, 0 ≤ E ∧ clsK K F E = clsK K F (Zdiv S + B)) :
    B ∈ PrincK K F := by
  by_cases hB : ellFK K F B = 0
  swap
  · have hne : LFK K F B ≠ ⊥ := by
      intro h
      apply hB
      rw [ellFK_def, h, finrank_bot]
    obtain ⟨f, hfL, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hz := eq_zero_of_nonneg_of_deg ((mem_LFK hf).1 hfL)
      (by rw [PlacesK.Divisor.deg_add, PlacesK.deg_div hf, hd, add_zero])
    exact ⟨f⁻¹, inv_ne_zero hf, by rw [divK_inv K hf]; exact (eq_neg_of_add_eq_zero_right hz).symm⟩
  obtain ⟨C, hCc, hC1⟩ := exists_ell_one hg B hB hd
  obtain ⟨f0, hf0, hpos, huniq⟩ := exists_eq_of_ell_one hC1
  have hpt : ∀ φ ∈ C, 1 ≤ (PlacesK.div f0 + (B + Zdiv C) : Places.Divisor K F) (Sum.inl (ptP φ)) := by
    intro φ hφ
    have hS : (C.erase φ).card = n0 K F := by
      rw [Finset.card_erase_of_mem hφ, hCc]
    obtain ⟨E, hE, hcl⟩ := hstab _ hS
    have hZ : Zdiv C = Zdiv (C.erase φ) + Finsupp.single (Sum.inl (ptP φ)) 1 := by
      conv_lhs => rw [← Finset.insert_erase hφ]
      exact Zdiv_insert (Finset.notMem_erase φ _)
    have hcls : clsK K F (E + Finsupp.single (Sum.inl (ptP φ)) 1) = clsK K F (B + Zdiv C) := by
      rw [hZ, show B + (Zdiv (C.erase φ) + Finsupp.single (Sum.inl (ptP φ)) 1) =
        (Zdiv (C.erase φ) + B) + Finsupp.single (Sum.inl (ptP φ)) 1 by abel,
        clsK_add (K := K) (F := F) E, clsK_add (K := K) (F := F) (Zdiv (C.erase φ) + B), hcl]
    have hE' := huniq _ (add_nonneg hE (Finsupp.single_nonneg.2 zero_le_one)) hcls
    rw [← hE', Finsupp.add_apply, Finsupp.single_eq_same]
    have := Finsupp.le_def.1 hE (Sum.inl (ptP φ))
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have hge : Zdiv C ≤ PlacesK.div f0 + (B + Zdiv C) := by
    rw [Finsupp.le_def]
    intro v
    by_cases hv : ∃ φ ∈ C, v = Sum.inl (ptP φ)
    · obtain ⟨φ, hφ, rfl⟩ := hv
      rw [Zdiv_inl_ptP, if_pos hφ]
      exact hpt φ hφ
    · have h0 : Zdiv C v = 0 := by
        rw [Zdiv, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun φ hφ => ?_
        rw [Finsupp.single_apply, if_neg]
        exact fun h => hv ⟨φ, hφ, h.symm⟩
      rw [h0]
      exact Finsupp.le_def.1 hpos v
  have h0 : 0 ≤ PlacesK.div f0 + B := by
    have := sub_nonneg.2 hge
    rwa [show PlacesK.div f0 + (B + Zdiv C) - Zdiv C = PlacesK.div f0 + B by abel] at this
  have hz := eq_zero_of_nonneg_of_deg h0 (by rw [PlacesK.Divisor.deg_add, PlacesK.deg_div hf0, hd, add_zero])
  exact ⟨f0⁻¹, inv_ne_zero hf0, by rw [divK_inv K hf0]; exact (eq_neg_of_add_eq_zero_right hz).symm⟩

end Stab

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_Lefschetz_CurveTr2 =====
section

/-!
# S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`

* `trace_cover_eq`: `Tr(F^m | H¹_c(E))` (true Frobenius data of `E`) equals the trace on `H¹_c(Γ ∩ H; Λ)`
  (`H = range thetaE`) with the Frobenius data `rangeElt`/`geoLift` of the Shapiro setting;
* **`trace_cover_sub`**: inside any ambient `G' = H·Γ`, `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` with the true
  Frobenius data of `U` at `thetaE ψ` equals `Tr(F^m | H¹_c(E))` with the true data of `E` at `ψ`
  (stated with the trace definitions `trH1Sub` / `trH1E`).

Big intermediate statements are `private` and the headline is stated through `def`s: the olean export step
(`LibrarySuggestions` symbol frequencies) folds over the type of every public theorem, and on the unwrapped
statements of this file it ran for hours (session 16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section BdryTr

end BdryTr

section CurveTr2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- The transport `h1cTr` along `eE` turns the Frobenius of `E` into the Shapiro-side Frobenius. -/
private theorem h1cTr_frob_cover (N : ℕ) (ψ : Pi1 (Rfin (Kc Fq E) E) E)
    (x : H1c (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N))
      (pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) (bdryInf (Kc Fq E) E).inertia) :
    h1cTr (intwE Fq K E hE N) (intwIE Fq K E hE)
      (frobH1c (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N))
        (pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) (bdryInf (Kc Fq E) E).inertia ψ
        (trueTau (bdryInf (Kc Fq E) E) ψ) (trueH (bdryInf (Kc Fq E) E) ψ)
        (trueCompat (bdryInf (Kc Fq E) E) ψ) x) =
    frobH1c (Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) (bdJE Fq K E hE)
      (rangeElt (thetaE Fq K E hE) ψ) (trueTau (bdryInf (Kc Fq E) E) ψ)
      (geoLift (thetaE Fq K E hE) (thetaE_mem_pi1geo_iff Fq K E hE) (trueH (bdryInf (Kc Fq E) E) ψ))
      (bdryCompat_geoLift Fq K E hE ψ)
      (h1cTr (intwE Fq K E hE N) (intwIE Fq K E hE) x) :=
  (h1cTr_frob (intwE Fq K E hE N) (intwIE Fq K E hE) (thEq Fq K E hE) (fun _ => rfl) ψ rfl
    (trueTau (bdryInf (Kc Fq E) E) ψ) (trueH (bdryInf (Kc Fq E) E) ψ) (trueCompat (bdryInf (Kc Fq E) E) ψ)
    (bdryCompat_eE Fq K E hE ψ) x).trans
  (congrFun (congrArg DFunLike.coe (frobH1c_congr
    (Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N))
    (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) (bdJE Fq K E hE)
    (thEq_eq_rangeElt Fq K E hE ψ) rfl (eE_eq_geoLift Fq K E hE (trueH (bdryInf (Kc Fq E) E) ψ))
    (bdryCompat_eE Fq K E hE ψ)
    (bdryCompat_geoLift Fq K E hE ψ))) _)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- `Tr(F^m | H¹_c(E))` (true Frobenius data of `E` at `ψ`) is the trace on `H¹_c(Γ ∩ H; Λ)` with the
Shapiro-side data `rangeElt`/`geoLift`. -/
def trace_cover_eq (N : ℕ) (ψ : Pi1 (Rfin (Kc Fq E) E) E) (m : ℕ) :
    LinearMap.trace (ZMod N) _ (frobH1c (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N))
      (pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) (bdryInf (Kc Fq E) E).inertia ψ
      (trueTau (bdryInf (Kc Fq E) E) ψ) (trueH (bdryInf (Kc Fq E) E) ψ)
      (trueCompat (bdryInf (Kc Fq E) E) ψ) ^ m) =
    LinearMap.trace (ZMod N) _ (frobH1c (Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) (bdJE Fq K E hE)
      (rangeElt (thetaE Fq K E hE) ψ) (trueTau (bdryInf (Kc Fq E) E) ψ)
      (geoLift (thetaE Fq K E hE) (thetaE_mem_pi1geo_iff Fq K E hE) (trueH (bdryInf (Kc Fq E) E) ψ))
      (bdryCompat_geoLift Fq K E hE ψ) ^ m) :=
  trace_pow_eq_of_comm (h1cTr (intwE Fq K E hE N) (intwIE Fq K E hE)) _ _ (h1cTr_frob_cover Fq K E hE N ψ) m

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **L4i2**: inside an ambient `G' = H·Γ` (`H = range thetaE`), the Frobenius trace on
`H¹_c(Γ ∩ G'; Ind_H^{G'} Λ)` with the true data of `U` at `thetaE ψ` is the trace on `H¹_c(E)` with the
true data of `E` at `ψ`. -/
theorem trace_cover_sub (N : ℕ) {G' : Subgroup (Pi1 (Rfin Fq K) K)}
    (hΓ : pi1geo (Rfin Fq K) K (Fintype.card Fq) ≤ G') (hH : (thetaE Fq K E hE).range ≤ G')
    (hcov' : ∀ x ∈ G', ∃ a ∈ (thetaE Fq K E hE).range, ∃ b ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x = a * b)
    (R : CosetReps (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range)
    (ψ : Pi1 (Rfin (Kc Fq E) E) E) (m : ℕ) :
    trH1Sub Fq K E hE N hΓ hH ψ m = trH1E Fq K E N ψ m := by
  have h1 := trace_shapiro_sub (Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)) hΓ hH
    (shap_inertiaLift Fq K E hE) (shap_dCover Fq K E hE hq he) (shap_dDisj Fq K E hE) R hcov'
    (isOpen_range_thetaE Fq K E hE) (rangeElt (thetaE Fq K E hE) ψ) _ _
    (trueCompat (bdryInf Fq K) (thetaE Fq K E hE ψ)) _ _
    (bdryCompat_geoLift Fq K E hE ψ)
    (gen_frobMatch (bdryInf Fq K) (bdryInf (Kc Fq E) E) (chartE Fq K E hE).symm (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (thetaE Fq K E hE) (fun σ x => chartE_symm_smul Fq K E hE σ x)
      (thetaE_mem_pi1geo_iff Fq K E hE)
      (hstabD_of (bdryInf Fq K) (fun _ => Iff.rfl) (stab_mem_inertia_K Fq K hq he)) ψ
      (frobSpec_true (bdryInf Fq K) (thetaE Fq K E hE ψ)) (frobSpec_true (bdryInf (Kc Fq E) E) ψ)) m
  have h2 := trace_cover_eq Fq K E hE N ψ m
  unfold trH1Sub trH1E
  with_reducible_and_instances exact h1.trans h2.symm

end CurveTr2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_LineBC =====
section

/-!
# S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`

* `bcbcIso`: the iterated base change `(c ×_B S) ×_S Y` and `c ×_B Y` are isomorphic compactification data;
* **`lineBcIso`**: for a family `F` on `A¹_T × S` and a line `g : A¹_s ⟶ S` over `K`,
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along `bcbcIso`);
* `hcIsoOfIso`: `H^n_c` along an isomorphism of sheaves;
* **`fovLine_bc`**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` whenever `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`
  (FOV-LINE for `lineSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

universe u

section BcBc

end BcBc

section Line

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)

include p hl hΛ in
/-- **FOV-LINE along a line**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` when `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`. -/
theorem fovLine_bc (hL : LpsiLin K Λ ψ) (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (P l' : Γ(A1 K, ⊤))
    (M : EtSh Λ (A1 K)) (hMl : IsLisse Λ M)
    (hM : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M)))
    (e : (pull (lineMap K gS g hg) Λ).obj F ≅ lineSh Fq K Λ ψ P l' M) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull g Λ).obj ((((A1.cpt K).baseChange gS).Rshriek Λ 1).obj F)) 0) :=
  haveI := fovLine Fq K Λ ψ p l hl m hΛ hL P l' M hMl hM
  (hcIsoOfIso Λ (A1.cpt K) (lineBcIso K Λ p l hl m hΛ gS g hg 1 F ≪≫
    (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).mapIso e) 0).toEquiv.subsingleton

end Line

end RamanujanPetersson.EtOrth

end

end


