-- Prove2me | Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
-- name    : RPLib_FX_Lisse2D_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:03:16.7759+00:00
-- url     : https://prove2.me/theorems/4a1aaf7f-86e8-5e46-87b2-b1703e9480d3
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 027
-- statement:
--   File 027 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
--   * `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
--   * `S4.Def_RP_CoreA_Det`: S4-CoreA part S3: kernels of endomorphisms of the divisible group through the Tate matrix
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
--   * `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacLaw_Shrink`: S4-JacLaw, file O10d-2: from a birational law on a domain `S` to an `AffChunk` on `S[1/u0]`
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
--   * `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
--   * `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
--   * `S4.Def_RP_GOS_B_Cot2`: S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)
--   * `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
--   * `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_86.hex_68.Def_RPLib_FX_Lisse2D_023
import Definitions.hex_56.hex_73.Def_RPLib_FX_Lisse2D_024
import Definitions.hex_58.hex_7b.Def_RPLib_FX_Lisse2D_025

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 027

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
* `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
* `S4.Def_RP_CoreA_Det`: S4-CoreA part S3: kernels of endomorphisms of the divisible group through the Tate matrix
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
* `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacLaw_Shrink`: S4-JacLaw, file O10d-2: from a birational law on a domain `S` to an `AffChunk` on `S[1/u0]`
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
* `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
* `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
* `S4.Def_RP_GOS_B_Cot2`: S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)
* `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
* `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
-/

set_option autoImplicit false

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

theorem mem_LD {D : ι →₀ ℤ} {f : F} : f ∈ d.LD D ↔ ∀ i, d.v i f ≤ exp (D i) := by
  simp [LD, mem_AD]

/-- `ℓ(D) = dim_Fq L(D)`. -/
noncomputable def ell (D : ι →₀ ℤ) : ℕ := Module.finrank Fq (d.LD D)

theorem rI_LD [Nonempty ι] (D E : ι →₀ ℤ) :
    rI (d.LD D) (d.LD E) = rI (d.AD D ⊓ d.Fs) (d.AD E ⊓ d.Fs) := by
  rw [← d.map_LD, ← d.map_LD]
  unfold rI
  rw [Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ d.const_injective]

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

/-- The local axioms of the abstract theory (discharged for function fields in part C):
places exist and have positive degree, the local index `[ball i (n+1) : ball i n] = q ^ deg i`,
the product formula and `L(0)` finite. -/
structure Axioms0 : Prop where
  nonempty : Nonempty ι
  deg_pos : ∀ i, 0 < d.deg i
  localIndex : ∀ i (n : ℤ), rI (d.ball i n) (d.ball i (n + 1)) = Fintype.card Fq ^ d.deg i
  deg_div : ∀ f : F, f ≠ 0 → d.degD (d.div f) = 0
  finite_L0 : Finite (d.LD 0)

variable {d}

theorem rI_AD_add_single_nat (hd : d.Axioms0) (D : ι →₀ ℤ) (i : ι) (n : ℕ) :
    rI (d.AD D) (d.AD (D + Finsupp.single i (n : ℤ))) = Fintype.card Fq ^ (n * d.deg i) := by
  induction n with
  | zero => simp [rI, AddSubgroup.relIndex_self]
  | succ n ih =>
    have e : D + Finsupp.single i ((n + 1 : ℕ) : ℤ) =
        (D + Finsupp.single i (n : ℤ)) + Finsupp.single i 1 := by
      rw [Nat.cast_succ, Finsupp.single_add, add_assoc]
    rw [e, ← rI_mul_rI (d.AD_mono (le_add_of_nonneg_right
        (Finsupp.single_nonneg.2 (Nat.cast_nonneg _))))
      (d.AD_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one))), ih,
      d.rI_AD_single, hd.localIndex, ← pow_add]
    congr 1; ring

theorem rI_AD_add (hd : d.Axioms0) {E : ι →₀ ℤ} (hE : 0 ≤ E) (D : ι →₀ ℤ) :
    rI (d.AD D) (d.AD (D + E)) = Fintype.card Fq ^ (d.degD E).toNat := by
  classical
  induction E using Finsupp.induction generalizing D with
  | zero => simp [rI, AddSubgroup.relIndex_self]
  | single_add a b f ha hb ih =>
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 ha
    have hb0 : 0 ≤ b := by have := hE a; simpa [hfa] using this
    have hf0 : 0 ≤ f := fun j => by
      by_cases hj : j = a
      · subst hj; simp [hfa]
      · have := hE j; simpa [Finsupp.single_apply, Ne.symm hj] using this
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    rw [← add_assoc, ← rI_mul_rI (d.AD_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 hb0)))
      (d.AD_mono (le_add_of_nonneg_right hf0)), rI_AD_add_single_nat hd, ih hf0, ← pow_add,
      degD_add, degD_single]
    congr 1
    have hdf := d.degD_nonneg hf0
    have hm : ((k : ℤ) * (d.deg a : ℤ)) = ((k * d.deg a : ℕ) : ℤ) := by push_cast; ring
    rw [hm]
    generalize k * d.deg a = m
    omega

/-- `[A(D') : A(D)] = q ^ (deg D' - deg D)`. -/
theorem rI_AD_le (hd : d.Axioms0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    rI (d.AD D) (d.AD D') = Fintype.card Fq ^ (d.degD D' - d.degD D).toNat := by
  have := rI_AD_add hd (sub_nonneg.2 h) D
  rwa [add_sub_cancel, degD_sub] at this

end Data

end RamanujanPetersson.RR


end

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

theorem exists_ne_zero_of_ell_pos {D : ι →₀ ℤ} (h : 0 < d.ell D) : ∃ f ∈ d.LD D, f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : d.LD D = ⊥ := (Submodule.eq_bot_iff _).2 hcon
  rw [ell, this, finrank_bot] at h
  exact lt_irrefl 0 h

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S3.SB_Core =====
section

/-!
# Stepanov-Bombieri, abstract core (twisted form)

For abstract Riemann-Roch data `d : Data Fq F ι` (RR_A/RR_B), a ring endomorphism `τ` of `F`
moving the valuations along a permutation `π` of the places, a place `P0` with `deg P0 = ℓ(0)`
(rational over the constant field) and `Q0 = p ^ k` (`p` the characteristic of `F`): every
finite set `T` of places such that `τ f ≡ f ^ (Q0 ^ 2)` at `P` for every `P`-integral `f` satisfies
`Q0 * Σ_{P ∈ T, P ≠ P0} deg P ≤ ℓ(0) * (Q0 (Q0 - 1) + Q0 ^ 2 B)`
as soon as `ℓ(0) B ≥ ℓ(0) Q0 + 2g` and `(g + ℓ(0)) ^ 2 < ℓ(0) ^ 2 Q0`.

Proof (Bombieri): `f_a` (`a ∈ S`) elements of `L((Q0-1) P0)` with pairwise distinct pole orders
`a < Q0` at `P0`; the additive map `g ↦ Σ f_a ^ Q0 τ(g_a)` from `L(B P0) ^ S` to
`L(Q0 (Q0-1) P0 + B π(P0))` has a nonzero kernel element (counting); then
`H = Σ f_a ^ Q0 g_a ^ (Q0 ^ 2) = (Σ f_a g_a ^ Q0) ^ Q0` is nonzero (distinct valuations at `P0`),
has its poles at `P0` only and vanishes to order `≥ Q0` on `T`; `deg div H = 0` gives the bound.
No linearity of `τ` over `Fq` is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.ZetaSB

open RR

/-! ### Arithmetic in `ℤᵐ⁰` and `ℤ` -/

/-! ### Divisor helpers -/

section Core

variable {Fq F ι : Type*} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]

theorem v_le_one_of_mem_single {d : Data Fq F ι} {P0 P : ι} (hP : P ≠ P0) {c : ℤ} {f : F}
    (hf : f ∈ d.LD (Finsupp.single P0 c)) : d.v P f ≤ 1 := by
  classical
  have := (d.mem_LD.1 hf) P
  rwa [Finsupp.single_apply, if_neg (Ne.symm hP), exp_zero] at this

theorem v_le_exp_of_mem_single {d : Data Fq F ι} {P0 : ι} {c : ℤ} {f : F}
    (hf : f ∈ d.LD (Finsupp.single P0 c)) : d.v P0 f ≤ exp c := by
  have := (d.mem_LD.1 hf) P0
  rwa [Finsupp.single_eq_same] at this

/-! ### Elements with distinct pole orders at `P0` -/

/-! ### The twisted Stepanov-Bombieri bound -/

end Core

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The ring of functions regular at all places over `x = ∞` (infinite places). -/
abbrev Rinf : Type _ := integralClosure (Oinf Fq) F

instance : IsDedekindDomain (Rinf Fq F) := integralClosure.isDedekindDomain (Oinf Fq) (RatFunc Fq) F

instance : IsFractionRing (Rinf Fq F) F := integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) F

instance : Module.Finite (Oinf Fq) (Rinf Fq F) := IsIntegralClosure.finite (Oinf Fq) (RatFunc Fq) F _

instance : Module.Free (Oinf Fq) (Rinf Fq F) := IsIntegralClosure.module_free (Oinf Fq) (RatFunc Fq) F _

instance faithfulSMul_poly : FaithfulSMul Fq[X] F :=
  (faithfulSMul_iff_algebraMap_injective Fq[X] F).mpr (by
    rw [IsScalarTower.algebraMap_eq Fq[X] (RatFunc Fq) F]
    exact (algebraMap (RatFunc Fq) F).injective.comp (IsFractionRing.injective Fq[X] (RatFunc Fq)))

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

end

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem isIntegral_Oinf_of_ord_nonneg {f : F}
    (h : ∀ P : HeightOneSpectrum (Rinf Fq F), 0 ≤ ord P f) : IsIntegral (Oinf Fq) f := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := F) f
    (fun P => valuation_le_one_of_neg_log_nonneg P (h P))
  exact a.2

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

end

-- ===== S3.RR_C =====
section

/-!
# Riemann-Roch, part C: the concrete instance for function fields

The abstract axioms of `RR_A` (`Data.Axioms`) hold for the places of a function field
`F / Fq` (unit S3-Places): the local index `[ball (n+1) : ball n] = q ^ deg P` (generic
Dedekind lemma `relIndex_ballG`), the product formula, `L(0)` = constants, and the Riemann
input with `B` the pole divisor of `x` and `C` the pole divisor of an integral basis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

/-! ### The local index at a place of a Dedekind domain -/

section LocalIndex

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem xF_ne_zero : xF Fq F ≠ 0 := by
  rw [xF, Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective Fq[X] F)]; exact X_ne_zero

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_PicDescent_B3 =====
section

/-!
# S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`

In the setting of part B2 (`hk : constField Fq F = ⊥`, `hdim : [F' : F] = [L : Fq]`, same `x`):
* `isIntegral_Rfin_poly`, `isIntegral_Rinf_Oinf`: `L[x]` and `O_∞(L)` are integral over the rings `Rfin`,
  `Rinf` of `F` inside `F'`;
* `fin_iff`, `inf_iff`: an element `Σ f_j c_j` is integral over `L[x]` (resp. `O_∞(L)`) iff every `f_j` is
  integral over `Fq[x]` (resp. `O_∞(Fq)`) (trace-dual coordinates, `Algebra.isIntegral_trace`);
* `isConstExt`: hence `RR.IsConstExt Fq F L F' pb.basis`; `genusF_eq`, `constField_eq_bot`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

theorem isIntegral_Rinf_L (a : L) : IsIntegral (Rinf Fq F) (algebraMap L F' a) :=
  isIntegral_L ((algebraMap (Oinf Fq) (Rinf Fq F)).comp (algebraMap Fq (Oinf Fq)))
    (fun r => (IsScalarTower.algebraMap_apply (Oinf Fq) (Rinf Fq F) F _).symm.trans
      (IsScalarTower.algebraMap_apply Fq (Oinf Fq) F r).symm) a

theorem isIntegral_Rinf_Oinf (pb : PowerBasis Fq L) (hx : algebraMap F F' (xF Fq F) = xF L F')
    (a : Oinf L) : IsIntegral (Rinf Fq F) (algebraMap (Oinf L) F' a) := by
  obtain ⟨g, hg, ha⟩ := exists_Oinf_coord pb.basis a.2
  rw [IsScalarTower.algebraMap_apply (Oinf L) (RatFunc L) F']
  change IsIntegral _ (algebraMap (RatFunc L) F' (a : RatFunc L))
  rw [ha, map_sum]
  refine IsIntegral.sum _ fun j _ => ?_
  rw [map_mul, compat_rat hx, ← IsScalarTower.algebraMap_apply L (RatFunc L) F']
  refine IsIntegral.mul ?_ (isIntegral_Rinf_L _)
  have hm : algebraMap (RatFunc Fq) F (g j) ∈ integralClosure (Oinf Fq) F := by
    have e : algebraMap (RatFunc Fq) F (g j) = algebraMap (Oinf Fq) F ⟨g j, hg j⟩ :=
      IsScalarTower.algebraMap_apply (Oinf Fq) (RatFunc Fq) F ⟨g j, hg j⟩
    rw [e]; exact isIntegral_algebraMap
  exact isIntegral_algebraMap (R := Rinf Fq F) (A := F') (x := ⟨_, hm⟩)

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4b =====
section

/-!
# S4-PicDescent, part D4b: contraction of places for a constant field extension

For `h : RR.IsConstExt Fq F L F' c`: the ring pairs `Rfin(F) → Rfin(F')`, `Rinf(F) → Rinf(F')` (`algFin`, `algInf`,
towers), `contract : Place L F' → Place Fq F`, `ord_contract` (orders agree), the finite fibres `fibre h P`
(`mem_fibre`), `sum_deg_fibre` (`Σ_{P' | P} deg_L P' = deg P`), `exists_contract_eq`,
the Galois action on places `plE h τ` with `contract_plE`, `ord_plE`, `exists_plE_of_contract_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places

section ConstPlaces

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

variable (Fq F) in
theorem injInf : Function.Injective (algebraMap (Rinf Fq F) F) := Subtype.val_injective

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CoreA_Fin =====
section

/-!
# S4-CoreA part F1: `A[l]` is finite

`pi : A →+ A` with every point periodic, `#Fix(pi^m) = l ^ nu m` for `m ≥ 1`, and
`nu m ≤ C + e * v_l(m)`. Then `A[l]` is finite (with an explicit bound).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

/-- **F1.** Under periodicity, the fixed-point counts `l ^ nu m` and the bound `nu m ≤ C + e v_l(m)`,
the `l`-torsion `A[l]` is finite. -/
theorem finite_torsion_of_fix_card {l : ℕ} [hl : Fact l.Prime] (pi : A →+ A) (nu : ℕ → ℕ) (C e : ℕ)
    (hper : ∀ x : A, ∃ m, 0 < m ∧ pi^[m] x = x)
    (hfix : ∀ m, 0 < m → Nat.card {x : A // pi^[m] x = x} = l ^ nu m)
    (hnu : ∀ m, 0 < m → nu m ≤ C + e * padicValNat l m) :
    {x : A | l • x = 0}.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (l ^ (C + e * (8 * (C + e) + 2)) + 1)
  have := card_le_of_torsion pi nu C e hper hfix hnu t (fun x hx => hts hx)
  omega

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacAlg_Kernel =====
section

/-!
# Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)

* `card_quotient_range` (K1): for `f` an endomorphism of a free finite `ℤ_l`-module with `det f ≠ 0`,
  `#(M ⧸ f M) = l ^ v_l(det f)` (Smith normal form over the PID `ℤ_l`).
* `card_ker_mod` (K2): for a matrix `B` over `ℤ_l` with `det B ≠ 0` and `N ≥ v_l(det B)`, the kernel of
  `B mod l^N` on `(ℤ/l^N)^n` has `l ^ v_l(det B)` elements. With `A[l^N] ≅ (ℤ/l^N)^n` this is
  `#Ker(b on A[l^∞]) = |det T_l b|_l⁻¹` (Milne p.52).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Matrix Module

variable {l : ℕ} [hl : Fact l.Prime]

variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M] [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]

/-- K2: `#Ker(B mod l^N on (ℤ/l^N)^n) = l ^ v_l(det B)` for `N ≥ v_l(det B)`. -/
theorem card_ker_mod {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℤ_[l]) (hB : B.det ≠ 0)
    (N : ℕ) (hN : B.det.valuation ≤ N) :
    Nat.card {x : n → ZMod (l ^ N) // (B.map (PadicInt.toZModPow N)) *ᵥ x = 0} =
      l ^ B.det.valuation := by
  classical
  set Bb := B.map (PadicInt.toZModPow N)
  let φ : (n → ZMod (l ^ N)) →+ (n → ZMod (l ^ N)) := (Matrix.toLin' Bb).toAddMonoidHom
  let π : (n → ℤ_[l]) →+ (n → ZMod (l ^ N)) :=
    { toFun := fun v i => PadicInt.toZModPow N (v i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hπ : Function.Surjective π := fun y =>
    ⟨fun i => (ZMod.ringHom_surjective (PadicInt.toZModPow N) (y i)).choose,
      funext fun i => (ZMod.ringHom_surjective (PadicInt.toZModPow N) (y i)).choose_spec⟩
  have hπB : ∀ v, π (B *ᵥ v) = Bb *ᵥ π v := fun v => by
    ext i; simp [π, Bb, Matrix.mulVec, dotProduct, map_sum]
  -- `l^N` is a multiple of `det B`
  obtain ⟨t, ht⟩ : B.det ∣ (l : ℤ_[l]) ^ N := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hB]
    rw [← Nat.add_sub_cancel' hN, pow_add]
    rw [mul_comm]
    exact mul_dvd_mul_left _ (Units.isUnit _).dvd
  let R : AddSubgroup (n → ℤ_[l]) := (LinearMap.range (Matrix.toLin' B)).toAddSubgroup
  have hker : ((QuotientAddGroup.mk' φ.range).comp π).ker = R := by
    ext w
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range, R, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range, Matrix.toLin'_apply, φ, LinearMap.toAddMonoidHom_coe]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := hπ y
      have hz : ∀ i, (w - B *ᵥ v) i ∈ Ideal.span {(l : ℤ_[l]) ^ N} := fun i => by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
        have := congrFun (show π (w - B *ᵥ v) = 0 by rw [map_sub, hπB, hy, sub_self]) i
        simpa [π] using this
      choose c hc using fun i => Ideal.mem_span_singleton'.mp (hz i)
      refine ⟨v + Matrix.adjugate B *ᵥ (t • c), ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, ← ht]
      ext i; simp [hc, mul_comm]
    · rintro ⟨v, rfl⟩
      exact ⟨π v, (hπB v).symm⟩
  have hcoker : Nat.card ((n → ZMod (l ^ N)) ⧸ φ.range) = l ^ B.det.valuation := by
    have hs : Function.Surjective ((QuotientAddGroup.mk' φ.range).comp π) :=
      (QuotientAddGroup.mk'_surjective _).comp hπ
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv, hker]
    have := card_quotient_range (Matrix.toLin' B) (by rwa [LinearMap.det_toLin'])
    rw [LinearMap.det_toLin'] at this
    exact this
  have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have e2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv] at e1
  have hr : 0 < Nat.card φ.range := Nat.card_pos
  have hk : Nat.card φ.ker = Nat.card ((n → ZMod (l ^ N)) ⧸ φ.range) :=
    Nat.eq_of_mul_eq_mul_left hr (by rw [← e1, e2, mul_comm])
  rw [← hcoker, ← hk]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    simp [φ, AddMonoidHom.mem_ker, Matrix.toLin'_apply])

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreA_Det =====
section

/-!
# S4-CoreA part S3: kernels of endomorphisms of the divisible group through the Tate matrix

For `φ` with Tate matrix `B` (`IsTateMat`), on an `l`-primary divisible `G`:
* `det B ≠ 0` ⇒ the kernel of `φ` is killed by `l ^ v(det B)` and has `l ^ v(det B)` elements;
* a finite kernel forces `det B ≠ 0`.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {G : Type*} [AddCommGroup G] {l : ℕ} [Fact l.Prime]

section Det

variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G) (hb1 : ∀ i, l • b1 i = 0)
  (h1inj : ∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i)
  (h1span : ∀ x : G, l • x = 0 → ∃ d : Fin s → ℤ, ∑ i, d i • b1 i = x)

include h1inj h1span in
/-- Kernel count: `#ker φ = l ^ v(det B)`. -/
theorem IsTateMat.card_ker (htors : ∀ x : G, ∃ k, l ^ k • x = 0)
    {φ : AddMonoid.End G} {B : Matrix (Fin s) (Fin s) ℤ_[l]} (h : IsTateMat hdiv b1 hb1 φ B)
    (hdet : B.det ≠ 0) : Nat.card {x : G // φ x = 0} = l ^ B.det.valuation := by
  rw [← JacAlg.card_ker_mod B hdet B.det.valuation le_rfl]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun cb => ⟨tateMap hdiv b1 hb1 _ cb.1, by rw [h, cb.2, map_zero]⟩) ⟨?_, ?_⟩)
  · intro a b hab
    exact Subtype.ext (tateMap_injective hdiv b1 hb1 h1inj _ (congrArg Subtype.val hab))
  · rintro ⟨x, hx⟩
    obtain ⟨cb, hcb⟩ := exists_tateMap_eq hdiv b1 hb1 h1span _ x
      (h.smul_eq_zero_of_map_eq_zero hdiv b1 hb1 h1inj h1span htors hdet x hx)
    refine ⟨⟨cb, ?_⟩, Subtype.ext hcb⟩
    apply tateMap_injective hdiv b1 hb1 h1inj
    rw [← h, hcb, hx, map_zero]

end Det

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CP4a_FrobLift =====
section

/-!
# S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist

For a function field `F/𝔽_q` (`q = p ^ e`) with `constField = 𝔽_q`:
* `cast_ne_zero_of_not_dvd`, `isUnit_cast_Rfin`, `isUnit_cast_Rinf`: `N = l ^ n` with `l ∤ q` is a unit;
* `exists_zeta_geo`: a primitive `N`-th root of unity `ζ ∈ K_U` fixed by `π₁^geo`;
* `exists_zeta_level`: primitive `(q ^ a - 1)`-th roots of unity in `K_U`;
* `exists_frobLift`: there is `φ ∈ π₁(U)` with `φ x = x ^ q` on all constants (a compactness argument over the
  closed sets `T_m = {σ | σ x = x ^ q whenever x ^ (q ^ m) = x}`, each nonempty by lifting `frobF` on `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places PicDescent CurveCoh Kummer GalCover

noncomputable section

section FrobSet

end FrobSet

section Exist

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

theorem isUnit_cast_Rinf {N : ℕ} (hN : (N : F) ≠ 0) : IsUnit (N : Rinf Fq F) := by
  have h : (N : Fq) ≠ 0 := by
    intro h0
    apply hN
    rw [← map_natCast (algebraMap Fq F), h0, map_zero]
  have h1 := (Ne.isUnit h).map (algebraMap Fq (Rinf Fq F))
  rwa [map_natCast] at h1

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf ord cnt deg degS mem_Oinf_iff' X_ne_zero')

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

theorem moduleFinite_residue [FDQ K S] (P : HeightOneSpectrum S) :
    Module.Finite K (S ⧸ P.asIdeal) := by
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have := FDQ.finite (K := K) a ha0
  have hle : Ideal.span {a} ≤ P.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 haP
  exact Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hle).toLinearMap)
    (Ideal.Quotient.factor_surjective hle)

theorem deg_pos [FDQ K S] (P : HeightOneSpectrum S) : 0 < deg K P := by
  have := moduleFinite_residue (K := K) P
  have : Nontrivial (S ⧸ P.asIdeal) := Ideal.Quotient.nontrivial_iff.2 P.isPrime.ne_top
  exact Module.finrank_pos

end Generic

section OinfDim

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

section RatHom

end RatHom

section Bridge

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
theorem transcendental_xF : Transcendental K (algebraMap K[X] F X) :=
  (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective K[X] F)).mpr
    (Polynomial.transcendental_X K)

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_B =====
section

/-!
# Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)

Port of the second half of `RR_B` (S3-RR) from a finite `Fq` to an arbitrary field `K`, using the
`ℕ∞`-valued codimension `cd` and `Data.AxiomsK` of part A.  The definitions (`gamma`, `iota`,
`genus`, `Omega`, `wsmul`, `IsCanonical`) and the `General` lemmas of `RR_B` are reused unchanged.
Main results: `cd_adelesK` (`dim A/(A(D)+F) = iota D`), `finrank_OmegaK`, `exists_eq_wsmulK`,
`exists_isCanonicalK`, `riemannRochK` (`ℓ D - ℓ (W - D) = deg D + ℓ 0 - g`), `degD_canonicalK`,
`ell_eq_of_large_degDK` (`ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {d : Data K F ι}

theorem exists_ne_zero_of_ell_posK {D : ι →₀ ℤ} (h : 0 < d.ell D) : ∃ f ∈ d.LD D, f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : d.LD D = ⊥ := (Submodule.eq_bot_iff _).2 hcon
  rw [ell, this, finrank_bot] at h
  exact lt_irrefl 0 h

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

end RRk

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem deg_eq_one {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S] [PlacesK.FDQ K S]
    (P : HeightOneSpectrum S) : Places.deg K P = 1 := by
  haveI := PlacesK.moduleFinite_residue (K := K) P
  haveI := P.isPrime
  have hs : Function.Surjective (algebraMap K (S ⧸ P.asIdeal)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
  have hb : Function.Bijective (Algebra.linearMap K (S ⧸ P.asIdeal)) :=
    ⟨(algebraMap K (S ⧸ P.asIdeal)).injective, hs⟩
  rw [Places.deg, ← (LinearEquiv.ofBijective _ hb).finrank_eq, finrank_self]

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymA_A =====
section

/-!
# S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`

For a commutative `k`-algebra `B` (the coordinate ring of an affine chart `X = Spec B` of a curve), the coordinate
ring of `X^g` is the tensor power `XPow k B g = ⨂[k] _ : Fin g, B`. The symmetric group `S_g = Perm (Fin g)` acts by
permuting the tensor factors, and the affine chart of `Sym^g X` is `Spec (SymRing k B g)` with
`SymRing k B g = (⨂ B)^(S_g)`. A `g`-tuple of `k`-points of `B` is the same as a `k`-point of `XPow k B g`.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

variable (k : Type*) [CommRing k] (B : Type*) [CommRing B] [Algebra k B] (g : ℕ)

variable {k B g}

theorem perm_smul_def (σ : Equiv.Perm (Fin g)) (x : XPow k B g) : σ • x = permHom σ x := rfl

instance : SMulCommClass (Equiv.Perm (Fin g)) k (XPow k B g) where
  smul_comm σ c x := by simp only [perm_smul_def, map_smul]

variable (k B g)

/-- The coordinate ring of the affine chart `Sym^g X`: the `S_g`-invariants of `X^g`. -/
noncomputable abbrev SymRing : Subalgebra k (XPow k B g) :=
  FixedPoints.subalgebra k (XPow k B g) (Equiv.Perm (Fin g))

variable {k B g}

theorem mem_symRing (x : XPow k B g) : x ∈ SymRing k B g ↔ ∀ σ : Equiv.Perm (Fin g), σ • x = x :=
  Iff.rfl

/-- `S_g` acts on `X^g / Sym^g` with the invariants as base ring (Mathlib's `Algebra.IsInvariant`). -/
instance isInvariant : Algebra.IsInvariant (SymRing k B g) (XPow k B g) (Equiv.Perm (Fin g)) where
  isInvariant x hx := ⟨⟨x, (mem_symRing x).2 hx⟩, rfl⟩

/-- `X^g` is integral over `Sym^g` (the quotient map `X^g → Sym^g` is finite). -/
instance isIntegral : Algebra.IsIntegral (SymRing k B g) (XPow k B g) :=
  Algebra.IsInvariant.isIntegral (SymRing k B g) (XPow k B g) (Equiv.Perm (Fin g))

theorem smul_symRing (σ : Equiv.Perm (Fin g)) (x : SymRing k B g) : σ • (x : XPow k B g) = x :=
  x.2 σ

/-! ### `k`-points of `X^g` are `g`-tuples of `k`-points of `X` -/

/-- The multilinear map `(b_i) ↦ ∏ a_i (b_i)`. -/
noncomputable def ptML (a : Fin g → (B →ₐ[k] k)) : MultilinearMap k (fun _ : Fin g => B) k :=
  (MultilinearMap.mkPiAlgebra k (Fin g) k).compLinearMap (fun i => (a i).toLinearMap)

theorem ptML_apply (a : Fin g → (B →ₐ[k] k)) (b : Fin g → B) : ptML a b = ∏ i, a i (b i) := by
  simp [ptML, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

/-- The `k`-point of `X^g` with coordinates `a_1, ..., a_g`: `b_1 ⊗ ... ⊗ b_g ↦ ∏ a_i (b_i)`. -/
noncomputable def ptOf (a : Fin g → (B →ₐ[k] k)) : XPow k B g →ₐ[k] k :=
  PiTensorProduct.liftAlgHom (ptML a) (by rw [ptML_apply]; simp)
    (fun x y => by rw [ptML_apply, ptML_apply, ptML_apply, ← Finset.prod_mul_distrib]; simp)

@[simp] theorem ptOf_tprod (a : Fin g → (B →ₐ[k] k)) (b : Fin g → B) :
    ptOf a (PiTensorProduct.tprod k b) = ∏ i, a i (b i) := by
  rw [ptOf, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod, ptML_apply]

/-- The inclusion of the `i`-th factor `B → X^g`, `b ↦ 1 ⊗ ... ⊗ b ⊗ ... ⊗ 1`. -/
noncomputable def inc (i : Fin g) : B →ₐ[k] XPow k B g :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin g => B) i

theorem ptOf_inc (a : Fin g → (B →ₐ[k] k)) (i : Fin g) : (ptOf a).comp (inc i) = a i := by
  ext b
  simp only [inc, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, ptOf_tprod]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem algHom_ext_inc {f h : XPow k B g →ₐ[k] k} (H : ∀ i, f.comp (inc i) = h.comp (inc i)) : f = h :=
  PiTensorProduct.algHom_ext H

/-- `k`-points of `X^g` are `g`-tuples of `k`-points of `X`. -/
noncomputable def ptsEquiv : (Fin g → (B →ₐ[k] k)) ≃ (XPow k B g →ₐ[k] k) where
  toFun := ptOf
  invFun ψ i := ψ.comp (inc i)
  left_inv a := by
    funext i
    exact ptOf_inc a i
  right_inv ψ := by
    apply algHom_ext_inc
    intro i
    exact ptOf_inc (fun j => ψ.comp (inc j)) i

theorem ptsEquiv_apply (a : Fin g → (B →ₐ[k] k)) : ptsEquiv a = ptOf a := rfl

theorem ptsEquiv_symm_apply (ψ : XPow k B g →ₐ[k] k) (i : Fin g) :
    ptsEquiv.symm ψ i = ψ.comp (inc i) := rfl

/-- Permuting the factors permutes the coordinates of a point. -/
theorem ptOf_comp_permHom (a : Fin g → (B →ₐ[k] k)) (τ : Equiv.Perm (Fin g)) :
    (ptOf a).comp (permHom τ) = ptOf (a ∘ τ) := by
  apply AlgHom.toLinearMap_injective
  refine PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)
  simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    permHom_tprod, ptOf_tprod, Function.comp_apply]
  exact (Equiv.prod_comp τ (fun i => a i (b (τ.symm i)))).symm.trans (by simp)

theorem ptOf_smul (a : Fin g → (B →ₐ[k] k)) (τ : Equiv.Perm (Fin g)) (x : XPow k B g) :
    ptOf a (τ • x) = ptOf (a ∘ τ) x := by
  rw [perm_smul_def, ← ptOf_comp_permHom]; rfl

/-- Points of `Sym^g` coming from `g`-tuples: restrict `ptOf a` to the invariants. -/
noncomputable def symPt (a : Fin g → (B →ₐ[k] k)) : SymRing k B g →ₐ[k] k :=
  (ptOf a).comp (SymRing k B g).val

theorem symPt_comp_perm (a : Fin g → (B →ₐ[k] k)) (τ : Equiv.Perm (Fin g)) :
    symPt (a ∘ τ) = symPt a := by
  ext x
  simp only [symPt, AlgHom.comp_apply, Subalgebra.coe_val]
  rw [← ptOf_smul, smul_symRing]

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Poly =====
section

/-!
# S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`

`X^g` for `X = A^1` is the polynomial ring in `g` variables (`polyEquiv`), `S_g`-equivariantly (`toMv_smul`), so
`Sym^g A^1 = Spec (k[X]^⊗g)^(S_g)` is the spectrum of the symmetric polynomials, which by the fundamental theorem of
symmetric polynomials is again a polynomial ring in `g` variables (`symPolyEquiv`).
-/

set_option autoImplicit false

open scoped TensorProduct
open Polynomial

namespace RamanujanPetersson.JacSym

section Poly

variable (k : Type*) [CommRing k] (g : ℕ)

/-- `k[X_1, ..., X_g] → k[X]^⊗g`, `X_i ↦ 1 ⊗ ... ⊗ X ⊗ ... ⊗ 1`. -/
noncomputable def ofMv : MvPolynomial (Fin g) k →ₐ[k] XPow k k[X] g :=
  MvPolynomial.aeval (fun i => inc i Polynomial.X)

end Poly

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

/-- `X^g → X'^g` induced by `f : B → B'`. -/
noncomputable def xMap (f : B →ₐ[k] B') : XPow k B g →ₐ[k] XPow k B' g := liftFam (fun i => (inc i).comp f)

end Map

section Section

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_GenPoly =====
section

/-!
# S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)

For `w ∈ B`, `E(w) = ∏_l (1 - inc_l(w) X) ∈ X^g(B)[X]` has symmetric coefficients, so it comes from
`genPoly w ∈ Sym^g(B)[X]`. Facts: naturality in `B`; `E(w)(t) = N(1 - t w)`; the Taylor identity
`N(1 - t a) · E(b) = E(a)(X + t)` when `(1 - t a) b = a`; and `reflect g E(w) = ∏_l (X - w_l)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section GenPoly

open Polynomial

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

/-- `E(w) = ∏_l (1 - w_l X)` over `X^g(B)`. -/
noncomputable def genE (w : B) : (XPow k B g)[X] := ∏ l, (1 - C (inc l w) * X)

theorem map_val_injective : Function.Injective (Polynomial.map (SymRing k B g).val.toRingHom) :=
  Polynomial.map_injective _ fun _ _ h => Subtype.ext h

theorem reflect_genE (w : B) : reflect g (genE (k := k) (g := g) w) = ∏ l : Fin g, (X - C (inc l w)) := by
  have := reflect_prod_one_sub (Finset.univ : Finset (Fin g)) (fun l => (inc l w : XPow k B g))
  rwa [Finset.card_univ, Fintype.card_fin] at this

end GenPoly

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Away

variable {K : Type*} [Field K] {T : Type*} [CommRing T] [Algebra K T]

theorem exists_baseAway (u : T) (y : T →ₐ[K] K) (hy : y u ≠ 0) :
    ∃ x : Localization.Away u →ₐ[K] K, baseAway u x = y := by
  have hf : ∀ m : Submonoid.powers u, IsUnit (y m) := by
    rintro ⟨_, n, rfl⟩
    show IsUnit (y (u ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hy).pow n
  refine ⟨IsLocalization.liftAlgHom (S := Localization.Away u) hf, ?_⟩
  ext s
  rw [baseAway_apply, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

end Away

namespace NuData

end NuData

section Step

namespace NuData

end NuData

end Step

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_ShrinkA =====
section

/-!
# S4-JacLaw, file O10d-1: tools for shrinking a chunk

* `pair a b`: the `K`-point `(a, b)` of `S ⊗ S`; slices `slL a` (`t ↦ t(a, ·)`), `slR b`.
* Nullstellensatz on a domain: three nonempty basic opens meet (`exists_pt_ne3`).
* `numA e`: a numerator of `e ∈ T[1/ω]` vanishing off `D(ω)`.
* `liftPt`: extend `A → B` to `A[1/ω]` when `ω` vanishes at no point of `B`.
* Base change to `R = S[1/u]`: `jj`, `extW`, `extK`, `extN` and their point lemmas.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Pair

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]

theorem exists_over_pair {ω : S ⊗[K] S} {a b : S →ₐ[K] K} (h : pair a b ω ≠ 0) :
    ∃ x : Localization.Away ω →ₐ[K] K, x.comp (awayι ω) = pair a b ∧ pL x = a ∧ pR x = b := by
  obtain ⟨x, hx⟩ := exists_baseAway ω (pair a b) h
  have hx' : x.comp (awayι ω) = pair a b := hx
  exact ⟨x, hx', pts_of_base hx'⟩

end Pair

section Num

end Num

section Lift

end Lift

section Ext

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] (u : S)

variable [IsAlgClosed K] [Algebra.FiniteType K S] {ω : S ⊗[K] S} (e : S ⊗[K] S)
  (ν : S →ₐ[K] Localization.Away ω)

theorem exists_ext_pt (a b : S →ₐ[K] K) (ha : a u ≠ 0) (hb : b u ≠ 0) (h : pair a b (e * numA (ν u)) ≠ 0) :
    ∃ y : Localization.Away (extW u e ν) →ₐ[K] K, (pL y).comp (awayι u) = a ∧ (pR y).comp (awayι u) = b := by
  obtain ⟨a', ha'⟩ := exists_baseAway u a ha
  obtain ⟨b', hb'⟩ := exists_baseAway u b hb
  have hp : (pair a' b').comp (jj K u) = pair a b := by
    refine tensor_ext ?_ ?_
    · show (pair a' b').comp ((jj K u).comp includeLeft) = (pair a b).comp includeLeft
      rw [jj_incL, pair_incL]
      show ((pair a' b').comp includeLeft).comp (awayι u) = a
      rw [pair_incL]; exact ha'
    · show (pair a' b').comp ((jj K u).comp includeRight) = (pair a b).comp includeRight
      rw [jj_incR, pair_incR]
      show ((pair a' b').comp includeRight).comp (awayι u) = b
      rw [pair_incR]; exact hb'
  obtain ⟨y, hy⟩ := exists_baseAway (extW u e ν) (pair a' b') (by
    show ((pair a' b').comp (jj K u)) (e * numA (ν u)) ≠ 0
    rw [hp]; exact h)
  have hy' : y.comp (awayι (extW u e ν)) = pair a' b' := hy
  refine ⟨y, ?_, ?_⟩
  · show ((y.comp (awayι (extW u e ν))).comp includeLeft).comp (awayι u) = a
    rw [hy', pair_incL]; exact ha'
  · show ((y.comp (awayι (extW u e ν))).comp includeRight).comp (awayι u) = b
    rw [hy', pair_incR]; exact hb'

end Ext

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Shrink =====
section

/-!
# S4-JacLaw, file O10d-2: from a birational law on a domain `S` to an `AffChunk` on `S[1/u0]`

`PreChunk K S`: `m` on `D(ω)`, `r(a,c)` on `D(ωr)`, `l(c,b)` on `D(ωl)` (opens of `Spec (S ⊗ S)`), the inverse relations
and associativity at `K`-points, and one point of `D(ω)` where `(a, m(a,b)) ∈ D(ωr)` and `(m(a,b), b) ∈ D(ωl)`.
`PreChunk.toAff`: shrink `Spec S` to `D(u0)` so that all fibres of `D(ω') → X` are nonempty.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

namespace PreChunk

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] (P : PreChunk K S)

theorem phi1 (x : Localization.Away P.ω →ₐ[K] K) (h1 : x (phiS P.μ P.ωr) ≠ 0) (s : S) (hs : (pR x) s ≠ 0) :
    x (phiS P.μ (numA (P.ρ s))) ≠ 0 := by
  have z : pair (pL x) (x.comp P.μ) P.ωr ≠ 0 := by rw [← phiS_pt]; exact h1
  obtain ⟨x', hx', hL, hR⟩ := exists_over_pair z
  have h2 : x' (P.ρ s) ≠ 0 := by rw [← AlgHom.comp_apply, P.r_m x x' hL hR]; exact hs
  have h3 := (numA_pt (P.ρ s) x').2 h2
  rw [hx', ← phiS_pt] at h3
  exact h3

theorem psi1 (x : Localization.Away P.ω →ₐ[K] K) (h1 : x (psiS P.μ P.ωl) ≠ 0) (s : S) (hs : (pL x) s ≠ 0) :
    x (psiS P.μ (numA (P.la s))) ≠ 0 := by
  have z : pair (x.comp P.μ) (pR x) P.ωl ≠ 0 := by rw [← psiS_pt]; exact h1
  obtain ⟨x', hx', hL, hR⟩ := exists_over_pair z
  have h2 : x' (P.la s) ≠ 0 := by rw [← AlgHom.comp_apply, P.l_m x x' hR hL]; exact hs
  have h3 := (numA_pt (P.la s) x').2 h2
  rw [hx', ← psiS_pt] at h3
  exact h3

variable [IsAlgClosed K] [IsDomain S] [Algebra.FiniteType K S]

theorem fibL_S (a : S →ₐ[K] K) (ha : a P.u0 ≠ 0) :
    ∃ b : S →ₐ[K] K, b P.u0 ≠ 0 ∧ pair a b (P.t1 * P.t2 * numA (P.μ P.u0)) ≠ 0 := by
  have hF := P.u0_left a ha
  rw [map_mul] at hF
  have h1 : pair a (pR P.x0) P.t1 ≠ 0 := left_ne_zero_of_mul hF
  obtain ⟨x1, hx1, hL1, -⟩ := exists_over_pair (numA_base (phiS P.μ P.ωr) _ h1)
  have hx1r : x1 (phiS P.μ P.ωr) ≠ 0 := (numA_pt (phiS P.μ P.ωr) x1).1 (by rw [hx1]; exact h1)
  have z1 : pair (pL x1) (x1.comp P.μ) P.ωr ≠ 0 := by rw [← phiS_pt]; exact hx1r
  obtain ⟨x1', hx1', hL1', hR1'⟩ := exists_over_pair z1
  have hr1 := P.r_m x1 x1' hL1' hR1'
  have w1 : pair a (x1.comp P.μ) (numA (phiS P.ρ P.ω)) ≠ 0 := by
    rw [← hL1, ← hx1', numA_pt, ← AlgHom.comp_apply, phiS_pt, hL1', hr1, ← base_pair, hx1]
    exact numA_base (phiS P.μ P.ωr) _ h1
  obtain ⟨c, hc1, hc2⟩ := exists_pt_ne2 (K := K) (f := slL a (numA (phiS P.ρ P.ω))) (g := P.u0)
    ⟨x1.comp P.μ, by rw [← AlgHom.comp_apply, slL_pt]; exact w1⟩ ⟨a, ha⟩
  rw [← AlgHom.comp_apply, slL_pt] at hc1
  obtain ⟨x', hx', hL', hR'⟩ := exists_over_pair (numA_base (phiS P.ρ P.ω) _ hc1)
  have hx'w : x' (phiS P.ρ P.ω) ≠ 0 := (numA_pt (phiS P.ρ P.ω) x').1 (by rw [hx']; exact hc1)
  have z2 : pair (pL x') (x'.comp P.ρ) P.ω ≠ 0 := by rw [← phiS_pt]; exact hx'w
  obtain ⟨x2, -, hL2, hR2⟩ := exists_over_pair z2
  have hm2 := P.m_r x' x2 hL2 hR2
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_pt_ne3 (K := K) (f := slL a (P.t1 * P.t2))
    (g := slL a (numA (P.μ P.u0))) (h := P.u0)
    ⟨pR P.x0, by rw [← AlgHom.comp_apply, slL_pt, map_mul]; exact hF⟩
    ⟨x'.comp P.ρ, by
      rw [← AlgHom.comp_apply, slL_pt, ← hL', ← hL2, ← hR2, ← base_pair, numA_pt, ← AlgHom.comp_apply, hm2, hR']
      exact hc2⟩
    ⟨a, ha⟩
  refine ⟨b, hb3, ?_⟩
  rw [← AlgHom.comp_apply, slL_pt] at hb1 hb2
  rw [map_mul]; exact mul_ne_zero hb1 hb2

theorem fibR_S (b : S →ₐ[K] K) (hb : b P.u0 ≠ 0) :
    ∃ a : S →ₐ[K] K, a P.u0 ≠ 0 ∧ pair a b (P.t1 * P.t2 * numA (P.μ P.u0)) ≠ 0 := by
  have hF := P.u0_right b hb
  rw [map_mul] at hF
  have h2 : pair (pL P.x0) b P.t2 ≠ 0 := right_ne_zero_of_mul hF
  obtain ⟨x1, hx1, -, hR1⟩ := exists_over_pair (numA_base (psiS P.μ P.ωl) _ h2)
  have hx1l : x1 (psiS P.μ P.ωl) ≠ 0 := (numA_pt (psiS P.μ P.ωl) x1).1 (by rw [hx1]; exact h2)
  have z1 : pair (x1.comp P.μ) (pR x1) P.ωl ≠ 0 := by rw [← psiS_pt]; exact hx1l
  obtain ⟨x1', hx1', hL1', hR1'⟩ := exists_over_pair z1
  have hl1 := P.l_m x1 x1' hR1' hL1'
  have w1 : pair (x1.comp P.μ) b (numA (psiS P.la P.ω)) ≠ 0 := by
    rw [← hR1, ← hx1', numA_pt, ← AlgHom.comp_apply, psiS_pt, hR1', hl1, ← base_pair, hx1]
    exact numA_base (psiS P.μ P.ωl) _ h2
  obtain ⟨c, hc1, hc2⟩ := exists_pt_ne2 (K := K) (f := slR b (numA (psiS P.la P.ω))) (g := P.u0)
    ⟨x1.comp P.μ, by rw [← AlgHom.comp_apply, slR_pt]; exact w1⟩ ⟨b, hb⟩
  rw [← AlgHom.comp_apply, slR_pt] at hc1
  obtain ⟨x', hx', hL', hR'⟩ := exists_over_pair (numA_base (psiS P.la P.ω) _ hc1)
  have hx'w : x' (psiS P.la P.ω) ≠ 0 := (numA_pt (psiS P.la P.ω) x').1 (by rw [hx']; exact hc1)
  have z2 : pair (x'.comp P.la) (pR x') P.ω ≠ 0 := by rw [← psiS_pt]; exact hx'w
  obtain ⟨x2, -, hL2, hR2⟩ := exists_over_pair z2
  have hm2 := P.m_l x' x2 hR2 hL2
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_pt_ne3 (K := K) (f := slR b (P.t1 * P.t2))
    (g := slR b (numA (P.μ P.u0))) (h := P.u0)
    ⟨pL P.x0, by rw [← AlgHom.comp_apply, slR_pt, map_mul]; exact hF⟩
    ⟨x'.comp P.la, by
      rw [← AlgHom.comp_apply, slR_pt, ← hR', ← hR2, ← hL2, ← base_pair, numA_pt, ← AlgHom.comp_apply, hm2, hL']
      exact hc2⟩
    ⟨b, hb⟩
  refine ⟨a, ha3, ?_⟩
  rw [← AlgHom.comp_apply, slR_pt] at ha1 ha2
  rw [map_mul]; exact mul_ne_zero ha1 ha2

end PreChunk

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

theorem uc_mul_x : uc (algebraMap K[X] F X) c0 * algebraMap K[X] F X =
    1 + algebraMap K F c0 * uc (algebraMap K[X] F X) c0 := by
  have h := sub_mul_uc (transcendental_xF K F) c0 0
  simp only [map_zero, sub_zero] at h
  rw [mul_comm]
  exact h

theorem uc_mul_sub : uc (algebraMap K[X] F X) c0 * (algebraMap K[X] F X - algebraMap K F c0) = 1 :=
  inv_mul_cancel₀ (sub_ne_zero_of_tr (transcendental_xF K F) c0)

theorem exists_uc_pow_mul_polyA {y : F} (hy : y ∈ polyX K F) :
    ∃ n : ℕ, uc (algebraMap K[X] F X) c0 ^ n * y ∈ polyA (algebraMap K[X] F X) {c0} := by
  have hw := uc_mem_polyA (algebraMap K[X] F X) (Finset.mem_singleton_self c0)
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨1, ?_⟩
    rw [pow_one, uc_mul_x]
    exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c0) hw)
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    rw [mul_add]
    exact Subalgebra.add_mem _ (pow_mul_mem_of_le hw (Nat.le_add_right m n) hm)
      (pow_mul_mem_of_le hw (Nat.le_add_left n m) hn)
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact Subalgebra.mul_mem _ hm hn

theorem exists_sub_pow_mul_polyX {y : F} (hy : y ∈ polyA (algebraMap K[X] F X) {c0}) :
    ∃ n : ℕ, (algebraMap K[X] F X - algebraMap K F c0) ^ n * y ∈ polyX K F := by
  have hw : algebraMap K[X] F X - algebraMap K F c0 ∈ polyX K F :=
    Subalgebra.sub_mem _ (Algebra.self_mem_adjoin_singleton K _) (Subalgebra.algebraMap_mem _ c0)
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    have hc' : c = c0 := Finset.mem_singleton.1 (Finset.mem_coe.1 hc)
    subst hc'
    exact ⟨1, by rw [pow_one, mul_comm, uc_mul_sub]; exact Subalgebra.one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    rw [mul_add]
    exact Subalgebra.add_mem _ (pow_mul_mem_of_le hw (Nat.le_add_right m n) hm)
      (pow_mul_mem_of_le hw (Nat.le_add_left n m) hn)
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact Subalgebra.mul_mem _ hm hn

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJCo =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`

`X1 K F = SymX K x 1` (`x = algebraMap K[X] F X`): the charts `Spec Sym¹ B_A` glued (JacSymB).
* `diag1 : B →ₐ Sym¹ B` (the single tensor factor) and its naturality `symMap_diag1`;
* `isReduced_X1`; `plA A θ`, the center of a `K`-point `θ` of `B_A` (`isCenter_plA`, `plA_restrict`);
* `chartAJ P0 A : chart A ⟶ J` (`Rfin (SynF c) ≅ B_{c} ⊆ B_A → Sym¹ B_A`, then `ajChart P0 c`), value `chartAJ_kpt`;
* **`ajX1 P0 : X1 K F ⟶ J`** glued (`JacChunk.glueY`); `ajX1_over`, **`ajX1_apply`**: the value at the closed
  point `colimit.ι A (kpt ψ)` is `ajPt P0 (plA A (ψ.comp diag1))` (class `[Q] - [P0]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- the instance diamonds on the nested localizations need nested synthPending (diagnostics, session 20)
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Diag

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]

/-- `B → Sym¹ B`: the single tensor factor (every element of `X¹` is `S_1`-invariant). -/
noncomputable def diag1 : B →ₐ[k] SymRing k B 1 :=
  (inc (k := k) (B := B) (g := 1) 0).codRestrict (SymRing k B 1) (fun b => by
    rw [mem_symRing]
    intro σ
    rw [Subsingleton.elim σ 1, one_smul])

theorem diag1_coe (b : B) : (diag1 (k := k) b : XPow k B 1) = inc 0 b := rfl

end Diag

section AJ1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance fact_transcendental_xF : Fact (Transcendental K (algebraMap K[X] F X)) := ⟨transcendental_xF K F⟩

end AJ1

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_BrD =====
section

/-!
# S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count

* generic: `deg_eq_one_of_const` (a place all of whose residues are constants has degree `1`),
  `exists_const_of_isAlgClosed` (over an algebraically closed field every residue is a constant);
* generic (constant field extensions): `exists_sum_fin/inf` (`A' = Σ L · A`), `const_of_base_fin/inf`;
* `degOne`: every place of `F-bar` contracts to a degree-1 place at all large levels;
* `sepB`, `contB_ne_mono`: places of `F-bar` are separated by their contractions;
* `uniqB`, `fibreB`, `exists_fibreB_singleton`: over a degree-1 level place there is exactly one place of `F-bar`;
* **`card_fibreB`**: `#{P | contB j P = Q} = deg Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenDeg

variable {L : Type*} [Field L] {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra L A]

/-- Over an algebraically closed field every residue is a constant. -/
theorem exists_const_of_isAlgClosed [IsAlgClosed L] [PlacesK.FDQ L A] (P : HeightOneSpectrum A) (y : A) :
    ∃ l : L, y - algebraMap L A l ∈ P.asIdeal := by
  haveI := PlacesK.moduleFinite_residue (K := L) P
  haveI := P.isPrime
  obtain ⟨l, hl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := A ⧸ P.asIdeal)).2
    (Ideal.Quotient.mk P.asIdeal y)
  refine ⟨l, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hl, IsScalarTower.algebraMap_apply L A (A ⧸ P.asIdeal),
    Ideal.Quotient.algebraMap_eq, sub_self]

end GenDeg

section Gen

end Gen

section DegOne

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_ThetaSquare_Plus =====
section

/-!
# Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings

For a `g`-tuple `a` of `k`-points of `B` and a slot `i0`, `plusMap a i0 : Sym^g B → R` sends a symmetric tensor to its
value at `(a_1, .., P, .., a_g)` with the generic point `P` of `B` in slot `i0`, where `ι : B →ₐ R` is any map
(the inclusion of the curve's coordinate ring in a larger chart ring). On `R`-points it is
`y ∘ plusMap = symPt (update a i0 (y ∘ ι))` (`comp_plusMap`), and on norms
`plusMap (Nm w) = ι w * ∏_{i ≠ i0} a_i(w)` (`plusMap_normS`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacSym

section PlusRing

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {R : Type*} [CommRing R] [Algebra k R]
  {R' : Type*} [CommRing R'] [Algebra k R'] {g : ℕ}

theorem ptOfR_comp_inc (a : Fin g → (B →ₐ[k] R)) (i : Fin g) : (ptOfR a).comp (inc i) = a i := by
  ext b
  simp only [inc, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, ptOfR_tprod]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem ptOfR_inc (a : Fin g → (B →ₐ[k] R)) (i : Fin g) (b : B) : ptOfR a (inc i b) = a i b :=
  AlgHom.congr_fun (ptOfR_comp_inc a i) b

theorem comp_ptOfR (φ : R →ₐ[k] R') (a : Fin g → (B →ₐ[k] R)) :
    φ.comp (ptOfR a) = ptOfR (fun i => φ.comp (a i)) := by
  apply PiTensorProduct.algHom_ext
  intro i
  change φ.comp ((ptOfR a).comp (inc i)) = (ptOfR _).comp (inc i)
  rw [ptOfR_comp_inc, ptOfR_comp_inc]

theorem ptOfR_eq_ptOf (a : Fin g → (B →ₐ[k] k)) : ptOfR a = ptOf a := by
  apply PiTensorProduct.algHom_ext
  intro i
  change (ptOfR a).comp (inc i) = (ptOf a).comp (inc i)
  rw [ptOfR_comp_inc, ptOf_inc]

/-- **The plus-curve on coordinate rings**: `Sym^g B → R`, `x ↦ x(a_1, .., P, .., a_g)` (`P` in slot `i0`). -/
noncomputable def plusMap (ι : B →ₐ[k] R) (a : Fin g → (B →ₐ[k] k)) (i0 : Fin g) : SymRing k B g →ₐ[k] R :=
  (ptOfR (plusTuple ι a i0)).comp (SymRing k B g).val

theorem plusMap_apply (ι : B →ₐ[k] R) (a : Fin g → (B →ₐ[k] k)) (i0 : Fin g) (x : SymRing k B g) :
    plusMap ι a i0 x = ptOfR (plusTuple ι a i0) (x : XPow k B g) := rfl

/-- `R`-points of the plus-curve: `y ∘ plusMap = symPt (update a i0 (y ∘ ι))`. -/
theorem comp_plusMap (ι : B →ₐ[k] R) (a : Fin g → (B →ₐ[k] k)) (i0 : Fin g) (y : R →ₐ[k] k) :
    y.comp (plusMap ι a i0) = symPt (Function.update a i0 (y.comp ι)) := by
  have h : y.comp (ptOfR (plusTuple ι a i0)) = ptOf (Function.update a i0 (y.comp ι)) := by
    rw [comp_ptOfR, ← ptOfR_eq_ptOf]
    congr 1
    funext i
    by_cases hi : i = i0
    · subst hi; simp [plusTuple]
    · rw [Function.update_of_ne hi]
      simp only [plusTuple, Function.update_of_ne hi]
      ext b
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
  ext x
  change y (ptOfR (plusTuple ι a i0) (x : XPow k B g)) = ptOf _ (x : XPow k B g)
  rw [← h]
  rfl

end PlusRing

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusC =====
section

/-!
# Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`

The plus-curve is placed on `R1 c0 := B_{c0} ⊔ Rfin ⊆ F`, which is both the localization of the chart ring
`B_{c0}` at `x' = 1/(x - c0)` (`isLocalization_bc_R1`) and the localization of `Rfin` at `x - c0`
(`isLocalization_rfin_R1`); both inclusions are open immersions on spectra. Also `Sym¹ B ≃ B` (`sym1Equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Sym1

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- `Sym¹ B → B`, the inverse of `diag1`. -/
noncomputable def undiag1 : SymRing k B 1 →ₐ[k] B :=
  (ptOfR (fun _ : Fin 1 => AlgHom.id k B)).comp (SymRing k B 1).val

theorem undiag1_diag1 (b : B) : undiag1 (diag1 (k := k) b) = b := by
  change ptOfR _ (diag1 (k := k) b : XPow k B 1) = b
  rw [diag1_coe, ptOfR_inc]
  rfl

theorem inc_comp_ptOfR_id :
    (inc (k := k) (B := B) (g := 1) 0).comp (ptOfR (fun _ : Fin 1 => AlgHom.id k B)) =
      AlgHom.id k (XPow k B 1) := by
  apply PiTensorProduct.algHom_ext
  intro i
  rw [Subsingleton.elim i 0]
  change ((inc 0).comp (ptOfR (fun _ : Fin 1 => AlgHom.id k B))).comp (inc 0) = (AlgHom.id k _).comp (inc 0)
  rw [AlgHom.comp_assoc, ptOfR_comp_inc, AlgHom.comp_id, AlgHom.id_comp]

theorem diag1_undiag1 (x : SymRing k B 1) : diag1 (undiag1 x) = x := by
  apply Subtype.ext
  rw [diag1_coe]
  change ((inc 0).comp (ptOfR (fun _ : Fin 1 => AlgHom.id k B))) (x : XPow k B 1) = _
  rw [inc_comp_ptOfR_id]
  rfl

/-- **`Sym¹ B ≃ B`.** -/
noncomputable def sym1Equiv : SymRing k B 1 ≃ₐ[k] B :=
  AlgEquiv.ofAlgHom undiag1 diag1 (AlgHom.ext undiag1_diag1) (AlgHom.ext diag1_undiag1)

@[simp] theorem sym1Equiv_apply (x : SymRing k B 1) : sym1Equiv x = undiag1 x := rfl

@[simp] theorem sym1Equiv_symm_apply (b : B) : sym1Equiv.symm b = diag1 (k := k) b := rfl

end Sym1

section PlusC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

@[simp] theorem coe_inclB (b : Bc F c0) : ((inclB c0 b : R1 F c0) : F) = b := rfl

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacSymB_Height =====
section

/-!
# S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`

Specialising the first `j` coordinates at a `k`-point gives a strictly increasing chain of `g + 1` primes of `X^g`
below the point; integrality (incomparability) keeps it strict on `Sym^g X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Height

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

/-- Specialise the coordinates `l < j` at `a l`. -/
noncomputable def specHom (a : Fin g → (B →ₐ[k] k)) (j : ℕ) : XPow k B g →ₐ[k] XPow k B g :=
  liftFam (fun l => if (l : ℕ) < j then (Algebra.ofId k (XPow k B g)).comp (a l) else inc l)

end Height

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_FF =====
section

/-!
# S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`

* `ffMap_Spec_algebraMap`: `Spec f` acts on fractions through `f`; `isIso_ffMap_openImm`.
* `rhoA A : Sym¹ B_A → F`, `psiA A : K(cht A) → F` (fractions), `PsiA A := psiA A ∘ ι_A^*`;
* `PsiA_eq`: chart independence; `PsiX := PsiA {0}`, `PsiA_eq_PsiX`; `PsiX_surjective`;
* `phiX : F ≃+* K(X1)` (inverse of `PsiX`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section FFSpec

end FFSpec

section FFX1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance fact_trX : Fact (Transcendental K (algebraMap K[X] F X)) := ⟨transcendental_xF K F⟩

end FFX1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_GOS_B_Cot =====
section

/-!
# S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)

A `Cotrace dK dL` packages the place map `pr : ιL → ιK` (with a section), ramification indices `e`,
the different exponents `d ≥ 0`, a `K`-linear trace `tr : L → K`, and the local facts
F2 (`trace_le`), F4 (`trace_sharp`), R (`resid`) and fibrewise approximation (`approx`).
Here: the conorm `con`, the semilocal adeles `S` (constant on fibres), the trace `Tfun` on them, and
* `Tfun_mem_AD`: `α ∈ S ∩ A_L(con D + d) → T α ∈ A_K(D)`;
* `Tfun_mem_adeles`: `α ∈ S → T α ∈ adeles_K`;
* `exists_S_sub_mem_AD` (F1): every adele of `L` is `s + a` with `s ∈ S`, `a ∈ A_L(E)`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)

/-- **F1.** Every adele of `L` is a semilocal adele plus an element of `A_L(E)`. -/
theorem exists_S_sub_mem_AD {α : ιL → L} (hα : α ∈ dL.adeles) (E : ιL →₀ ℤ) :
    ∃ s ∈ c.S, α - s ∈ dL.AD E := by
  choose y hy using fun P => c.approx P α E
  have hsub : α - (fun Q => y (c.pr Q)) ∈ dL.AD E := dL.mem_AD.2 fun Q => hy (c.pr Q) Q rfl
  refine ⟨fun Q => y (c.pr Q), ⟨?_, fun Q => by simp only [c.pr_sec]⟩, hsub⟩
  have := dL.adeles.sub_mem hα (dL.AD_le_adeles E hsub)
  rwa [sub_sub_cancel] at this

variable [IsScalarTower Fq K L]

theorem Tfun_mem_AD {α : ιL → L} (hα : α ∈ c.S) {D : ιK →₀ ℤ} (hD : α ∈ dL.AD (c.con D + c.d)) :
    c.Tfun α ∈ dK.AD D := by
  rw [dK.mem_AD]
  intro P
  rw [Tfun_apply]
  apply c.trace_le P (D P)
  intro Q hQ
  have h1 := dL.mem_AD.1 hD Q
  rw [hα.2 Q, Finsupp.add_apply, con_apply, hQ] at h1
  exact h1

theorem Tfun_mem_adeles {α : ιL → L} (hα : α ∈ c.S) : c.Tfun α ∈ dK.adeles := by
  rw [dK.mem_adeles]
  apply ((dL.mem_adeles.1 hα.1).image c.pr).subset
  intro P hP
  simp only [Set.mem_ofPred_eq, Tfun_apply] at hP
  by_contra h
  apply absurd hP (not_lt.2 _)
  have h0 := c.trace_le P 0 (α (c.sec P)) fun Q hQ => by
    have hQ' : ¬ 1 < dL.v Q (α Q) := fun h' => h ⟨Q, h', hQ⟩
    rw [hα.2 Q, hQ] at hQ'
    rw [mul_zero, zero_add]
    have hd0 : (0 : ℤ) ≤ c.d Q := c.d_nonneg Q
    exact (not_lt.1 hQ').trans (by rw [← exp_zero]; exact exp_le_exp.2 hd0)
  rwa [exp_zero] at h0

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Cot2 =====
section

/-!
# S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)

For `c : Cotrace dK dL` and a Weil differential `η ∈ Ω_K(W)`:
* `omega`: `α ↦ η (T s)` for any semilocal `s ≡ α mod A_L(con W + d)` (F1; F2 makes it well defined);
* `omega_apply`: `ω α = η (T s)` whenever `α - s ∈ A_L(con W + d)`, `s ∈ S`;
* `omega_mem_Omega`: `ω ∈ Ω_L(con W + d)`;
* `eta_mem_of_omega_mem`: F4 + R turn `ω ∈ Ω_L(con W + d + Q0)` into `η ∈ Ω_K(W + pr Q0)`;
* **`isCanonical_con`**: `W` canonical for `K` ⟹ `con W + d` canonical for `L`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L] [IsScalarTower Fq K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)
variable {η : Module.Dual Fq dK.adeles}

/-- The trace of a semilocal adele, as an adele of `K`. -/
def Tad {s : ιL → L} (hs : s ∈ c.S) : dK.adeles := ⟨c.Tfun s, c.Tfun_mem_adeles hs⟩

@[simp] theorem coe_Tad {s : ιL → L} (hs : s ∈ c.S) : (c.Tad hs : ιK → K) = c.Tfun s := rfl

omit [IsScalarTower Fq K L] in
theorem exists_sel (α : dL.adeles) (E : ιL →₀ ℤ) :
    ∃ s : ιL → L, s ∈ c.S ∧ (α : ιL → L) - s ∈ dL.AD E := by
  obtain ⟨s, hs, h⟩ := c.exists_S_sub_mem_AD α.2 E
  exact ⟨s, hs, h⟩

/-- A chosen semilocal adele congruent to `α` modulo `A_L(E)` (F1). -/
def sel (E : ιL →₀ ℤ) (α : dL.adeles) : ιL → L := (c.exists_sel α E).choose

omit [IsScalarTower Fq K L] in
theorem sel_mem (E : ιL →₀ ℤ) (α : dL.adeles) : c.sel E α ∈ c.S := (c.exists_sel α E).choose_spec.1

omit [IsScalarTower Fq K L] in
theorem sub_sel_mem (E : ιL →₀ ℤ) (α : dL.adeles) : (α : ιL → L) - c.sel E α ∈ dL.AD E :=
  (c.exists_sel α E).choose_spec.2

/-- `α ↦ η (T (sel α))`. -/
def omegaFun (η : Module.Dual Fq dK.adeles) (E : ιL →₀ ℤ) (α : dL.adeles) : Fq :=
  η (c.Tad (c.sel_mem E α))

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_BS =====
section

/-!
# S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`

For `F = 𝔽_q(T)` the residue field of `R_∞` at `∞` is `𝔽_q` (`exists_sub_mem_span_piInf`), so every `r ∈ R_∞` has
the constant residue `a ∈ 𝔽_q` at every boundary prime (`hres_inf`); `exists_pi1geo_smul` (S4-CP4a) then makes any
two boundary primes `π₁^geo`-conjugate: **`bdryS_subsingleton`**, and with `nonempty_bdryS` the boundary type
`BdryS` of `bdryInf` is a singleton.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh CP4a
open scoped Pointwise

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]

omit [Fintype Fq] in
theorem mem_Oinf_of_rinf (r : Rinf Fq (RatFunc Fq)) : (r : RatFunc Fq) ∈ Oinf Fq := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 r.2
  rw [← hy]
  exact y.2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_B_Scl =====
section

/-!
# S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)

Two Riemann-Roch data `d1 : Data Fq F ι1`, `d2 : Data k F ι2` for a tower `Fq ⊆ k ⊆ F`, with a bijection
`e : ι2 ≃ ι1` of the places, equal valuations and `deg₁ (e i) = n deg₂ i`, `n = [k : Fq]`:

* `LD_scl`, `ell_scl`: `L₁(D) = L₂(D ∘ e)` and `ℓ₁(D) = [k : Fq] ℓ₂(D ∘ e)`;
* `degD_scl`: `deg₁ D = n deg₂ (D ∘ e)`;
* `gamma_scl`, **`genus_scl`**: `γ₁ = n γ₂` and `g₁ = n g₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.GOS

open RR

section Scl

variable {Fq k F ι1 ι2 : Type*} [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Field F] [Algebra Fq k]
  [Algebra k F] [Algebra Fq F] [IsScalarTower Fq k F] (d1 : Data Fq F ι1) (d2 : Data k F ι2) (e : ι2 ≃ ι1)
  (hv : ∀ i, d1.v (e i) = d2.v i)

include hv in
theorem LD_scl (D : ι1 →₀ ℤ) (f : F) : f ∈ d1.LD D ↔ f ∈ d2.LD (D.equivMapDomain e.symm) := by
  rw [Data.mem_LD, Data.mem_LD]
  constructor
  · intro h i
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, ← hv]
    exact h (e i)
  · intro h j
    have := h (e.symm j)
    rwa [Finsupp.equivMapDomain_apply, Equiv.symm_symm, ← hv, Equiv.apply_symm_apply] at this

end Scl

end RamanujanPetersson.GOS


end


