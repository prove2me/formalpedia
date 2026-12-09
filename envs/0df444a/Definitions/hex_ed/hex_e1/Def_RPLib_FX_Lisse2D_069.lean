-- Prove2me | Definitions.hex_ed.hex_e1.Def_RPLib_FX_Lisse2D_069
-- name    : RPLib_FX_Lisse2D_069
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:33:01.983011+00:00
-- url     : https://prove2.me/theorems/ede1dde5-8a4e-5545-8faf-6bb852d6a8c4
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 069
-- statement:
--   File 069 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
--   * `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
--   * `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
--   * `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
--   * `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
--   * `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
--   * `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_58.hex_c2.Def_RPLib_FX_Lisse2D_066
import Definitions.hex_37.hex_6c.Def_RPLib_FX_Lisse2D_067

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 069

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
* `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
* `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
* `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
* `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
* `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
* `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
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

/-- The defect of effective divisors is bounded by the Riemann-input constant. -/
theorem defect_le_of_nonneg (hd : d.Axioms) {B : ι →₀ ℤ} (hBdeg : 0 < d.degD B) {c : ℤ}
    (hc : ∀ n : ℕ, (n : ℤ) * d.degD B - c ≤ d.ell (n • B)) {A : ι →₀ ℤ} (hA : 0 ≤ A) :
    d.degD A - d.ell A ≤ c := by
  set n : ℕ := (c + d.degD A).toNat + 1 with hn
  have h1 : (n : ℤ) ≥ c + d.degD A + 1 := by omega
  have h2 : (n : ℤ) * d.degD B ≥ n := by
    have : (1 : ℤ) ≤ d.degD B := hBdeg
    nlinarith
  have hle : n • B - A ≤ n • B := sub_le_self _ hA
  have h3 := (ell_sub_le hd.1 hle).1
  rw [degD_sub] at h3
  have hcn := hc n
  have hpos : 0 < d.ell (n • B - A) := by
    rw [degD_nsmul] at h3
    omega
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_ell_pos hpos
  have hdiv := (d.mem_LD_iff_div hz0).1 hz
  have hA2 : A + d.div z⁻¹ ≤ n • B := by
    rw [d.div_inv hz0, Finsupp.le_def]
    intro i
    have := Finsupp.le_def.1 hdiv i
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  have h4 := (ell_sub_le hd.1 hA2).1
  rw [d.ell_add_div (inv_ne_zero hz0), degD_add, hd.deg_div _ (inv_ne_zero hz0), degD_nsmul] at h4
  linarith

/-- Riemann's bound: `deg D - ℓ D` is bounded above. -/
theorem defect_le (hd : d.Axioms) : ∃ c : ℤ, ∀ D : ι →₀ ℤ, d.degD D - d.ell D ≤ c := by
  obtain ⟨B, _, hBdeg, C, hC, c0, hc0⟩ := hd.riemannInput
  have hc : ∀ n : ℕ, (n : ℤ) * d.degD B - (c0 + d.degD C) ≤ d.ell (n • B) := fun n => by
    have h1 := (ell_sub_le hd.1 (le_add_of_nonneg_right hC : n • B ≤ n • B + C)).1
    rw [degD_add] at h1
    have := hc0 n
    linarith
  refine ⟨c0 + d.degD C, fun D => ?_⟩
  have h1 := (ell_sub_le hd.1 (le_sup_left : D ≤ D ⊔ 0)).1
  have h2 := defect_le_of_nonneg hd hBdeg hc (le_sup_right : (0 : ι →₀ ℤ) ≤ D ⊔ 0)
  linarith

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

/-! ### Elements with distinct pole orders at `P0` -/

/-- `ℓ((n-1) P0) ≤ deg P0 · #{pole orders a < n attained at P0}`. -/
theorem ell_single_le {d : Data Fq F ι} (hd : d.Axioms) (P0 : ι) (n : ℕ) :
    d.ell (Finsupp.single P0 ((n : ℤ) - 1)) ≤ d.deg P0 * (ordSet d P0 n).card := by
  classical
  induction n with
  | zero =>
    have h : d.degD (Finsupp.single P0 (((0 : ℕ) : ℤ) - 1)) < 0 := by
      rw [d.degD_single]
      have := hd.deg_pos P0
      push_cast
      have : (0 : ℤ) < d.deg P0 := by exact_mod_cast this
      linarith
    rw [Data.ell_eq_zero_of_degD_neg hd h]
    exact Nat.zero_le _
  | succ n ih =>
    have h2 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [h2]
    by_cases hn : ∃ f ∈ d.LD (Finsupp.single P0 (n : ℤ)), d.v P0 f = exp (n : ℤ)
    · have hS : ordSet d P0 (n + 1) = insert n (ordSet d P0 n) := by
        ext a
        simp only [mem_ordSet, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hf⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
          · exact Or.inr ⟨ha, hf⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨ha, hf⟩)
          · exact ⟨Nat.lt_succ_self _, hn⟩
          · exact ⟨Nat.lt_succ_of_lt ha, hf⟩
      have hnot : n ∉ ordSet d P0 n := fun h => (lt_irrefl n) (mem_ordSet.1 h).1
      rw [hS, Finset.card_insert_of_notMem hnot]
      have h1 := (Data.ell_sub_le hd.toAxioms0 (single_sub_one_le P0 (n : ℤ))).1
      rw [d.degD_single, d.degD_single] at h1
      have ih' : (d.ell (Finsupp.single P0 ((n : ℤ) - 1)) : ℤ) ≤ d.deg P0 * (ordSet d P0 n).card := by
        exact_mod_cast ih
      have : (d.ell (Finsupp.single P0 (n : ℤ)) : ℤ) ≤ d.deg P0 * ((ordSet d P0 n).card + 1) := by
        linarith
      exact_mod_cast this
    · have hS : ordSet d P0 (n + 1) = ordSet d P0 n := by
        ext a
        simp only [mem_ordSet]
        constructor
        · rintro ⟨ha, hf⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
          · exact ⟨ha, hf⟩
          · exact absurd hf hn
        · rintro ⟨ha, hf⟩
          exact ⟨Nat.lt_succ_of_lt ha, hf⟩
      have hL : d.LD (Finsupp.single P0 (n : ℤ)) = d.LD (Finsupp.single P0 ((n : ℤ) - 1)) := by
        refine le_antisymm (fun f hf => ?_) (d.LD_mono (single_sub_one_le P0 n))
        rw [Data.mem_LD] at hf ⊢
        intro i
        by_cases hi : i = P0
        · rw [hi]
          have h1 := hf P0
          rw [Finsupp.single_eq_same] at h1 ⊢
          have h3 : d.v P0 f ≠ exp (n : ℤ) := fun h => hn ⟨f, d.mem_LD.2 hf, h⟩
          exact lt_exp_iff_le_exp_sub_one.1 (lt_of_le_of_ne h1 h3)
        · have h1 := hf i
          have hi' : P0 ≠ i := Ne.symm hi
          simp only [Finsupp.single_apply, hi', if_false] at h1 ⊢
          exact h1
      rw [hS]
      have : d.ell (Finsupp.single P0 (n : ℤ)) = d.ell (Finsupp.single P0 ((n : ℤ) - 1)) := by
        unfold Data.ell; rw [hL]
      rw [this]
      exact ih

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

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

theorem moduleFinite_of_algHom (Fq : Type*) [Field Fq] {k S : Type*} [Field k] [Algebra Fq k]
    [CommRing S] [Algebra Fq S] (φ : k →ₐ[Fq] S) (P : Ideal S) [P.IsMaximal] [Finite (S ⧸ P)] :
    Module.Finite Fq k ∧ finrank Fq k ∣ finrank Fq (S ⧸ P) := by
  letI : Field (S ⧸ P) := Ideal.Quotient.field P
  let ψ : k →ₐ[Fq] S ⧸ P := (Ideal.Quotient.mkₐ Fq P).comp φ
  letI : Algebra k (S ⧸ P) := ψ.toRingHom.toAlgebra
  have : IsScalarTower Fq k (S ⧸ P) := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have : Module.Finite Fq (S ⧸ P) := Module.Finite.of_finite
  have : Module.Finite k (S ⧸ P) := Module.Finite.of_restrictScalars_finite Fq k (S ⧸ P)
  have : Module.Finite Fq k :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom Fq k (S ⧸ P)).toLinearMap
      (algebraMap k (S ⧸ P)).injective
  exact ⟨inferInstance, Dvd.intro _ (Module.finrank_mul_finrank Fq k (S ⧸ P))⟩

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem not_isField_Rinf : ¬ IsField (Rinf Fq F) := by
  rw [← Algebra.IsIntegral.isField_iff_isField (algebraMap_Oinf_Rinf_injective Fq F)]
  exact IsDiscreteValuationRing.not_isField _

/-- There is at least one place over `x = ∞`. -/
theorem nonempty_infPlace : Nonempty (HeightOneSpectrum (Rinf Fq F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Rinf Fq F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (not_isField_Rinf Fq F)⟩⟩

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

-- ===== S4.Def_RP_PicDescent_D1 =====
section

/-!
# S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension

Generic setting of C1 (`F'` with an `F`-basis `c'_j = algebraMap L F' (c j)`, `c` an `Fq`-basis of `L`).
* `fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F'`; `gal τ : F' ≃ₐ[F] F'` acts by `τ ⊗ id`; `galHom` is an injective group hom;
  `gal_algebraMap_L : gal τ l' = (τ l)'`.
* `mem_range_of_forall_gal`: the fixed field of all `gal τ` is `F` (Artin, `[F' : F] = [L : Fq] = #Gal(L/Fq)`).
* On a ring `A' ≃ L ⊗ A` (C1 `tensorEquiv`): `galA' τ` with `algebraMap_galA'`, `galA'Hom`, `toA' : A → A'`,
  `exists_toA'_eq` (fixed elements of `A'` come from `A`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.PicDescent

section Galois

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))

/-- `τ ↦ gal τ` as a group hom. -/
noncomputable def galHom : (L ≃ₐ[Fq] L) →* (F' ≃ₐ[F] F') where
  toFun := gal hli hsp
  map_one' := AlgEquiv.ext fun x => by
    obtain ⟨t, rfl⟩ := (fieldEquiv hli hsp).surjective x
    rw [gal_fieldEquiv, AlgEquiv.one_apply]
    congr 1
    exact DFunLike.congr_fun (Algebra.TensorProduct.congr_refl (S := Fq) (R := Fq) (A := L) (B := F)) t
  map_mul' τ1 τ2 := AlgEquiv.ext fun x => by
    obtain ⟨t, rfl⟩ := (fieldEquiv hli hsp).surjective x
    rw [AlgEquiv.mul_apply, gal_fieldEquiv, gal_fieldEquiv, gal_fieldEquiv]
    congr 1
    exact DFunLike.congr_fun
      (Algebra.TensorProduct.congr_trans τ2 τ1 (AlgEquiv.refl : F ≃ₐ[Fq] F) AlgEquiv.refl) t

theorem galHom_apply (τ : L ≃ₐ[Fq] L) : galHom hli hsp τ = gal hli hsp τ := rfl

theorem galHom_injective : Function.Injective (galHom hli hsp) := by
  rw [injective_iff_map_eq_one]
  intro τ hτ
  ext l
  have h := congrArg (fun g : F' ≃ₐ[F] F' => g (algebraMap L F' l)) hτ
  simp only [galHom_apply, gal_algebraMap_L, AlgEquiv.one_apply] at h
  exact (algebraMap L F').injective h

/-- **The fixed field of `Gal(L/Fq)` acting on `F'` is `F`.** -/
theorem mem_range_of_forall_gal [Finite L] (x : F') (hx : ∀ τ : L ≃ₐ[Fq] L, gal hli hsp τ x = x) :
    x ∈ (algebraMap F F').range := by
  have : FiniteDimensional F F' := Module.Finite.of_basis (Module.Basis.mk hli hsp)
  have hcard : Nat.card (galHom hli hsp).range = Module.finrank F F' := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (galHom_injective hli hsp)).toEquiv,
      IsGalois.card_aut_eq_finrank, finrank_F' hli hsp]
  have h1 : Module.finrank (IntermediateField.fixedField (galHom hli hsp).range) F' =
      Module.finrank F F' := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard]
  have h2 := Module.finrank_mul_finrank F (IntermediateField.fixedField (galHom hli hsp).range) F'
  rw [h1] at h2
  have hpos : 0 < Module.finrank F F' := Module.finrank_pos
  have h3 : Module.finrank F (IntermediateField.fixedField (galHom hli hsp).range) = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (h2.trans (one_mul _).symm)
  rw [IntermediateField.finrank_eq_one_iff] at h3
  have hmem : x ∈ IntermediateField.fixedField (galHom hli hsp).range := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨τ, rfl⟩
    exact hx τ
  rw [h3, IntermediateField.mem_bot] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

section Rings

variable {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)

theorem gal_tensorMap (τ : L ≃ₐ[Fq] L) (t : L ⊗[Fq] A) :
    gal hli hsp τ (tensorMap Fq L F F' A t) =
      tensorMap Fq L F F' A (Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[Fq] A) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul l a =>
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, tensorMap_tmul, tensorMap_tmul,
      Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes, gal_algebraMap_L]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

theorem algebraMap_galA' (τ : L ≃ₐ[Fq] L) (y : A') :
    algebraMap A' F' (galA' hli hsp hA hA' hc τ y) = gal hli hsp τ (algebraMap A' F' y) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv hA hA' hli hsp hc).surjective y
  have e1 : galA' hli hsp hA hA' hc τ (tensorEquiv hA hA' hli hsp hc t) =
      tensorEquiv hA hA' hli hsp hc (Algebra.TensorProduct.congr τ AlgEquiv.refl t) := by
    show tensorEquiv hA hA' hli hsp hc (Algebra.TensorProduct.congr τ AlgEquiv.refl
      ((tensorEquiv hA hA' hli hsp hc).symm (tensorEquiv hA hA' hli hsp hc t))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [e1, algebraMap_tensorEquiv, algebraMap_tensorEquiv]
  exact (gal_tensorMap hli hsp τ t).symm

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- The generic Galois isomorphism `θ_s : Gal(η̄_{A¹}) ≃* Gal(η̄_A)` on the chart at `s`. -/
def thetaP1 (s : P1 k) : Gal (GenBr.genPt (Polynomial k)) ≃* Gal (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genGal (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

theorem thetaP1_apply (σ : Gal (GenBr.genPt (Polynomial k))) (x : SeparableClosure (GenBr.genField A)) :
    thetaP1 j s σ x = sepP1 j s (σ ((sepP1 j s).symm x)) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  trGal_apply (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)
    (genEta (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_fst (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_snd (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)) σ x

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_PicDescent_D3 =====
section

/-!
# S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`

Setting of D1 section `Rings` plus an algebra `A → A'` compatible with `F → F'`.
* `algebraMap_A_A'`: `algebraMap A A' = toA'`; `eAB : A ⊗[Fq] L ≃ₐ[A] A'`.
* `moduleFree`, `moduleFinite`, `finrank_A_A'` (`= [L : Fq]`), `formallyUnramified`, `isTorsionFree`.
* `galAct`: `Gal(L/Fq)` acts on `A'` by `galA'`; `smulCommClass`, `isInvariant` (fixed ring `A`),
  `exists_pullH_of_under_eq`: `Gal(L/Fq)` is transitive on the places of `A'` over a place of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Pointwise
open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Pair

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

/-- `galA' τ` fixes `A`. -/
theorem galA'_algebraMap (τ : L ≃ₐ[Fq] L) (a : A) :
    galA' hli hsp hA hA' hc τ (algebraMap A A' a) = algebraMap A A' a :=
  hA' (by rw [algebraMap_galA', ← IsScalarTower.algebraMap_apply A A' F',
    IsScalarTower.algebraMap_apply A F F', AlgEquiv.commutes])

end Pair

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4a =====
section

/-!
# S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic

Setting of D3 (Dedekind `A`, `A'`, finite `L`).
* `cont w = w ∩ A` (contraction); `ord_cont`: `ord_{cont w} f = ord_w f'`; fibres finite (`finite_cont`)
  and nonempty (`exists_cont_eq`); `deg_cont_mul`: `deg (cont w) · f(w) = [L : Fq] · deg_L w`;
  `sum_deg_cont`: `Σ_{cont w = v} deg_L w = deg v`.
* Galois: `cont_pullH`, `ord_pullH` (`ord_{τ⁻¹ w} f = ord_w (gal τ f)`), `pullH_pullH`, `pullH_one`,
  `plEquiv`, `exists_pullH_of_cont_eq` (transitivity on fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section PairPlaces

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']
  [IsDedekindDomain A] [IsDedekindDomain A'] [Finite L]

/-- **Transport of orders**: `ord_{τ⁻¹ w} f = ord_w (gal τ f)`. -/
theorem ord_pullH [IsFractionRing A' F'] (τ : L ≃ₐ[Fq] L) (w : HeightOneSpectrum A') (f : F') :
    Places.ord (pullH (galA' hli hsp hA hA' hc τ) w) f = Places.ord w (gal hli hsp τ f) := by
  unfold Places.ord
  rw [valuation_pullH (galA' hli hsp hA hA' hc τ) (gal hli hsp τ).toRingEquiv
    (fun b => algebraMap_galA' hli hsp hA hA' hc τ b) w f]
  rfl

end PairPlaces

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
variable (h : RR.IsConstExt Fq F L F' c)

theorem towerFin : letI := algFin h; IsScalarTower (Rfin Fq F) (Rfin L F') F' := by
  letI := algFin h
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  rw [IsScalarTower.algebraMap_apply (Rfin Fq F) F F' a]
  exact (algebraMap_toA' h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin a).symm

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CP4a_Bres =====
section

/-!
# S4-CP4a, part e3a: the constant residue map of a boundary prime

* `exists_frob_pow_of_finite`: two embeddings of a finite field `k ⊇ k0` into a field that agree on `k0`
  differ by a power of the `#k0`-Frobenius.
* `bres Q hQ : R0 →+* K_U`: `r ↦` the constant congruent to `r` modulo the boundary prime `Q` (via `resEquiv`),
  with `bres_spec`, `bres_eq`, `bres_isConst`, `bres_ker`, `bres_const`.
* Transport: `bres_smul` (`bres (σ Q) = σ ∘ bres Q`), `bres_geo` (`π₁^geo` does not change it), `bres_frob_pow`
  (`bres (φ^j Q) = Frob_q^j ∘ bres Q` for a Frobenius lift `φ`).
* `bres_conj`: equal residue maps force `π₁^geo`-conjugate primes (`exists_pi1geo_smul`).
* `exists_bres_eq`: every `k0`-compatible `χ : R0 →+* K_U` with nonzero kernel is `bres Q` of a boundary prime
  (lying over, `exists_frob_pow_of_finite`, then `φ^j`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section FinFrob

end FinFrob

section Bres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)

set_option synthInstance.maxHeartbeats 200000 in
theorem bres_frob_pow {φ : Pi1 A K} (hφ : IsFrobLift A K (p ^ e) φ) (Q : Ideal (proChart A K R0))
    (hQ : IsBdryPrime A K R0 Q) (j : ℕ) (r : R0) :
    bres he hζ hgood (φ ^ j • Q) (isBdryPrime_smul A K R0 _ hQ) r = bres he hζ hgood Q hQ r ^ ((p ^ e) ^ j) := by
  induction j with
  | zero =>
    rw [bres_congr he hζ hgood ((congrArg (fun g : Pi1 A K => g • Q) (pow_zero φ)).trans (one_smul (Pi1 A K) Q)) _ hQ, pow_zero, pow_one]
  | succ j ih =>
    rw [bres_congr he hζ hgood ((congrArg (fun g : Pi1 A K => g • Q) (pow_succ' φ j)).trans (mul_smul φ (φ ^ j) Q)) _
      (isBdryPrime_smul A K R0 φ (isBdryPrime_smul A K R0 _ hQ)),
      bres_frob he hζ hgood hφ (φ ^ j • Q) (isBdryPrime_smul A K R0 _ hQ), ih, ← pow_mul,
      pow_succ]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Surjectivity**: a `k0`-compatible `χ : R0 →+* K_U` with nonzero kernel is the residue map of a boundary
prime. -/
theorem exists_bres_eq {φ : Pi1 A K} (hφ : IsFrobLift A K (p ^ e) φ) {k0 : Type} [Field k0] [Fintype k0]
    [Algebra k0 R0] (hq0 : Fintype.card k0 = p ^ e) (χ : R0 →+* maxUnram A K)
    (hχ : ∀ a : k0, χ (algebraMap k0 R0 a) = algebraMap R0 (maxUnram A K) (algebraMap k0 R0 a))
    (hker : RingHom.ker χ ≠ ⊥) :
    ∃ (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q), bres he hζ hgood Q hQ = χ := by
  have hinj := algebraMap_proChart_injective (A := A) (K := K) (R0 := R0)
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  obtain ⟨Q, -, hQp, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ)
    (⊥ : Ideal (proChart A K R0)) (fun x hx => by
      have h0 : algebraMap R0 (proChart A K R0) x = 0 := Ideal.mem_bot.1 (Ideal.mem_comap.1 hx)
      rw [hinj (h0.trans (map_zero _).symm)]
      exact zero_mem _)
  have hQ : IsBdryPrime A K R0 Q := ⟨hQp, fun h0 => hker (by
    rw [← hQP, h0]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩)⟩
  haveI := hQp
  haveI := (hgood Q hQ).1
  have hunder : Q.under R0 = RingHom.ker χ := hQP
  haveI : (Q.under R0).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R0 ⧸ Q.under R0))
  letI := Ideal.Quotient.field (Q.under R0)
  have hconst : ∀ a : k0, IsConst (p ^ e) (algebraMap R0 (maxUnram A K) (algebraMap k0 R0 a)) := fun a =>
    ⟨1, one_pos, by rw [pow_one, ← map_pow, ← map_pow, ← hq0, FiniteField.pow_card]⟩
  have H1 : ∀ a ∈ Q.under R0, bres he hζ hgood Q hQ a = 0 := fun a ha => (bres_ker he hζ hgood Q hQ a).2 ha
  have H2 : ∀ a ∈ Q.under R0, χ a = 0 := fun a ha => (RingHom.mem_ker).1 (hunder ▸ ha)
  have hfg : ∀ a : k0, Ideal.Quotient.lift (Q.under R0) (bres he hζ hgood Q hQ) H1
      (algebraMap k0 (R0 ⧸ Q.under R0) a) = Ideal.Quotient.lift (Q.under R0) χ H2 (algebraMap k0 (R0 ⧸ Q.under R0) a) := by
    intro a
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, hχ,
      bres_const he hζ hgood Q hQ (hconst a)]
  obtain ⟨j, hj⟩ := exists_frob_pow_of_finite _ _ hfg
  refine ⟨φ ^ j • Q, isBdryPrime_smul A K R0 _ hQ, RingHom.ext fun r => ?_⟩
  rw [bres_frob_pow he hζ hgood hφ Q hQ j r]
  have h3 := hj (Ideal.Quotient.mk _ r)
  rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, hq0] at h3
  exact h3.symm

end Bres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_PicDescent_D5 =====
section

/-!
# S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension

For `h : RR.IsConstExt Fq F L F' c` with `constField Fq F = ⊥`, `π = frobL Fq L` the ARITHMETIC Frobenius `x ↦ x ^ q`
of `L / Fq` (review R4), acting on `F' = L ⊗ F` by `frobF h = π ⊗ id`, on divisors by `actD h π` and on classes by
`actPic h π`:
* `conormPic h : Pic Fq F →+ Pic L F'`, `degPic_conormPic` (degree preserved), `actPic_conormPic` (image is fixed);
* `conormPic_injective` (Hilbert 90 for `L / Fq`, `hilbert90_cyclic`);
* `exists_conormPic_eq`: every `π`-fixed class comes from `F` (Hilbert 90 for `F' / F` plus surjectivity of the norm
  `L^× → Fq^×`, i.e. `Br(Fq) = 0`, `exists_pnorm_frob_eq`);
* **`picEquiv h hk : Pic Fq F ≃+ fixedPic h`** (`Pic(F) = Pic(F')^π`) and
  **`pic0Equiv h hk : Pic0 Fq F ≃+ (fixedPic h ⊓ Pic0 L F')`** (`Pic⁰(F) = Pic⁰(F')^π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Toolkit

end Toolkit

section Frob

end Frob

section Descent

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
variable (h : RR.IsConstExt Fq F L F' c)

/-! ### Places and divisors -/

/-! ### The Frobenius on `F'` -/

theorem gal_pow (τ : L ≃ₐ[Fq] L) (n : ℕ) :
    gal h.linearIndependent h.span (τ ^ n) = gal h.linearIndependent h.span τ ^ n :=
  map_pow (galHom h.linearIndependent h.span) τ n

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_InfMain =====
section

/-!
# S4-Kummer K5c: parabolic Kummer classes (main theorem)

Generic chart `R0` (Dedekind, fraction field `K`), boundary data `D` whose `B` is "nonzero prime of the pro-chart".
* `forall_dvd_congr_range`: the divisibility condition `N ∣ v(a)` does not depend on the Dedekind model of the integral
  closure of `R0` in `M`.
* `fixed_of_dvd`: `N ∣ v(a)` at all primes over `R0` ⇒ boundary inertia fixing `M` fixes every `N`-th root of `a`.
* `dvd_of_mem_maxUnram`: an `N`-th root of `a` unramified over `R0` ⇒ `N ∣ v(a)` at all primes over `R0`.
* `fixed_of_mem_curveH1par`: a parabolic Kummer class is fixed by the inertia of EVERY boundary prime.
* **`kclass_mem_curveH1par_iff`**: `kclass α ∈ H¹_par ↔ α ∈ maxUnram R0 K ↔ ∀ v over R0, N ∣ v(α ^ N)`.
* Curve instance (`R0 = Rinf`): `isIntegral_iff_mem_Rinf`, `perfect_Rinf`, `Fc_mem_unramSet_inf`, `fixed_of_mem_Fc`,
  **`kclass_mem_curveH1par_iff_ord`** (orders at the infinite places of the constant level `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

section GenericInf

end GenericInf

/-! ## The curve instance: `R0 = Rinf` -/

section GenericC

open PicDescent Places

end GenericC

section InfC

open PicDescent Places

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Residue fields of `Rinf(F)` at maximal ideals are finite, hence perfect. -/
theorem perfect_Rinf : ∀ (P : Ideal (Rinf Fq F)) [P.IsMaximal], PerfectField P.ResidueField := by
  intro P hP
  have hne : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (not_isField_Rinf Fq F)
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  haveI := Places.FiniteQuot.finite (S := Rinf Fq F) a ha0
  haveI : Finite (Rinf Fq F ⧸ P) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr haP))
  haveI : Finite P.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField P).2
  infer_instance

end InfC

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_BdryInf =====
section

/-!
# S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`

For the chart `Rinf` at infinity of a function field `F/𝔽_q`, with `𝔽_{q^m} ⊆ K_U` for all `m` (`hζc`):
* `good_inf`: residue rings of boundary primes are finite of `q`-power order.
* `card_fix_inf`: `#{s | τ^m s = s} = #Hom_{𝔽_q}(Rinf, 𝔽_{q^m})` for the true boundary permutation `τ` of `φ⁻¹`.
* `numPoints_eq_add_fix`: `N_m = #U(𝔽_{q^m}) + #{s | τ^m s = s}`, `#U(L) := #Hom_{𝔽_q}(Rfin, L)`, `[L : 𝔽_q] = m`.
* `lefschetz_count`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = #U(𝔽_{q^m})` in `ℤ/l^n` (Core B as a hypothesis).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section BdryInf

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e)
variable {N : ℕ} [NeZero N]

include hq in
/-- Residue rings at boundary primes over `∞` are finite of `q`-power order. -/
theorem good_inf (Q : Ideal (proChart (Rfin Fq F) F (Rinf Fq F)))
    (hQ : IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) :
    Finite (Rinf Fq F ⧸ Q.under (Rinf Fq F)) ∧
      ∃ d, Nat.card (Rinf Fq F ⧸ Q.under (Rinf Fq F)) = (p ^ e) ^ d := by
  have := hQ.1
  have hne : Q.under (Rinf Fq F) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  let P : IsDedekindDomain.HeightOneSpectrum (Rinf Fq F) := ⟨Q.under (Rinf Fq F), inferInstance, hne⟩
  refine ⟨Places.finite_residue P, deg Fq P, ?_⟩
  rw [← hq]
  exact card_residue_eq Fq P

end BdryInf

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_BdS =====
section

/-!
# S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty

* `bdrySetoid`, `BdryS`, `bdryData`: for any chart `R0`, the `π₁^geo`-orbits of nonzero primes of the pro-chart
  with chosen representatives form a `BdryData` whose `B` is exactly `IsBdryPrime` (`bdryData_B`).
* For `R0 = Rinf` of a function field `F/𝔽_q`: `piInf_mem` (`π_∞` lies under every boundary prime),
  `bres_pow_card` (all residues lie in `𝔽_{q^M}`, `M = (#Rinf/(π_∞))!`), `finite_bdry` (any boundary data over `∞`
  has finitely many points: `s ↦ sres s` factors through the finite ring `Rinf/(π_∞)` into `𝔽_{q^M}`) and
  `nonempty_bdry` (lying over a place at `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Orb

end Orb

section Setoid

end Setoid

section Fin

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
set_option synthInstance.maxHeartbeats 200000 in
/-- All residues at boundary points over `∞` lie in `𝔽_{q^M}`, `M = (#Rinf/(π_∞))!`. -/
theorem bres_pow_card (Q : Ideal (proChart (Rfin Fq F) F (Rinf Fq F)))
    (hQ : IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) (r : Rinf Fq F) :
    bres he hζc (good_inf hq) Q hQ r ^ (Fintype.card Fq ^
      (Nat.card (Rinf Fq F ⧸ Ideal.span {algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq)})).factorial) =
      bres he hζc (good_inf hq) Q hQ r := by
  set r0 := algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq)
  set Qs := Q.under (Rinf Fq F)
  have := hQ.1
  haveI hmax : Qs.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (under_ne_bot Q hQ)
  obtain ⟨hfin, d, hd⟩ := good_inf hq Q hQ
  letI : Field (Rinf Fq F ⧸ Qs) := Ideal.Quotient.field Qs
  letI : Fintype (Rinf Fq F ⧸ Qs) := Fintype.ofFinite _
  have hr0 : r0 ≠ 0 := fun h =>
    piInf_ne_zero Fq ((algebraMap_Oinf_Rinf_injective Fq F) (by rw [map_zero]; exact h))
  haveI : Finite (Rinf Fq F ⧸ Ideal.span {r0}) := FiniteQuot.finite r0 hr0
  have hle : Nat.card (Rinf Fq F ⧸ Qs) ≤ Nat.card (Rinf Fq F ⧸ Ideal.span {r0}) :=
    Nat.card_le_card_of_surjective _
      (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).2 (piInf_mem Q hQ)))
  have hcard : Fintype.card (Rinf Fq F ⧸ Qs) = Fintype.card Fq ^ d := by
    rw [← Nat.card_eq_fintype_card, hd, hq]
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · have h1 := Fintype.one_lt_card (α := Rinf Fq F ⧸ Qs)
      rw [hcard, h, pow_zero] at h1
      exact absurd h1 (lt_irrefl 1)
    · exact h
  have hdM : d ∣ (Nat.card (Rinf Fq F ⧸ Ideal.span {r0})).factorial := by
    apply Nat.dvd_factorial hd0
    have h2 : d < Fintype.card Fq ^ d := Nat.lt_pow_self hq1
    rw [Nat.card_eq_fintype_card (α := Rinf Fq F ⧸ Qs), hcard] at hle
    exact (h2.trans_le hle).le
  obtain ⟨k, hk⟩ := hdM
  have hfr : Ideal.Quotient.mk Qs r ^ (Fintype.card Fq ^ d) = Ideal.Quotient.mk Qs r := by
    rw [← hcard]
    exact FiniteField.pow_card _
  have hmem : r ^ (Fintype.card Fq ^ d) - r ∈ Qs := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hfr, sub_self]
  have hb : bres he hζc (good_inf hq) Q hQ r ^ (Fintype.card Fq ^ d) = bres he hζc (good_inf hq) Q hQ r := by
    have h3 := (bres_ker he hζc (good_inf hq) Q hQ _).2 hmem
    rwa [map_sub, map_pow, sub_eq_zero] at h3
  rw [hk, pow_mul]
  exact pow_pow_iter hb k

include hq he hζc in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Finitely many boundary points over `∞`.** -/
theorem finite_bdry {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S)
    (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) : Finite S := by
  set r0 := algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq)
  set M := (Nat.card (Rinf Fq F ⧸ Ideal.span {r0})).factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hr0 : r0 ≠ 0 := fun h =>
    piInf_ne_zero Fq ((algebraMap_Oinf_Rinf_injective Fq F) (by rw [map_zero]; exact h))
  haveI : Finite (Rinf Fq F ⧸ Ideal.span {r0}) := FiniteQuot.finite r0 hr0
  obtain ⟨z, hz⟩ := exists_prim_level hq hζc M hM
  have hc := card_levelField hM hz
  have : Finite (levelField Fq (maxUnram (Rfin Fq F) F) M) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Fintype.card_ne_zero)
  have hpow : ∀ s r, sres he hζc (good_inf hq) D hDB s r ∈ levelField Fq (maxUnram (Rfin Fq F) F) M :=
    fun s r => mem_levelField.2 (bres_pow_card hq he hζc _ _ r)
  have hker : ∀ s, sres he hζc (good_inf hq) D hDB s r0 = 0 := fun s =>
    (bres_ker he hζc (good_inf hq) _ _ r0).2 (piInf_mem _ ((hDB _).1 (D.mem s)))
  let g : S → (Rinf Fq F ⧸ Ideal.span {r0} → levelField Fq (maxUnram (Rfin Fq F) F) M) := fun s x =>
    ⟨sres he hζc (good_inf hq) D hDB s (Function.surjInv Ideal.Quotient.mk_surjective x), hpow s _⟩
  refine Finite.of_injective g fun s t hst => ?_
  apply sres_injective he hζc (good_inf hq) D hDB hq
  refine RingHom.ext fun r => ?_
  have hs := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {r0})) (Ideal.Quotient.mk _ r)
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hs)
  have e1 : ∀ u, sres he hζc (good_inf hq) D hDB u r = sres he hζc (good_inf hq) D hDB u
      (Function.surjInv Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span {r0}) r)) := by
    intro u
    have h0 := congrArg (sres he hζc (good_inf hq) D hDB u) hc'
    rw [map_mul, hker, mul_zero, map_sub] at h0
    exact (sub_eq_zero.1 h0.symm).symm
  rw [e1 s, e1 t]
  have h5 : ((g s (Ideal.Quotient.mk _ r) : levelField Fq (maxUnram (Rfin Fq F) F) M) : maxUnram (Rfin Fq F) F) =
      ((g t (Ideal.Quotient.mk _ r) : levelField Fq (maxUnram (Rfin Fq F) F) M) : maxUnram (Rfin Fq F) F) :=
    congrArg (fun x : levelField Fq (maxUnram (Rfin Fq F) F) M => (x : maxUnram (Rfin Fq F) F)) (congrFun hst _)
  exact h5

end Fin

end

end RamanujanPetersson.CP4a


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

end Map

section Section

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

/-- Kernel of `X^g → X'^g` for a surjection: generated by the coordinate copies of `ker f`. -/
theorem ker_xMap_le (f : B →ₐ[k] B') (hf : Function.Surjective f) :
    RingHom.ker (xMap (g := g) f) ≤ Ideal.span (⋃ l : Fin g, inc l '' (RingHom.ker f : Set B)) := by
  classical
  set J : Ideal (XPow k B g) := Ideal.span (⋃ l : Fin g, inc l '' (RingHom.ker f : Set B))
  obtain ⟨s, hs⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hs' : ∀ b, f (s b) = b := fun b => by simpa using LinearMap.congr_fun hs b
  have key : (Ideal.Quotient.mkₐ k J).toLinearMap =
      (Ideal.Quotient.mkₐ k J).toLinearMap.comp ((secMap s).comp (xMap (g := g) f).toLinearMap) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro b
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, xMap_tprod,
      secMap, PiTensorProduct.map_tprod, Ideal.Quotient.mkₐ_eq_mk]
    rw [← prod_inc, ← prod_inc, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Ideal.Quotient.eq, ← map_sub]
    refine Ideal.subset_span (Set.mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
    change f _ = 0
    rw [map_sub, hs', sub_self]
  intro t ht
  have h := LinearMap.congr_fun key t
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, (RingHom.mem_ker).1 ht, map_zero,
    Ideal.Quotient.mkₐ_eq_mk] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacChunkB_Act =====
section

/-!
# Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`

* `lamT_mul`: for a closed point `q` of `Ω`, `λ_{pr₁ q} λ_{pr₂ q} = λ_{m q}`;
* `act`: glued from the pieces `Ω ⟶ G ×_k X`, `(x, y) ↦ (ι σ x, y)` with value `ι σ (m(x, y))`;
  `PtT (act z) = PtT (pr₁ z) * lamT (pr₂ z)` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

end StrictChunk

variable [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma act_comp (σ τ : C.H) (p p' : C.Ω.toScheme) (hp : IsClosed {p}) (hp' : IsClosed {p'})
    (e : (C.Ω.ι ≫ C.jA σ) p = (C.Ω.ι ≫ C.jA τ) p') : (C.m ≫ ι C.H σ) p = (C.m ≫ ι C.H τ) p' := by
  have hq := C.isClosed_Ωval p hp
  have hq' := C.isClosed_Ωval p' hp'
  have e1 : ι C.H σ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) p.1) =
      ι C.H τ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) p'.1) :=
    (C.jA_fst_apply σ p.1).symm.trans
      ((congrArg (pullback.fst (sG C.H) (X ↘ Spec (.of k))) e).trans (C.jA_fst_apply τ p'.1))
  have e2 : pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) p.1 =
      pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) p'.1 :=
    (C.jA_snd_apply σ p.1).symm.trans
      ((congrArg (pullback.snd (sG C.H) (X ↘ Spec (.of k))) e).trans (C.jA_snd_apply τ p'.1))
  have h1 := (C.ι_eq_iff_mulT σ τ _ (isClosed_fst _ hq) _ (isClosed_fst _ hq')).1 e1
  show ι C.H σ (C.m p) = ι C.H τ (C.m p')
  rw [C.ι_eq_iff_mulT σ τ _ (C.isClosed_m p hq) _ (C.isClosed_m p' hq'), ← C.lamT_mul p hq,
    ← C.lamT_mul p' hq', e2, ← mul_assoc, ← mul_assoc, h1]

/-- The right action `G ×_k X ⟶ G`, `(ι σ x, y) ↦ ι σ (m(x, y))`. -/
noncomputable def act : pullback (sG C.H) (X ↘ Spec (.of k)) ⟶ G C.H :=
  glueG C.H C.sGX (fun _ : C.H => C.Ω.toScheme) (fun σ => C.Ω.ι ≫ C.jA σ) (fun σ => C.m ≫ ι C.H σ)
    C.act_cov C.act_over C.act_comp

lemma act_over' : C.act ≫ sG C.H = C.sGX :=
  glueG_over C.H C.sGX (fun _ : C.H => C.Ω.toScheme) (fun σ => C.Ω.ι ≫ C.jA σ) (fun σ => C.m ≫ ι C.H σ)
    C.act_cov C.act_over C.act_comp

/-- The value of `act` at a closed point: `PtT (act z) = PtT (pr₁ z) * λ_{pr₂ z}`. -/
theorem PtT_act (t : (pullback (sG C.H) (X ↘ Spec (.of k)) : Scheme.{u})) (ht : IsClosed {t}) :
    C.PtT (C.act t) = C.PtT (pullback.fst (sG C.H) (X ↘ Spec (.of k)) t) *
      C.lamT (pullback.snd (sG C.H) (X ↘ Spec (.of k)) t) := by
  obtain ⟨σ, p, rfl⟩ := C.act_cov t ht
  have hp : IsClosed {p} := isClosed_of_inj _ (C.Ω.ι ≫ C.jA σ).continuous
    (C.Ω.ι ≫ C.jA σ).isOpenEmbedding.injective p ht
  have hq := C.isClosed_Ωval p hp
  have e : C.act ((C.Ω.ι ≫ C.jA σ) p) = ι C.H σ (C.m p) :=
    glueG_apply C.H C.sGX (fun _ : C.H => C.Ω.toScheme) (fun σ => C.Ω.ι ≫ C.jA σ) (fun σ => C.m ≫ ι C.H σ)
      C.act_cov C.act_over C.act_comp σ p
  have e1 : pullback.fst (sG C.H) (X ↘ Spec (.of k)) ((C.Ω.ι ≫ C.jA σ) p) =
      ι C.H σ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) p.1) := C.jA_fst_apply σ p.1
  have e2 : pullback.snd (sG C.H) (X ↘ Spec (.of k)) ((C.Ω.ι ≫ C.jA σ) p) =
      pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) p.1 := C.jA_snd_apply σ p.1
  rw [e, e1, e2, C.PtT_ι σ _ (C.isClosed_m p hq), C.PtT_ι σ _ (isClosed_fst _ hq), mul_assoc, C.lamT_mul p hq]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Grp =====
section

/-!
# Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`

* `GO := Over.mk (sG H)`; `kval a := PtT (a (closed point))` for a `k`-point `a : 𝟙_ ⟶ GO`;
* `hom_ext_kpt`: maps `B ⟶ GO` out of a reduced `B` locally of finite type agree once they agree on `k`-points;
* `kval_mul`, `kval_inv`, `kval_one'`: the values of `μ`, `ginv`, `η` on `k`-points;
* `grpObj`: `GrpObj GO` with `one := η`, `mul := μ`, `inv := ginv`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- The value in `H` of a `k`-point of `G`. -/
noncomputable def kval (a : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO) : Bir k X :=
  C.PtT (a.left (IsLocalRing.closedPoint k))

lemma kpt_ext (a b : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO) (h : C.kval a = C.kval b) : a = b :=
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (sG C.H) (Over.w a) (Over.w b)
    (C.PtT_inj _ _ (C.isClosed_kpt a) (C.isClosed_kpt b) h))

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Smooth =====
section

/-!
# Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`

* `smooth_sG`: `G` is smooth over `k` (Mathlib `smooth_of_grpObj`);
* `kptH h`: the `k`-point named by `h ∈ H`; `transitive`: right translations act transitively on `G(k)`;
* `denseRange_ι1`: the chart `ι 1 : X ⟶ G` is an open immersion with dense range;
* `mu_ι1`: on `Ω`, `μ ∘ (ι 1 × ι 1) = ι 1 ∘ m` (the group law extends the chunk law).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma kval_mem (a : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO) : C.kval a ∈ C.H := C.PtT_mem _

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacSymB_Sep =====
section

/-!
# S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)

Template: Mathlib `ProjectiveSpectrum/Proper.lean` (`isSeparated`). For charts `A, A'` the overlap of `Spec S_A` and
`Spec S_A'` in `Sym^g X` is `Spec S_{A ∪ A'}` (`isPullback_ι_ι`, from `ι_eq_ι_iff`), and
`S_A ⊗_k S_A' → S_{A ∪ A'}` is surjective: `S_{A ∪ A'} = S_A[1/N w]` and `1/N w = N(1/w)` comes from `S_A'`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section SepAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

theorem chartMap_normS_inv_mul [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} {c0 : k} (hc0 : c0 ∈ A) :
    chartMap x g (Finset.subset_union_right : A' ⊆ A ∪ A')
      (normS k (⟨(wt x c0 ((A ∪ A') \ A))⁻¹, wt_inv_mem_chartRing hx (sdiff_subset_union_right A A') c0⟩ :
        chartRing x A')) *
    chartMap x g (Finset.subset_union_left : A ⊆ A ∪ A')
      (normS k (⟨wt x c0 ((A ∪ A') \ A), wt_mem_chartRing hx hc0 _⟩ : chartRing x A)) = 1 := by
  rw [chartMap, chartMap, symMap_normS, symMap_normS, ← normS_mul, ← normS_one (k := k) (g := g)]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
  exact inv_mul_cancel₀ (wt_ne_zero hx c0 _)

end SepAlg

section SepScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

/-- `S_A ⊗_k S_A' → S_{A ∪ A'}` (surjective, `lift_chartMap_surjective`). -/
noncomputable def overlapHom [DecidableEq k] (i j : (ChartIdx k)ᵒᵖ) :
    CommRingCat.of (SymRing k (chartRing x i.unop.1) g ⊗[k] SymRing k (chartRing x j.unop.1) g) ⟶
      CommRingCat.of (SymRing k (chartRing x (i.unop.1 ∪ j.unop.1)) g) :=
  CommRingCat.ofHom (Algebra.TensorProduct.lift (chartMap x g (Finset.subset_union_left : i.unop.1 ⊆ i.unop.1 ∪ j.unop.1))
    (chartMap x g (Finset.subset_union_right : j.unop.1 ⊆ i.unop.1 ∪ j.unop.1)) (fun _ _ => Commute.all _ _)).toRingHom

end SepScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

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
variable (h : RR.IsConstExt Fq F L F' c)

theorem coe_algFin (a : Rfin Fq F) :
    letI := algFin h
    ((algebraMap (Rfin Fq F) (Rfin L F') a : Rfin L F') : F') = algebraMap F F' (a : F) := by
  letI := algFin h; haveI := towerFin h
  exact (IsScalarTower.algebraMap_apply (Rfin Fq F) (Rfin L F') F' a).symm.trans
    (IsScalarTower.algebraMap_apply (Rfin Fq F) F F' a)

end PairInt

section Cont

end Cont

end RamanujanPetersson.JacFrob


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

end GenDeg

section Gen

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
variable (h : RR.IsConstExt Fq F L F' c)

/-- `Rfin L F' = Σ_j L c_j · Rfin Fq F`. -/
theorem exists_sum_fin (y : Rfin L F') :
    letI := algFin h
    ∃ a : ι → Rfin Fq F, y = ∑ j, algebraMap L (Rfin L F') (c j) * algebraMap (Rfin Fq F) (Rfin L F') (a j) := by
  letI := algFin h
  have hy : (y : F') ∈ Submodule.span F (Set.range fun j => algebraMap L F' (c j)) := h.span Submodule.mem_top
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy
  have hmem : ∀ j, f j ∈ (algebraMap (Rfin Fq F) F).range := (h.fin f).1 (hf ▸ ⟨y, rfl⟩)
  choose a ha using hmem
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hf, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MulMemClass.coe_mul, coe_algFin h (a j), Algebra.smul_def, ← ha j, mul_comm]
  try rfl

/-- If the base ring has constant residues mod `I`, so has `Rfin L F'`. -/
theorem const_of_base_fin (I : Ideal (Rfin L F')) :
    letI := algFin h
    (∀ a : Rfin Fq F, ∃ l : L, algebraMap (Rfin Fq F) (Rfin L F') a - algebraMap L (Rfin L F') l ∈ I) →
      ∀ y : Rfin L F', ∃ l : L, y - algebraMap L (Rfin L F') l ∈ I := by
  letI := algFin h
  intro hb y
  obtain ⟨a, hy⟩ := exists_sum_fin h y
  choose l hl using fun j => hb (a j)
  refine ⟨∑ j, c j * l j, ?_⟩
  rw [hy, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul, ← mul_sub]
  exact I.mul_mem_left _ (hl j)

end Gen

section DegOne

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_IntersectB_Pen5 =====
section

/-!
# S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)

* `mem_of_mul_mem_of_ass`, `nzd_algebraMap`: non-zero-divisors from associated primes and
  under localisation.
* `nzd_germ_subscheme`, `nzd_germ_CO`: a local equation avoiding the associated points of `C`
  is a non-zero-divisor in the stalks of `C` and of `C ∩ O`.
* `pencil_chart2`: charts of the pencil at a point of the fibre with the unit `u - v` and the
  associated-prime condition on the fibre equation.
* `hy_pencil`, `hm_pencil`: the two hypotheses of `flat_famL`.
* `len_pencil`: `len (effI (div f) ⊔ C) = len (effI (-div f) ⊔ C)` for `C` avoiding the common
  points of zeros and poles and with no associated point on them.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section NZD

end NZD

section Chart

end Chart

section Len

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [IsProper A.hom] [IsIntegral A.left]
  [IsLocallyNoetherian A.left]

/-- **The pencil**: the zeros and the poles of `f` meet `C` in subschemes of the same length,
when `C` misses their common points and has no associated point on them. -/
theorem len_pencil (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    {f : A.left.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1)
    (hfin : (Function.support (div A.left f)).Finite) (C : A.left.IdealSheafData)
    (hCPN : ∀ y, y ∈ C.support → y ∈ (effI (div A.left f)).support →
      y ∉ (effI (-div A.left f)).support)
    (hAss : ∀ ξ ∈ assSet C,
      ξ ∉ (effI (div A.left f)).support ∧ ξ ∉ (effI (-div A.left f)).support)
    (hfin0 : ((effI (div A.left f) ⊔ C).support : Set A.left).Finite)
    (hfin1 : ((effI (-div A.left f) ⊔ C).support : Set A.left).Finite) :
    len A (effI (div A.left f) ⊔ C) = len A (effI (-div A.left f) ⊔ C) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsNoetherian A.left := { }
  have : IsLocallyNoetherian (Ln (Spec (.of k))) :=
    LocallyOfFiniteType.isLocallyNoetherian (prL (Spec (.of k)))
  obtain ⟨O, g, hg, hreg⟩ := exists_regOpen (f / (f - 1))
  have hO : genericPoint A.left ∈ O := hreg _ (mem_range_generic _ _ rfl)
  have : TopologicalSpace.NoetherianSpace (COo C O).toScheme := 
    (C.subschemeι.isEmbedding.comp (COo C O).ι.isEmbedding).isInducing.noetherianSpace
  let σ : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm
  have hfib : ∀ (J : A.left.IdealSheafData) (n : ℤ),
      (J = effI (div A.left f) ⊔ C ∧ n = 0 ∨ J = effI (-div A.left f) ⊔ C ∧ n = 1) →
      (J.support : Set A.left).Finite →
      ∃ m : J.subscheme ⟶ (COo C O).toScheme,
        IsPullback (m ≫ (gam C O g).toImage) (J.subschemeι ≫ A.hom) (famL A.hom C O g)
          (ptL (σ (n : k))) ∧
        ((famL A.hom C O g) ⁻¹' {ptL (σ (n : k)) (pt0 k)}).Finite ∧
        ∀ z, famL A.hom C O g z = ptL (σ (n : k)) (pt0 k) →
          ((famL A.hom C O g).stalkMap z).hom.Flat := by
    intro J n hJ hJf
    have hl : σ (n : k) = (n : Γ(Spec (.of k), ⊤)) := map_intCast σ n
    have hCJ : C ≤ J := by rcases hJ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact le_sup_right
    have hJO := pencil_supp_le hufd hf hf1 hfin hreg hCPN J n hJ
    have hgm := pencil_hg A.hom C O hufd hf hf1 hfin g hg hCPN J n hJ hCJ hJO _ hl
    have hpb := isPullback_fibre A.hom C O g _ J _ (mCO_ιCO C O J hCJ hJO) hgm
      (pencil_H A.hom C O hufd hf hf1 hfin g hO hg J n hJ _ hl)
    have : Finite J.subscheme := finite_subscheme J hJf
    refine ⟨mCO C O J hCJ hJO, hpb, (Set.finite_range _).subset (preimage_subset_range hpb _),
      fun z hz => ?_⟩
    obtain ⟨y, rfl⟩ := preimage_subset_range hpb (pt0 k) hz
    have hxJ : ιCO C O (mCO C O J hCJ hJO y) ∈ J.support := by
      rw [← Scheme.Hom.comp_apply, mCO_ιCO]
      show J.subschemeι y ∈ (J.support : Set A.left)
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact flat_famL A.hom C O σ g (n : k) _
      (hy_pencil A.hom C O hufd hf hf1 hfin g hO hg hCPN hAss J n hJ _ hl _ hxJ)
      (hm_pencil A.hom C O g _ J _ (mCO_ιCO C O J hCJ hJO) hgm y)
  obtain ⟨m0, h0, hfin0', hflat0⟩ := hfib _ 0 (Or.inl ⟨rfl, rfl⟩) hfin0
  obtain ⟨m1, h1, hfin1', hflat1⟩ := hfib _ 1 (Or.inr ⟨rfl, rfl⟩) hfin1
  exact finrank_eq_of_fibres (famL A.hom C O g) _ _ hfin0' hfin1' hflat0 hflat1 _ _ _ h0
    (fun s => by rw [Subsingleton.elim (α := Spec (.of k)) s (pt0 k)]) _ _ _ h1
    (fun s => by rw [Subsingleton.elim (α := Spec (.of k)) s (pt0 k)]) (pt0 k) (pt0 k)

end Len

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_Cone_ResBdry =====
section

/-!
# S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level

S3 setting: a function field `F / 𝔽_q`, the chart `(Rfin, F, Rinf)` and a finite level `L ≤ K_U`.
* `hasFiniteQuotients_of_finiteQuot`: the S3 finiteness class gives Mathlib's `Ring.HasFiniteQuotients`.
* `finite_card_quot_sup`: `card_quot_sup_le` together with finiteness of the residue field.
* `exists_bdry_pow`: one `m0 > 0` with `y ^ (q ^ (m0 j)) ≡ y` modulo every boundary prime of `L`.
* `exists_prim_sup`: a level containing `K(𝔽_{p^(e m)})` contains a primitive `(q^m - 1)`-th root of unity.
* (`card_bdry_sup`, exact boundary degrees, is in `Def_RP_Cone_ResBdry2`.)
* `card_fin_level`: every finite residue field of a level containing `𝔽_{q^m}` has `q^(m k)` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

end Chart

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **A uniform boundary exponent at a level**: one `m0 > 0` with `y ^ (q ^ (m0 j)) ≡ y` modulo every boundary
prime of `L` (all boundary residue degrees divide `m0`). -/
theorem exists_bdry_pow (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    [Algebra.IsSeparable F L] :
    ∃ m0 : ℕ, 0 < m0 ∧ ∀ w : Ideal (integralClosure (Places.Rinf Fq F) L), w.IsPrime → w ≠ ⊥ →
      ∀ (j : ℕ) (y : integralClosure (Places.Rinf Fq F) L), y ^ (Fintype.card Fq ^ (m0 * j)) - y ∈ w := by
  classical
  refine ⟨∏ P ∈ (ZetaSB.finite_infPlaces Fq L).toFinset, Places.deg Fq P,
    Finset.prod_pos fun P _ => Places.deg_pos Fq P, fun w hw hw0 j y => ?_⟩
  haveI := hw
  obtain ⟨x, hxw, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw0
  have hQ0 : w.comap (infEquivM Fq L) ≠ ⊥ := by
    intro h
    have h1 : (infEquivM Fq L).symm x ∈ w.comap (infEquivM Fq L) := by
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hxw
    rw [h, Ideal.mem_bot] at h1
    exact hx0 (by simpa using congrArg (infEquivM Fq L) h1)
  obtain ⟨P, hPQ⟩ : ∃ P : HeightOneSpectrum (Places.Rinf Fq L), P.asIdeal = w.comap (infEquivM Fq L) :=
    ⟨⟨_, Ideal.comap_isPrime _ _, hQ0⟩, rfl⟩
  have hPm : P.asIdeal.IsMaximal := P.isMaximal
  have hPf : Finite (Places.Rinf Fq L ⧸ P.asIdeal) := Places.finite_residue P
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun P => Places.deg Fq P) (ZetaSB.mem_infPlaces P)
  rw [hd]
  have h1 := pow_card_pow_sub_mem P.asIdeal (d * j) ((infEquivM Fq L).symm y)
  rw [Places.card_residue_eq Fq P, ← pow_mul, ← mul_assoc, hPQ] at h1
  have h2 := Ideal.mem_comap.1 h1
  rwa [map_sub, map_pow, RingEquiv.apply_symm_apply] at h2

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResSum =====
section

/-!
# S4-PD (4), E4B part 4: the residue theorem at a level

* `comap_inclU_ne_bot`, `exists_bdry_comap_eq` (any chart): boundary primes of the pro-chart restrict to nonzero
  primes of `B_L`, and every nonzero prime of `B_L` is such a restriction (lying over).
* `eq_of_comap_eq_reps`, `exists_rep_comap_eq` (any chart): for representatives `Q t` of the
  `π₁^geo ∩ Gal(K_U/L)`-orbits of boundary primes, `t ↦ Q t ∩ B_L` is injective (when `L ⊇ K(𝔽_{p^k})` and
  `y ^ (p^k) ≡ y` at the boundary of `L`) and onto the nonzero primes of `B_L`.
* `dvd_sum_reps` (S3 chart, `R0 = O_∞`): if every boundary residue field of `L` has `q^m` elements and
  `L ⊇ F(𝔽_{q^m})`, then for `α ∈ K_U` with `α ^ N = b ∈ L`, `N ∣ Σ_t v_t(b)` over the representatives.
* `sum_reps_eq_zero`: the same for any `χ` with `χ(τ_t) = v_t(b) mod N` (normalised tame generators).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

variable {p e : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
/-- One-to-one: two orbit representatives with the same trace on `B_L` coincide. -/
theorem eq_of_comap_eq_reps [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K] (he : 0 < e)
    (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
      Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
    {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [FiniteDimensional K L]
    {k : ℕ} (hk : 0 < k) (hC : constLevel K p k ≤ L)
    (hres : ∀ w : Ideal (integralClosure R0 L), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ w)
    {T : Type} (Qt : T → Ideal (proChart A K R0)) (hQt : ∀ t, IsBdryPrime A K R0 (Qt t))
    (hdisj : ∀ t t', ∀ g ∈ pi1geo A K (p ^ e), g ∈ (IntermediateField.restrict hLU).fixingSubgroup →
      Qt t' = g • Qt t → t = t')
    {t t' : T} (h : (Qt t).comap (inclU R0 hLU) = (Qt t').comap (inclU R0 hLU)) : t = t' := by
  have := (hQt t).1
  have := (hQt t').1
  obtain ⟨hfin, hcard⟩ := hgood _ (hQt t)
  obtain ⟨γ, hγ, hγL, hγQ⟩ := exists_geo_fix_smul he hζ hLU hk hC hcard
    (hres _ (Ideal.comap_isPrime _ _) (comap_inclU_ne_bot hLU (hQt t))) h
  exact hdisj t t' γ hγ hγL hγQ

end Chart

section Level

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Sub =====
section

/-!
# S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`

`ιE : Ē ≃ₐ[E] K̄`; `map_maxUnram`: `ιE` maps `K_U(E)` onto `K_U` (as `E`-field), giving `jE`; `theta`:
`π₁(E) → π₁(K)`, `σ ↦ jE σ jE⁻¹`, injective, continuous, with range the automorphisms fixing `E`; `thetaHomeo`:
`π₁(E) ≃ₜ* Δ` for `Δ` the fixing group of `E`; `exists_sub_of_isOpen`: every open `Δ` is such a fixing group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

section Pi1Sub

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K)

theorem map_maxUnram [FiniteDimensional K E] :
    (maxUnram A E).map (ιE K E : AlgebraicClosure E →ₐ[E] AlgebraicClosure K) =
      IntermediateField.extendScalars hE := by
  ext y
  rw [IntermediateField.mem_map, IntermediateField.mem_extendScalars]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_maxUnram_iff_of_sub A K E hE (ιE K E) x).1 hx
  · intro hy
    refine ⟨(ιE K E).symm y, (mem_maxUnram_iff_of_sub A K E hE (ιE K E) _).2 ?_, ?_⟩
    · rwa [AlgEquiv.apply_symm_apply]
    · exact (ιE K E).apply_symm_apply y

end Pi1Sub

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

open CurveCoh PerfectCx MonoidAlgebra Representation

section TotC

end TotC

section Blocks

end Blocks

section Trace

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] [Fintype (Γ.map π)]

theorem smul_lftΓ_pow (c : Λ) (ψ : G) (m : ℕ) :
    (c • lftΓ π Γ ψ : Module.End Λ (AΓ (Λ := Λ) π Γ)) ^ m = c ^ m • lftΓ π Γ (ψ ^ m) := by
  induction m with
  | zero => simp only [pow_zero, one_smul, lftΓ_one]
  | succ m ih => rw [pow_succ, ih, pow_succ, pow_succ, lftΓ_mul, smul_mul_smul_comm]

/-- **Block trace on `A_Γ`**: `Tr(eBΓ [a] ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m) = c^m` when `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`. -/
theorem trace_aΓ_blk (ψ : G) (γ a : Gf) (c : Λ) (m : ℕ) (hfix : π (ψ ^ m) * a * γ * a⁻¹ ∈ Γ.map π) :
    LinearMap.trace Λ (AΓ (Λ := Λ) π Γ)
      (eBΓ Λ π Γ (blk (Γ.map π) a) * (rRepΓ π Γ γ⁻¹ * (c • lftΓ π Γ ψ) ^ m)) = c ^ m := by
  rw [smul_lftΓ_pow]
  exact trace_blk_op π Γ (ψ ^ m) γ a hfix (c ^ m)

end Trace

section TotH2

end TotH2

section KN

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ) (hπ : IsOpen (π.ker : Set G))
  (hσB : IsOpen ((σB σH).ker : Set G'))
  (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

include hΓ hHΓ hcov hσ a in
theorem h2KN_free [IsLocalRing Λ] [Module.Free Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))]
    [Module.Finite Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))] :
    Module.Free Λ (H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB) :=
  haveI := h2KN_projective π Γ I σH hπ hσB hΓ hHΓ hcov hσ a
  haveI := h2KN_finite π Γ I σH hπ hσB hΓ hHΓ hcov hσ a
  Module.free_of_flat_of_isLocalRing

end KN

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwS3 =====
section

/-!
# S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data

* `twist_jt` (chart-generic): the local twist `χ (φ σ φ⁻¹) = q • χ σ` on `J = I(Q) ∩ ker π` for `φ • Q = Q`.
* `twist_loc_S3`: the same in the S3 chart for a Frobenius lift `φ` (`q = |𝔽_q|`), level data discharged.
* `tw_core`: for the normalised generators `τ` of `exists_norm_tau_fin`, `g⁻¹` a Frobenius lift with
  `P u = g⁻¹ • P s`: `χ (g⁻¹ τ_s g) = q • χ τ_u` (local twist if `u = s`, global normalisation otherwise).
* **`exists_resDat_tw`**: `exists_resDat` together with this twist clause.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Gen

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option maxHeartbeats 800000 in
/-- **Local twist on `J = I(Q) ∩ ker π`** (chart-generic): for `φ • Q = Q` with `φ ζ = ζ ^ q`. -/
theorem twist_jt {Gf : Type} [Group Gf] [Finite Gf] (π : Pi1 A K →* Gf) {Q : Ideal (proChart A K R0)}
    (hQ : IsBdryPrime A K R0 Q) [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N d : ℕ}
    [NeZero N] [NeZero d] (hNA : IsUnit ((N * d : ℕ) : A)) (hNR : IsUnit ((N * d : ℕ) : R0))
    {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ (N * d)) (hζI : ∀ σ ∈ Inert Q, σ ζ = ζ)
    (x : HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    (a : A) (ha : 1 < x.valuation K (algebraMap A K a)) (k : ℕ) (hpd : p ^ k * d = Nat.card Gf)
    (φ : Pi1 A K) (hφQ : φ • Q = Q) (q : ℕ) (hφζ : φ ζ = ζ ^ q)
    {Mo : Type*} [AddCommGroup Mo] (hMo : ∀ m : Mo, N • m = 0) (χ : Jt π Q → Mo)
    (hχc : IsLocallyConstant χ) (hχ : ∀ a b, χ (a * b) = χ a + χ b) (σ : Pi1 A K) (hσ : σ ∈ Jt π Q)
    (hσ' : φ * σ * φ⁻¹ ∈ Jt π Q) :
    χ ⟨φ * σ * φ⁻¹, hσ'⟩ = q • χ ⟨σ, hσ⟩ := by
  have hφ : ∀ b : proChart A K R0, φ • b ∈ Q ↔ b ∈ Q := fun b => by
    have h := Ideal.smul_mem_pointwise_smul_iff (a := φ) (S := Q) (x := b)
    rwa [hφQ] at h
  have hd : ∀ σ ∈ Q.inertia (Pi1 A K), σ ^ (p ^ k * d) ∈ Jt π Q := fun σ hσ => by
    rw [hpd]
    exact Subgroup.mem_inf.2 ⟨Subgroup.pow_mem _ hσ _, by rw [MonoidHom.mem_ker, map_pow, pow_card_eq_one']⟩
  exact twist_hom (p := p) hQ hNA hNR hζ hζI x hx ha inf_le_left k hd φ hφ q hφζ hMo χ hχc hχ σ hσ hσ'

end Gen

section S3

section Tau

end Tau

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ClassCount =====
section

/-!
# S4-Lefschetz L2b: class traces of `F^m` from twisted counts

The Lefschetz numbers of the powers of the Frobenius reduce along `Λ → Λ/(ϖ)` (`lefschetz_frob_pow_red`). Combined
with the centraliser formula `Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · L(F^m)[γ]` (Hattori–Stallings) at the level
`ℤ/l^(n+k)` and the cancellation of the non-unit `|Z(γ)|` (`cast_eq_of_mul_eq'`), a twisted count
`Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · N_γ` at level `n + k` gives `L(F^m)[γ] = N_γ` at level `n`
(`lefschetz_pow_eq_count`), as soon as `l^k` kills the `l`-part of `|Gf|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct PerfectCx

noncomputable section

section Red

end Red

section Count

variable {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G) (ψ : G) (t : S → S) (h : S → Γ)
  (hI : BdryCompat Γ I ψ t h) {l : ℕ} (hl : l.Prime) (n k : ℕ)
  (hall : H2All (ZMod (l ^ (n + k))) G Γ l (n + k)) (hallI : ∀ s, H2All (ZMod (l ^ (n + k))) G (Γ ⊓ I s) l (n + k))
  (hπ : IsOpen (π.ker : Set G))

include hl hall hallI hπ in
/-- **Class traces of `F^m` from twisted counts.** If at level `l^(n+k)`, with `l^k` killing the `l`-part of `|Gf|`,
`Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · N_γ`, then `L(F^m)[γ] = N_γ` at level `l^n`. -/
theorem lefschetz_pow_eq_count (hkv : (Fintype.card Gf).factorization l ≤ k)
    [∀ i, Module.Free (ZMod (l ^ (n + k))) (PC (ZMod (l ^ (n + k))) π Γ I i)]
    [∀ i, Module.Finite (ZMod (l ^ (n + k))) (PC (ZMod (l ^ (n + k))) π Γ I i)]
    [∀ i, Module.Free (ZMod (l ^ n)) (PC (ZMod (l ^ n)) π Γ I i)]
    [∀ i, Module.Finite (ZMod (l ^ n)) (PC (ZMod (l ^ n)) π Γ I i)]
    (hρ : ∀ i, IsProj (ρPC (ZMod (l ^ (n + k))) π Γ I i)) (m : ℕ) (Nc : Gf → ℕ) (γ : Gf)
    (hcount : ∑ i ∈ Finset.range (2 + 1), (-1 : ZMod (l ^ (n + k))) ^ i *
        LinearMap.trace _ _ (ρPC (ZMod (l ^ (n + k))) π Γ I i γ⁻¹ ∘ₗ
          frobPC (ZMod (l ^ (n + k))) π Γ I ψ t h hI i ^ m) =
      (Nat.card {z : Gf // z⁻¹ * γ * z = γ} : ZMod (l ^ (n + k))) * Nc γ) :
    lefschetz (ρPC (ZMod (l ^ n)) π Γ I) 2 (fun i => frobPC (ZMod (l ^ n)) π Γ I ψ t h hI i ^ m)
      (ConjClasses.mk γ) = Nc γ := by
  have : NeZero (l ^ (n + k)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  let _ : Algebra (ZMod (l ^ (n + k))) (ZMod (l ^ n)) := ZMod.algebra' (ZMod (l ^ n)) (l ^ n) (lvl_dvd l n k)
  have hsurj : Function.Surjective (algebraMap (ZMod (l ^ (n + k))) (ZMod (l ^ n))) := ZMod.ringHom_surjective _
  have ht : algebraMap (ZMod (l ^ (n + k))) (ZMod (l ^ n)) ((l ^ n : ℕ) : ZMod (l ^ (n + k))) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have hk : ∀ r, algebraMap (ZMod (l ^ (n + k))) (ZMod (l ^ n)) r = 0 →
      ∃ s, r = ((l ^ n : ℕ) : ZMod (l ^ (n + k))) * s := by
    intro r hr
    rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_eq_zero_iff] at hr
    obtain ⟨b, hb⟩ := hr
    exact ⟨b, by rw [← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]⟩
  have hΛ : ((l ^ (n + k) : ℕ) : ZMod (l ^ (n + k))) = 0 := ZMod.natCast_self _
  have hred := lefschetz_frob_pow_red π Γ I hsurj ht hk hΛ hall hallI hπ ψ t h hI m hρ (ConjClasses.mk γ)
  have H := lefschetz_trace_inv_comp hρ (fun i => isEquivariant_pow (frobPC_equiv π Γ I ψ t h hI i) m) 2 γ
  have H2 := hcount.symm.trans H
  have hZ0 : Nat.card {z : Gf // z⁻¹ * γ * z = γ} ≠ 0 := Nat.card_ne_zero.2 ⟨⟨⟨1, by simp⟩⟩, inferInstance⟩
  have hZv : (Nat.card {z : Gf // z⁻¹ * γ * z = γ}).factorization l ≤ k :=
    le_trans ((Nat.factorization_le_iff_dvd hZ0 Fintype.card_ne_zero).2 (card_centralizer_dvd γ) l) hkv
  have hc := cast_eq_of_mul_eq' hl n k _ hZ0 hZv _ _ H2
  exact hred.trans (hc.symm.trans (map_natCast _ _))

end Count

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_PHI =====
section

/-!
# S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups

For `IsGaloisGroup G K L` and a place `Q | ∞` of `L`: the lower ramification groups `G_{Q,u} ≤ I_Q ≤ G`
(`lowerQ`, from `Swan.inertiaLocData`), their finsets `W_Q(j) = G_{Q,j+1}` (`WQ`), and for `σ ≠ 1`
**`Φ(σ) = Σ_Q Σ_{j < J} [σ ∈ W_Q(j)] deg Q`** (`Phi_eq_sum_WQ`); in characteristic `p` the groups `W_Q(j)`
have order prime to every `l ≠ p` (`not_dvd_card_lowerQ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)

section PhiW

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

/-- The local data of the inertia group at a place `Q | ∞` (valuation `v_Q`, uniformizer `unifQ`). -/
def locQ (Q : HeightOneSpectrum (Rinf Fq L)) :
    letI := actRinf Fq K L G
    Swan.LocData (Q.asIdeal.inertia G) L :=
  letI := actRinf Fq K L G
  haveI := isGaloisGroup_rinf Fq K L G
  Swan.inertiaLocData (R := Rinf Fq K) (fun _ _ => rfl) Q

end PhiW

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

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime]
  [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

set_option synthInstance.maxHeartbeats 200000 in
include hq he in
/-- **Constant residues agree** at any two boundary primes over `∞` of `𝔽_q(T)`. -/
theorem hres_inf {Q Q' : Ideal (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))}
    (hQ : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) Q)
    (hQ' : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) Q')
    (r : Rinf Fq (RatFunc Fq)) (c : proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
    (hc : c ∈ constSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) p e)
    (h : algebraMap _ _ r - c ∈ Q) : algebraMap _ _ r - c ∈ Q' := by
  obtain ⟨z, rfl⟩ : ∃ z : Oinf Fq, algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) z = r :=
    ⟨⟨(r : RatFunc Fq), mem_Oinf_of_rinf Fq r⟩, Subtype.ext rfl⟩
  obtain ⟨a, ha⟩ := exists_sub_mem_span_piInf Fq z
  have h1 := proChart_sub_mem_of Q (sub_const_mem Fq z a ha Q hQ) h
  rw [const_eq_of_sub_mem he hQ.1.ne_top hc (const_rinf_mem Fq hq a) h1]
  exact sub_const_mem Fq z a ha Q' hQ'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
include hq he in
/-- **One geometric point at `∞`**: the boundary type of `𝔽_q(T)` over `R_∞` is a subsingleton. -/
theorem bdryS_subsingleton :
    Subsingleton (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) := by
  refine ⟨fun s t => Quotient.inductionOn₂
    (s₁ := bdrySetoid (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))
    (s₂ := bdrySetoid (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))
    (motive := fun s t => s = t) s t (fun x y => Quotient.sound ?_)⟩
  obtain ⟨Q, hQ⟩ := x
  obtain ⟨Q', hQ'⟩ := y
  show ∃ g ∈ pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq), Q' = g • Q
  have := hQ.1
  have := hQ'.1
  obtain ⟨hfin, hcard⟩ := good_inf hq Q hQ
  have := hfin
  rw [hq]
  exact exists_pi1geo_smul he (exists_zeta_level (F := RatFunc Fq) he) hcard (fun r c hc h => hres_inf Fq hq he hQ hQ' r c hc h)

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [DecidableEq (RatFunc Fq)] in
include p in
theorem bdryS_subsingleton_A1 [DecidableEq (RatFunc Fq)] :
    Subsingleton (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) := by
  obtain ⟨e, he, hq⟩ := hq_A1 Fq p
  haveI := charP_RF Fq p
  exact bdryS_subsingleton Fq hq he

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

theorem piInfR_rat :
    algebraMap (Rinf Fq (RatFunc Fq)) (RatFunc Fq) (piInfR Fq (RatFunc Fq)) = 1 / RatFunc.X := by
  rw [piInfR, ← IsScalarTower.algebraMap_apply]
  rfl

theorem one_le_ord_invX (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :
    1 ≤ Places.ord P (1 / RatFunc.X : RatFunc Fq) := by
  have h1 := one_le_ord_of_mem (K := RatFunc Fq) P (piInfR_ne_zero (Fq := Fq) (F := RatFunc Fq))
    (piInfR_mem P)
  rwa [piInfR_rat] at h1

theorem mem_support_invX (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :
    P ∈ (divS (Rinf Fq (RatFunc Fq)) (1 / RatFunc.X : RatFunc Fq)).support := by
  rw [Finsupp.mem_support_iff, divS_apply]
  have := one_le_ord_invX Fq P
  omega

theorem term_nonneg_rat (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :
    0 ≤ (divS (Rinf Fq (RatFunc Fq)) (1 / RatFunc.X : RatFunc Fq)) P * (Places.deg Fq P : ℤ) := by
  rw [divS_apply]
  have := one_le_ord_invX Fq P
  exact mul_nonneg (by omega) (Int.natCast_nonneg _)

end RAT

end

end RamanujanPetersson.GOS


end


