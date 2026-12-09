-- Prove2me | Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
-- name    : RPLib_FX_Lisse2D_040
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:12:40.691198+00:00
-- url     : https://prove2.me/theorems/a0285e47-596d-5662-b024-33b98c65bcc6
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 040
-- statement:
--   File 040 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_IntersectA`: S4-IntersectA: intersection numbers at generic translates (L31-L32)
--   * `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
--   * `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
--   * `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
--   * `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
--   * `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
--   * `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_GOS_B_Cot2`: S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--   * `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
--   * `S4.Def_RP_GOS_B_GPt`: S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)
--   * `S4.Def_RP_GOS_B_GCnt`: S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0f.hex_cb.Def_RPLib_FX_Lisse2D_031
import Definitions.hex_1d.hex_70.Def_RPLib_FX_Lisse2D_032
import Definitions.hex_a1.hex_00.Def_RPLib_FX_Lisse2D_033
import Definitions.hex_04.hex_12.Def_RPLib_FX_Lisse2D_035
import Definitions.hex_11.hex_98.Def_RPLib_FX_Lisse2D_036

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 040

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_IntersectA`: S4-IntersectA: intersection numbers at generic translates (L31-L32)
* `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
* `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
* `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
* `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
* `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
* `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_GOS_B_Cot2`: S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
* `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
* `S4.Def_RP_GOS_B_GPt`: S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)
* `S4.Def_RP_GOS_B_GCnt`: S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)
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

theorem LD_eq_bot_of_degD_neg (hd : d.Axioms) {D : ι →₀ ℤ} (hD : d.degD D < 0) : d.LD D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  have h := d.degD_nonneg ((d.mem_LD_iff_div hf0).1 hf)
  rw [degD_add, hd.deg_div f hf0] at h
  linarith

theorem ell_eq_zero_of_degD_neg (hd : d.Axioms) {D : ι →₀ ℤ} (hD : d.degD D < 0) : d.ell D = 0 := by
  rw [ell, LD_eq_bot_of_degD_neg hd hD, finrank_bot]

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_CP4a_Les =====
section

/-!
# S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)

* `trace_les` / `trace_les_pow`: for an exact `0 → H₀ → B → C → P → 0` with compatible endomorphisms
  (`H₀`, `B / H₀`, `P` finite free), `Tr(f_C^m) = Tr(f_B^m) - Tr(f_{H₀}^m) + Tr(f_P^m)`.
* `trace_funLeft`: the trace of `b ↦ b ∘ σ` on `S → R` is `#{s | σ s = s}`.
* Constant coefficients (`Representation.trivial k G k`, generic profinite-style `G`, `Γ`, boundary `I`):
  `trace_frobH0_triv` (`= 1`), `trace_frobBdry_triv` (`= #Fix(τ^m)`), `trace_frobH2c_triv` (`= χ^m`),
  `trace_frobH1c_triv`: `Tr(F^m | H¹_c) = #Fix(τ^m) - 1 + Tr(F^m | H¹_par)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CP4a

open CurveCoh

section Abstract

end Abstract

section Pair

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)

/-- **Constant coefficients**: `Tr(F^m | H¹_c) = #Fix(τ^m) - 1 + Tr(F^m | H¹_par)` (`F = T_ψ`, any `fP` on
`H¹_par` compatible with `h1cToH1`, `H¹_par` finite free). -/
theorem trace_frobH1c_triv [Fintype S] [DecidableEq S] [Nonempty S] (ψ : G) (τ : S → S) (h : S → Γ)
    (hI : BdryCompat Γ I ψ τ h) (fP : Module.End k (H1par (Representation.trivial k G k) Γ I))
    (hfP : ∀ c, h1cToH1 (Representation.trivial k G k) Γ I (frobH1c (Representation.trivial k G k) Γ I ψ τ h hI c) =
      (fP (h1cToH1par (k := k) Γ I c) : H1 (Representation.trivial k G k) Γ))
    (hP : Module.Free k (H1par (Representation.trivial k G k) Γ I) ∧
      Module.Finite k (H1par (Representation.trivial k G k) Γ I))
    (m : ℕ) {tP : k} (htP : LinearMap.trace k _ (fP ^ m) = tP) :
    LinearMap.trace k (H1c (Representation.trivial k G k) Γ I)
        (frobH1c (Representation.trivial k G k) Γ I ψ τ h hI ^ m) =
      ((Finset.univ.filter fun s => τ^[m] s = s).card : k) - 1 + tP :=
  by
  refine trace_les_pow (h0ToBdry _ Γ I) (bdryToH1c _ Γ I) (h1cToH1par (k := k) Γ I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hP
    (frobH0 _ Γ ψ) (frobBdry _ Γ I ψ τ h hI) _ fP ?_ ?_ ?_ m ?_ ?_ htP
  · exact h0ToBdry_injective _ Γ I
  · exact exact_h0ToBdry_bdryToH1c _ Γ I
  · exact exact_codRestrict _ _ _ _ (exact_bdryToH1c_h1cToH1 _ Γ I)
  · exact surjective_codRestrict _ _ _ (range_h1cToH1 _ Γ I)
  · exact ⟨Module.Free.of_equiv (h0ConstEquiv (Representation.trivial k G k) Γ (fun _ => rfl)).symm,
      Module.Finite.equiv (h0ConstEquiv (Representation.trivial k G k) Γ (fun _ => rfl)).symm⟩
  · exact Module.Finite.equiv (bdryTrivEquiv Γ I).symm
  · exact Module.Free.of_equiv (constQuotEquiv (Representation.trivial k G k) Γ I (Classical.arbitrary S)
      (fun _ => rfl)).symm
  · exact frobBdry_h0ToBdry _ Γ I ψ τ h hI
  · exact frobH1c_bdryToH1c _ Γ I ψ τ h hI
  · exact fun c => Subtype.ext (hfP c)
  · exact trace_frobH0_triv Γ ψ m
  · exact trace_frobBdry_triv Γ I ψ τ h hI m

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_IntersectA =====
section

/-!
# S4-IntersectA: intersection numbers at generic translates (L31-L32)

`A` is an integral group scheme, proper over an algebraically closed field `k`, all of whose points
have height `≤ g`; `D : Fin g → A.left.IdealSheafData` are proper closed subschemes. For a `k`-point
`c` of `A^g`, `Zid A D (c ≫ proj A g ·)` is the intersection of the translates `D i · cᵢ`.

* `exists_inum` (L31-L32): there are `n` and a nonempty open `U ⊆ A^g` such that for every `k`-point
  `c ∈ U` the intersection is finite and has length `n` (generic flatness of the family `famP`).
* `inum A g hdim D hD` is this `n`, the intersection number `(D_1 ⋯ D_g)`; `inum_spec` and
  `inum_unique` (any nonempty open with a constant length gives `inum`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- L31-L32: on a nonempty open of `A^g`, the translated intersections are finite of constant
length. -/
theorem exists_inum (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) :
    ∃ n : ℕ, ∃ U : Set (Pw A g).left, IsOpen U ∧ U.Nonempty ∧
      ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g, pt (Pw A g) c ∈ U →
        ((Zid A D (fun i => c ≫ proj A g i)).support : Set A.left).Finite ∧
          len A (Zid A D (fun i => c ≫ proj A g i)) = n := by
  have := noetherianSpace_left A
  have := isIntegral_Pw A g
  have := isLocallyNoetherian_Pw A g
  have := isProper_famP A D
  obtain ⟨a0, ha0, -⟩ := exists_finite_support A g hdim D hD
  obtain ⟨T, W, j, i0, q, hj, hT, hsq, hflat, hfin, n, hn⟩ :=
    goodNbhd_of_isProper (famP A D) _ (finite_fibre A D a0 ha0)
  have := hj
  have := hT
  have := hflat
  have := hfin
  exact ⟨n, Set.range j, j.isOpenEmbedding.isOpen_range, Set.range_nonempty j,
    fun c hc => fibre_of_goodNbhd A D j i0 q hsq n hn c hc⟩

/-- The intersection number `(D_1 ⋯ D_g)`: the length of the intersection of generic translates. -/
noncomputable def inum (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) : ℕ :=
  Classical.choose (exists_inum A g hdim D hD)

theorem inum_spec (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) :
    ∃ U : Set (Pw A g).left, IsOpen U ∧ U.Nonempty ∧
      ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g, pt (Pw A g) c ∈ U →
        ((Zid A D (fun i => c ≫ proj A g i)).support : Set A.left).Finite ∧
          len A (Zid A D (fun i => c ≫ proj A g i)) = inum A g hdim D hD :=
  Classical.choose_spec (exists_inum A g hdim D hD)

/-- Any nonempty open of `A^g` on which the length is constant computes `inum`. -/
theorem inum_unique (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) (n : ℕ)
    (U : Set (Pw A g).left) (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g, pt (Pw A g) c ∈ U →
      len A (Zid A D (fun i => c ≫ proj A g i)) = n) :
    n = inum A g hdim D hD := by
  obtain ⟨U', hU', hne', h'⟩ := inum_spec A g hdim D hD
  have := isIntegral_Pw A g
  have := isProper_Pw A g
  obtain ⟨c, hc⟩ := exists_pt_mem (Pw A g) (U ∩ U') (hU.inter hU').isLocallyClosed
    (nonempty_preirreducible_inter hU hU' hne hne')
  rw [← h c hc.1, (h' c hc.2).2]

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectB_Sym =====
section

/-!
# S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)

`liftPw` builds maps into `A^n` from their coordinates (`liftPw_proj`, `Pw_hom_ext`).
`inum_eq_of_reparam`: an automorphism `ψ` of the parameter space `A^g` that carries the translated
intersections of `D'` to those of `D` gives `inum D' = inum D`. Applied to coordinate permutations
(`inum_perm`) and coordinatewise translations (`inum_shift`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Lift

end Lift

section Reparam

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- Reparametrising the translations by a surjective endomorphism of `A^g` does not change `inum`. -/
theorem inum_eq_of_reparam (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D D' : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤)
    (hD' : ∀ i, (D' i).support ≠ ⊤) (ψ : Pw A g ⟶ Pw A g) (hψ : Function.Surjective ψ.left)
    (h : ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g,
      Zid A D' (fun i => c ≫ proj A g i) = Zid A D (fun i => (c ≫ ψ) ≫ proj A g i)) :
    inum A g hdim D' hD' = inum A g hdim D hD := by
  obtain ⟨U, hU, hne, hc⟩ := inum_spec A g hdim D hD
  refine (inum_unique A g hdim D' hD' _ (ψ.left ⁻¹' U) (hU.preimage ψ.left.continuous) ?_ ?_).symm
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨x, rfl⟩ := hψ y
    exact ⟨x, hy⟩
  · intro c hcU
    rw [h c]
    exact (hc (c ≫ ψ) (by rw [pt_comp]; exact hcU)).2

/-- B1 (symmetry): `inum` is invariant under permuting the divisors. -/
theorem inum_perm (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) (σ : Equiv.Perm (Fin g)) :
    inum A g hdim (fun i => D (σ i)) (fun i => hD (σ i)) = inum A g hdim D hD := by
  refine inum_eq_of_reparam A g hdim D _ hD _ (permPw A g σ)
    (surjective_left_of_comp_eq_id _ _ (permPw_inv A g σ)) fun c => ?_
  simp only [Zid]
  refine (iSup_congr fun i => ?_).trans (Equiv.iSup_comp (g := fun j =>
    (D j).comap (transl A ((c ≫ permPw A g σ) ≫ proj A g j)).left) σ)
  rw [Category.assoc, permPw_proj, Equiv.symm_apply_apply]

/-- B2 (translation invariance): translating the divisors does not change `inum`. -/
theorem inum_shift (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤)
    (b : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    inum A g hdim (fun i => (D i).comap (transl A (b i)).left)
      (fun i => support_comap_transl_ne_top A (D i) (hD i) (b i)) = inum A g hdim D hD := by
  refine inum_eq_of_reparam A g hdim D _ hD _ (shiftPw A g b)
    (surjective_left_of_comp_eq_id _ _ (shiftPw_inv A g b)) fun c => ?_
  simp only [Zid]
  refine iSup_congr fun i => ?_
  rw [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, transl_comp_transl, Category.assoc,
    shiftPw_proj, ← Category.assoc, point_comp_transl]

end Reparam

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Add =====
section

/-!
# S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)

For a locally principal `I'` (`IsLocPrin`), `(I I' · E) = (I · E) + (I' · E)`.
Proof (slice trick): pick a `k`-point `c*` of `A^(n+1)` where all three intersections are generic,
freeze its last `n` coordinates (intersection `C`), and move the first coordinate inside the slice
so that the translate of `supp I'` avoids the finitely many associated points of `C`; then
`len_mul` applies.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Slice

end Slice

section B3

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- B3: additivity of the intersection number in a locally principal factor. -/
theorem inum_mul (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    (I I' : A.left.IdealSheafData) (E : Fin n → A.left.IdealSheafData)
    (h1 : ∀ i, ((Fin.cons (I * I') E : Fin (n + 1) → A.left.IdealSheafData) i).support ≠ ⊤)
    (h2 : ∀ i, ((Fin.cons I E : Fin (n + 1) → A.left.IdealSheafData) i).support ≠ ⊤)
    (h3 : ∀ i, ((Fin.cons I' E : Fin (n + 1) → A.left.IdealSheafData) i).support ≠ ⊤)
    (hloc : IsLocPrin I') :
    inum A (n + 1) hdim (Fin.cons (I * I') E) h1 =
      inum A (n + 1) hdim (Fin.cons I E) h2 + inum A (n + 1) hdim (Fin.cons I' E) h3 := by
  have := isIntegral_Pw A (n + 1)
  have := isProper_Pw A (n + 1)
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨U1, hU1o, hU1n, hU1⟩ := inum_spec A (n + 1) hdim _ h1
  obtain ⟨U2, hU2o, hU2n, hU2⟩ := inum_spec A (n + 1) hdim _ h2
  obtain ⟨U3, hU3o, hU3n, hU3⟩ := inum_spec A (n + 1) hdim _ h3
  have hUo : IsOpen (U1 ∩ U2 ∩ U3) := (hU1o.inter hU2o).inter hU3o
  obtain ⟨cs, hcs⟩ := exists_pt_mem (Pw A (n + 1)) (U1 ∩ U2 ∩ U3) hUo.isLocallyClosed
    (nonempty_preirreducible_inter (hU1o.inter hU2o) hU3o
      (nonempty_preirreducible_inter hU1o hU2o hU1n hU2n) hU3n)
  obtain ⟨C, hC⟩ : ∃ C : A.left.IdealSheafData,
      C = ⨆ j, (E j).comap (transl A (cs ≫ proj A (n + 1) j.succ)).left := ⟨_, rfl⟩
  have hEf := assSet_finite C
  have hI' : (I'.support : Set A.left) ≠ Set.univ := fun h => h3 0 (by
    rw [Fin.cons_zero]; exact SetLike.coe_injective (h.trans TopologicalSpace.Closeds.coe_top.symm))
  choose G hGo hGn hG using fun ξ => exists_open_good A ξ _ I'.support.isClosed hI'
  have hO : IsOpen ((slice A cs).left ⁻¹' (U1 ∩ U2 ∩ U3)) := hUo.preimage (slice A cs).left.continuous
  have hOn : pt A (cs ≫ proj A (n + 1) 0) ∈ (slice A cs).left ⁻¹' (U1 ∩ U2 ∩ U3) := by
    show (slice A cs).left (pt A _) ∈ U1 ∩ U2 ∩ U3
    rw [← pt_comp, slice_self]; exact hcs
  obtain ⟨c0, hc0O, hc0G⟩ := exists_pt_mem A _ (hO.inter (isOpen_biInter_finset fun ξ _ => hGo ξ)).isLocallyClosed
    (nonempty_preirreducible_inter hO (isOpen_biInter_finset fun ξ _ => hGo ξ) ⟨_, hOn⟩
      (nonempty_biInter_finset hEf.toFinset G (fun ξ _ => hGo ξ) fun ξ _ => hGn ξ))
  have hc : pt (Pw A (n + 1)) (c0 ≫ slice A cs) ∈ U1 ∩ U2 ∩ U3 := by rw [pt_comp]; exact hc0O
  have hZ (X : A.left.IdealSheafData) :
      Zid A (Fin.cons X E : Fin (n + 1) → A.left.IdealSheafData)
        (fun i => (c0 ≫ slice A cs) ≫ proj A (n + 1) i) = X.comap (transl A c0).left ⊔ C := by
    rw [Zid_cons, hC, pt_slice_zero]
    simp only [pt_slice_succ]
  have := isIso_translL A c0
  obtain ⟨hfin1, hl1⟩ := hU1 _ hc.1.1
  obtain ⟨-, hl2⟩ := hU2 _ hc.1.2
  obtain ⟨-, hl3⟩ := hU3 _ hc.2
  rw [hZ, comap_mul_of_isIso] at hfin1 hl1
  rw [hZ] at hl2 hl3
  rw [← hl1, ← hl2, ← hl3]
  refine len_mul A _ _ C hfin1 (isLocPrin_comap I' _ hloc) fun x hx => ?_
  rw [Scheme.IdealSheafData.support_comap]
  exact hG x c0 (Set.mem_iInter₂.1 hc0G x (hEf.mem_toFinset.2 hx))

end B3

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Form =====
section

/-!
# S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)

* `support_finite_of_compact`: a cycle on a quasi-compact scheme has finite support.
* `support_mul_ne_top`, `support_prod_mul_ne_top`: proper supports stay proper under products.
* `inumZ`: `inum` extended by `0`; `inumZ_perm` (B1), `inumZ_cons_top`, `inumZ_mul` (B3),
  `inumZ_pow_mul`, `inumZ_prod_mul`: `(∏ P_z^{f z}) · J · E = Σ f z (P_z · E) + (J · E)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

end Top

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

open Classical in
/-- `inum` extended by `0` to configurations with a dense slot. -/
noncomputable def inumZ (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) : ℤ :=
  if h : ∀ i, (D i).support ≠ ⊤ then (inum A g hdim D h : ℤ) else 0

lemma inumZ_of (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (h : ∀ i, (D i).support ≠ ⊤) :
    inumZ A g hdim D = inum A g hdim D h := by
  rw [inumZ, dif_pos h]

lemma inumZ_of_not (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (h : ¬ ∀ i, (D i).support ≠ ⊤) :
    inumZ A g hdim D = 0 := by
  rw [inumZ, dif_neg h]

/-- B1 for `inumZ`. -/
lemma inumZ_perm (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (σ : Equiv.Perm (Fin g)) :
    inumZ A g hdim (fun i => D (σ i)) = inumZ A g hdim D := by
  by_cases h : ∀ i, (D i).support ≠ ⊤
  · rw [inumZ_of A g hdim D h, inumZ_of A g hdim _ (fun i => h (σ i)), inum_perm]
  · rw [inumZ_of_not A g hdim D h, inumZ_of_not A g hdim]
    exact fun h' => h fun i => by simpa using h' (σ.symm i)

lemma inumZ_cons_top (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    (E : Fin n → A.left.IdealSheafData) :
    inumZ A (n + 1) hdim (Fin.cons ⊤ E : Fin (n + 1) → A.left.IdealSheafData) = 0 := by
  by_cases h : ∀ i, ((Fin.cons ⊤ E : Fin (n + 1) → A.left.IdealSheafData) i).support ≠ ⊤
  · rw [inumZ_of A _ hdim _ h]
    have := isIntegral_Pw A (n + 1)
    have := isProper_Pw A (n + 1)
    obtain ⟨U, hU, hne, hc⟩ := inum_spec A (n + 1) hdim _ h
    obtain ⟨c, hcU⟩ := exists_pt_mem (Pw A (n + 1)) U hU.isLocallyClosed hne
    rw [← (hc c hcU).2, Zid_cons, Scheme.IdealSheafData.comap_top, top_sup_eq, len_top]
    rfl
  · exact inumZ_of_not A _ hdim _ h

lemma inumZ_cons_of_not (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    {E : Fin n → A.left.IdealSheafData} (hE : ¬ ∀ j, (E j).support ≠ ⊤)
    (X : A.left.IdealSheafData) :
    inumZ A (n + 1) hdim (Fin.cons X E : Fin (n + 1) → A.left.IdealSheafData) = 0 := by
  refine inumZ_of_not A _ hdim _ fun h => hE fun j => ?_
  simpa using h j.succ

/-- B3 for `inumZ`. -/
lemma inumZ_mul (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    {I I' : A.left.IdealSheafData} (E : Fin n → A.left.IdealSheafData)
    (hI : I.support ≠ ⊤) (hI' : I'.support ≠ ⊤) (hloc : IsLocPrin I') :
    inumZ A (n + 1) hdim (Fin.cons (I * I') E : Fin (n + 1) → A.left.IdealSheafData) =
      inumZ A (n + 1) hdim (Fin.cons I E : Fin (n + 1) → A.left.IdealSheafData) +
        inumZ A (n + 1) hdim (Fin.cons I' E : Fin (n + 1) → A.left.IdealSheafData) := by
  by_cases hE : ∀ j, (E j).support ≠ ⊤
  · rw [inumZ_of A _ hdim _ (cons_support_ne_top A (support_mul_ne_top hI hI') hE),
      inumZ_of A _ hdim _ (cons_support_ne_top A hI hE),
      inumZ_of A _ hdim _ (cons_support_ne_top A hI' hE), inum_mul A n hdim I I' E _ _ _ hloc]
    push_cast; rfl
  · rw [inumZ_cons_of_not A n hdim hE, inumZ_cons_of_not A n hdim hE,
      inumZ_cons_of_not A n hdim hE, add_zero]

lemma inumZ_pow_mul (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    {P J : A.left.IdealSheafData} (E : Fin n → A.left.IdealSheafData)
    (hP : P.support ≠ ⊤) (hJ : J.support ≠ ⊤) (hloc : IsLocPrin P) (m : ℕ) :
    inumZ A (n + 1) hdim (Fin.cons (P ^ m * J) E : Fin (n + 1) → A.left.IdealSheafData) =
      m * inumZ A (n + 1) hdim (Fin.cons P E : Fin (n + 1) → A.left.IdealSheafData) +
        inumZ A (n + 1) hdim (Fin.cons J E : Fin (n + 1) → A.left.IdealSheafData) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, _root_.mul_right_comm,
      inumZ_mul A n hdim E (support_pow_mul_ne_top hP hJ m) hP hloc, ih]
    push_cast; ring

/-- Expansion of a product of locally principal factors in slot `0`. -/
lemma inumZ_prod_mul (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    (P : A.left → A.left.IdealSheafData) (f : A.left → ℕ) (E : Fin n → A.left.IdealSheafData)
    (s : Finset A.left) (hP : ∀ z ∈ s, (P z).support ≠ ⊤) (hloc : ∀ z ∈ s, IsLocPrin (P z))
    {J : A.left.IdealSheafData} (hJ : J.support ≠ ⊤) :
    inumZ A (n + 1) hdim
        (Fin.cons ((∏ z ∈ s, P z ^ f z) * J) E : Fin (n + 1) → A.left.IdealSheafData) =
      ∑ z ∈ s, (f z : ℤ) *
          inumZ A (n + 1) hdim (Fin.cons (P z) E : Fin (n + 1) → A.left.IdealSheafData) +
        inumZ A (n + 1) hdim (Fin.cons J E : Fin (n + 1) → A.left.IdealSheafData) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ z ∈ s, (P z).support ≠ ⊤ := fun z hz => hP z (Finset.mem_insert_of_mem hz)
    rw [Finset.prod_insert ha, _root_.mul_assoc,
      inumZ_pow_mul A n hdim E (hP a (Finset.mem_insert_self _ _))
        (support_prod_mul_ne_top P f s hs hJ) (hloc a (Finset.mem_insert_self _ _)),
      ih hs fun z hz => hloc z (Finset.mem_insert_of_mem hz), Finset.sum_insert ha]
    ring

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Form2 =====
section

/-!
# S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)

* `multi_expand`: a slot-wise expansion rule expands all `n` slots at once.
* `effI D = ∏ᶠ z, P_z ^ (D z)⁺`; `inumZ_update_effI`: expansion of an effective Weil divisor in
  any slot.
* `iform D = Σ_z (∏ D_i(z_i)) · (P_{z_1} ⋯ P_{z_n})`: additive in each slot (`iform_update_add`),
  symmetric (`iform_perm`), and equal to `inumZ (effI ∘ D)` on effective Weil divisors
  (`iform_eq_inumZ`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.JacDivisors

section Comb

end Comb

section Eff

end Eff

section Iform

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- **L33**: the intersection form on all cycles, the multilinear extension of `inumZ` on prime
divisors. -/
noncomputable def iform (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ n)
    (D : Fin n → AlgebraicCycle A.left ℤ) : ℤ :=
  ∑ᶠ z : Fin n → A.left, (∏ i, D i (z i)) * inumZ A n hdim (fun i => primeI (z i))

/-- **L33**: additivity in each slot. -/
theorem iform_update_add (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ n)
    (D : Fin n → AlgebraicCycle A.left ℤ) (i : Fin n) (D₁ D₂ : AlgebraicCycle A.left ℤ) :
    iform A n hdim (Function.update D i (D₁ + D₂)) =
      iform A n hdim (Function.update D i D₁) + iform A n hdim (Function.update D i D₂) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have e : ∀ z : Fin n → A.left,
      (∏ j, Function.update D i (D₁ + D₂) j (z j)) * inumZ A n hdim (fun j => primeI (z j)) =
        (∏ j, Function.update D i D₁ j (z j)) * inumZ A n hdim (fun j => primeI (z j)) +
          (∏ j, Function.update D i D₂ j (z j)) * inumZ A n hdim (fun j => primeI (z j)) := by
    intro z
    have h : ∀ Y : AlgebraicCycle A.left ℤ, ∏ j, Function.update D i Y j (z j) =
        Y (z i) * ∏ j ∈ Finset.univ.erase i, D j (z j) := fun Y => by
      rw [← prod_update_apply (fun j => ⇑(D j)) i (⇑Y) z]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [h, h, h, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    ring
  simp only [iform]
  rw [finsum_congr e]
  exact finsum_add_distrib
    (finite_support_prod _ (fun j => support_finite_of_compact (Function.update D i D₁ j)) _)
    (finite_support_prod _ (fun j => support_finite_of_compact (Function.update D i D₂ j)) _)

/-- **L33**: symmetry. -/
theorem iform_perm (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ n)
    (D : Fin n → AlgebraicCycle A.left ℤ) (σ : Equiv.Perm (Fin n)) :
    iform A n hdim (fun i => D (σ i)) = iform A n hdim D := by
  simp only [iform]
  let e : (Fin n → A.left) ≃ (Fin n → A.left) :=
    { toFun := fun z i => z (σ i), invFun := fun z i => z (σ.symm i),
      left_inv := fun z => by funext i; simp, right_inv := fun z => by funext i; simp }
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun z => ?_
  show (∏ i, D (σ i) (z (σ i))) * inumZ A n hdim (fun i => primeI (z (σ i))) = _
  congr 1
  · exact Equiv.prod_comp σ (fun i => D i (z i))
  · exact inumZ_perm A n hdim (fun i => primeI (z i)) σ

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen9 =====
section

/-!
# S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)

* `support_effI_ne_top`: `effI D` of a Weil divisor has a proper support.
* `inumZ_cons_effI'`: slot-`0` expansion of `effI D` for any Weil divisor (positive parts).
* `inumZ_pencil`: `inumZ (effI (div f), E) = inumZ (effI (-div f), E)`.
* `iform_cons`: slot-`0` expansion of `iform`.
* `iform_cons_div`, `iform_update_div`: `iform` vanishes with a principal divisor in any slot.
* `iform_linEquiv`, `iform_linEquiv_all`: `iform` is invariant under linear equivalence.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

end Top

section Iform

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]

/-- Slot-`0` expansion of the intersection form. -/
theorem iform_cons (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    (D : AlgebraicCycle A.left ℤ) (E : Fin n → AlgebraicCycle A.left ℤ) :
    iform A (n + 1) hdim (Fin.cons D E) = ∑ᶠ z' : Fin n → A.left, (∏ j, E j (z' j)) *
      ∑ᶠ a, D a * inumZ A (n + 1) hdim
        (Fin.cons (primeI a) fun j => primeI (z' j) : Fin (n + 1) → A.left.IdealSheafData) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let e : (Fin n → A.left) × A.left ≃ (Fin (n + 1) → A.left) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => A.left)
  have hfin := finite_support_prod
    (fun i => ⇑((Fin.cons D E : Fin (n + 1) → AlgebraicCycle A.left ℤ) i))
    (fun i => support_finite_of_compact _) (fun z => inumZ A (n + 1) hdim fun i => primeI (z i))
  simp only [iform]
  rw [← finsum_comp_equiv e,
    finsum_curry _ ((hfin.preimage e.injective.injOn).subset fun x hx => hx)]
  refine finsum_congr fun z' => ?_
  rw [mul_finsum]
  refine finsum_congr fun a => ?_
  show (∏ i, (Fin.cons D E : Fin (n + 1) → AlgebraicCycle A.left ℤ) i
      ((Fin.cons a z' : Fin (n + 1) → A.left) i)) *
    inumZ A (n + 1) hdim (fun i => primeI ((Fin.cons a z' : Fin (n + 1) → A.left) i)) = _
  have hc : (fun i => primeI ((Fin.cons a z' : Fin (n + 1) → A.left) i)) =
      (Fin.cons (primeI a) fun j => primeI (z' j) : Fin (n + 1) → A.left.IdealSheafData) := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  rw [hc]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_DegPoly_Cube =====
section

/-!
# Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)

The input `hquad` of `deg_poly_of_quad` in the form the theorem of the cube gives it (Milne, Abelian Varieties,
Cor. 5.4 and the proof of Lemma 10.12): if `Q : R → N` on an abelian group satisfies `Q 0 = 0`, the cube relation
`Q (a+b+e) - Q (a+b) - Q (a+e) - Q (b+e) + Q a + Q b + Q e = 0` and `Q (-a) = Q a` (`D` symmetric), then
`Q (n • a + b) = n² • Q a + n • B a b + Q b` with `B a b = Q (a + b) - Q a - Q b`. `quad_of_cube` states it for
`c : R → M` up to numerical equivalence (`numKer I`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

section Quad

end Quad

variable {M : Type*} [AddCommGroup M] {g : ℕ}

/-- **Input for `deg_poly_of_quad`** from the cube relation, `0^* D ≡ 0` and `[-1]^* D ≡ D`, all up to numerical
equivalence. -/
theorem quad_of_cube (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ) {R : Type*} [Ring R] (c : R → M)
    (hzero : c 0 ∈ numKer I) (hsym : ∀ a, c (-a) - c a ∈ numKer I)
    (hcube : ∀ a b e : R,
      c (a + b + e) - c (a + b) - c (a + e) - c (b + e) + c a + c b + c e ∈ numKer I)
    (a b : R) : ∃ e : M, ∀ n : ℤ, c (n * a + b) - (n ^ 2 • c a + n • e + c b) ∈ numKer I := by
  refine ⟨c (a + b) - c a - c b, fun n => ?_⟩
  have hQ0 : ((c 0 : M) : M ⧸ numKer I) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hzero
  have hQs : ∀ x : R, ((c (-x) : M) : M ⧸ numKer I) = ((c x : M) : M ⧸ numKer I) :=
    fun x => QuotientAddGroup.eq_iff_sub_mem.mpr (hsym x)
  have hQc : ∀ x y z : R, ((c (x + y + z) : M) : M ⧸ numKer I) - (c (x + y) : M ⧸ numKer I) -
      (c (x + z) : M ⧸ numKer I) - (c (y + z) : M ⧸ numKer I) + (c x : M ⧸ numKer I) +
      (c y : M ⧸ numKer I) + (c z : M ⧸ numKer I) = 0 := by
    intro x y z
    have h := (QuotientAddGroup.eq_zero_iff _).mpr (hcube x y z)
    simpa only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub] using h
  have hmain := quad_of_cube_fun (Q := fun x => ((c x : M) : M ⧸ numKer I)) hQ0 hQc hQs n a b
  simp only [polar] at hmain
  rw [← QuotientAddGroup.eq_zero_iff, ← zsmul_eq_mul]
  simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul]
  rw [hmain, sub_self]

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacAlg_Multiset =====
section

/-!
# Core B algebra, part 3: the multiset lemma with RH (A6, L7)

If `∏_{a ∈ A} (1 - a^m) = ∏_{b ∈ B} (1 - b^m)` for every `m ≥ 1`, the `a` are nonzero and every `b`
has `‖b‖ = r > 1`, then `A = B` (`multiset_eq_of_prod_one_sub_pow`; RH enters as `‖b‖ = r`).

Method (group rings, no analysis): put `onePoly Y = ∏_{y ∈ Y} (1 - [y])` in `ℤ[H]`.
1. `onePoly_eq_of_prod_eq`: the identity for all `m ≥ 1` gives `onePoly A = onePoly B` in `ℤ[ℂˣ]`
   (S3-ExpSum's exponential-polynomial uniqueness).
2. Push to `ℤ[Multiplicative ℝ]` along `z ↦ log ‖z‖` (a domain): `eq_replicate_of_onePoly_eq` shows
   `∏ (1 - [y]) = (1 - [c])^n` with `c > 0` forces `Y = {c, ..., c}` (lowest-term arguments
   `onePoly_coeff_inf`, `onePoly_coeff_of_lt`, then cancel one factor and induct).
3. So `‖a‖ = r` for all `a`, and the coefficients at `‖t‖ = r` are `-count t A = -count t B`.
Without RH this fails: `{2, 3, 5, 1/30}` and `{1/2, 1/3, 1/5, 30}`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open MonoidAlgebra

section Graded

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

/-- **A6 over `ℂˣ`.** -/
theorem units_multiset_eq (A B : Multiset ℂˣ) {r : ℝ} (hr : 1 < r)
    (hB : ∀ b ∈ B, ‖(b : ℂ)‖ = r)
    (h : ∀ m : ℕ, 1 ≤ m →
      (A.map fun a : ℂˣ => 1 - (a : ℂ) ^ m).prod = (B.map fun b : ℂˣ => 1 - (b : ℂ) ^ m).prod) :
    A = B := by
  have h1 := onePoly_eq_of_prod_eq A B h
  have hμ : 0 < Real.log r := Real.log_pos hr
  have hc : 0 < Multiplicative.toAdd (Multiplicative.ofAdd (Real.log r)) := hμ
  have hBc : B.map logNorm =
      Multiset.replicate (Multiset.card B) (Multiplicative.ofAdd (Real.log r)) := by
    rw [Multiset.eq_replicate]
    refine ⟨Multiset.card_map _ _, fun x hx => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    show Multiplicative.ofAdd (Real.log ‖(b : ℂ)‖) = _
    rw [hB b hb]
  have h2 : onePoly (A.map logNorm) =
      onePoly (Multiset.replicate (Multiset.card B) (Multiplicative.ofAdd (Real.log r))) := by
    rw [← hBc, ← mapDomain_onePoly, ← mapDomain_onePoly, h1]
  have hA := eq_replicate_of_onePoly_eq hc _ _ _ rfl h2
  have hAeq : ∀ a ∈ A, Real.log ‖(a : ℂ)‖ = Real.log r := by
    intro a ha
    have e := Multiset.eq_of_mem_replicate (hA ▸ Multiset.mem_map_of_mem logNorm ha)
    exact congrArg Multiplicative.toAdd e
  have hBeq : ∀ b ∈ B, Real.log ‖(b : ℂ)‖ = Real.log r := fun b hb => by rw [hB b hb]
  ext t
  by_cases ht : Real.log ‖(t : ℂ)‖ = Real.log r
  · have eA := (onePoly_coeff_of_lt (fun z : ℂˣ => Real.log ‖(z : ℂ)‖) logNorm_hom hμ A
      (fun a ha => (hAeq a ha).ge)).2 t ht
    have eB := (onePoly_coeff_of_lt (fun z : ℂˣ => Real.log ‖(z : ℂ)‖) logNorm_hom hμ B
      (fun b hb => (hBeq b hb).ge)).2 t ht
    rw [h1, eB, neg_inj, Nat.cast_inj] at eA
    exact eA.symm
  · rw [Multiset.count_eq_zero.2 (fun ht' => ht (hAeq t ht')),
      Multiset.count_eq_zero.2 (fun ht' => ht (hBeq t ht'))]

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Charpoly =====
section

/-!
# Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)

* C1 `norm_resultant_eq_of_int`, `norm_resultant_eq_of_int_rat`: for monic `P, Q` over `ℤ_l`, equal norms
  `‖Res(P, F)‖ = ‖Res(Q, F)‖` for all integer `F` with `p ∤ F(0)` (`p ≠ l` prime) extend to all `G` over `ℤ_l`
  (approximation mod `l^K`) and then over `ℚ_l` (clearing denominators; the degrees agree via `F = l`).
* C2 `charpoly_eq_of_norm_det`: if `‖Res(P₀, F)‖_l = ‖det F(M)‖_l` for those `F`, then `charpoly M = P₀`.
  `DegreeData.deg_eq_resultant`: `deg F = Res(P₀, F)` when `P_π = P₀` (Milne 10.22).
  `DegreeData.charpoly_eq`: `‖deg F‖_l = ‖det F(M)‖_l` for `p ∤ F(0)` gives `charpoly(M) = P_π` (Milne 10.20),
  and `DegreeData.finrank_eq`: the rank is `2g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

variable {l : ℕ} [hl : Fact l.Prime]

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

/-- **Milne 10.20 / route A4.** `charpoly(M) = P_π` over `ℤ_l` when `‖deg F‖_l = ‖det F(M)‖_l` for every
integer `F` with `p ∤ F(0)` (`p ≠ l` prime) and `P_π = P₀ ∈ ℤ[X]`. -/
theorem charpoly_eq (hp : p.Prime) (hpl : p ≠ l) {P0 : ℤ[X]}
    (hP0 : D.charPoly = P0.map (Int.castRingHom ℚ)) {T : Type*} [AddCommGroup T] [Module ℤ_[l] T]
    [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (M : Module.End ℤ_[l] T)
    (hkey : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      ‖((D.deg F : ℕ) : ℤ_[l])‖ = ‖LinearMap.det (aeval M (F.map (Int.castRingHom ℤ_[l])))‖) :
    M.charpoly = P0.map (Int.castRingHom ℤ_[l]) := by
  have hmono : P0.Monic := monic_of_injective (Int.castRingHom ℚ).injective_int (hP0 ▸ D.charPoly_monic)
  refine charpoly_eq_of_norm_det hp hpl hmono M fun F hF => ?_
  rw [← D.deg_eq_resultant hP0 F, Int.cast_natCast]
  exact hkey F hF

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreB_Pert =====
section

/-!
# Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only

`DegreeData.charpoly_eq` asks for `‖deg F‖_l = ‖det F(M)‖_l` for every `F` with `p ∤ F(0)`. When `deg F = 0`
(so `Res(P₀, F) = 0`) we perturb: `F + C (l^K p k)` keeps `p ∤ F(0)`, has `deg ≠ 0` for some `k` (a monic polynomial
in `c` has finitely many roots), and moves both resultants by at most `l^-K`; hence `det F(M) = 0`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg

variable {l : ℕ} [hl : Fact l.Prime]

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ}

/-- **O7.** `DegreeData.charpoly_eq` with the norm identity required only when `deg F ≠ 0`. -/
theorem charpoly_eq_of_deg_ne (D : DegreeData π g p) (hp : p.Prime) (hpl : p ≠ l) {P0 : ℤ[X]}
    (hP0 : D.charPoly = P0.map (Int.castRingHom ℚ)) {T : Type*} [AddCommGroup T] [Module ℤ_[l] T]
    [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (M : Module.End ℤ_[l] T)
    (hkey : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 → D.deg F ≠ 0 →
      ‖((D.deg F : ℕ) : ℤ_[l])‖ = ‖LinearMap.det (aeval M (F.map (Int.castRingHom ℤ_[l])))‖) :
    M.charpoly = P0.map (Int.castRingHom ℤ_[l]) := by
  refine D.charpoly_eq hp hpl hP0 M fun F hF => ?_
  by_cases h0 : D.deg F = 0
  swap
  · exact hkey F hF h0
  rw [h0, Nat.cast_zero, norm_zero, eq_comm, norm_eq_zero, linearMap_det_aeval_eq_resultant]
  refine eq_zero_of_norm_le_pow fun K => ?_
  have ha : (l : ℤ) ^ K * p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.out.ne_zero)) (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨k, hk⟩ := exists_deg_add_ne D F _ ha
  set c : ℤ := (l : ℤ) ^ K * p * k with hc_def
  have hpc : (p : ℤ) ∣ c := ⟨(l : ℤ) ^ K * k, by rw [hc_def]; ring⟩
  have hFc : ¬ (p : ℤ) ∣ (F + C c).coeff 0 := by
    rw [coeff_add, coeff_C_zero]
    exact fun h => hF ((dvd_add_left hpc).mp h)
  have hcK : PadicInt.toZModPow K (Int.castRingHom ℤ_[l] c) = 0 := by
    rw [eq_intCast, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨(p : ℤ) * k, by rw [hc_def]; push_cast; ring⟩
  have h1 := hkey (F + C c) hFc hk
  rw [linearMap_det_aeval_eq_resultant, Polynomial.map_add, map_C, natDegree_add_C] at h1
  have e1 := D.deg_eq_resultant hP0 (F + C c)
  rw [natDegree_add_C] at e1
  have e0 := D.deg_eq_resultant hP0 F
  rw [h0, Nat.cast_zero] at e0
  have r1 : ((D.deg (F + C c) : ℕ) : ℤ_[l]) =
      resultant (P0.map (Int.castRingHom ℤ_[l])) ((F.map (Int.castRingHom ℤ_[l])) + C (Int.castRingHom ℤ_[l] c))
        P0.natDegree F.natDegree -
      resultant (P0.map (Int.castRingHom ℤ_[l])) (F.map (Int.castRingHom ℤ_[l])) P0.natDegree F.natDegree := by
    rw [← map_C, ← Polynomial.map_add, resultant_map_map, resultant_map_map, ← map_sub, ← e1, ← e0, sub_zero,
      map_natCast]
  have hb1 : ‖resultant (LinearMap.charpoly M) ((F.map (Int.castRingHom ℤ_[l])) + C (Int.castRingHom ℤ_[l] c))
      (Module.finrank ℤ_[l] T) (F.map (Int.castRingHom ℤ_[l])).natDegree‖ ≤ (l : ℝ) ^ (-(K : ℤ)) := by
    rw [← h1, r1]
    exact norm_resultant_add_C_sub_le _ _ hcK _ _
  have h2 := norm_resultant_add_C_sub_le (LinearMap.charpoly M) (F.map (Int.castRingHom ℤ_[l])) hcK
    (Module.finrank ℤ_[l] T) (F.map (Int.castRingHom ℤ_[l])).natDegree
  calc _ = ‖-(resultant (LinearMap.charpoly M) ((F.map (Int.castRingHom ℤ_[l])) + C (Int.castRingHom ℤ_[l] c))
          (Module.finrank ℤ_[l] T) (F.map (Int.castRingHom ℤ_[l])).natDegree -
        resultant (LinearMap.charpoly M) (F.map (Int.castRingHom ℤ_[l])) (Module.finrank ℤ_[l] T)
          (F.map (Int.castRingHom ℤ_[l])).natDegree) +
        resultant (LinearMap.charpoly M) ((F.map (Int.castRingHom ℤ_[l])) + C (Int.castRingHom ℤ_[l] c))
          (Module.finrank ℤ_[l] T) (F.map (Int.castRingHom ℤ_[l])).natDegree‖ := by
        rw [neg_sub, sub_add_cancel]
    _ ≤ max ‖-(resultant (LinearMap.charpoly M) ((F.map (Int.castRingHom ℤ_[l])) +
          C (Int.castRingHom ℤ_[l] c)) (Module.finrank ℤ_[l] T) (F.map (Int.castRingHom ℤ_[l])).natDegree -
        resultant (LinearMap.charpoly M) (F.map (Int.castRingHom ℤ_[l])) (Module.finrank ℤ_[l] T)
          (F.map (Int.castRingHom ℤ_[l])).natDegree)‖
        ‖resultant (LinearMap.charpoly M) ((F.map (Int.castRingHom ℤ_[l])) + C (Int.castRingHom ℤ_[l] c))
          (Module.finrank ℤ_[l] T) (F.map (Int.castRingHom ℤ_[l])).natDegree‖ :=
        PadicInt.nonarchimedean _ _
    _ ≤ (l : ℝ) ^ (-(K : ℤ)) := max_le (by rw [norm_neg]; exact h2) hb1

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_HattoriStallings_Core =====
section

/-!
# Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)

A `R[G]`-module is a representation `ρ : Representation R G P` on a free finite `R`-module `P`.
Projectivity over `R[G]` is expressed by Higman's criterion (`IsHigman ρ E`:
`∑ h, ρ h ∘ E ∘ ρ h⁻¹ = id`). The Hattori–Stallings trace of an equivariant `φ` is the class function
`hs ρ φ c = ∑_{g ∈ c} Tr_R (ρ g⁻¹ ∘ φ ∘ E)`; it is independent of `E` and is the vector of class-sum
coordinates of the classical HS trace in `R[G]/[R[G], R[G]]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section ClassSum

end ClassSum

section Higman

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]

variable {ρ : Representation R G P} {σ : Representation R G Q}

variable [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]

/-- The cross trace property, the heart of the theory. -/
theorem classSum_hsFun_comp_comm {EP : P →ₗ[R] P} {EQ : Q →ₗ[R] Q}
    (hP : IsHigman ρ EP) (hQ : IsHigman σ EQ) (f : P →ₗ[R] Q) (g : Q →ₗ[R] P)
    (hf : IsEquivariant ρ σ f) (hg : IsEquivariant σ ρ g) :
    classSum (hsFun ρ EP (g ∘ₗ f)) = classSum (hsFun σ EQ (f ∘ₗ g)) := by
  set F : G → G → R := fun h y =>
    LinearMap.trace R Q (f ∘ₗ (ρ h⁻¹ ∘ₗ EP ∘ₗ ρ h) ∘ₗ ρ y⁻¹ ∘ₗ g ∘ₗ EQ) with hF
  have step1 : ∀ x : G, hsFun ρ EP (g ∘ₗ f) x = ∑ h : G, F h (h⁻¹ * x * h) := by
    intro x
    have hsplit : ρ x⁻¹ ∘ₗ (g ∘ₗ f) ∘ₗ EP
        = ∑ h : G, (ρ x⁻¹ ∘ₗ g ∘ₗ σ h ∘ₗ EQ) ∘ₗ (σ h⁻¹ ∘ₗ f ∘ₗ EP) := by
      ext v
      have := hQ.apply (f (EP v))
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      conv_lhs => rw [← this]
      simp [map_sum]
    simp only [hsFun]
    rw [hsplit, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [LinearMap.trace_comp_comm']
    simp only [hF]
    congr 1
    ext v
    simp only [LinearMap.comp_apply]
    rw [← hf.apply, hg.apply, rep_apply_apply, rep_apply_apply,
      show h * (h⁻¹ * x * h)⁻¹ = x⁻¹ * h by group]
  have step2 : classSum (hsFun ρ EP (g ∘ₗ f)) = ∑ h : G, classSum (F h) := by
    have e : hsFun ρ EP (g ∘ₗ f) = ∑ h : G, (fun x => F h (h⁻¹ * x * h)) := by
      funext x; rw [step1 x, Finset.sum_apply]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have := classSum_conj (F h) h⁻¹
    simpa [inv_inv] using this
  have step3 : ∀ y, ∑ h : G, F h y = hsFun σ EQ (f ∘ₗ g) y := by
    intro y
    simp only [hF, hsFun]
    rw [← map_sum]
    congr 1
    ext v
    have := hP.apply_inv (ρ y⁻¹ (g (EQ v)))
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum f, this, hf.apply]
  rw [step2, ← map_sum]
  congr 1
  funext y
  rw [Finset.sum_apply]
  exact step3 y

end Higman

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_CxAlg =====
section

/-!
# S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module

* `repPi`: the pointwise representation on a dependent product; `isProj_prod`, `isProj_pi`;
* `coinvProd`, `coinvPi`: `((P × Q) ⊗ M)_G ≃ (P ⊗ M)_G × (Q ⊗ M)_G` and the same for finite products;
* `rRep`: `Gf` acting on `k[Gf]` by right multiplication by `h⁻¹`; `isProj_rRep`; balancedness `mk_mul_tmul`;
  `coinvA : (k[Gf] ⊗ M)_{Gf} ≃ M`, `⟦a ⊗ m⟧ ↦ a · m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open MonoidAlgebra TensorProduct HattoriStallings Representation

noncomputable section

section Gen

variable {k : Type} [CommRing k] {Gf : Type} [Group Gf]

variable {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M)

section Prod

end Prod

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (σ : ∀ i, Representation k Gf (V i))

/-- `((Π_i V_i) ⊗ M)_G ≃ Π_i (V_i ⊗ M)_G` for finite `ι`. -/
def coinvPi : Coinvariants ((repPi σ).tprod τ) ≃ₗ[k] ∀ i, Coinvariants ((σ i).tprod τ) :=
  LinearEquiv.ofLinearMap (piFwd τ σ) (piInv τ σ)
    (LinearMap.pi_ext' fun i => Coinvariants.hom_ext (TensorProduct.ext' fun v m => funext fun j => by
      show piFwd τ σ (piInv τ σ (Pi.single i (Coinvariants.mk _ (v ⊗ₜ m)))) j =
        Pi.single (M := fun i => Coinvariants ((σ i).tprod τ)) i (Coinvariants.mk _ (v ⊗ₜ m)) j
      rw [piInv_single, Coinvariants.map_mk, IntertwiningMap.rTensor_apply, singleI_apply, piFwd_mk]
      by_cases h : j = i
      · subst h
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_tmul, map_zero]))
    (Coinvariants.hom_ext (TensorProduct.ext' fun x m => by
      show piInv τ σ (piFwd τ σ (Coinvariants.mk _ (x ⊗ₜ m))) = Coinvariants.mk _ (x ⊗ₜ m)
      rw [piInv_apply]
      simp only [piFwd_mk, Coinvariants.map_mk, IntertwiningMap.rTensor_apply, singleI_apply]
      rw [← map_sum, ← TensorProduct.sum_tmul, Finset.univ_sum_single]))

theorem coinvPi_mk_tmul (x : ∀ i, V i) (m : M) (i : ι) :
    coinvPi τ σ (Coinvariants.mk _ (x ⊗ₜ m)) i = Coinvariants.mk _ (x i ⊗ₜ m) := rfl

end Pi

end Gen

section Right

end Right

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_TensorIso =====
section

/-!
# S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`

Under `H2All` (exactness of `Z¹(Γ; -)` on finite `lᴺ`-torsion modules), the evaluation map `Phi` of part 1 is
bijective (`tensorEquiv`) and natural in `M` (`Phi_natural`).
* surjective: lift a cocycle along `qMap : (M → Λ[Gf]) → M`, `(a_m) ↦ Σ_m a_m · m`;
* injective: a family `(c_m)` killed by `Phi` assembles to a cocycle with values in `K = ker qMap`; it lifts along
  `combMap : (K → Λ[Gf]) → K`, `(d_k) ↦ Σ_k d_k k`, and balancedness (`mk_eMul_tmul`) kills `⟦Σ_m c_m ⊗ m⟧`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra TensorProduct

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

section Pi

end Pi

section QMap

end QMap

section Comb

end Comb

section Iso

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

/-- **E2(c) headline**: `(E ⊗_Λ M)_{Gf} ≃ Z¹(Γ; M)` for finite `M` (`E = Z¹(Γ; Λ[Gf])`), given `H² = 0` on `Γ`. -/
def tensorEquiv [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
    (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G)) :
    Representation.Coinvariants ((eRep (Λ := Λ) π Γ).tprod τ) ≃ₗ[Λ] Z1 (τ.comp π) Γ :=
  LinearEquiv.ofBijective (Phi π Γ τ) ⟨Phi_injective π Γ τ hΛ hall hπ, Phi_surjective π Γ τ hΛ hall hπ⟩

theorem tensorEquiv_apply [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
    (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G))
    (u : Representation.Coinvariants ((eRep (Λ := Λ) π Γ).tprod τ)) :
    tensorEquiv π Γ τ hΛ hall hπ u = Phi π Γ τ u := rfl

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Cx =====
section

/-!
# S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model

For a representation `ρ` of `G` with open kernel, `Γ ≤ G` and boundary subgroups `I : S → Subgroup G`, the cone
complex `K(M) : M → Z¹(Γ; M) × (S → M) → Π_s Z¹(Γ ⊓ I s; M)` (`cx0`, `cx1`; `cx1_comp_cx0`), natural in the
coefficients (`cx0_natural`, `cx1_natural`). At `ρ = regRep Λ π` (`A = Λ[Gf]`) the right `Gf`-actions are the
naturality maps of right multiplication, so `d0 = cx0`, `d1 = cx1` are `Gf`-equivariant (`d0_equiv`, `d1_equiv`) and
the terms `A`, `E_Γ × A^S`, `Π_s E_s` are projective once the `E`'s are (`isProj_rho1`, `isProj_rho2`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings

noncomputable section

section Generic

end Generic

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

theorem isProj_rho2 [Fintype Gf] (hE : ∀ s, IsProj (eRep (Λ := Λ) π (Γ ⊓ I s))) : IsProj (rho2 Λ π Γ I) :=
  isProj_pi hE

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_HattoriStallings_CT =====
section

/-!
# Hattori–Stallings traces, part C: cohomologically trivial modules are projective

The classical statement "a finitely generated cohomologically trivial `ℤ/ℓⁿ[G]`-module is
projective" is false as literally stated (for `G = 1`, `ℤ/ℓ` over `ℤ/ℓ²` is cohomologically trivial
but not projective); the correct form needs the module to be free over `ℤ/ℓⁿ`, and the cohomological
input is only `Ĥ⁰(S, P/𝔪P) = 0` for a Sylow subgroup `S`. We prove it over any local ring `R`
with finite residue field `k` of characteristic `p` (e.g. `R = ZMod (p^n)`):

* `eq_bot_of_no_invariants`: the fixed-point lemma for `p`-groups.
* `isProj_of_isPGroup` (field case): a finite-dimensional representation `M` of a `p`-group `S`
  over a finite field of characteristic `p` with `M^S = N_S M` (i.e. `Ĥ⁰(S, M) = 0`) is projective.
* `IsHigman.of_subgroup`: relative Higman criterion (`[G : S]` invertible).
* `isProj_of_residue`: a free finite `R[G]`-module whose reduction to `k` is projective is projective.
* `isProj_of_sylow`: **main theorem**: `P` free finite over `R`, `S ≤ G` a `p`-subgroup of index
  prime to `p`, and `Ĥ⁰(S, k ⊗ P) = 0`, then `P` is projective over `R[G]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section FixedPoint

end FixedPoint

section FieldCase

end FieldCase

section Relative

end Relative

section Lift

end Lift

section Main

variable {R : Type*} [CommRing R] [IsLocalRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
variable {ρ : Representation R G P}

/-- **Cohomologically trivial ⇒ projective** (corrected form). Let `R` be a local ring with finite
residue field `k` of characteristic `p` (e.g. `R = ZMod (p^n)`), `P` a free finite `R`-module with a
`G`-action, and `S ≤ G` a `p`-subgroup of index prime to `p` (e.g. a Sylow subgroup). If
`Ĥ⁰(S, k ⊗ P) = 0`, i.e. every `S`-invariant of `k ⊗ P` is a norm, then `P` is projective over
`R[G]`. -/
theorem isProj_of_sylow (p : ℕ) [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) p] (S : Subgroup G) [Fintype S] (hS : IsPGroup p S)
    (hindex : ¬ p ∣ S.index)
    (hN : ∀ x : IsLocalRing.ResidueField R ⊗[R] P,
      (∀ s : S, repBaseChange (IsLocalRing.ResidueField R) ρ s x = x) →
        ∃ y, x = ∑ s : S, repBaseChange (IsLocalRing.ResidueField R) ρ s y) :
    IsProj ρ := by
  have hσ : IsProj ((repBaseChange (IsLocalRing.ResidueField R) ρ).comp S.subtype) :=
    isProj_of_isPGroup p hS hN
  have hunit : IsUnit (S.index : IsLocalRing.ResidueField R) := by
    refine isUnit_iff_ne_zero.2 ?_
    rwa [Ne, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p]
  obtain ⟨F, hF⟩ := IsProj.of_subgroup S hσ hunit
  exact isProj_of_residue hF

end Main

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_Proj =====
section

/-!
# S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective

* `isProj_of_sylow_mod`: the `S4-HattoriStallings` Sylow criterion with the residue-field hypothesis stated in `P`
  itself: if every `x` with `s x - x ∈ ϖP` (`s ∈ S`) is a norm `∑ₛ s y` modulo `ϖP`, then `P` is projective;
* `exists_norm_add`: the norm step on `Λ[Gf]` (coefficients constant mod `ϖ` on the cosets `hS` come from the
  transversal truncation `trunc`);
* `norm_E`: the same norm step on cocycles (lift along `psi : (a, b) ↦ a·N_S + ϖ b`, `lift_of_values`);
* `proj_E`: **E2(b)**, `E` is projective over `Λ[Gf]` (given `H² = 0` on `Γ` and finiteness of `E`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra IsLocalRing TensorProduct

noncomputable section

section Mod

variable {R : Type} [CommRing R] [IsLocalRing R] {P : Type} [AddCommGroup P] [Module R P]

variable {Gf : Type} [Group Gf] [Fintype Gf]

/-- The Sylow projectivity criterion with the residue-field norm hypothesis stated modulo `ϖ` in `P`. -/
theorem isProj_of_sylow_mod [Module.Free R P] [Module.Finite R P] {ρ : Representation R Gf P} {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) (p : ℕ) [Fact p.Prime] [Finite (ResidueField R)]
    [CharP (ResidueField R) p] (S : Subgroup Gf) [Fintype S] (hS : IsPGroup p S) (hindex : ¬ p ∣ S.index)
    (hN : ∀ x : P, (∀ s : S, ∃ z, ρ s x - x = ϖ • z) → ∃ y w, x - ∑ s : S, ρ s y = ϖ • w) :
    HattoriStallings.IsProj ρ := by
  refine HattoriStallings.isProj_of_sylow p S hS hindex fun x hx => ?_
  obtain ⟨v, rfl⟩ := exists_one_tmul x
  have hv : ∀ s : S, ∃ z, ρ s v - v = ϖ • z := fun s => by
    have h1 := hx s
    rw [HattoriStallings.repBaseChange_apply, LinearMap.baseChange_tmul] at h1
    have h2 : (1 : ResidueField R) ⊗ₜ[R] (ρ s v - v) = 0 := by rw [tmul_sub, h1, sub_self]
    exact (mem_smul_top_iff_of_span hϖ _).1 ((one_tmul_eq_zero_iff _).1 h2)
  obtain ⟨y, w, hyw⟩ := hN v hv
  refine ⟨1 ⊗ₜ[R] y, ?_⟩
  simp only [HattoriStallings.repBaseChange_apply, LinearMap.baseChange_tmul]
  rw [← tmul_sum, ← sub_eq_zero, ← tmul_sub, hyw]
  exact (one_tmul_eq_zero_iff _).2 ((mem_smul_top_iff_of_span hϖ _).2 ⟨w, rfl⟩)

end Mod

section Norm

end Norm

section Cocycles

end Cocycles

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Pkg =====
section

/-!
# S4-PD (5), E3: the perfect complex as a Hattori–Stallings package

`PC Λ π Γ I = [A → E_Γ × A^S → Π_s E_s]` (`A = Λ[Gf]`, `E_Δ = Z¹(Δ; A)`) as the `ℕ`-indexed family consumed by
`HattoriStallings.lefschetz`, with its `Gf`-representations `ρPC`, projectivity (`isProj_ρPC`, from a Sylow subgroup:
`isProj_ρPC_of_sylow`), freeness and finiteness (`pc_free_finite`), the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)`
(`pcIso0`, `pcIso1`, `pcIso2`) and the twisted trace formula (`lefschetz_PC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct IsLocalRing LinearMap

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

theorem isProj_ρPC [Fintype Gf] (hE : IsProj (eRep (Λ := Λ) π Γ))
    (hEs : ∀ s, IsProj (eRep (Λ := Λ) π (Γ ⊓ I s))) : ∀ i, IsProj (ρPC Λ π Γ I i) :=
  isProj_tri isProj_rRep (isProj_rho1 π Γ hE) (isProj_rho2 π Γ I hEs)

section Hyps

end Hyps

section Iso

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_CdSub =====
section

/-!
# S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)

`Δ ≤ π₁^geo` closed. `E₀' := K_U^Δ ⊇ constFieldU`, `Gal(K_U/E₀') ≅ Δ` (closed: infinite Galois correspondence;
homeomorphism: compact to Hausdorff), and `hypL_of_field` applies to `K_U / E₀'`:
* C1: `isC1_subfield` (a subfield of an algebraic extension containing a C1 field is C1) with Tsen
  (`isC1_constFieldU`), giving `allC1_of_le`;
* Kummer closure: `kumClosure_of_picDiv_of_le` (from `PicDivU`).
Results: `hypL_of_closed`, **`h2_closed_eq_zero`** (`H²(Δ, M) = 0` for finite `lⁿ`-torsion `M` with open kernel),
`inertia_isClosed` (the inertia group `Q.inertia (Pi1 A K)` of a prime of the pro-chart is closed) and
`inertia_inf_isClosed` (so `I_s ∩ π₁^geo` is a closed subgroup of `π₁^geo`).
No local ramification theory is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh Topology

section Closed

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K] {p : ℕ} [Fact p.Prime] [CharP K p] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

theorem fixEquiv_symm_continuous (E₀ : IntermediateField K (maxUnram A K)) (Δ : Subgroup (Pi1 A K))
    (h : E₀.fixingSubgroup = Δ) [CompactSpace Δ] : Continuous (fixEquiv A E₀ Δ h).symm := by
  have : T2Space Gal(maxUnram A K / E₀) := krullTopology_t2
  exact (Continuous.homeoOfEquivCompactToT2 (f := (fixEquiv A E₀ Δ h).toEquiv)
    (fixEquiv_continuous A E₀ Δ h)).symm.continuous

end Closed

section Inertia

end Inertia

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_Cone_E4SInd =====
section

/-!
# S4-PD E4S, part 4: sections and induction cocycles

* `secOf π Δ p`: a section of `π` over `π(Δ)` with values in `Δ`.
* `lc_of_cocycle`: a cocycle vanishing on an open neighbourhood of `1` is locally constant.
* `indCoc`: the induction cocycle `g ↦ Σ_p p · χ((sec p)⁻¹ g sec((π g)⁻¹ p))` of a locally constant homomorphism
  `χ : Δ ∩ ker π → Λ`, a locally constant cocycle of `Δ` with values in `Λ[Gf]`.
* `coeff_nrmS`, `sum_single_ind`: norm elements through indicator coefficients.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra

section Sec

end Sec

section LC

end LC

section Ind

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Δ : Subgroup G) (K : Subgroup G)
  (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1)

variable [Fintype (Δ.map π)]

/-- The induction cocycle of a locally constant homomorphism `χ : Δ ∩ ker π → Λ`. -/
def indCoc (hπ : IsOpen (π.ker : Set G)) (χ : K → Λ) (hχc : IsLocallyConstant χ)
    (hχ : ∀ a b, χ (a * b) = χ a + χ b) : Z1 (regRep Λ π) Δ :=
  ⟨indFun π Δ K hK χ, (mem_Z1 _ _ _).2 ⟨indFun_lc π Δ K hK hπ χ hχc hχ, indFun_mul π Δ K hK χ hχ⟩⟩

theorem indCoc_apply (hπ : IsOpen (π.ker : Set G)) (χ : K → Λ) (hχc : IsLocallyConstant χ)
    (hχ : ∀ a b, χ (a * b) = χ a + χ b) (g : Δ) :
    (indCoc π Δ K hK hπ χ hχc hχ : Δ → MonoidAlgebra Λ Gf) g = indFun π Δ K hK χ g := rfl

end Ind

section Norm

end Norm

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SLoc =====
section

/-!
# S4-PD E4S, part 5a: local residue hypotheses from normalised generators

* `LocGen J I' N τ`: the body of `Residue.TauProp` with the inertia group as a parameter `I'`.
* `LocGen.eq_zero`, `LocGen.conj`: locally constant homomorphisms `J → M` (`N M = 0`) are determined by the
  value at `τ`, which is invariant under conjugation by `I'`.
* `hom_conj`, `sum_eq_zero_of_zmod` (transfer of a `ℤ/N`-valued vanishing statement to `N`-torsion groups).
* `zlift : ℤ/N →+ Λ` (`N = 0` in `Λ`), `resK` (restriction of a cocycle to `Δ ∩ ker π`).
* `ldet_of_locGen`, `linv_of_locGen`, `lex_of_locGen`: the hypotheses `Ldet`, `Linv`, `Lex` of `ResHyp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra TameInertia

section Gen

end Gen

section Loc

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf)

variable {N : ℕ} [NeZero N]

/-- (Lex) from `LocGen`: the induction cocycle of `θ` takes the value `N_{π Δ}` at `τ`. -/
theorem lex_of_locGen {Δ K I' : Subgroup G} [Fintype (Δ.map π)] (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1)
    (hΔ : Δ ≤ I') {τ : K} (h : LocGen K I' N τ) (hN : (N : Λ) = 0) (hπ : IsOpen (π.ker : Set G)) :
    ∃ ε : Z1 (regRep Λ π) Δ, (ε : Δ → MonoidAlgebra Λ Gf) ⟨τ, ((hK τ).1 τ.2).1⟩ = nrmS Λ (Δ.map π) := by
  obtain ⟨θ, hθc, hθ, hθ1, hθconj, -⟩ := h
  refine ⟨indCoc π Δ K hK hπ (fun k => zlift Λ N hN (θ k)) (hθc.comp fun z => zlift Λ N hN z)
    (fun a b => by simp only [hθ, map_add]), ?_⟩
  rw [indCoc_apply]
  unfold indFun nrmS
  refine Finset.sum_congr rfl fun p _ => ?_
  have hw : π ((⟨τ, ((hK τ).1 τ.2).1⟩ : Δ) : G) = 1 := ((hK τ).1 τ.2).2
  have hc := indK_coe_of_ker π Δ K hK p ⟨τ, ((hK τ).1 τ.2).1⟩ hw
  have hj : (secOf π Δ p)⁻¹ * (τ : G) * secOf π Δ p ∈ K :=
    (congrArg (· ∈ K) hc).mp (indK π Δ K hK p ⟨τ, ((hK τ).1 τ.2).1⟩).2
  have e : indK π Δ K hK p ⟨τ, ((hK τ).1 τ.2).1⟩ = ⟨_, hj⟩ := Subtype.ext hc
  have key : θ (indK π Δ K hK p ⟨τ, ((hK τ).1 τ.2).1⟩) = 1 :=
    (congrArg θ e).trans ((hθconj _ (hΔ (secOf_mem π Δ p)) τ τ.2 hj).trans hθ1)
  show single (p : Gf) (zlift Λ N hN (θ (indK π Δ K hK p ⟨τ, ((hK τ).1 τ.2).1⟩))) = single (p : Gf) 1
  rw [key, zlift_one]

end Loc

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_CoinvG =====
section

/-!
# S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`

* `AΓ π Γ := Λ[Gf]_Γ`, the coinvariants of `Γ` acting on `Λ[Gf]` by left multiplication through `π`.
* `rRepΓ π Γ`: `Gf` acting on `AΓ` by right multiplication by `h⁻¹` (it descends: left and right multiplication commute).
* `coinvG π Γ τ : (AΓ ⊗ M)_{Gf} ≃ M_Γ`, `⟦⟦a⟧ ⊗ m⟧ ↦ ⟦a · m⟧`, inverse `⟦m⟧ ↦ ⟦⟦1⟧ ⊗ m⟧`
  (`M_Γ = Coinvariants ((τ.comp π).comp Γ.subtype)`, which is `CurveCoh.H2c (τ.comp π) Γ` by definition).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section CoinvG

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

/-- Backward map `M_Γ → (A_Γ ⊗ M)_{Gf}`, `⟦m⟧ ↦ ⟦⟦1⟧ ⊗ m⟧`. -/
def gBwd : Coinvariants ((τ.comp π).comp Γ.subtype) →ₗ[Λ] Coinvariants ((rRepΓ π Γ).tprod τ) :=
  Coinvariants.lift _ _ (gBk_inv π Γ τ)

theorem gBwd_mk (m : M) :
    gBwd π Γ τ (Coinvariants.mk _ m) = Coinvariants.mk _ (Coinvariants.mk _ 1 ⊗ₜ m) := rfl

end CoinvG

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SRes =====
section

/-!
# S4-PD E4S, part 2: the residue map on the top term of the cone

`ResHyp` collects the base-level input (normalised inertia generators `σ s ∈ Γ ⊓ I s` with `π (σ s) = 1`,
`N_s · N_{D_s} = N_P`, the local statements `Ldet`, `Linv`, `Lex`, the residue theorem `GR` and the
existence statements `GE1`, `GE2`).
* `resL H e = Σ_s N_s · e_s(σ_s)`; `resL_d1`: it kills the image of `d¹`.
* `exists_cocycle_of_family`: a family `(N_{D_s} u_s)_s` with `Σ_s u_s` in the coinvariant kernel is realised by
  a global cocycle at the `σ_s`.
* `mem_range_of_resL_eq_zero`: `resL H e = 0` puts `e` in the image of `d¹`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} [Fintype S] [DecidableEq S]
  (I : S → Subgroup G) [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]

variable {π Γ I}

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

/-- A family `(N_{D_s} u_s)_s` with `Σ_s u_s` in the coinvariant kernel is the family of values at the `σ_s` of a
global cocycle (from `GE1`, `GE2`). -/
theorem exists_cocycle_of_family (u : S → MonoidAlgebra Λ Gf)
    (hu : ∑ s, u s ∈ Coinvariants.ker ((regRep Λ π).comp Γ.subtype)) :
    ∃ c : Z1 (regRep Λ π) Γ, ∀ s', (c : Γ → MonoidAlgebra Λ Gf) (H.sG s') = nrmS Λ ((Γ ⊓ I s').map π) * u s' := by
  choose c1 hc1 using H.GE1'
  obtain ⟨c2, hc2⟩ := H.exists_cocycle_of_ker hu
  refine ⟨∑ s, eMul π Γ (u s) (c1 s) + c2, fun s' => ?_⟩
  have e1 : ∀ s, (eMul π Γ (u s) (c1 s) : Γ → MonoidAlgebra Λ Gf) (H.sG s') =
      (if s' = s then nrmS Λ ((Γ ⊓ I s).map π) * u s else 0) -
        (if s' = H.s0 then nrmS Λ ((Γ ⊓ I H.s0).map π) * u s else 0) := fun s => by
    rw [eMul_apply, hc1 s s', sub_mul]
    simp only [ite_mul, zero_mul]
  rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_sum, Finset.sum_apply, hc2]
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : s' = H.s0
  · subst h
    simp only [if_true]
    rw [Finset.mul_sum]
    abel
  · simp [h]

/-- (Injectivity) `R e = 0` puts `e` in the image of `d¹`. -/
theorem mem_range_of_resL_eq_zero [Fintype Gf] (hπ : IsOpen (π.ker : Set G))
    (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (he : H.resL e = 0) :
    e ∈ LinearMap.range (d1 Λ π Γ I hπ) := by
  have hu : ∀ s, ∃ u, (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) = nrmS Λ ((Γ ⊓ I s).map π) * u := fun s =>
    exists_eq_nrmS_mul_of_inv ((Γ ⊓ I s).map π) _ (fun d hd => H.inv_sg s (e s) d hd)
  choose u hu using hu
  have hU : nrmS Λ (Γ.map π) * ∑ s, u s = 0 := by
    calc nrmS Λ (Γ.map π) * ∑ s, u s = H.resL e := by
          rw [resL_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hu s, ← mul_assoc, H.hNs s]
      _ = 0 := he
  obtain ⟨c, hc⟩ := H.exists_cocycle_of_family u (mem_ker_of_nrmS_mul π Γ _ hU)
  have hf : ∀ s, ∃ b : MonoidAlgebra Λ Gf, ∀ g : ↥(Γ ⊓ I s), (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) g -
      (c : Γ → MonoidAlgebra Λ Gf) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ = regRep Λ π (g : G) b - b := by
    intro s
    let f : Z1 (regRep Λ π) (Γ ⊓ I s) := e s - res (regRep Λ π) Γ inf_le_left c
    have h0 : (f : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) = 0 := by
      show (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) - (c : Γ → MonoidAlgebra Λ Gf) (H.sG s) = 0
      rw [hu s, hc s, sub_self]
    exact exists_cob_of_ker π f.2 (H.Ldet' s f h0)
  choose b hb using hf
  refine ⟨(c, -b), funext fun s => Subtype.ext (funext fun g => ?_)⟩
  show (c : Γ → MonoidAlgebra Λ Gf) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ - (regRep Λ π (g : G) (-b s) - -b s) =
    (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) g
  have h1 := hb s g
  rw [sub_eq_iff_eq_add] at h1
  rw [map_neg, h1]
  abel

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SFrob =====
section

/-!
# S4-PD E4frob (generic): the Frobenius on the top term of the cone

For `ψ` with boundary data `(t, h)` (`BdryCompat`), bijective `t`, conjugate decomposition images `hD` and the twist
`hTW : e(φ_s⁻¹ σ_s φ_s) = c • e(σ_{t s})` (`φ_s = ψ h_s`), the residue carries the cone Frobenius `frob2` to
`c • (π ψ) ·` (`resL_frob2`), so `cokResEquiv` carries it to `c • lftΓ ψ` (`cokResEquiv_frob`).
* `single_mul_nrmS`: `x · N_{D'} = N_D · x` for `D = x D' x⁻¹`; `map_conj_mem`: `π ψ` normalises `π(Γ)`.
* `lftΓ ψ : A_Γ → A_Γ`, `[a] ↦ [π(ψ) a]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Nrm

end Nrm

section Lft

end Lft

section Frob

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

namespace ResHyp

variable (H : ResHyp Λ π Γ I) (c : Λ)

omit [Fintype Gf] in
/-- **Frobenius and the residue**: `R(F e) = c • π(ψ) · R(e)`. -/
theorem resL_frob2 (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
    (ht : Function.Bijective t)
    (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
      (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (H.sg s)) =
        c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (H.sg (t s)))
    (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :
    H.resL (frob2 (regRep Λ π) Γ I ψ t h hI e) = c • (single (π ψ) (1 : Λ) * H.resL e) := by
  rw [resL_apply, resL_apply, Finset.mul_sum, Finset.smul_sum,
    ← Equiv.sum_comp (Equiv.ofBijective t ht)
      (fun s => c • (single (π ψ) (1 : Λ) * (H.Ns s * (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s))))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [frob2_apply, regRep_apply, hTW s (e (t s)), mul_smul_comm, mul_smul_comm,
    H.Ns_mul_frob ψ t h hD s _ (fun d hd => H.inv_sg (t s) (e (t s)) d hd), Equiv.ofBijective_apply]

end ResHyp

end Frob

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Unr =====
section

/-!
# Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)

If `G ∈ A[X]` is monic and every root `y ∈ K̄` of `G` satisfies `y · G'(y) = u` for one unit `u` of `A`, then
the field generated over `K` by the roots of `G` is unramified over `A` (`udField_mem_unramSet`), so every root
lies in `K_U` (`mem_maxUnram_of_ud`). Proof: two distinct roots `a ≠ b` of `G` in the integral closure `S`
give `G = (X - a)(X - b) G₂` over `S`, so `a · G'(a) = (a - b) · a · G₂(a)` and `a - b` is a unit of `S`;
an inertia element moving `a` would put `a - σ a` in a prime.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Unr

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K}

theorem udField_le_maxUnram {G : A[X]} (hG : G.Monic) (u : Aˣ)
    (hu : ∀ y : AlgebraicClosure K, aeval y G = 0 →
      y * aeval y (derivative G) = algebraMap A (AlgebraicClosure K) (u : A)) :
    udField A K G ≤ maxUnram A K := by
  rw [maxUnram_eq_sSup]
  exact le_sSup (udField_mem_unramSet hG u hu)

/-- Every root of a unit-derivative polynomial lies in `K_U`. -/
theorem mem_maxUnram_of_ud {G : A[X]} (hG : G.Monic) (u : Aˣ)
    (hu : ∀ y : AlgebraicClosure K, aeval y G = 0 →
      y * aeval y (derivative G) = algebraMap A (AlgebraicClosure K) (u : A))
    {y : AlgebraicClosure K} (hy : aeval y G = 0) : y ∈ maxUnram A K := by
  refine udField_le_maxUnram hG u hu (IntermediateField.subset_adjoin K _ ?_)
  rw [mem_rootSet]
  refine ⟨(hG.map (algebraMap A K)).ne_zero, ?_⟩
  rw [aeval_map_algebraMap]
  exact hy

end Unr

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LevProd =====
section

/-!
# S4-PD (4), E4B part 1: the product formula at a finite level

For a function field `F / Fq` (S3 setting) and a finite separable level `M / F` inside `F̄`, the places of `M` are
the primes of `B_M = integralClosure (Rfin Fq F) M` (finite) and `B∞_M = integralClosure (Rinf Fq F) M` (over `∞`).
* `valuation_equiv'`, `card_equiv'`: valuations and residue cardinalities are transported along a ring isomorphism of
  Dedekind domains with the same fraction field.
* `finEquivM`, `infEquivM`: `Rfin Fq M ≃+* B_M` and `Rinf Fq M ≃+* B∞_M` (same carrier in `M`).
* `dvd_sum_bdry` (residue sum at a level): if `N ∣ v_y(f)` at every finite place, every finite residue field has
  cardinality `(q^m)^k` and every boundary residue field has cardinality `q^m`, then `N ∣ Σ_w v_w(f)` over the
  boundary places. From the S3 product formula `degS_fin_add_degS_inf` for `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Transport

end Transport

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (M : IntermediateField F (AlgebraicClosure F))

/-- `Rinf Fq M ≃+* integralClosure (Rinf Fq F) M` (same carrier). -/
def infEquivM : Places.Rinf Fq M ≃+* integralClosure (Places.Rinf Fq F) M where
  toFun x := ⟨x.1, (mem_inf_iff Fq M x.1).1 x.2⟩
  invFun y := ⟨y.1, (mem_inf_iff Fq M y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SDat =====
section

/-!
# S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data

`ResDat` collects data in the shape the arithmetic side produces: normalised generators `σ s` with `LocGen`,
cover points `t : T` over `sh t : S` with conjugators `x t ∈ Γ` and `y t = x t σ (sh t) (x t)⁻¹ ∈ Γ_H = Γ ∩ ker π`,
the coset condition `hrep`, the residue theorem `hR` and the existence statement `hE` (both `ℤ/N`-valued).
`ResDat.toResHyp` builds the `ResHyp` of part 2 over any `Λ` with `N = 0` in `Λ`
(`GR` via `conj_x`, `GE1`/`GE2` via the global induction cocycle `exists_glob` and `conj_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra TameInertia

section Dat

variable {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (π : G →* Gf) (Γ : Subgroup G) {S : Type} [Fintype S] [DecidableEq S] (I : S → Subgroup G)
  (N : ℕ) (T : Type) [Fintype T]

variable {π Γ I N T}

namespace ResDat

variable (D : ResDat π Γ I N T) {Λ : Type} [CommRing Λ] [Fintype (Γ.map π)]
  [∀ s, Fintype ((Γ ⊓ I s).map π)]

variable [DecidableEq T]

/-- The global induction cocycle of a `χ` with prescribed values `c` on the `y t`. -/
theorem exists_glob [NeZero N] (hN : (N : Λ) = 0) (hπ : IsOpen (π.ker : Set G)) (c : T → ZMod N)
    (hc : ∑ t, c t = 0) : ∃ e : Z1 (regRep Λ π) Γ, ∀ s', (e : Γ → MonoidAlgebra Λ Gf) (D.sG s') =
      ∑ p : Γ.map π, single (p : Gf) (zlift Λ N hN (c (D.tOf s' p⁻¹))) := by
  obtain ⟨χ, hχc, hχ, hχy⟩ := D.hE c hc
  have hMz : ∀ m : ZMod N, N • m = 0 := fun m => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨indCoc π Γ D.ΓH D.hΓH hπ (fun k => zlift Λ N hN (χ k)) (hχc.comp fun z => zlift Λ N hN z)
    (fun a b => by simp only [hχ, map_add]), fun s' => ?_⟩
  rw [indCoc_apply]
  unfold indFun
  refine Finset.sum_congr rfl fun p _ => ?_
  have hw : π ((D.sG s' : Γ) : G) = 1 := D.hσπ s'
  have hc' := indK_coe_of_ker π Γ D.ΓH D.hΓH p (D.sG s') hw
  have hgs : (secOf π Γ p)⁻¹ * D.σ s' * secOf π Γ p ∈ D.ΓH :=
    (congrArg (· ∈ D.ΓH) hc').mp (indK π Γ D.ΓH D.hΓH p (D.sG s')).2
  have hgt : (π (D.x (D.tOf s' p⁻¹)))⁻¹ * (π (secOf π Γ p))⁻¹ ∈ (Γ ⊓ I s').map π := by
    rw [secOf_map π Γ p.2]
    exact (D.tOf_spec s' p⁻¹).2
  have e : indK π Γ D.ΓH D.hΓH p (D.sG s') = ⟨_, hgs⟩ := Subtype.ext hc'
  have key : χ (indK π Γ D.ΓH D.hΓH p (D.sG s')) = c (D.tOf s' p⁻¹) :=
    ((congrArg χ e).trans
      (D.conj_eq hMz χ hχc hχ _ (secOf_mem π Γ p) s' _ (D.tOf_spec s' p⁻¹).1 hgt hgs)).trans (hχy _)
  show single (p : Gf) (zlift Λ N hN (χ (indK π Γ D.ΓH D.hΓH p (D.sG s')))) = _
  rw [key]

/-- (GE1) from `hE`. -/
theorem GE1 [NeZero N] (hN : (N : Λ) = 0) (hπ : IsOpen (π.ker : Set G)) (s : S) :
    ∃ c : Z1 (regRep Λ π) Γ, ∀ s', (c : Γ → MonoidAlgebra Λ Gf) (D.sG s') =
      (if s' = s then nrmS Λ ((Γ ⊓ I s).map π) else 0) -
        (if s' = D.s0 then nrmS Λ ((Γ ⊓ I D.s0).map π) else 0) := by
  obtain ⟨e, he⟩ := D.exists_glob hN hπ
    (fun t => (if t = D.tOf s 1 then 1 else 0) - (if t = D.tOf D.s0 1 then 1 else 0))
    (by simp [Finset.sum_sub_distrib])
  refine ⟨e, fun s' => (he s').trans ?_⟩
  have h1 : single (((1 : Γ.map π) : Gf))⁻¹ (1 : Λ) = 1 := by
    show single (1 : Gf)⁻¹ (1 : Λ) = 1
    rw [inv_one, one_def]
  simp only [map_sub, zlift_ite, single_sub, Finset.sum_sub_distrib, D.sum_glob, h1, mul_one]

/-- (GE2) from `hE`. -/
theorem GE2 [NeZero N] (hN : (N : Λ) = 0) (hπ : IsOpen (π.ker : Set G)) (γ : Γ) :
    ∃ c : Z1 (regRep Λ π) Γ, ∀ s', (c : Γ → MonoidAlgebra Λ Gf) (D.sG s') =
      if s' = D.s0 then nrmS Λ ((Γ ⊓ I D.s0).map π) * (single (π γ) 1 - 1) else 0 := by
  obtain ⟨e, he⟩ := D.exists_glob hN hπ
    (fun t => (if t = D.tOf D.s0 (gP π Γ γ)⁻¹ then 1 else 0) - (if t = D.tOf D.s0 1 then 1 else 0))
    (by simp [Finset.sum_sub_distrib])
  refine ⟨e, fun s' => (he s').trans ?_⟩
  have h1 : single (((1 : Γ.map π) : Gf))⁻¹ (1 : Λ) = 1 := by
    show single (1 : Gf)⁻¹ (1 : Λ) = 1
    rw [inv_one, one_def]
  have h2 : single ((((gP π Γ γ)⁻¹ : Γ.map π) : Gf))⁻¹ (1 : Λ) = single (π (γ : G)) 1 := by
    show single ((π (γ : G))⁻¹)⁻¹ (1 : Λ) = _
    rw [inv_inv]
  simp only [map_sub, zlift_ite, single_sub, Finset.sum_sub_distrib, D.sum_glob, h1, h2, mul_one]
  split_ifs
  · rw [mul_sub, mul_one]
  · rw [sub_zero]

/-- The `ResHyp` of the data. -/
def toResHyp [NeZero N] (hN : (N : Λ) = 0) (hπ : IsOpen (π.ker : Set G)) : ResHyp Λ π Γ I where
  σ := D.σ
  hσ := D.hσ
  hσπ := D.hσπ
  Ns := D.Ns Λ
  hNs := D.hNs
  s0 := D.s0
  Ldet s e h0 j hj := ldet_of_locGen π (D.hJ s) (D.hloc s) hN e h0 j hj
  Linv s e g := linv_of_locGen π (D.hJ s) inf_le_right (D.hloc s) hN e g
  Lex s := lex_of_locGen π (D.hJ s) inf_le_right (D.hloc s) hN hπ
  GR := D.GR hN
  GE1 := D.GE1 hN hπ
  GE2 := D.GE2 hN hπ

theorem toResHyp_σ [NeZero N] (hN : (N : Λ) = 0) (hπ : IsOpen (π.ker : Set G)) :
    (D.toResHyp hN hπ).σ = D.σ := rfl

end ResDat

end Dat

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_CupDuality_GysD =====
section

/-!
# S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`

Route G (session 44). `Γ_L` (`fixLev`) fixes the constants of level `L`; these sets are closed, directed, and
`⋂ Γ_L = π₁^geo`, so by compactness some `Γ_L` lies in the open set `π₁^geo · N` (`exists_fixLev_sub`). Any `ψ`
acts on `𝔽_{q^L} ⊆ K_U` as a power `x ↦ x^{q^j}` (`exists_pow_lev`, CP4a's `exists_frob_pow_of_finite`), as does `φ^j`
for a Frobenius lift `φ`; hence `(φ^j)⁻¹ ψ ∈ Γ_L` and `ψ = φ^j γ n` (`exists_frobPow_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open Places PicDescent CurveCoh Kummer GalCover CP4a
open scoped Pointwise Polynomial

noncomputable section

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **O4G-4.** `ψ = φ^j γ n` with `γ ∈ π₁^geo`, `n ∈ N`, for a Frobenius lift `φ` and an open `N`. -/
theorem exists_frobPow_mul {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ)
    (N : Subgroup (Pi1 (Rfin Fq F) F)) (hN : IsOpen (N : Set (Pi1 (Rfin Fq F) F))) (ψ : Pi1 (Rfin Fq F) F) :
    ∃ j : ℕ, ∃ γ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), ∃ n ∈ N, ψ = φ ^ j * γ * n := by
  obtain ⟨L, hL, hsub⟩ := exists_fixLev_sub (A := Rfin Fq F) (K := F) (Fintype.card Fq)
    (U := (pi1geo (Rfin Fq F) F (Fintype.card Fq) : Set (Pi1 (Rfin Fq F) F)) * (N : Set (Pi1 (Rfin Fq F) F)))
    hN.mul_left (fun σ hσ => Set.mem_mul.2 ⟨σ, hσ, 1, N.one_mem, mul_one σ⟩)
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨j, hj⟩ := exists_pow_lev ψ L
  have hmem : (φ ^ j)⁻¹ * ψ ∈ fixLev (A := Rfin Fq F) (K := F) (Fintype.card Fq) L := by
    simp only [fixLev, Set.mem_ofPred_eq]
    intro x hx
    show (φ ^ j).symm (ψ x) = x
    rw [hj x hx, ← frob_pow_apply hφ hL j x hx]
    exact (φ ^ j).symm_apply_apply x
  obtain ⟨γ, hγ, n, hn, hγn⟩ := Set.mem_mul.1 (hsub hmem)
  exact ⟨j, γ, hγ, n, hn, by rw [mul_assoc, hγn, mul_inv_cancel_left]⟩

end S3

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] [IsDomain A] in
theorem hSU : (SU j s).ShortExact :=
  ParNec.shortExact_endMod ((pbSES_shortExact s).map_of_exact (res j Λ)) (aIso j G) (resUnitIsoOf (Λ := Λ) j)

/-- A lift `ε_b` of `1` in `(E_s)_b̄`. -/
def eps (b : P1 k) : stalk Λ (pbSES s).X₂ b := Classical.choose (exists_eps j s b)

end P1

end RamanujanPetersson.EtCompact.RelDat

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
variable {W : ιK →₀ ℤ} {η : Module.Dual Fq dK.adeles}

theorem eta_Tad_eq (hη : η ∈ dK.Omega W) {s s' : ιL → L} (hs : s ∈ c.S) (hs' : s' ∈ c.S)
    (h : s - s' ∈ dL.AD (c.con W + c.d)) : η (c.Tad hs) = η (c.Tad hs') := by
  have hss : s - s' ∈ c.S := c.S.sub_mem hs hs'
  have h1 : c.Tad hs - c.Tad hs' = c.Tad hss := Subtype.ext (by simp [map_sub])
  have h2 : η (c.Tad hss) = 0 :=
    dK.mem_Omega.1 hη _ (Submodule.mem_sup_left (c.Tfun_mem_AD hss h))
  rw [← sub_eq_zero, ← map_sub, h1, h2]

theorem omegaFun_eq (hη : η ∈ dK.Omega W) {α : dL.adeles} {s : ιL → L} (hs : s ∈ c.S)
    (h : (α : ιL → L) - s ∈ dL.AD (c.con W + c.d)) : c.omegaFun η (c.con W + c.d) α = η (c.Tad hs) := by
  apply c.eta_Tad_eq hη
  have := (dL.AD (c.con W + c.d)).sub_mem h (c.sub_sel_mem (c.con W + c.d) α)
  rwa [sub_sub_sub_cancel_left] at this

/-- The Weil differential `η ∘ T` of `L` (well defined on `adeles_L` by F1 and F2). -/
def omega (hη : η ∈ dK.Omega W) : Module.Dual Fq dL.adeles where
  toFun := c.omegaFun η (c.con W + c.d)
  map_add' α β := by
    have hα := c.sel_mem (c.con W + c.d) α
    have hβ := c.sel_mem (c.con W + c.d) β
    have hs := c.S.add_mem hα hβ
    have h : ((α + β : dL.adeles) : ιL → L) - (c.sel (c.con W + c.d) α + c.sel (c.con W + c.d) β) ∈ dL.AD (c.con W + c.d) := by
      have := (dL.AD (c.con W + c.d)).add_mem (c.sub_sel_mem (c.con W + c.d) α) (c.sub_sel_mem (c.con W + c.d) β)
      rwa [← add_sub_add_comm] at this
    rw [c.omegaFun_eq hη hs h]
    have h2 : c.Tad hs = c.Tad hα + c.Tad hβ := Subtype.ext (by simp [map_add])
    rw [h2, map_add]
    rfl
  map_smul' r α := by
    have hα := c.sel_mem (c.con W + c.d) α
    have hs := c.S.smul_mem r hα
    have h : ((r • α : dL.adeles) : ιL → L) - r • c.sel (c.con W + c.d) α ∈ dL.AD (c.con W + c.d) := by
      have := (dL.AD (c.con W + c.d)).smul_mem r (c.sub_sel_mem (c.con W + c.d) α)
      rwa [smul_sub] at this
    rw [c.omegaFun_eq hη hs h]
    have h2 : c.Tad hs = r • c.Tad hα := Subtype.ext (by simp [map_smul])
    rw [h2, map_smul]
    rfl

theorem omega_apply (hη : η ∈ dK.Omega W) {α : dL.adeles} {s : ιL → L} (hs : s ∈ c.S)
    (h : (α : ιL → L) - s ∈ dL.AD (c.con W + c.d)) : c.omega hη α = η (c.Tad hs) :=
  c.omegaFun_eq hη hs h

theorem omega_mem_Omega (hη : η ∈ dK.Omega W) : c.omega hη ∈ dL.Omega (c.con W + c.d) := by
  rw [dL.mem_Omega]
  intro α hα
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hα
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hb
  have hfS : dL.const f ∈ c.S := ⟨dL.Fs_le_adeles ⟨f, rfl⟩, fun _ => rfl⟩
  rw [c.omega_apply hη hfS (by rw [← hab, add_sub_cancel_right]; exact ha)]
  exact dK.mem_Omega.1 hη _ (Submodule.mem_sup_right ⟨c.tr f, funext fun _ => rfl⟩)

/-- If `ω = η ∘ T` vanishes on `A_L(con W + d + Q0)`, then `η` vanishes on `A_K(W + pr Q0)`. -/
theorem eta_mem_of_omega_mem (hη : η ∈ dK.Omega W) (Q0 : ιL)
    (hω : c.omega hη ∈ dL.Omega (c.con W + c.d + Finsupp.single Q0 1)) :
    η ∈ dK.Omega (W + Finsupp.single (c.pr Q0) 1) := by
  classical
  set P := c.pr Q0 with hP_def
  obtain ⟨y, hy, hTy⟩ := c.trace_sharp Q0 (W P)
  have key : ∀ c' : K, dK.v P c' ≤ 1 → ∀ hm : (Pi.single P (c' * c.tr y) : ιK → K) ∈ dK.adeles,
      η ⟨_, hm⟩ = 0 := by
    intro c' hc' hm
    set α : ιL → L := fun Q => if c.pr Q = P then algebraMap K L c' * y else 0 with hα_def
    have hαAD : α ∈ dL.AD (c.con W + c.d + Finsupp.single Q0 1) := by
      rw [dL.mem_AD]
      intro Q
      by_cases hQ : c.pr Q = P
      · simp only [hα_def, hQ, if_true, map_mul, c.v_algebraMap, Finsupp.add_apply, con_apply]
        calc dK.v P c' ^ c.e Q * dL.v Q y ≤ 1 * dL.v Q y := by gcongr; exact pow_le_one' hc' _
          _ ≤ _ := by rw [one_mul]; exact hy Q hQ
      · simp only [hα_def, hQ, if_false, map_zero]; exact zero_le
    have hαS : α ∈ c.S := ⟨dL.AD_le_adeles _ hαAD, fun Q => by simp only [hα_def, c.pr_sec]⟩
    have h0 : c.omega hη ⟨α, hαS.1⟩ = 0 := dL.mem_Omega.1 hω _ (Submodule.mem_sup_left hαAD)
    rw [c.omega_apply hη hαS (by simp)] at h0
    rw [← h0]
    congr 1
    apply Subtype.ext
    funext P'
    simp only [coe_Tad, Tfun_apply, hα_def, c.pr_sec]
    by_cases hP' : P' = P
    · subst hP'
      simp only [Pi.single_eq_same, if_true]
      rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    · simp only [hP', if_false, Pi.single_apply, map_zero]
  rw [dK.mem_Omega]
  intro β hβ
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hβ
  have hz : dK.v P (a P) ≤ exp (W P + 1) := by
    have := dK.mem_AD.1 ha P
    simpa [Finsupp.add_apply] using this
  obtain ⟨c', hc', hcz⟩ := c.resid P (W P) (a P) (c.tr y) hz hTy
  have hm1 : (Pi.single P (c' * c.tr y) : ιK → K) ∈ dK.adeles := by
    rw [dK.mem_adeles]
    apply (Set.finite_singleton P).subset
    intro i hi
    by_contra h
    rw [Set.mem_singleton_iff] at h
    simp [Pi.single_apply, h] at hi
  have hβ' : β = ⟨_, hm1⟩ + (β - ⟨_, hm1⟩) := (add_sub_cancel _ _).symm
  rw [hβ', map_add, key c' hc' hm1, zero_add]
  apply dK.mem_Omega.1 hη
  show (β : ιK → K) - Pi.single P (c' * c.tr y) ∈ _
  rw [← hab]
  have hsplit : a + b - Pi.single P (c' * c.tr y) = (a - Pi.single P (c' * c.tr y)) + b := by abel
  rw [hsplit]
  apply Submodule.add_mem_sup _ hb
  rw [dK.mem_AD]
  intro P'
  by_cases hP' : P' = P
  · subst hP'
    simpa using hcz
  · have := dK.mem_AD.1 ha P'
    simpa [Pi.single_apply, hP', Finsupp.single_apply, Ne.symm hP'] using this

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

section RFix

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

theorem incl_mem_rfixE (x : Rfin Fq E) :
    (⟨IntermediateField.inclusion hEL (x : E), isIntegral_incl_ptE Fq hEL x⟩ :
      integralClosure (Rfin Fq K) L) ∈ rfixE Fq hEL := by
  rw [mem_rfixE_iff]
  intro h
  apply Subtype.ext
  have hh := h.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh
  exact hh _ ((IntermediateField.mem_restrict hEL _).2 (x : E).2)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem isGaloisGroup_rfixE [FiniteDimensional K L] [IsGalois K L] :
    IsGaloisGroup (galLE hEL) (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) := by
  have hG := isGaloisGroup_ptE Fq (L := L)
  exact { faithful := by
            have := hG.faithful
            infer_instance
          commutes := inferInstance
          isInvariant := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩ }

end RFix

section Hyp

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ShapFrob =====
section

/-!
# S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius

Setting of `Def_RP_CurveCoh_ShapiroCone`: `H = π₁(U) ≤ G = π₁(V)`, `Γ = π₁^geo(V)` normal, boundary data
`I`, `J`, `π`, `xT`. A Frobenius lift `ψ ∈ H` acts on the cone complex of `V` (with boundary data `τ`, `h`) and on the
cone complex of `U` (with `τ'`, `h'`).

* `FrobMatch`: the two sets of boundary data match: `π (τ' t) = τ (π t)` and
  `(h'_t x_{τ' t})⁻¹ (ψ⁻¹ x_t ψ h_{π t}) ∈ I (τ (π t))`;
* `resEvc_twistc` (cocycle level, exact equality) and `shapiroH1c_frob`:
  `shapiroH1c ∘ frobH1c(f_* M; ψ, τ, h) = frobH1c(M; ψ, τ', h') ∘ shapiroH1c`;
* `trace_pow_eq_of_comm`, `trace_frob_shapiro`: equal traces of all powers through `shapiroH1cEquiv`;
* `conjΓ_tr`, `h1cTr_frob`: the ambient transport `h1cTr` (along `e : Δ₁ ≃ₜ* Δ₂` restricting `E : G₁ ≃* G₂`)
  commutes with the Frobenius on `H¹_c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

/-! ## Traces through a linear equivalence -/

/-! ## Shapiro and Frobenius -/

section Shap

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) [Γ.Normal] (σ : Representation k H M)
  {S T : Type} (I : S → Subgroup G) (J : T → Subgroup H) (π : T → S) (xT : T → Γ)

/-- **Shapiro for `H¹_c` commutes with Frobenius**: for matching Frobenius data,
`shapiroH1c ∘ frobH1c(f_* M; ψ, τ, h) = frobH1c(M; ψ, τ', h') ∘ shapiroH1c`. -/
theorem shapiroH1c_frob (hJ : InertiaLift Γ H I J π xT) (ψ : H) (τ : S → S) (h : S → Γ)
    (hI : BdryCompat Γ I (ψ : G) τ h) (τ' : T → T) (h' : T → geoU Γ H)
    (hI' : BdryCompat (geoU Γ H) J ψ τ' h') (hM : FrobMatch Γ H I π xT ψ τ h τ' h')
    (x : H1c (pushRep H σ) Γ I) :
    shapiroH1c Γ H σ I J π xT hJ (frobH1c (pushRep H σ) Γ I (ψ : G) τ h hI x) =
      frobH1c σ (geoU Γ H) J ψ τ' h' hI' (shapiroH1c Γ H σ I J π xT hJ x) := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (H1c.mk σ (geoU Γ H) J)
    (Subtype.ext (resEvc_twistc Γ H σ I π xT hp ψ τ h τ' h' hM))

end Shap

/-! ## Ambient transport commutes with Frobenius -/

section Amb

open CupDuality

end Amb

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtSum =====
section

/-!
# S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count

* `ptCount S f γ`: the number of `u ∈ S` with `f u` conjugate to `γ`;
* group counting: `card_conj_fiber`, `card_conj_fiber_zero`, `sum_card_conj_eq`, `card_coset_conj`,
  `sum_fixed_blk_card`;
* `pi_mem_geo_of_fix`: an element of `π₁` fixing a primitive `(q^N0 - 1)`-th root of unity (`|Gf| ∣ N0`) maps into
  `π(π₁^geo)`;
* `euler_eq_count`: `Σ_i (-1)^i Tr(ρPC γ⁻¹ ∘ frobPC^m | PC^i) = |Z(γ)| · #{u ∈ S | π(F_u) ~ γ}` (the `hcount`
  hypothesis of `lefschetz_pow_eq_count`), `S` the `F_{q^m}`-points of `U` and `F_u` normalized Frobenius elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation

section Count

end Count

section Main

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- An element of `π₁` fixing a primitive `(q^N0 - 1)`-th root of unity with `|Gf| ∣ N0` maps into `π(π₁^geo)`. -/
theorem pi_mem_geo_of_fix {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K))) {N0 : ℕ} (hN0 : 0 < N0) (hdvd : Fintype.card Gf ∣ N0)
    {ζ : maxUnram (Rfin Fq K) K} (hζ : IsPrimitiveRoot ζ (Fintype.card Fq ^ N0 - 1)) (y : Pi1 (Rfin Fq K) K)
    (hy : y ζ = ζ) : π y ∈ (pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hQ1 : 1 ≤ Fintype.card Fq ^ N0 := Nat.one_le_pow _ _ (by omega)
  have hcst : IsConst (Fintype.card Fq) ζ := ⟨N0, hN0, prim_pow_fix hQ1 hζ⟩
  have hint : IsIntegral K ζ := by
    rw [IntermediateField.isIntegral_iff]
    exact Algebra.IsIntegral.isIntegral _
  haveI : FiniteDimensional K (IntermediateField.adjoin K ({ζ} : Set (maxUnram (Rfin Fq K) K))) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hopen := IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin K ({ζ} : Set (maxUnram (Rfin Fq K) K)))
  obtain ⟨j, z0, hz0, nn, hnn, hdec⟩ := CupDuality.exists_frobPow_mul hφ
    (π.ker ⊓ (IntermediateField.adjoin K ({ζ} : Set (maxUnram (Rfin Fq K) K))).fixingSubgroup)
    (hπ.inter hopen) y
  obtain ⟨hnk, hnf⟩ := Subgroup.mem_inf.1 hnn
  have hnζ : nn ζ = ζ := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hnf
    exact hnf ζ (IntermediateField.mem_adjoin_simple_self K ζ)
  have hj : ζ ^ (Fintype.card Fq ^ j) = ζ := by
    have h := hy
    rw [hdec, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hnζ, (mem_pi1geo _ _ _ z0).1 hz0 _ hcst,
      frob_pow_apply hφ hcst j] at h
    exact h
  obtain ⟨t, rfl⟩ := dvd_of_pow_fix hq2 hN0 hζ hj
  refine Subgroup.mem_map.2 ⟨z0, hz0, ?_⟩
  rw [hdec, map_mul, map_mul, MonoidHom.mem_ker.1 hnk, mul_one, map_pow]
  obtain ⟨s, rfl⟩ := hdvd
  rw [pow_mul, pow_mul, pow_card_eq_one, one_pow, one_pow, one_mul]

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_SwB =====
section

/-!
# S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`

S4-GOS-C states K4 with `swanQ` (S4-Swan's ramification function of the inertia local data on the `Rinf` chart,
base ring `Rinf Fq Fq(X)`), S4-Swan's `swanInf_Lpsi` is about `GalCover.swanInf` (inertia local data on
`infChart`, base ring `O_∞`). Both charts are `integralClosure O_∞ Mf`, the valuations and the chosen uniformizers
agree, and the two inertia groups agree; **`swanQ_eq_swanInf`** is the bridge for `coverOf Rfin Fq(X) Mf hM`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.EtPi1Geo

open Places GalCover GOS

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

set_option synthInstance.maxHeartbeats 400000 in
instance covM_isFractionRing : IsFractionRing (covM Fq hM).B Mf :=
  integralClosure.isFractionRing_of_finite_extension (A := Rfin Fq (RatFunc Fq)) (RatFunc Fq) Mf

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_Swan_GlobASF1 =====
section

/-!
# S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)

For Artin-Schreier generator data `h : C.IsASGen Fq L y f N` every `σ` of the cover group moves `y` by a
constant: `σ y = y + h.val σ` with `h.val σ ∈ Fq`. The map `h.val` is an injective additive character
(`h.char : C.G →* Multiplicative Fq`), bijective because `|G| = q`. For an additive character `ψ : Fq → k`
the rank-one character `h.lpsi ψ : σ ↦ ψ(σ y - y)` is the cover-level `L_ψ(f)`; for `ψ` nontrivial it has
`Sw_∞ = N` (`swanInf_lpsi`), and Katz's K4 holds for `ρ ⊗ L_ψ(f)` when `Sw_∞(ρ) < N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASChar

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}
variable {Fq : Type} [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable {L : Type} [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]
variable {y : L} {f : RatFunc Fq} {N : ℕ}

theorem IsASGen.val_one (h : C.IsASGen Fq L y f N) : h.val 1 = 0 := by
  have h1 := h.val_mul 1 1
  rw [one_mul] at h1
  linear_combination -h1

end ASChar

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_GOS_B_GPt =====
section

/-!
# S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)

`K = RatFunc 𝔽_q`, `M ⊆ K_U` finite Galois and unramified over `R_fin(K)`, `G = Gal(M/K)`, `H ≤ G`,
`E' = M^H` (`fixF`). For a point `u : R_fin(K) → K̄` with finite image and a lift `w` of `u` to the pro-chart on
which `F ∈ π_1` acts as `Fr`:
**`card_conj_mem_eq`**: `#{x ∈ G | x⁻¹ F|_M x ∈ H} = #{v : R_fin(E') → K̄ over u | Fr ∘ v = v} · |H|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz CupDuality

section GPt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

set_option synthInstance.maxHeartbeats 400000 in
theorem faithfulSMul_rfin_fixF (H : Subgroup (M ≃ₐ[RatFunc Fq] M)) :
    FaithfulSMul (Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H)) (Rfin Fq M) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro a b hab
  have h1 := congrArg Subtype.val hab
  rw [algebraMap_rfin, algebraMap_rfin] at h1
  exact Subtype.ext ((algebraMap (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) M).injective h1)

end GPt

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_GCnt =====
section

/-!
# S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)

`K = RatFunc 𝔽_q`, `M ⊆ K_U` finite Galois and unramified over `R_fin(K)`, `π : π_1 → Gf` with kernel `π_1(M)` and
`π` surjective, `ι = iotaG : Gal(M/K) ≅ Gf`. For `H ≤ Gal(M/K)`, `E' = M^H`, `m > 0`:
**`sum_ptSeq_map`**: `Σ_{h ∈ ι H} ptSeq h m = |ι H| · weilSeq E' m` (`= |H| · #Hom_{𝔽_q}(R_fin(E'), 𝔽_{q^m})`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz CupDuality CP4a

section GCnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)

theorem ιK_comp_algebraMap (r : ℕ) :
    (ιK Fq (RatFunc Fq) hq r).comp (algebraMap Fq (kStar (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hq r)) =
      algebraMap Fq (AlgebraicClosure (RatFunc Fq)) := by
  refine RingHom.ext fun c => ?_
  show (((algebraMap Fq (kStar (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hq r) c :
    kStar (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hq r) : maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
      AlgebraicClosure (RatFunc Fq)) = _
  rw [kStar_algebraMap_val, IsScalarTower.algebraMap_apply Fq (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))]
  rfl

end GCnt

end

end RamanujanPetersson.GOS


end


