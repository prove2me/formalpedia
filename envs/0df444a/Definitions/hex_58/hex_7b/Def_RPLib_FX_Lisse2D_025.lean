-- Prove2me | Definitions.hex_58.hex_7b.Def_RPLib_FX_Lisse2D_025
-- name    : RPLib_FX_Lisse2D_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:00:16.824112+00:00
-- url     : https://prove2.me/theorems/587b4b9a-a22a-5d0f-98a9-a88879689cfe
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 025
-- statement:
--   File 025 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacComplete_PlaceVal`: The Jacobian (unit S4-JacComplete), part `PlaceVal` (dictionary D1, generic valuation theory)
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_IsogDegA_Fib2`: S4-IsogDegA, file Fib2: generic fibre count, part 2 (lower bound via going-up, exact count)
--   * `S4.Def_RP_IsogDegA_Fib3`: S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
--   * `S4.Def_RP_IsogDegA_Fib4`: S4-IsogDegA, file Fib4: the generic fibre has `finSepDegree` points (O1 headline)
--   * `S4.Def_RP_JacLaw_Bridge`: S4-JacLaw, file O10a: open immersions from maps that are inverse at points
--   * `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacLaw_Shrink`: S4-JacLaw, file O10d-2: from a birational law on a domain `S` to an `AffChunk` on `S[1/u0]`
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacLaw_GeoRed`: S4-JacLaw, file O10c: `Spec R` is geometrically reduced over `K`
--   * `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
--   * `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_Prod`: S4-IntersectA, file Prod: products of integral varieties over an algebraically closed field
--   * `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
--   * `S4.Def_RP_IntersectB_Pen7`: S4-IntersectB, file Pen7: generic translates of a small configuration do not meet (L34, B4)
--   * `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
--   * `S4.Def_RP_CdOne_KumVal`: S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`
--   * `S4.Def_RP_CdOne_KumLev`: S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_HattoriStallings_Complex`: Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)
--   * `S4.Def_RP_CdOne_KumMain`: S4-PD (3)(iii)(K), main: the Kummer-closure property of `K_U / E₀` from the divisibility of `Pic(V̄)`
--   * `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
--   * `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_ExDef`: S4-PD (4), E4X part 1: the divisibility hypothesis for boundary divisors, and Kummer roots from it
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_17.Def_RPLib_FX_Lisse2D_021
import Definitions.hex_ff.hex_a3.Def_RPLib_FX_Lisse2D_022

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 025

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacComplete_PlaceVal`: The Jacobian (unit S4-JacComplete), part `PlaceVal` (dictionary D1, generic valuation theory)
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_IsogDegA_Fib2`: S4-IsogDegA, file Fib2: generic fibre count, part 2 (lower bound via going-up, exact count)
* `S4.Def_RP_IsogDegA_Fib3`: S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
* `S4.Def_RP_IsogDegA_Fib4`: S4-IsogDegA, file Fib4: the generic fibre has `finSepDegree` points (O1 headline)
* `S4.Def_RP_JacLaw_Bridge`: S4-JacLaw, file O10a: open immersions from maps that are inverse at points
* `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacLaw_Shrink`: S4-JacLaw, file O10d-2: from a birational law on a domain `S` to an `AffChunk` on `S[1/u0]`
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacLaw_GeoRed`: S4-JacLaw, file O10c: `Spec R` is geometrically reduced over `K`
* `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
* `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_Prod`: S4-IntersectA, file Prod: products of integral varieties over an algebraically closed field
* `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
* `S4.Def_RP_IntersectB_Pen7`: S4-IntersectB, file Pen7: generic translates of a small configuration do not meet (L34, B4)
* `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
* `S4.Def_RP_CdOne_KumVal`: S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`
* `S4.Def_RP_CdOne_KumLev`: S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_HattoriStallings_Complex`: Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)
* `S4.Def_RP_CdOne_KumMain`: S4-PD (3)(iii)(K), main: the Kummer-closure property of `K_U / E₀` from the divisibility of `Pic(V̄)`
* `S4.Def_RP_Swan_GlobV`: S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group
* `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_ExDef`: S4-PD (4), E4X part 1: the divisibility hypothesis for boundary divisors, and Kummer roots from it
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
-/

set_option autoImplicit false

-- ===== S3.SB_Count =====
section

/-!
# Twisted orbit counting (obligation E2, abstract part)

`G` acts on an `Fq`-algebra `B` by `Fq`-algebra automorphisms, `A → B` with `B^G = A` (`Algebra.IsInvariant`),
`L` a finite field and `φ : L →ₐ[Fq] L`. For `y : B →ₐ[Fq] L` and `g : G` put `twist y g = y ∘ g`.
Main result `sum_card_twisted_eq`:
  `Σ_g #{y | y ∘ g = φ ∘ y} = |G| · #{z : A →ₐ[Fq] L | φ ∘ z = z, z lifts to B}`.
The proof uses only the transitivity of `G` on the lifts of a fixed `z` (`exists_twist_eq`, from Mathlib's
`exists_smul_of_under_eq` and `Ideal.Quotient.stabilizerHom_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise

namespace RamanujanPetersson.ZetaSB

section Abstract

variable {Fq : Type*} [CommRing Fq]
variable {B : Type*} [CommRing B] [Algebra Fq B]
variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G Fq B]
variable {L : Type*} [Field L] [Algebra Fq L]

variable (A : Type*) [CommRing A] [Algebra Fq A] [Algebra A B] [IsScalarTower Fq A B]

variable [SMulCommClass G A B]

variable [Algebra.IsInvariant A B G]

/-- The stabilisers along one fibre of `res` add up to `|G|`. -/
theorem sum_card_stab_fiber [Fintype G] [Finite L] [Fintype (B →ₐ[Fq] L)] [DecidableEq (B →ₐ[Fq] L)]
    [DecidableEq (A →ₐ[Fq] L)] (y0 : B →ₐ[Fq] L) :
    ∑ y ∈ Finset.univ.filter (fun y : B →ₐ[Fq] L => res A y = res A y0),
      (Finset.univ.filter fun s : G => twist y s = y).card = Fintype.card G := by
  classical
  have hk : ∀ y : B →ₐ[Fq] L, ∃ k : G, res A y = res A y0 → y = twist y0 k := by
    intro y
    by_cases hy : res A y = res A y0
    · obtain ⟨k, hk⟩ := exists_twist_eq (G := G) A y0 y hy.symm
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose k hk using hk
  rw [← Finset.card_sigma]
  rw [← Finset.card_univ (α := G)]
  refine Finset.card_nbij' (fun p => k p.1 * p.2)
    (fun h => ⟨twist y0 h, (k (twist y0 h))⁻¹ * h⟩) ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro h _
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨res_twist A y0 h, ?_⟩
    have e := hk (twist y0 h) (res_twist A y0 h)
    calc twist (twist y0 h) ((k (twist y0 h))⁻¹ * h)
        = twist (twist y0 (k (twist y0 h))) ((k (twist y0 h))⁻¹ * h) := by rw [← e]
      _ = twist y0 h := by rw [twist_twist, mul_inv_cancel_left]
  · rintro ⟨y, s⟩ hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    obtain ⟨hy, hs⟩ := hp
    have e : twist y0 (k y * s) = y := by rw [← twist_twist, ← hk y hy, hs]
    simp only [e, ← mul_assoc, inv_mul_cancel, one_mul]
  · intro h _
    simp only [mul_inv_cancel_left]

/-- Twisted counting identity. -/
theorem sum_card_twisted_eq [Fintype G] [Finite L] [Fintype (B →ₐ[Fq] L)] [Fintype (A →ₐ[Fq] L)]
    [DecidableEq (B →ₐ[Fq] L)] [DecidableEq (A →ₐ[Fq] L)] (φ : L →ₐ[Fq] L) :
    ∑ g : G, (Finset.univ.filter fun y : B →ₐ[Fq] L => twist y g = φ.comp y).card =
      ∑ z ∈ Finset.univ.filter (fun z : A →ₐ[Fq] L => φ.comp z = z),
        (if ∃ y : B →ₐ[Fq] L, res A y = z then Fintype.card G else 0) := by
  classical
  calc ∑ g : G, (Finset.univ.filter fun y : B →ₐ[Fq] L => twist y g = φ.comp y).card
      = ∑ y : B →ₐ[Fq] L, (Finset.univ.filter fun g : G => twist y g = φ.comp y).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ z : A →ₐ[Fq] L, ∑ y ∈ Finset.univ.filter (fun y : B →ₐ[Fq] L => res A y = z),
          (Finset.univ.filter fun g : G => twist y g = φ.comp y).card :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ z ∈ Finset.univ.filter (fun z : A →ₐ[Fq] L => φ.comp z = z),
          (if ∃ y : B →ₐ[Fq] L, res A y = z then Fintype.card G else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : φ.comp z = z
        · rw [if_pos hz]
          by_cases hex : ∃ y : B →ₐ[Fq] L, res A y = z
          · rw [if_pos hex]
            obtain ⟨y0, rfl⟩ := hex
            rw [← sum_card_stab_fiber A y0]
            refine Finset.sum_congr rfl fun y hy => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            have hφy : res A (φ.comp y) = res A y := by rw [res_comp, hy, hz]
            obtain ⟨t0, ht0⟩ := exists_twist_eq (G := G) A y (φ.comp y) hφy.symm
            exact card_twistSet_eq φ y t0 ht0.symm
          · rw [if_neg hex]
            refine Finset.sum_eq_zero fun y hy => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact absurd ⟨y, hy⟩ hex
        · rw [if_neg hz]
          refine Finset.sum_eq_zero fun y hy => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ht
          apply hz
          rw [← hy, ← res_comp, ← ht, res_twist]

end Abstract

end RamanujanPetersson.ZetaSB


end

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

theorem mem_AD {D : ι →₀ ℤ} {α : ι → F} : α ∈ d.AD D ↔ ∀ i, d.v i (α i) ≤ exp (D i) := by
  simp [AD, Submodule.mem_pi]

theorem AD_mono {D E : ι →₀ ℤ} (h : D ≤ E) : d.AD D ≤ d.AD E := fun _ hα =>
  d.mem_AD.2 fun i => (d.mem_AD.1 hα i).trans (exp_le_exp.2 (h i))

theorem AD_le_adeles (D : ι →₀ ℤ) : d.AD D ≤ d.adeles := by
  intro α hα
  refine D.support.finite_toSet.subset fun i hi => ?_
  by_contra h
  have h0 : D i = 0 := by simpa using h
  have h1 := d.mem_AD.1 hα i
  rw [h0, exp_zero] at h1
  exact absurd h1 (not_le.2 hi)

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

theorem rI_AD_single (D : ι →₀ ℤ) (i : ι) :
    rI (d.AD D) (d.AD (D + Finsupp.single i 1)) = rI (d.ball i (D i)) (d.ball i (D i + 1)) := by
  classical
  set D' := D + Finsupp.single i 1 with hD'
  have hsi : ∀ j, j ≠ i → D' j = D j := fun j hj => by
    simp [hD', Ne.symm hj]
  have hii : D' i = D i + 1 := by simp [hD']
  let ev : (ι → F) →+ F := Pi.evalAddMonoidHom (fun _ => F) i
  have hAD : (d.AD D).toAddSubgroup =
      (d.ball i (D i)).toAddSubgroup.comap ev ⊓ (d.AD D').toAddSubgroup := by
    ext α
    simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_inf, AddSubgroup.mem_comap, mem_AD,
      Submodule.mem_toAddSubgroup, mem_ball, ev, Pi.evalAddMonoidHom_apply]
    constructor
    · intro h
      refine ⟨h i, fun j => (h j).trans (exp_le_exp.2 ?_)⟩
      by_cases hj : j = i
      · subst hj; rw [hii]; omega
      · rw [hsi j hj]
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; exact h1
      · simpa [hsi j hj] using h2 j
  have hmap : (d.AD D').toAddSubgroup.map ev = (d.ball i (D i + 1)).toAddSubgroup := by
    ext f
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, mem_AD, mem_ball, ev,
      Pi.evalAddMonoidHom_apply]
    constructor
    · rintro ⟨α, hα, rfl⟩; simpa [hii] using hα i
    · intro hf
      refine ⟨Pi.single i f, fun j => ?_, by simp⟩
      by_cases hj : j = i
      · subst hj; simpa [hii] using hf
      · simp [hj]
  unfold rI
  rw [hAD, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_comap, hmap]

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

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

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! ### Definitions -/

theorem AD_sup (D1 D2 : ι →₀ ℤ) : d.AD (D1 ⊔ D2) = d.AD D1 ⊔ d.AD D2 := by
  classical
  apply le_antisymm
  · intro α hα
    rw [mem_AD] at hα
    refine Submodule.mem_sup.2 ⟨fun i => if D2 i ≤ D1 i then α i else 0, ?_,
      fun i => if D2 i ≤ D1 i then 0 else α i, ?_, ?_⟩
    · rw [mem_AD]; intro i
      split_ifs with h
      · have := hα i; rwa [Finsupp.sup_apply, sup_eq_left.2 h] at this
      · simp
    · rw [mem_AD]; intro i
      split_ifs with h
      · simp
      · have := hα i; rwa [Finsupp.sup_apply, sup_eq_right.2 (not_le.1 h).le] at this
    · funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  · exact sup_le (d.AD_mono le_sup_left) (d.AD_mono le_sup_right)

/-! ### Weil differentials -/

end General

/-! ### Results under the axioms -/

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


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

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {K : Type*} [Field K] [Algebra S K]
  [IsFractionRing S K]

/-- The local index `[ball P (n+1) : ball P n] = #(S / P)`. -/
theorem relIndex_ballG (P : HeightOneSpectrum S) (n : ℤ) :
    (ballG (K := K) P n).relIndex (ballG P (n + 1)) = Nat.card (S ⧸ P.asIdeal) := by
  obtain ⟨c, hc⟩ := exists_valuation_eq_exp (K := K) P (-(n + 1))
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact (exp_ne_zero hc.symm).elim
  let g : K →+ K := AddMonoidHom.mulLeft c
  have e1 : ballG (K := K) P n = (ballG (K := K) P (-1)).comap g := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_ballG, g, AddMonoidHom.coe_mulLeft, map_mul, hc,
      exp_mul_le_exp_iff]
    rw [show (-1 : ℤ) - -(n + 1) = n by ring]
  have e2 : (ballG (K := K) P (n + 1)).map g = ballG P 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      show P.valuation K (c * x) ≤ exp 0
      rw [map_mul, hc, exp_mul_le_exp_iff, show (0 : ℤ) - -(n + 1) = n + 1 by ring]; exact hx
    · intro hy
      refine ⟨c⁻¹ * y, ?_, ?_⟩
      · show P.valuation K (c⁻¹ * y) ≤ exp (n + 1)
        rw [map_mul, map_inv₀, hc, ← exp_neg, exp_mul_le_exp_iff,
          show n + 1 - -(-(n + 1)) = (0 : ℤ) by ring]; exact hy
      · show c * (c⁻¹ * y) = y
        rw [mul_inv_cancel_left₀ hc0]
  rw [e1, AddSubgroup.relIndex_comap, e2, relIndex_ballG_neg_one]

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

theorem eq_of_forall_le_exp_neg_iff {x y : ℤᵐ⁰} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : ∀ n : ℕ, x ≤ exp (-(n : ℤ)) ↔ y ≤ exp (-(n : ℤ))) : x = y :=
  le_antisymm (le_of_forall_le_exp_neg hy fun n hn => (h n).mpr hn)
    (le_of_forall_le_exp_neg hx fun n hn => (h n).mp hn)

section Generic

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

theorem intValuation_equiv (e : S ≃+* S) (P : HeightOneSpectrum S) (r : S) :
    (HeightOneSpectrum.equivOfRingEquiv e P).intValuation (e r) = P.intValuation r := by
  refine eq_of_forall_le_exp_neg_iff (HeightOneSpectrum.intValuation_le_one _ _)
    (HeightOneSpectrum.intValuation_le_one _ _) fun n => ?_
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    mem_equiv_pow_iff]

/-- Valuations are transported along a ring automorphism `σ` of `K` restricting to `e` on `S`. -/
theorem valuation_equiv (e : S ≃+* S) (σ : K →+* K)
    (hσ : ∀ r : S, σ (algebraMap S K r) = algebraMap S K (e r)) (P : HeightOneSpectrum S) (f : K) :
    (HeightOneSpectrum.equivOfRingEquiv e P).valuation K (σ f) = P.valuation K f := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) f
  rw [map_div₀, hσ, hσ, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_equiv, intValuation_equiv]

end Generic

section FF

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

/-- The residue field `κ` is `B ⧸ 𝔓`, as `A`-algebras. -/
def quotEquiv [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω))) :
    κ ≃ₐ[A] integralClosure A Ω ⧸ 𝔓 :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A κ) hκ).symm.trans
    ((Ideal.quotientEquivAlgOfEq A (hker.trans (ker_quot 𝔓).symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A (integralClosure A Ω ⧸ 𝔓))
        (algebraMap_quot_surjective 𝔓 hκ hker.le)))

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- The `chi`-algebra map `(sepPair x).Ring → Ω_t`, `X ↦ x mod 𝔓`. -/
def sepWa (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    @AlgHom R (sepPair x).Ring (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  letI := (chi t).hom.toAlgebra
  (sepPair x).lift (((quotEquiv 𝔓 hκ hker).symm : _ →ₐ[R] Om t).comp (Ideal.Quotient.mkₐ R 𝔓) x) (by
    let φ : integralClosure R Ω →ₐ[R] Om t := ((quotEquiv 𝔓 hκ hker).symm : _ →ₐ[R] Om t).comp
      (Ideal.Quotient.mkₐ R 𝔓)
    have hφ : ∀ y, φ y = 0 → y ∈ 𝔓 := fun y hy => by
      have h1 : (quotEquiv 𝔓 hκ hker).symm (Ideal.Quotient.mk 𝔓 y) = 0 := hy
      rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    have hf0 : aeval x (minpoly R (x : Ω)) = 0 := Subtype.ext ((coe_aeval _ x _).trans (minpoly.aeval R _))
    refine ⟨?_, ?_⟩
    · change aeval (φ x) (minpoly R (x : Ω)) = 0
      rw [aeval_algHom_apply, hf0, map_zero]
    · change IsUnit (aeval (φ x) (derivative (minpoly R (x : Ω))))
      rw [aeval_algHom_apply]
      exact isUnit_iff_ne_zero.2 fun h => hd (hφ _ h))

/-- `sepWa` as a ring map. -/
def sepW (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    (sepPair x).Ring →+* Om t :=
  letI := (chi t).hom.toAlgebra
  (sepWa t 𝔓 hκ hker x hd).toRingHom

end Nbd

section Conj

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

/-- `pushTr` on germs: the germ at `e(a')` goes to the germ at `a'`. -/
theorem pushTr_germ (W : X.Etale) (a' : (comapPt j (geomPtAt u0)).fiber.obj W)
    (z : ((push j Λ).obj G).obj.obj (op W)) :
    pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W ((openPtIso j u0).hom.hom.app W a')
      ((push j Λ).obj G).obj).hom z) =
      ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W) a' G.obj).hom z := by
  have h2 : (geomPtAt (j u0)).point.toPresheafFiber W ((openPtIso j u0).hom.hom.app W a') ((push j Λ).obj G).obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) (openPtIso j u0).inv).app
        ((push j Λ).obj G).obj =
      (comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, eInv_hom]
  have h1 := congrArg (fun φ => φ.hom z) (germ_pushFib Λ j (geomPtAt u0) G W a')
  exact (congrArg (pushFib Λ j (geomPtAt u0) G).hom (congrArg (fun φ => φ.hom z) h2)).trans h1

end Push

section Spec

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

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

variable {R : Type*} [CommRing R]

/-- `trace_les` for powers, with the three known traces as hypotheses (for term-mode use on heavy types). -/
theorem trace_les_pow {H0 B C P : Type*} [AddCommGroup H0] [Module R H0] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup P] [Module R P]
    (i : H0 →ₗ[R] B) (d : B →ₗ[R] C) (π : C →ₗ[R] P) (hi : Function.Injective i)
    (hid : Function.Exact i d) (hdπ : Function.Exact d π) (hπ : Function.Surjective π)
    (hH0 : Module.Free R H0 ∧ Module.Finite R H0) (hBf : Module.Finite R B)
    (hQ : Module.Free R (B ⧸ LinearMap.range i)) (hP : Module.Free R P ∧ Module.Finite R P)
    (f0 : Module.End R H0) (fB : Module.End R B) (fC : Module.End R C) (fP : Module.End R P)
    (h0 : ∀ x, fB (i x) = i (f0 x)) (h1 : ∀ b, fC (d b) = d (fB b)) (h2 : ∀ c, π (fC c) = fP (π c))
    (m : ℕ) {t0 tB tP : R} (ht0 : LinearMap.trace R H0 (f0 ^ m) = t0)
    (htB : LinearMap.trace R B (fB ^ m) = tB) (htP : LinearMap.trace R P (fP ^ m) = tP) :
    LinearMap.trace R C (fC ^ m) = tB - t0 + tP := by
  rw [← ht0, ← htB, ← htP]
  exact trace_les i d π hi hid hdπ hπ hH0 hBf hQ hP _ _ _ _ (pow_apply_comm i f0 fB h0 m)
    (pow_apply_comm d fB fC h1 m) (fun c => (pow_apply_comm π fC fP (fun c => (h2 c).symm) m c).symm)

end Abstract

section Pair

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_Sep2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)

* `fp K F p`: the field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`;
* `adjoin_fp_eq_top`, `finrank_fp_le`: `F = F^p⟮x⟯` and `[F : F^p] ≤ p` when `F / K⟮x⟯` is separable;
* `exists_sum_pow`: every `y` is `Σ_{r<p} h^r c_r^p` when a valuation has `v h = exp (-1)`;
* `mem_range_of_sum_pow`, `isSeparable_of_sum_pow`: then `F` is separable over `K⟮h⟯`;
* **`isSeparable_adjoin_of_val`**: `F / K⟮h⟯` is separable for every `h` of valuation `exp (-1)` (any
  characteristic, `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental).
-/

set_option autoImplicit false

open IntermediateField Polynomial Module
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fp

variable (K : Type*) (F : Type u) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  [CharP K p] [PerfectRing K p] [CharP F p]

/-- `1, h, ..., h^(p-1)` are independent over `F^p` when `v h = exp (-1)`. -/
theorem linearIndependent_pow_fp (v : Valuation F ℤᵐ⁰) {h : F} (hv : v h = WithZero.exp (-1 : ℤ)) :
    LinearIndependent (fp K F p) (fun r : Fin p => h ^ (r : ℕ)) := by
  have hp : p.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  choose c hc using fun r => (mem_fp K F p _).1 (g r).2
  have h0 := eq_zero_of_sum_pow_mul p v hv c (by
    rw [← hg]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← hc r, mul_comm])
  have h1 : ((g r : F)) = 0 := by rw [← hc r, h0 r, zero_pow hp.ne_zero]
  exact_mod_cast h1

end Fp

section Pinsep

variable {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- `F = F^p[h]` and `F` finite over `K⟮h⟯` give `F / K⟮h⟯` separable. -/
theorem isSeparable_of_sum_pow (K : Type*) [Field K] [Algebra K F] {h : F} [FiniteDimensional K⟮h⟯ F]
    (hsp : ∀ y : F, ∃ c : Fin p → F, ∑ r : Fin p, h ^ (r : ℕ) * c r ^ p = y) :
    Algebra.IsSeparable K⟮h⟯ F := by
  have : Algebra.IsAlgebraic K⟮h⟯ F := Algebra.IsAlgebraic.of_finite _ _
  have : FiniteDimensional (separableClosure K⟮h⟯ F) F :=
    Module.Finite.of_restrictScalars_finite K⟮h⟯ (separableClosure K⟮h⟯ F) F
  have hh : h ∈ (algebraMap (separableClosure K⟮h⟯ F) F).range :=
    ⟨⟨h, (separableClosure K⟮h⟯ F).algebraMap_mem ⟨h, IntermediateField.mem_adjoin_simple_self K h⟩⟩,
      rfl⟩
  rw [← separableClosure.eq_top_iff]
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, rfl⟩ := mem_range_of_sum_pow p hh hsp y
  exact a.2

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PlaceVal =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceVal` (dictionary D1, generic valuation theory)

* `val_le_one_of_isIntegral`: `w ≤ 1` on the image of `S` and `y` integral over `S` give `w y ≤ 1`;
* `val_eq_of_isEquiv`: two equivalent `ℤᵐ⁰`-valuations with `exp (-1)` uniformizers are equal;
* `valuation_eq_of_le`: if `w ≤ 1` on a Dedekind domain `R ⊆ F` and `w = 1` off the prime `p`, then `v_p = w`;
* **`exists_heightOneSpectrum_valuation_eq`**: a normalized discrete valuation `w ≤ 1` on `R` is `v_p` for
  `p = {r | w r < 1}`.
-/

set_option autoImplicit false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

section PlaceVal

/-- If `w ≤ 1` on `R` and `w = 1` off `p`, then `v_p = w` (a DVR is maximal among proper valuation subrings). -/
theorem valuation_eq_of_le {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] (p : HeightOneSpectrum R) (w : Valuation F ℤᵐ⁰) {ϖ : F}
    (hϖ : w ϖ = WithZero.exp (-1 : ℤ)) (hle : ∀ r : R, w (algebraMap R F r) ≤ 1)
    (hlt : ∀ r : R, r ∉ p.asIdeal → w (algebraMap R F r) = 1) : p.valuation F = w := by
  have hsub : HeightOneSpectrum.valuationSubringAtPrime F p ≤ w.valuationSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀, hlt s hs, inv_one, mul_one]
    exact hle a
  have hne : w.valuationSubring ≠ ⊤ := by
    intro htop
    have hmem : ϖ⁻¹ ∈ w.valuationSubring := by rw [htop]; exact ValuationSubring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
    omega
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub hne
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at heq
  obtain ⟨π, hπ⟩ := p.valuation_exists_uniformizer F
  exact val_eq_of_isEquiv ((Valuation.isEquiv_iff_valuationSubring _ _).2 heq) hπ hϖ

/-- **A normalized discrete valuation `≤ 1` on a Dedekind domain `R` is the valuation of a height-one prime.** -/
theorem exists_heightOneSpectrum_valuation_eq {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (w : Valuation F ℤᵐ⁰) {ϖ : F} (hϖ : w ϖ = WithZero.exp (-1 : ℤ))
    (hle : ∀ r : R, w (algebraMap R F r) ≤ 1) : ∃ p : HeightOneSpectrum R, p.valuation F = w := by
  let I : Ideal R :=
    { carrier := {r | w (algebraMap R F r) < 1}
      add_mem' := fun {a b} ha hb => by
        show w (algebraMap R F (a + b)) < 1
        rw [map_add]
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by
        show w (algebraMap R F 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
      smul_mem' := fun c x hx => by
        show w (algebraMap R F (c • x)) < 1
        rw [smul_eq_mul, map_mul, map_mul]
        exact mul_lt_of_le_one_of_lt (hle c) hx }
  have hmemI : ∀ r : R, r ∈ I ↔ w (algebraMap R F r) < 1 := fun r => Iff.rfl
  have hprime : I.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hmemI, map_one, map_one]
      exact lt_irrefl 1
    · intro a b hab
      rw [hmemI, map_mul, map_mul] at hab
      rw [hmemI, hmemI]
      rcases lt_or_eq_of_le (hle a) with ha | ha
      · exact Or.inl ha
      rcases lt_or_eq_of_le (hle b) with hb | hb
      · exact Or.inr hb
      rw [ha, hb, one_mul] at hab
      exact absurd hab (lt_irrefl 1)
  have hϖ0 : ϖ ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hϖ]; exact WithZero.exp_ne_zero)
  have hne : I ≠ ⊥ := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) ϖ
    have hb0 : algebraMap R F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    intro hbot
    have ha : a ∈ I := by
      rw [hmemI]
      have e : algebraMap R F a = ϖ * algebraMap R F b := by
        rw [← hab]
        field_simp
      rw [e, map_mul, hϖ]
      have h1 : WithZero.exp (-1 : ℤ) * w (algebraMap R F b) ≤ WithZero.exp (-1 : ℤ) := by
        first
          | exact mul_le_of_le_one_right' (hle b)
          | exact mul_le_of_le_one_right zero_le' (hle b)
      exact lt_of_le_of_lt h1 (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    rw [hbot, Ideal.mem_bot] at ha
    rw [ha, map_zero, zero_div] at hab
    exact hϖ0 hab.symm
  refine ⟨⟨I, hprime, hne⟩, valuation_eq_of_le _ w hϖ hle fun r hr => ?_⟩
  exact le_antisymm (hle r) (not_lt.1 hr)

end PlaceVal

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] (d : Data K F ι)

theorem cd_AD_single (D : ι →₀ ℤ) (i : ι) :
    cd (d.AD D) (d.AD (D + Finsupp.single i 1)) = cd (d.ball i (D i)) (d.ball i (D i + 1)) := by
  classical
  set D' := D + Finsupp.single i 1 with hD'
  have hsi : ∀ j, j ≠ i → D' j = D j := fun j hj => by
    simp [hD', Ne.symm hj]
  have hii : D' i = D i + 1 := by simp [hD']
  let ev : (ι → F) →ₗ[K] F := LinearMap.proj i
  have hAD : d.AD D = (d.ball i (D i)).comap ev ⊓ d.AD D' := by
    ext α
    simp only [Submodule.mem_inf, Submodule.mem_comap, mem_AD, mem_ball, ev, LinearMap.proj_apply]
    constructor
    · intro h
      refine ⟨h i, fun j => (h j).trans (exp_le_exp.2 ?_)⟩
      by_cases hj : j = i
      · subst hj; rw [hii]; omega
      · rw [hsi j hj]
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; exact h1
      · simpa [hsi j hj] using h2 j
  have hmap : (d.AD D').map ev = d.ball i (D i + 1) := by
    ext f
    simp only [Submodule.mem_map, mem_AD, mem_ball, ev, LinearMap.proj_apply]
    constructor
    · rintro ⟨α, hα, rfl⟩; simpa [hii] using hα i
    · intro hf
      refine ⟨Pi.single i f, fun j => ?_, by simp⟩
      by_cases hj : j = i
      · subst hj; simpa [hii] using hf
      · simp [hj]
  rw [hAD, cd_inf_right, cd_comap, hmap]

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_IsogDegA_Fib2 =====
section

/-!
# S4-IsogDegA, file Fib2: generic fibre count, part 2 (lower bound via going-up, exact count)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section Lower

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {R B : Type*} [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B] [Algebra.IsIntegral R B]

/-- Exact count: if moreover `f0 mod χ` is separable, the fibre has exactly `deg f0` points. -/
theorem card_fiber_eq (χ : R →ₐ[k] k) (s : Set B) (hs : Submodule.span R s = ⊤) (β : B)
    (q : ℕ) [ExpChar k q]
    (hgen : ∀ b ∈ s, ∃ n : ℕ, ∃ c : R, ∃ h : R[X],
      χ c ≠ 0 ∧ algebraMap R B c * b ^ q ^ n = aeval β h)
    (f0 : R[X]) (hf0 : f0.Monic) (hβ0 : aeval β f0 = 0)
    (hdvd : ∀ g : R[X], aeval β g = 0 → f0 ∣ g) (hsep : (f0.map (χ : R →+* k)).Separable) :
    Finite (fiber k B χ) ∧ Nat.card (fiber k B χ) = f0.natDegree := by
  classical
  obtain ⟨hfin, hle⟩ := card_fiber_le s hs β q hgen f0 hf0 hβ0
  refine ⟨hfin, le_antisymm hle ?_⟩
  set p : k[X] := f0.map (χ : R →+* k) with hpdef
  have hp : p ≠ 0 := (hf0.map _).ne_zero
  have hroot : ∀ α ∈ p.roots.toFinset, ∃ ψ : fiber k B χ, ψ.1 β = α := by
    intro α hα
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, hpdef, eval_map] at hα
    exact exists_fiber_of_root χ β f0 hdvd α hα
  choose G hG using hroot
  let G' : p.roots.toFinset → fiber k B χ := fun α => G α.1 α.2
  have hG' : Function.Injective G' := by
    intro a b hab
    apply Subtype.ext
    rw [← hG a.1 a.2, ← hG b.1 b.2]
    exact congrArg (fun ψ : fiber k B χ => ψ.1 β) hab
  calc f0.natDegree = p.natDegree := (hf0.natDegree_map _).symm
    _ = Multiset.card p.roots := IsAlgClosed.card_roots_eq_natDegree.symm
    _ = p.roots.toFinset.card := (Multiset.toFinset_card_of_nodup (nodup_roots hsep)).symm
    _ = Nat.card p.roots.toFinset := (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (fiber k B χ) := Nat.card_le_card_of_injective G' hG'

end Lower

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Fib3 =====
section

/-!
# S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
-/

set_option autoImplicit false

open Polynomial IntermediateField

namespace RamanujanPetersson.IsogDegA

section Adjoin

end Adjoin

section Lift

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

theorem exists_monic_lift_minpoly {θ : L} (hθ : IsIntegral K θ) :
    ∃ d : R, d ≠ 0 ∧ ∃ f0 : R[X], f0.Monic ∧
      f0.map (algebraMap R K) = minpoly K (algebraMap R L d * θ) := by
  classical
  have hp : (minpoly K θ).Monic := minpoly.monic hθ
  obtain ⟨f0, hf1, -, hf2⟩ := lifts_and_natDegree_eq_and_monic
    (IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors R) (minpoly K θ)
      (by rw [hp.leadingCoeff]; exact one_mem _)) ((monic_scaleRoots_iff _).2 hp)
  set D := IsLocalization.commonDenom (nonZeroDivisors R) (minpoly K θ).support (minpoly K θ).coeff
  have hD : algebraMap R K D ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2
  refine ⟨D, nonZeroDivisors.ne_zero D.2, f0, hf2, ?_⟩
  rw [hf1, IsScalarTower.algebraMap_apply R K L, minpoly_mul_eq hD hθ]

end Lift

section Generic

variable {R B K L : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Module.Finite R B]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L]

variable (R B K L) in
/-- A generic element: `β ∈ B` generating the separable closure, with a monic lift over `R` of its
minimal polynomial. -/
theorem exists_generic_element :
    ∃ β : B, ∃ f0 : R[X], f0.Monic ∧ f0.map (algebraMap R K) = minpoly K (algebraMap B L β) ∧
      K⟮algebraMap B L β⟯ = separableClosure K L := by
  have : FiniteDimensional K L := finiteDimensional_of_finite (R := R) (B := B)
  obtain ⟨θ0, hθ0⟩ := exists_adjoin_eq_separableClosure (K := K) (L := L)
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective (A := B) θ0
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hne := Ideal.comap_ne_bot_of_integral_mem hc0 (Ideal.mem_span_singleton_self c)
    (Algebra.IsIntegral.isIntegral (R := R) c)
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hr
  obtain ⟨c', hc'⟩ := hr
  have hcL : algebraMap B L c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hrK : algebraMap R K r ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr0)
  have hθ : algebraMap B L (b * c') = algebraMap K L (algebraMap R K r) * θ0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R B L, ← hc', ← hbc,
      map_mul, map_mul]
    first | (field_simp; ring) | field_simp
  have hθint : IsIntegral K (algebraMap B L (b * c')) :=
    ((Algebra.IsIntegral.isIntegral (R := R) (b * c')).map
      (IsScalarTower.toAlgHom R B L)).tower_top
  obtain ⟨d, hd, f0, hf0, hmap⟩ := exists_monic_lift_minpoly (R := R) hθint
  have hdK : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hd)
  refine ⟨algebraMap R B d * (b * c'), f0, hf0, ?_, ?_⟩
  · rw [map_mul, ← IsScalarTower.algebraMap_apply]; exact hmap
  · rw [map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L,
      adjoin_simple_mul_eq hdK, hθ, adjoin_simple_mul_eq hrK, hθ0]

end Generic

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Fib4 =====
section

/-!
# S4-IsogDegA, file Fib4: the generic fibre has `finSepDegree` points (O1 headline)

`B` finite over `R` (domains, `k`-algebras, `k` algebraically closed), `K = Frac R`, `L = Frac B`.
Over a dense open set of `k`-points `χ` of `Spec R` (those with `χ a ≠ 0`), the fibre of
`Spec B → Spec R` has exactly `[L : K]_s` points.
-/

set_option autoImplicit false

open Polynomial IntermediateField

namespace RamanujanPetersson.IsogDegA

section Headline

variable {R B K L : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Module.Finite R B]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L]

/-- Every element of `B` has a `q`-power which, up to a nonzero constant, is a polynomial in a
generic element. -/
theorem exists_pow_eq_aeval (q : ℕ) [ExpChar K q] (β : B)
    (hβ : K⟮algebraMap B L β⟯ = separableClosure K L) (b : B) :
    ∃ n : ℕ, ∃ c : R, ∃ h : R[X], c ≠ 0 ∧ algebraMap R B c * b ^ q ^ n = aeval β h := by
  have : FiniteDimensional K L := finiteDimensional_of_finite (R := R) (B := B)
  have : ExpChar (separableClosure K L) q :=
    expChar_of_injective_algebraMap (algebraMap K _).injective q
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem (separableClosure K L) q (algebraMap B L b)
  obtain ⟨y, hy⟩ := RingHom.mem_range.1 hn
  have hθint : IsIntegral K (algebraMap B L β) :=
    ((Algebra.IsIntegral.isIntegral (R := R) β).map (IsScalarTower.toAlgHom R B L)).tower_top
  have hmem : algebraMap B L b ^ q ^ n ∈ Algebra.adjoin K {algebraMap B L β} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic, hβ, ← hy]
    exact y.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨hK, hhK⟩ := (AlgHom.mem_range _).1 hmem
  obtain ⟨c, hc, hH⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) hK
  refine ⟨n, c, IsLocalization.integerNormalization (nonZeroDivisors R) hK,
    nonZeroDivisors.ne_zero hc, ?_⟩
  apply IsFractionRing.injective B L
  calc algebraMap B L (algebraMap R B c * b ^ q ^ n)
      = algebraMap R L c * algebraMap B L b ^ q ^ n := by
        rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    _ = aeval (algebraMap B L β)
          ((IsLocalization.integerNormalization (nonZeroDivisors R) hK).map (algebraMap R K)) := by
        rw [hH, ← algebraMap_smul K c hK, smul_eq_C_mul, aeval_mul, aeval_C, hhK,
          ← IsScalarTower.algebraMap_apply]
    _ = _ := by rw [aeval_map_algebraMap, aeval_algebraMap_apply]

variable (k : Type*) [Field k] [IsAlgClosed k] [Algebra k R] [Algebra k B] [IsScalarTower k R B]

variable (K L) in
/-- **O1 headline.** There is `a ≠ 0` in `R` such that over every `k`-point `χ` with `χ a ≠ 0` the
fibre has exactly `Field.finSepDegree K L` points. -/
theorem exists_card_fiber_eq_finSepDegree :
    ∃ a : R, a ≠ 0 ∧ ∀ χ : R →ₐ[k] k, χ a ≠ 0 →
      Finite (fiber k B χ) ∧ Nat.card (fiber k B χ) = Field.finSepDegree K L := by
  classical
  have : FiniteDimensional K L := finiteDimensional_of_finite (R := R) (B := B)
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have : ExpChar K q := expChar_of_injective_ringHom
    (f := (algebraMap R K).comp (algebraMap k R)) (RingHom.injective _) q
  obtain ⟨β, f0, hf0, hmap, hadj⟩ := exists_generic_element R B K L
  have hθint : IsIntegral K (algebraMap B L β) :=
    ((Algebra.IsIntegral.isIntegral (R := R) β).map (IsScalarTower.toAlgHom R B L)).tower_top
  have hsep : (f0.map (algebraMap R K)).Separable := by
    rw [hmap]
    have h : algebraMap B L β ∈ separableClosure K L := hadj ▸ mem_adjoin_simple_self K _
    exact h
  obtain ⟨a1, ha1, hsepχ⟩ := exists_sep_witness (K := K) k f0 hsep
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B)
  have hg := fun b : B => exists_pow_eq_aeval (R := R) (K := K) (L := L) q β hadj b
  choose n c h hc hch using hg
  refine ⟨a1 * ∏ b ∈ s, c b, mul_ne_zero ha1 (Finset.prod_ne_zero_iff.2 fun b _ => hc b), ?_⟩
  intro χ hχ
  rw [map_mul, map_prod] at hχ
  have hχ1 : χ a1 ≠ 0 := left_ne_zero_of_mul hχ
  have hχ2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hχ)
  have hβ0 : aeval β f0 = 0 := by
    have h0 : aeval (algebraMap B L β) (f0.map (algebraMap R K)) = 0 := by
      rw [hmap]; exact minpoly.aeval K _
    rw [aeval_map_algebraMap, aeval_algebraMap_apply] at h0
    exact IsFractionRing.injective B L (h0.trans (map_zero _).symm)
  have hdeg : f0.natDegree = Field.finSepDegree K L := by
    rw [← hf0.natDegree_map (algebraMap R K), hmap, ← adjoin.finrank hθint, hadj,
      Field.finSepDegree_eq K L]
    rfl
  rw [← hdeg]
  exact card_fiber_eq χ (s : Set B) hs β q (fun b hb => ⟨n b, c b, h b, hχ2 b hb, hch b⟩) f0 hf0
    hβ0 (dvd_of_aeval_eq_zero (K := K) (L := L) β f0 hf0 hmap) (hsepχ χ hχ1)

end Headline

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_JacLaw_Bridge =====
section

/-!
# S4-JacLaw, file O10a: open immersions from maps that are inverse at points

`T` reduced of finite type over an algebraically closed field `K`. If `f : T → T[1/ω]` and `g : T → T[1/ω']`
are mutually inverse at `K`-points (`h3`, `h4`) and `f` sends `D(ω)` into `D(ω')` (`h1`), then
`Spec f : Spec T[1/ω] ⟶ Spec T` is an open immersion (`isOpenImmersion_of_ptInv`): `f` factors as
`T → T[1/ω'] → T[1/ω'][1/g(ω)] ≅ T[1/ω]`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory AlgebraicGeometry

universe u

section Away

end Away

section OI

variable {K : Type u} [Field K] [IsAlgClosed K] {T : Type u} [CommRing T] [Algebra K T] [IsReduced T]
  [Algebra.FiniteType K T]

/-- If `f : T → T[1/ω]` and `g : T → T[1/ω']` are inverse at points and `f` maps `D(ω)` into `D(ω')`, then
`Spec f` is an open immersion. -/
theorem isOpenImmersion_of_ptInv {ω ω' : T} (f : T →ₐ[K] Localization.Away ω)
    (g : T →ₐ[K] Localization.Away ω')
    (h1 : ∀ x : Localization.Away ω →ₐ[K] K, x (f ω') ≠ 0)
    (h3 : ∀ (x : Localization.Away ω →ₐ[K] K) (y : Localization.Away ω' →ₐ[K] K),
      y.comp (awayι ω') = x.comp f → y.comp g = x.comp (awayι ω))
    (h4 : ∀ (y : Localization.Away ω' →ₐ[K] K) (x : Localization.Away ω →ₐ[K] K),
      x.comp (awayι ω) = y.comp g → x.comp f = y.comp (awayι ω')) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (f : T →+* Localization.Away ω))) := by
  have hu : IsUnit (f ω') := isUnit_of_forall_ne_zero (k := K) _ h1
  obtain ⟨ft, hft⟩ : ∃ ft : Localization.Away ω' →ₐ[K] Localization.Away ω, ft.comp (awayι ω') = f :=
    ⟨IsLocalization.Away.liftAlgHom ω' hu, by
      refine AlgHom.ext fun t => ?_; rw [AlgHom.comp_apply, awayι_apply, IsLocalization.Away.liftAlgHom_apply,
        IsLocalization.Away.lift_eq]; rfl⟩
  have hfg : ft.comp g = awayι ω := by
    apply algHom_ext_pts (k := K)
    intro x
    have := h3 x (x.comp ft) (by rw [AlgHom.comp_assoc, hft])
    rw [← AlgHom.comp_assoc, this]
  have hu2 : IsUnit (ft (g ω)) := by
    rw [← AlgHom.comp_apply, hfg]; exact IsLocalization.Away.algebraMap_isUnit ω
  obtain ⟨F, hF⟩ : ∃ F : Localization.Away (g ω) →ₐ[K] Localization.Away ω, F.comp (awayι (g ω)) = ft :=
    ⟨IsLocalization.Away.liftAlgHom (g ω) hu2, by
      refine AlgHom.ext fun t => ?_; rw [AlgHom.comp_apply, awayι_apply, IsLocalization.Away.liftAlgHom_apply,
        IsLocalization.Away.lift_eq]; rfl⟩
  have hι2 : IsUnit (((awayι (g ω)).comp g) ω) := IsLocalization.Away.algebraMap_isUnit (g ω)
  obtain ⟨G, hG⟩ : ∃ G : Localization.Away ω →ₐ[K] Localization.Away (g ω),
      G.comp (awayι ω) = (awayι (g ω)).comp g :=
    ⟨IsLocalization.Away.liftAlgHom ω hι2, by
      refine AlgHom.ext fun t => ?_; rw [AlgHom.comp_apply, awayι_apply, IsLocalization.Away.liftAlgHom_apply,
        IsLocalization.Away.lift_eq]; rfl⟩
  have hFG : F.comp G = AlgHom.id K _ := by
    apply away_algHom_ext
    rw [AlgHom.comp_assoc, hG, AlgHom.id_comp, ← AlgHom.comp_assoc, hF, hfg]
  have hGf : G.comp f = (awayι (g ω)).comp (awayι ω') := by
    apply algHom_ext_pts (k := K)
    intro y2
    have hx : (y2.comp G).comp (awayι ω) = ((y2.comp (awayι (g ω)))).comp g := by
      rw [AlgHom.comp_assoc, hG]; rfl
    have := h4 (y2.comp (awayι (g ω))) (y2.comp G) hx
    rw [← AlgHom.comp_assoc, this]; rfl
  have hGF : G.comp F = AlgHom.id K _ := by
    apply away_algHom_ext
    apply away_algHom_ext
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← AlgHom.comp_assoc F, hF, hft, hGf, AlgHom.id_comp]
  have hiso : IsIso (CommRingCat.ofHom (F : Localization.Away (g ω) →+* Localization.Away ω)) := by
    refine ⟨⟨CommRingCat.ofHom (G : Localization.Away ω →+* Localization.Away (g ω)), ?_, ?_⟩⟩
    · ext a; simpa using DFunLike.congr_fun hGF a
    · ext a; simpa using DFunLike.congr_fun hFG a
  have hfac : CommRingCat.ofHom (f : T →+* Localization.Away ω) =
      CommRingCat.ofHom (algebraMap T (Localization.Away ω')) ≫
        CommRingCat.ofHom (algebraMap (Localization.Away ω') (Localization.Away (g ω))) ≫
          CommRingCat.ofHom (F : Localization.Away (g ω) →+* Localization.Away ω) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
    refine RingHom.ext fun t => ?_
    show f t = F (algebraMap _ _ (algebraMap T _ t))
    rw [← hft, ← hF]; rfl
  rw [hfac, Spec.map_comp, Spec.map_comp]
  infer_instance

end OI

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Sch =====
section

/-!
# S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`

* `kpt x`: the point of `Spec A` of a `K`-point `x : A →ₐ[K] K`; `comap_kpt`, `kpt_injective`, `isClosed_kpt`,
  `exists_kpt` (closed points are `kpt`s for `K` algebraically closed and `A` of finite type), `SpecMap_kpt`.
* `AffChunk K R`: a law `μ : R → (R ⊗ R)[1/ω]` with point-level inverse data for `Φ = (pr₁, m)` and `Ψ = (m, pr₂)`
  (the hypotheses of `isOpenImmersion_of_ptInv`), fibres and associativity at `K`-points.
* `AffChunk.toStrict`: the `StrictChunk` on `Spec R` (structure map `sR K R`), `Ω = D(ω) ⊆ Spec (R ⊗ R) ≅ X ×_K X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory Limits AlgebraicGeometry RamanujanPetersson.JacSym RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Kpt

end Kpt

section Sch

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]

instance isDomain_RR [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R] : IsDomain (R ⊗[K] R) :=
  isDomain_tensor (k := K) (B := R) (A := R)

/-- `(x, y) ↦ (x, m(x,y))` on functions. -/
noncomputable def phiS {ω : R ⊗[K] R} (μ : R →ₐ[K] Localization.Away ω) : R ⊗[K] R →ₐ[K] Localization.Away ω :=
  Algebra.TensorProduct.lift ((awayι ω).comp includeLeft) μ fun _ _ => Commute.all _ _

/-- `(x, y) ↦ (m(x,y), y)` on functions. -/
noncomputable def psiS {ω : R ⊗[K] R} (μ : R →ₐ[K] Localization.Away ω) : R ⊗[K] R →ₐ[K] Localization.Away ω :=
  Algebra.TensorProduct.lift μ ((awayι ω).comp includeRight) fun _ _ => Commute.all _ _

theorem phiS_incL {ω : R ⊗[K] R} (μ : R →ₐ[K] Localization.Away ω) :
    (phiS μ).comp includeLeft = (awayι ω).comp includeLeft :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

theorem phiS_incR {ω : R ⊗[K] R} (μ : R →ₐ[K] Localization.Away ω) : (phiS μ).comp includeRight = μ :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

theorem psiS_incL {ω : R ⊗[K] R} (μ : R →ₐ[K] Localization.Away ω) : (psiS μ).comp includeLeft = μ :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

theorem psiS_incR {ω : R ⊗[K] R} (μ : R →ₐ[K] Localization.Away ω) :
    (psiS μ).comp includeRight = (awayι ω).comp includeRight :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- First coordinate of a `K`-point of `D(ω) ⊆ Spec (R ⊗ R)`. -/
noncomputable abbrev pL {ω : R ⊗[K] R} (x : Localization.Away ω →ₐ[K] K) : R →ₐ[K] K :=
  x.comp ((awayι ω).comp includeLeft)

/-- Second coordinate of a `K`-point of `D(ω) ⊆ Spec (R ⊗ R)`. -/
noncomputable abbrev pR {ω : R ⊗[K] R} (x : Localization.Away ω →ₐ[K] K) : R →ₐ[K] K :=
  x.comp ((awayι ω).comp includeRight)

/-- Algebraic strict-chunk data on `R`: a law `μ` on `D(ω) ⊆ Spec (R ⊗ R)`; `Φ = (pr₁, m)` and `Ψ = (m, pr₂)`
satisfy the hypotheses of `isOpenImmersion_of_ptInv`; fibres and associativity at `K`-points. -/
structure AffChunk (K R : Type u) [Field K] [CommRing R] [Algebra K R] where
  ω : R ⊗[K] R
  μ : R →ₐ[K] Localization.Away ω
  ωΦ : R ⊗[K] R
  gΦ : R ⊗[K] R →ₐ[K] Localization.Away ωΦ
  Φ1 : ∀ x : Localization.Away ω →ₐ[K] K, x (phiS μ ωΦ) ≠ 0
  Φ3 : ∀ (x : Localization.Away ω →ₐ[K] K) (y : Localization.Away ωΦ →ₐ[K] K),
    y.comp (awayι ωΦ) = x.comp (phiS μ) → y.comp gΦ = x.comp (awayι ω)
  Φ4 : ∀ (y : Localization.Away ωΦ →ₐ[K] K) (x : Localization.Away ω →ₐ[K] K),
    x.comp (awayι ω) = y.comp gΦ → x.comp (phiS μ) = y.comp (awayι ωΦ)
  ωΨ : R ⊗[K] R
  gΨ : R ⊗[K] R →ₐ[K] Localization.Away ωΨ
  Ψ1 : ∀ x : Localization.Away ω →ₐ[K] K, x (psiS μ ωΨ) ≠ 0
  Ψ3 : ∀ (x : Localization.Away ω →ₐ[K] K) (y : Localization.Away ωΨ →ₐ[K] K),
    y.comp (awayι ωΨ) = x.comp (psiS μ) → y.comp gΨ = x.comp (awayι ω)
  Ψ4 : ∀ (y : Localization.Away ωΨ →ₐ[K] K) (x : Localization.Away ω →ₐ[K] K),
    x.comp (awayι ω) = y.comp gΨ → x.comp (psiS μ) = y.comp (awayι ωΨ)
  fibL : ∀ a : R →ₐ[K] K, ∃ x : Localization.Away ω →ₐ[K] K, pL x = a
  fibR : ∀ b : R →ₐ[K] K, ∃ x : Localization.Away ω →ₐ[K] K, pR x = b
  assoc : ∀ x₁ x₂ x₃ x₄ : Localization.Away ω →ₐ[K] K, pR x₁ = pL x₂ → pL x₃ = x₁.comp μ →
    pR x₃ = pR x₂ → pL x₄ = pL x₁ → pR x₄ = x₂.comp μ → x₃.comp μ = x₄.comp μ

/-- `D(ω) ⊆ Spec (R ⊗ R) ≅ X ×_K X`. -/
noncomputable def jAway (ω : R ⊗[K] R) : Spec (.of (Localization.Away ω)) ⟶ pullback (sR K R) (sR K R) :=
  Spec.map (CommRingCat.ofHom (awayι (K := K) ω : R ⊗[K] R →+* Localization.Away ω)) ≫
    (pullbackSpecIso K R R).inv

instance isOpenImmersion_jAway (ω : R ⊗[K] R) : IsOpenImmersion (jAway ω) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (awayι (K := K) ω : R ⊗[K] R →+* Localization.Away ω))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (R ⊗[K] R)) ω
  unfold jAway; infer_instance

@[reassoc] theorem eInv_fst : (pullbackSpecIso K R R).inv ≫ pullback.fst (sR K R) (sR K R) =
    Spec.map (CommRingCat.ofHom ((includeLeft : R →ₐ[K] R ⊗[K] R) : R →+* R ⊗[K] R)) :=
  pullbackSpecIso_inv_fst K R R

@[reassoc] theorem eInv_snd : (pullbackSpecIso K R R).inv ≫ pullback.snd (sR K R) (sR K R) =
    Spec.map (CommRingCat.ofHom ((includeRight : R →ₐ[K] R ⊗[K] R) : R →+* R ⊗[K] R)) :=
  pullbackSpecIso_inv_snd K R R

@[reassoc] theorem jAway_fst (ω : R ⊗[K] R) : jAway ω ≫ pullback.fst (sR K R) (sR K R) =
    Spec.map (CommRingCat.ofHom (((awayι ω).comp includeLeft : R →ₐ[K] Localization.Away ω) : R →+* _)) := by
  rw [jAway, Category.assoc, eInv_fst, SpecMap_comp]

@[reassoc] theorem jAway_snd (ω : R ⊗[K] R) : jAway ω ≫ pullback.snd (sR K R) (sR K R) =
    Spec.map (CommRingCat.ofHom (((awayι ω).comp includeRight : R →ₐ[K] Localization.Away ω) : R →+* _)) := by
  rw [jAway, Category.assoc, eInv_snd, SpecMap_comp]

theorem fst_jAway (ω : R ⊗[K] R) (x : Localization.Away ω →ₐ[K] K) :
    pullback.fst (sR K R) (sR K R) (jAway ω (kpt x)) = kpt (pL x) := by
  rw [← Scheme.Hom.comp_apply, jAway_fst, SpecMap_kpt]

theorem snd_jAway (ω : R ⊗[K] R) (x : Localization.Away ω →ₐ[K] K) :
    pullback.snd (sR K R) (sR K R) (jAway ω (kpt x)) = kpt (pR x) := by
  rw [← Scheme.Hom.comp_apply, jAway_snd, SpecMap_kpt]

theorem isClosed_jAway (ω : R ⊗[K] R) (x : Localization.Away ω →ₐ[K] K) :
    IsClosed ({jAway ω (kpt x)} : Set (pullback (sR K R) (sR K R) : Scheme.{u})) := by
  have h := (Scheme.homeoOfIso (pullbackSpecIso K R R).symm).isClosedMap _ (isClosed_kpt (x.comp (awayι ω)))
  rw [Set.image_singleton] at h
  rw [jAway, Scheme.Hom.comp_apply, SpecMap_kpt]
  exact h

variable [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R]

omit [IsDomain R] in
theorem exists_pt_jAway (ω : R ⊗[K] R) (z : (jAway ω).opensRange)
    (hz : IsClosed ({z.1} : Set (pullback (sR K R) (sR K R) : Scheme.{u}))) :
    ∃ x : Localization.Away ω →ₐ[K] K, z.1 = jAway ω (kpt x) ∧ (jAway ω).isoOpensRange.inv z = kpt x := by
  obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.1 z.2
  have hinj := (jAway ω).isOpenEmbedding.injective
  have hpc : IsClosed ({p} : Set (Spec (.of (Localization.Away ω)) : Scheme.{u})) := by
    have e : (jAway ω) ⁻¹' {z.1} = {p} := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hp, hinj.eq_iff]
    rw [← e]; exact hz.preimage (jAway ω).continuous
  obtain ⟨x, rfl⟩ := exists_kpt (K := K) (A := Localization.Away ω) p hpc
  refine ⟨x, hp.symm, hinj ?_⟩
  exact (congrArg (fun f => f z) (Scheme.Hom.isoOpensRange_inv_comp (jAway ω))).trans hp.symm

omit [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R] in
theorem mS_apply (ω : R ⊗[K] R) (μ : R →ₐ[K] Localization.Away ω) (z : (jAway ω).opensRange)
    (x : Localization.Away ω →ₐ[K] K) (h : (jAway ω).isoOpensRange.inv z = kpt x) :
    ((jAway ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (μ : R →+* _))) z = kpt (x.comp μ) := by
  have e : ((jAway ω).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (μ : R →+* _))) z =
      Spec.map (CommRingCat.ofHom (μ : R →+* _)) ((jAway ω).isoOpensRange.inv z) := rfl
  rw [e, h, SpecMap_kpt]

namespace AffChunk

end AffChunk

end Sch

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

theorem base_pair {ω : S ⊗[K] S} (x : Localization.Away ω →ₐ[K] K) : x.comp (awayι ω) = pair (pL x) (pR x) :=
  eq_pair _

theorem pts_of_base {ω : S ⊗[K] S} {x : Localization.Away ω →ₐ[K] K} {a b : S →ₐ[K] K}
    (h : x.comp (awayι ω) = pair a b) : pL x = a ∧ pR x = b :=
  ⟨(congrArg (fun z => z.comp includeLeft) h).trans (pair_incL a b),
    (congrArg (fun z => z.comp includeRight) h).trans (pair_incR a b)⟩

theorem phiS_pt {ω : S ⊗[K] S} (μ : S →ₐ[K] Localization.Away ω) (x : Localization.Away ω →ₐ[K] K) :
    x.comp (phiS μ) = pair (pL x) (x.comp μ) := by
  refine tensor_ext ?_ ?_
  · show x.comp ((phiS μ).comp includeLeft) = (pair (pL x) (x.comp μ)).comp includeLeft
    rw [phiS_incL, pair_incL]
  · show x.comp ((phiS μ).comp includeRight) = (pair (pL x) (x.comp μ)).comp includeRight
    rw [phiS_incR, pair_incR]

theorem psiS_pt {ω : S ⊗[K] S} (μ : S →ₐ[K] Localization.Away ω) (x : Localization.Away ω →ₐ[K] K) :
    x.comp (psiS μ) = pair (x.comp μ) (pR x) := by
  refine tensor_ext ?_ ?_
  · show x.comp ((psiS μ).comp includeLeft) = (pair (x.comp μ) (pR x)).comp includeLeft
    rw [psiS_incL, pair_incL]
  · show x.comp ((psiS μ).comp includeRight) = (pair (x.comp μ) (pR x)).comp includeRight
    rw [psiS_incR, pair_incR]

variable [IsAlgClosed K] [IsDomain S] [Algebra.FiniteType K S]

theorem exists_pt_ne2 {f g : S} (hf : ∃ x : S →ₐ[K] K, x f ≠ 0) (hg : ∃ x : S →ₐ[K] K, x g ≠ 0) :
    ∃ x : S →ₐ[K] K, x f ≠ 0 ∧ x g ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_pt_ne (K := K) (mul_ne_zero (ne_zero_of_pt hf) (ne_zero_of_pt hg))
  rw [map_mul] at hx
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

theorem exists_pt_ne3 {f g h : S} (hf : ∃ x : S →ₐ[K] K, x f ≠ 0) (hg : ∃ x : S →ₐ[K] K, x g ≠ 0)
    (hh : ∃ x : S →ₐ[K] K, x h ≠ 0) : ∃ x : S →ₐ[K] K, x f ≠ 0 ∧ x g ≠ 0 ∧ x h ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_pt_ne (K := K)
    (mul_ne_zero (mul_ne_zero (ne_zero_of_pt hf) (ne_zero_of_pt hg)) (ne_zero_of_pt hh))
  rw [map_mul, map_mul] at hx
  exact ⟨x, left_ne_zero_of_mul (left_ne_zero_of_mul hx), right_ne_zero_of_mul (left_ne_zero_of_mul hx),
    right_ne_zero_of_mul hx⟩

end Pair

section Num

end Num

section Lift

variable {K : Type u} [Field K] [IsAlgClosed K]

theorem liftPt_comp {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (f : A →ₐ[K] B) (ω : A) (h : ∀ y : B →ₐ[K] K, y (f ω) ≠ 0) :
    (liftPt f ω h).comp (awayι ω) = f :=
  AlgHom.ext fun t => by
    rw [AlgHom.comp_apply, awayι_apply]
    unfold liftPt
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl

end Lift

/-- `S ⊗ S → S[1/u] ⊗ S[1/u]`. -/
noncomputable def jj (K : Type u) [Field K] {S : Type u} [CommRing S] [Algebra K S] (u : S) :
    S ⊗[K] S →ₐ[K] Localization.Away u ⊗[K] Localization.Away u :=
  Algebra.TensorProduct.map (awayι u) (awayι u)

section Ext

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] (u : S)

theorem jj_incL : (jj K u).comp includeLeft = includeLeft.comp (awayι (K := K) u) :=
  Algebra.TensorProduct.map_comp_includeLeft _ _

theorem jj_incR : (jj K u).comp includeRight = includeRight.comp (awayι (K := K) u) :=
  Algebra.TensorProduct.map_comp_includeRight _ _

theorem jj_ext {C : Type u} [CommRing C] [Algebra K C]
    {f g : Localization.Away u ⊗[K] Localization.Away u →ₐ[K] C}
    (h : f.comp (jj K u) = g.comp (jj K u)) : f = g := by
  refine tensor_ext (away_algHom_ext ?_) (away_algHom_ext ?_)
  · have := congrArg (fun F => F.comp includeLeft) h
    simp only [AlgHom.comp_assoc, jj_incL] at this
    exact this
  · have := congrArg (fun F => F.comp includeRight) h
    simp only [AlgHom.comp_assoc, jj_incR] at this
    exact this

theorem jj_pt {w : Localization.Away u ⊗[K] Localization.Away u} (y : Localization.Away w →ₐ[K] K) :
    (y.comp (awayι w)).comp (jj K u) = pair ((pL y).comp (awayι u)) ((pR y).comp (awayι u)) := by
  refine tensor_ext ?_ ?_
  · rw [pair_incL]
    show (y.comp (awayι w)).comp ((jj K u).comp includeLeft) =
      (y.comp (awayι w)).comp (includeLeft.comp (awayι u))
    rw [jj_incL]
  · rw [pair_incR]
    show (y.comp (awayι w)).comp ((jj K u).comp includeRight) =
      (y.comp (awayι w)).comp (includeRight.comp (awayι u))
    rw [jj_incR]

variable [IsAlgClosed K] [Algebra.FiniteType K S] {ω : S ⊗[K] S} (e : S ⊗[K] S)
  (ν : S →ₐ[K] Localization.Away ω)

/-- `w ∈ S[1/u] ⊗ S[1/u]`, the image of `e · num(ν u)`. -/
noncomputable def extW : Localization.Away u ⊗[K] Localization.Away u := jj K u (e * numA (ν u))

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

/-- Birational group-law data on `S` (see the module doc). -/
structure PreChunk (K S : Type u) [Field K] [CommRing S] [Algebra K S] where
  ω : S ⊗[K] S
  μ : S →ₐ[K] Localization.Away ω
  ωr : S ⊗[K] S
  ρ : S →ₐ[K] Localization.Away ωr
  ωl : S ⊗[K] S
  la : S →ₐ[K] Localization.Away ωl
  r_m : ∀ (x : Localization.Away ω →ₐ[K] K) (x' : Localization.Away ωr →ₐ[K] K),
    pL x' = pL x → pR x' = x.comp μ → x'.comp ρ = pR x
  m_r : ∀ (x' : Localization.Away ωr →ₐ[K] K) (x : Localization.Away ω →ₐ[K] K),
    pL x = pL x' → pR x = x'.comp ρ → x.comp μ = pR x'
  l_m : ∀ (x : Localization.Away ω →ₐ[K] K) (x' : Localization.Away ωl →ₐ[K] K),
    pR x' = pR x → pL x' = x.comp μ → x'.comp la = pL x
  m_l : ∀ (x' : Localization.Away ωl →ₐ[K] K) (x : Localization.Away ω →ₐ[K] K),
    pR x = pR x' → pL x = x'.comp la → x.comp μ = pL x'
  assoc : ∀ x₁ x₂ x₃ x₄ : Localization.Away ω →ₐ[K] K, pR x₁ = pL x₂ → pL x₃ = x₁.comp μ →
    pR x₃ = pR x₂ → pL x₄ = pL x₁ → pR x₄ = x₂.comp μ → x₃.comp μ = x₄.comp μ
  wit : ∃ x : Localization.Away ω →ₐ[K] K, x (phiS μ ωr) ≠ 0 ∧ x (psiS μ ωl) ≠ 0

namespace PreChunk

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] (P : PreChunk K S)

theorem phi3 (x : Localization.Away P.ω →ₐ[K] K) (x' : Localization.Away P.ωr →ₐ[K] K)
    (h : x'.comp (awayι P.ωr) = x.comp (phiS P.μ)) : x'.comp (phiS P.ρ) = x.comp (awayι P.ω) := by
  obtain ⟨hL, hR⟩ := pts_of_base (h.trans (phiS_pt P.μ x))
  rw [phiS_pt, base_pair, hL, P.r_m x x' hL hR]

theorem phi4 (x' : Localization.Away P.ωr →ₐ[K] K) (x : Localization.Away P.ω →ₐ[K] K)
    (h : x.comp (awayι P.ω) = x'.comp (phiS P.ρ)) : x.comp (phiS P.μ) = x'.comp (awayι P.ωr) := by
  obtain ⟨hL, hR⟩ := pts_of_base (h.trans (phiS_pt P.ρ x'))
  rw [phiS_pt, base_pair, hL, P.m_r x' x hL hR]

theorem psi3 (x : Localization.Away P.ω →ₐ[K] K) (x' : Localization.Away P.ωl →ₐ[K] K)
    (h : x'.comp (awayι P.ωl) = x.comp (psiS P.μ)) : x'.comp (psiS P.la) = x.comp (awayι P.ω) := by
  obtain ⟨hL, hR⟩ := pts_of_base (h.trans (psiS_pt P.μ x))
  rw [psiS_pt, base_pair, hR, P.l_m x x' hR hL]

theorem psi4 (x' : Localization.Away P.ωl →ₐ[K] K) (x : Localization.Away P.ω →ₐ[K] K)
    (h : x.comp (awayι P.ω) = x'.comp (psiS P.la)) : x.comp (psiS P.μ) = x'.comp (awayι P.ωl) := by
  obtain ⟨hL, hR⟩ := pts_of_base (h.trans (psiS_pt P.la x'))
  rw [psiS_pt, base_pair, hR, P.m_l x' x hR hL]

/-- `(a, b) ↦ (a, m(a,b)) ∈ D(ωr)`. -/
noncomputable def t1 : S ⊗[K] S := numA (phiS P.μ P.ωr)

/-- `(a, b) ↦ (m(a,b), b) ∈ D(ωl)`. -/
noncomputable def t2 : S ⊗[K] S := numA (psiS P.μ P.ωl)

/-- The witness point. -/
noncomputable def x0 : Localization.Away P.ω →ₐ[K] K := P.wit.choose

/-- `u0(a) = (t1 t2)(a, b0) · (t1 t2)(a0, a)`. -/
noncomputable def u0 : S := slR (pR P.x0) (P.t1 * P.t2) * slL (pL P.x0) (P.t1 * P.t2)

theorem u0_left (a : S →ₐ[K] K) (ha : a P.u0 ≠ 0) : pair a (pR P.x0) (P.t1 * P.t2) ≠ 0 := by
  rw [u0, map_mul] at ha
  have h := left_ne_zero_of_mul ha
  rwa [← AlgHom.comp_apply, slR_pt] at h

theorem u0_right (b : S →ₐ[K] K) (hb : b P.u0 ≠ 0) : pair (pL P.x0) b (P.t1 * P.t2) ≠ 0 := by
  rw [u0, map_mul] at hb
  have h := right_ne_zero_of_mul hb
  rwa [← AlgHom.comp_apply, slL_pt] at h

variable [IsAlgClosed K] [IsDomain S] [Algebra.FiniteType K S]

theorem u0_ne : P.u0 ≠ 0 := by
  have h0 : pair (pL P.x0) (pR P.x0) (P.t1 * P.t2) ≠ 0 := by
    rw [← base_pair, map_mul]
    exact mul_ne_zero ((numA_pt _ _).2 P.wit.choose_spec.1) ((numA_pt _ _).2 P.wit.choose_spec.2)
  refine mul_ne_zero (ne_zero_of_pt (K := K) ⟨pL P.x0, ?_⟩) (ne_zero_of_pt (K := K) ⟨pR P.x0, ?_⟩)
  · rw [← AlgHom.comp_apply, slR_pt]; exact h0
  · rw [← AlgHom.comp_apply, slL_pt]; exact h0

instance isDomain_u0 : IsDomain (Localization.Away P.u0) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors P.u0_ne)

end PreChunk

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenNu =====
section

/-!
# S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point

* `crossVec_ne_zero_of_finrank_ker`: an `m × (m+1)` matrix with kernel of dimension `≤ 1` has a nonzero cofactor vector.
* `crossVec_evMat_ne_zero`: if every element of `L` vanishing at `a_1..a_d` is a multiple of `s ≠ 0`, the evaluation
  matrix of a basis of `L` has a nonzero cofactor vector.
* `exists_dual_sep`, `exists_lift_li`: separating functionals, lifts of a basis of `B/(s)`.
* `NuData.good_ne_zero_of`: the four factors of `good` at `symPt a` from hyperplane, independence and separation data.
* `exists_nuData`: given `Hn ≥ 0` at infinity of degree `d + g`, `s` with exact pole divisor `Hn`, distinct points
  `a_1..a_d` such that `L(Hn) ∩ B` vanishing at them is the line of `s`, and the `d + g` zeros `Z` of `s`, there is
  `D : NuData` with `D.Hn = Hn`, `symPt a D.good ≠ 0` and `D.sec (symPt a) = c • s`, `c ≠ 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section AbsNu

variable {k : Type*} [Field k]

theorem famDet_res_ne_zero {B : Type*} [CommRing B] [Algebra k B] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ}
    (c : Fin n → S) (h : Fin n → B) {L L' : Submodule k B} (hhL : ∀ l, ∀ y ∈ L', h l * y ∈ L) {a N : ℕ}
    (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L) {e : Fin N → B} (he : ∀ i, e i ∈ L) (w : B)
    (hw : ∀ i, w * e i ∈ L) (x : S →ₐ[k] k) (hfin : Module.Finite k (B ⧸ Ideal.span {secAt c h x}))
    (hP : x (famPres c h hhL α β he) ≠ 0)
    (hli : LinearIndependent k fun i => Ideal.Quotient.mkₐ k (Ideal.span {secAt c h x}) (e i))
    (hcard : finrank k (B ⧸ Ideal.span {secAt c h x}) = N) (Z : Finset (B →ₐ[k] k))
    (hZ : ∀ φ ∈ Z, φ (secAt c h x) = 0) (hZc : Z.card = N) (hw0 : Set.InjOn (fun φ : B →ₐ[k] k => φ w) Z) :
    resultant ((famDet c h hhL α β he w hw).map x.toRingHom) (derivative ((famDet c h hhL α β he w hw).map
      x.toRingHom)) N N ≠ 0 := by
  have hmap := map_famDet_eq_li c h hhL α β he w hw x hfin hP hli hcard
  have hchar : LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {secAt c h x})
      (Ideal.Quotient.mkₐ k (Ideal.span {secAt c h x}) w)) = ∏ φ ∈ Z, (X - C (φ w)) :=
    charpoly_eq_prod_of_card (secAt c h x) Z hZ hfin (hZc.trans hcard.symm) w
  have hres := resultant_prod_ne_zero Z w hw0 hP
  rw [hZc] at hres
  rw [hmap]
  erw [hchar]
  exact hres

end AbsNu

section GenNu

namespace NuData

end NuData

end GenNu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GeoRed =====
section

/-!
# S4-JacLaw, file O10c: `Spec R` is geometrically reduced over `K`

For `K` algebraically closed and `R` a finitely generated `K`-domain, `R ⊗[K] L` is a domain for every field `L`
(`isDomain_tensor`), so every base change of `sR K R` to a field is reduced (`geometricallyReduced_sR`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory Limits AlgebraicGeometry RamanujanPetersson.JacSym
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {R : Type u} [CommRing R] [IsDomain R] [Algebra K R]
  [Algebra.FiniteType K R]

/-- `Spec R` is geometrically reduced over `K`. -/
instance geometricallyReduced_sR : GeometricallyReduced (sR K R) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing]
  intro L _ _ Y fst snd h
  have : IsDomain (R ⊗[K] L) := isDomain_tensor (k := K) (B := R) (A := L)
  exact ObjectProperty.prop_of_iso _ (h.isoPullback ≪≫ pullbackSpecIso K R L).symm inferInstance

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_CommH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)

* `ChunkComm C`: the law of a strict group chunk is commutative at closed points, `m(a,b) = m(b,a)`.
* `lamB_eq_rhoB`, `H_comm_of_chunkComm`: then `λ_a = ρ_a` for every closed `a`, so the generators of `H` are central
  (every element of `H` commutes with every right translation, `H_comm_rhoB`) and `H` is commutative.
* `AffComm`, `chunkComm_toStrict`: commutativity of algebraic chunk data (`AffChunk`) at `K`-points passes to the
  strict chunk `toStrict`; `PreComm`, `affComm_toAff`: and from a `PreChunk` to its shrunken `toAff`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

end Strict

section Aff

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]

/-- Commutativity of algebraic chunk data at `K`-points. -/
def AffComm (C : AffChunk K R) : Prop :=
  ∀ x x' : Localization.Away C.ω →ₐ[K] K, pL x' = pR x → pR x' = pL x → x.comp C.μ = x'.comp C.μ

end Aff

section Pre

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]

/-- Commutativity of a `PreChunk` law at `K`-points. -/
def PreComm (P : PreChunk K S) : Prop :=
  ∀ x x' : Localization.Away P.ω →ₐ[K] K, pL x' = pR x → pR x' = pL x → x.comp P.μ = x'.comp P.μ

end Pre

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicT =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)

* `chunkRigid_of_m`; `psiS ψ` reads a function on `K`-points of `R` on `Spec R` (`psiS_kpt`);
* `AffAdd`, `AffRigid` pass to `toStrict` (`chunkAdd_toStrict`, `rigid_toStrict`); `PreAdd`, `PreRigid` pass to
  the shrunken `toAff` (`affAdd_toAff`, `affRigid_toAff`, with `psiA`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

end Strict

section Aff

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R] {A : Type*} [AddCommGroup A]

/-- Additivity of a function on `K`-points for algebraic chunk data. -/
def AffAdd (C : AffChunk K R) (ψ : (R →ₐ[K] K) → A) : Prop :=
  ∀ x : Localization.Away C.ω →ₐ[K] K, ψ (x.comp C.μ) = ψ (pL x) + ψ (pR x)

/-- Rigidity of a function on `K`-points at the outputs of the law. -/
def AffRigid (C : AffChunk K R) (ψ : (R →ₐ[K] K) → A) : Prop :=
  ∀ (x : Localization.Away C.ω →ₐ[K] K) (y : R →ₐ[K] K), ψ y = ψ (x.comp C.μ) → y = x.comp C.μ

variable [IsAlgClosed K] [Algebra.FiniteType K R] [IsDomain R]

open Classical in
/-- A function on `K`-points read on `Spec R` (closed points are `kpt`s; `0` elsewhere). -/
noncomputable def psiS (ψ : (R →ₐ[K] K) → A) (p : Spec (.of R)) : A :=
  if h : IsClosed ({p} : Set (Spec (.of R))) then ψ (exists_kpt (K := K) p h).choose else 0

theorem psiS_kpt (ψ : (R →ₐ[K] K) → A) (y : R →ₐ[K] K) : psiS ψ (kpt y) = ψ y := by
  rw [psiS, dif_pos (isClosed_kpt y)]
  exact congrArg ψ (kpt_injective (exists_kpt (K := K) (kpt y) (isClosed_kpt y)).choose_spec)

end Aff

section Pre

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] {A : Type*} [AddCommGroup A]

/-- Additivity of a function on `K`-points for a `PreChunk` law. -/
def PreAdd (P : PreChunk K S) (ψ : (S →ₐ[K] K) → A) : Prop :=
  ∀ x : Localization.Away P.ω →ₐ[K] K, ψ (x.comp P.μ) = ψ (pL x) + ψ (pR x)

/-- Rigidity at the outputs of a `PreChunk` law. -/
def PreRigid (P : PreChunk K S) (ψ : (S →ₐ[K] K) → A) : Prop :=
  ∀ (x : Localization.Away P.ω →ₐ[K] K) (y : S →ₐ[K] K), ψ y = ψ (x.comp P.μ) → y = x.comp P.μ

/-- `ψ` on `K`-points of `S[1/u0]`. -/
noncomputable def psiA (P : PreChunk K S) (ψ : (S →ₐ[K] K) → A) (y : Localization.Away P.u0 →ₐ[K] K) : A :=
  ψ (y.comp (awayι P.u0))

end Pre

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJPiece =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`

In `F' = SynF K F c0` (coordinate `x' = 1/(x - c0)`), the `ν`-piece `pieceMap D c : Sym^g(B') → B'[1/f]` of
`AJLoc` is localized at `N(x')` (`ConvR`), converted to `F`-coordinates by `convSym` (`convS`), and localized at
the image of `u0` (`LocR`). This gives **`lawMapP : LawRing K F → LocR`**, i.e. `Spec LocR → X0`, on the open
`Spec LocR ⊆ Spec B'` (`pieceIn`), with the class formula **`psiJ_lawMapP`**: `ψ(piece(Q)) = κ - [Θ] - [Q]`.
`exists_pieceIn`: a point `Q` of `B'` lies on the piece when `f`, `N(x')` and `u0` do not vanish there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AwayPt

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A `K`-point not killing `ω` extends to `A[1/ω]`. -/
theorem exists_away_pt {A : Type u} [CommRing A] [Algebra K A] (Q : A →ₐ[K] K) (ω : A) (h : Q ω ≠ 0) :
    ∃ x : Localization.Away ω →ₐ[K] K, x.comp (awayι (K := K) ω) = Q :=
  ⟨liftPt (B := K) Q ω fun y => by rw [show y (Q ω) = Q ω from y.commutes (Q ω)]; exact h,
    liftPt_comp (B := K) Q ω _⟩

end AwayPt

section AJPiece

open Classical

end AJPiece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_IntersectA_Top =====
section

/-!
# S4-IntersectA, file Top: general position by a dimension count (topology only)

`X` a Noetherian scheme (points ordered by specialization, `x ≤ y ↔ y ⤳ x`, so `Order.height x` is the
dimension of `closure {x}`). If `height x ≤ g` everywhere and, for each `i < g`, the closed sets `H i a`
(`a : α`) can be chosen to avoid any finite set of points, then some choice makes `⋂ i < g, H i (a i)`
a finite set of closed points. This is the dimension half of L31 (S4_COREB_ROUTE.md section 3).
-/

set_option autoImplicit false

universe u

open Topology TopologicalSpace AlgebraicGeometry

namespace RamanujanPetersson.IntersectA

variable {X : Scheme.{u}} [NoetherianSpace X]

/-- **General position (topological form).** If `dim X ≤ g` and each `H i ·` can avoid any finite set,
some choice of parameters makes `⋂ i < g, H i (a i)` a finite set of closed points. -/
theorem exists_finite_inter {α : Type*} (g : ℕ) (hdim : ∀ x : X, Order.height x ≤ g)
    (H : ℕ → α → Set X) (hHc : ∀ i a, IsClosed (H i a))
    (hH : ∀ i (S : Finset X), ∃ a, ∀ η ∈ S, η ∉ H i a) :
    ∃ a : ℕ → α, (⋂ i < g, H i (a i)).Finite ∧
      ∀ x ∈ ⋂ i < g, H i (a i), IsClosed ({x} : Set X) := by
  obtain ⟨S0, -, hS0⟩ := exists_finset_closure (Set.univ : Set X) isClosed_univ
  obtain ⟨a, S, hsub, hht⟩ := gp_aux g H hHc hH S0 (fun η _ => hdim η) g le_rfl
  have hcl : ∀ η ∈ S, closure {η} = ({η} : Set X) := fun η hη => by
    have h0 : Order.height η = 0 := by
      have h1 := hht η hη
      by_contra h
      have h3 : (1 : ℕ∞) + g ≤ Order.height η + g := by
        gcongr
        exact Order.one_le_iff_ne_zero.mpr h
      have h2 := h3.trans h1
      norm_cast at h2
      omega
    exact (isClosed_singleton_of_height_eq_zero η h0).closure_eq
  have key : (⋂ i < g, H i (a i)) ⊆ (S : Set X) := by
    intro x hx
    have hx' := hsub ⟨by rw [← hS0]; trivial, hx⟩
    simp only [Set.mem_iUnion, exists_prop] at hx'
    obtain ⟨η, hη, hxη⟩ := hx'
    rw [hcl η hη, Set.mem_singleton_iff] at hxη
    rw [hxη]
    exact hη
  refine ⟨a, S.finite_toSet.subset key, fun x hx => ?_⟩
  exact closure_eq_iff_isClosed.mp (hcl x (key hx))

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_Gen =====
section

/-!
# S4-IntersectA, file Gen: translates in general position (L31 existence)

`A : Over (Spec k)` a group scheme, `k` algebraically closed, `A` locally of finite type.
Left translations `ltransl A w` move `k`-points by `w * _`. For a point `y` and a proper closed `D`,
the right translation parameters `a` with `(transl A a).left y ∈ D` have their points in a proper
closed set (`exists_open_good`); with `A` irreducible, finitely many points can be moved off `D` by one
`a` (`exists_good`). Combined with the dimension count of file Top: for `g` closed subschemes `D i`
with proper supports on `A` of dimension `≤ g`, some translates meet in a finite set of closed points
(`exists_finite_support`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

section Left

end Left

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [LocallyOfFiniteType A.hom]

/-- L31 (existence): some translates of `g` proper closed subschemes meet in finitely many closed
points, on a Noetherian irreducible `A` of dimension `≤ g`. -/
theorem exists_finite_support [NoetherianSpace A.left] [IrreducibleSpace A.left] (g : ℕ)
    (hdim : ∀ x : A.left, Order.height x ≤ g) (D : Fin g → A.left.IdealSheafData)
    (hD : ∀ i, (D i).support ≠ ⊤) :
    ∃ a : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A),
      ((Zid A D a).support : Set A.left).Finite ∧
        ∀ x ∈ ((Zid A D a).support : Set A.left), IsClosed ({x} : Set A.left) := by
  classical
  let H : ℕ → (𝟙_ (Over (Spec (.of k))) ⟶ A) → Set A.left := fun i a =>
    if h : i < g then (transl A a).left ⁻¹' (D ⟨i, h⟩).support else ∅
  have hHc : ∀ i a, IsClosed (H i a) := by
    intro i a
    by_cases h : i < g
    · simp only [H, dif_pos h]
      exact (D ⟨i, h⟩).support.isClosed.preimage (transl A a).left.continuous
    · simp only [H, dif_neg h]
      exact isClosed_empty
  have hH : ∀ i (S : Finset A.left), ∃ a, ∀ y ∈ S, y ∉ H i a := by
    intro i S
    by_cases h : i < g
    · have hne : ((D ⟨i, h⟩).support : Set A.left) ≠ Set.univ := fun he =>
        hD ⟨i, h⟩ (TopologicalSpace.Closeds.ext (by rw [he]; rfl))
      obtain ⟨a, ha⟩ := exists_good A S _ (D ⟨i, h⟩).support.isClosed hne
      exact ⟨a, fun y hy => by simp only [H, dif_pos h]; exact ha y hy⟩
    · exact ⟨1, fun y _ => by simp only [H, dif_neg h]; exact Set.notMem_empty y⟩
  obtain ⟨a, hfin, hcl⟩ := exists_finite_inter g hdim H hHc hH
  have hsub : ((Zid A D (fun i => a i)).support : Set A.left) ⊆ ⋂ i < g, H i (a i) := by
    intro x hx
    rw [coe_support_Zid, Set.mem_iInter] at hx
    refine Set.mem_iInter₂.2 fun i hi => ?_
    simp only [H, dif_pos hi]
    exact hx ⟨i, hi⟩
  exact ⟨fun i => a i, hfin.subset hsub, fun x hx => hcl x (hsub hx)⟩

end Generic

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_Prod =====
section

/-!
# S4-IntersectA, file Prod: products of integral varieties over an algebraically closed field

Mathlib's `IsIntegral (pullback f g)` instance asks for `UniversallyOpen g`, which this Mathlib cannot
supply. We redo the chart argument of file GI with the field `K` replaced by a `k`-domain `C`
(`isIntegral_of_isPullback_domain`), then cover `S` by affine charts `Spec C`:
`isIntegral_pullback f g` for `X` integral, locally of finite type over `Spec k` and `S` integral.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace RamanujanPetersson.IntersectA

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsIntegral X] [LocallyOfFiniteType f]

include f in
/-- A nonempty affine chart of `X`, base changed to a `k`-domain `C`, is integral. -/
theorem isIntegral_chart_domain {C : Type u} [CommRing C] [IsDomain C] [Algebra k C] {Y : Scheme.{u}}
    {fst : Y ⟶ X} {snd : Y ⟶ Spec (.of C)}
    (h : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k C))))
    {B : CommRingCat.{u}} (v : Spec B ⟶ X) (hv : IsOpenImmersion v) (hB : Nonempty (Spec B)) :
    IsIntegral (pullback fst v) := by
  have := hv
  have := hB
  have : IsIntegral (Spec B) := isIntegral_of_isOpenImmersion v
  have : IsDomain B := (affine_isIntegral_iff B).mp inferInstance
  set φ : CommRingCat.of k ⟶ B := Spec.preimage (v ≫ f)
  have hφ : Spec.map φ = v ≫ f := Spec.map_preimage _
  letI : Algebra k B := φ.hom.toAlgebra
  have : Algebra.FiniteType k B := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have : IsDomain (B ⊗[k] C) := JacSym.isDomain_tensor
  have hT := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k B C)
  have hP := (IsPullback.of_hasPullback fst v).flip.paste_vert h
  rw [← hφ] at hP
  let e := hP.isoIsPullback _ _ hT
  obtain ⟨t⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of (B ⊗[k] C))))
  have : Nonempty (pullback fst v : Scheme.{u}) := ⟨e.inv t⟩
  exact isIntegral_of_isOpenImmersion e.hom

/-- The base change of `X` to a `k`-domain `C` is integral. -/
theorem isIntegral_of_isPullback_domain {C : Type u} [CommRing C] [IsDomain C] [Algebra k C]
    {Y : Scheme.{u}} {fst : Y ⟶ X} {snd : Y ⟶ Spec (.of C)}
    (h : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k C)))) : IsIntegral Y := by
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k C))) :=
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have hfst : Surjective fst :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) h.flip inferInstance
  have key : ∀ i, Nonempty (X.affineCover.X i) → IsIntegral (pullback fst (X.affineCover.f i)) :=
    fun i hi => isIntegral_chart_domain f h (X.affineCover.f i) (X.affineCover.map_prop i) hi
  have hc : ∀ x, Nonempty (X.affineCover.X (X.affineCover.idx x)) := fun x =>
    ⟨(X.affineCover.covers x).choose⟩
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  obtain ⟨y0, hy0⟩ := fst.surjective x0
  have : Nonempty Y := ⟨y0⟩
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨irreducibleSpace_of_cover
    (fun x => Set.range (pullback.fst fst (X.affineCover.f (X.affineCover.idx x))))
    (fun x => (pullback.fst fst _).isOpenEmbedding.isOpen_range)
    (fun x => ?_) (fun y => ?_) (fun x x' => ?_), ?_⟩
  · have := key _ (hc x)
    simpa [Set.image_univ] using ((IrreducibleSpace.isIrreducible_univ _).image _
      (pullback.fst fst (X.affineCover.f (X.affineCover.idx x))).continuous.continuousOn).isPreirreducible
  · obtain ⟨z, hz⟩ := X.affineCover.covers (fst y)
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
    exact ⟨fst y, w, hw⟩
  · obtain ⟨x1, ⟨z, hz⟩, ⟨z', hz'⟩⟩ := nonempty_preirreducible_inter
      (X.affineCover.f (X.affineCover.idx x)).isOpenEmbedding.isOpen_range
      (X.affineCover.f (X.affineCover.idx x')).isOpenEmbedding.isOpen_range
      ⟨_, (X.affineCover.covers x)⟩ ⟨_, (X.affineCover.covers x')⟩
    obtain ⟨y, rfl⟩ := fst.surjective x1
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
    obtain ⟨w', hw', -⟩ := Scheme.Pullback.exists_preimage_pullback y z' hz'.symm
    exact ⟨y, ⟨w, hw⟩, ⟨w', hw'⟩⟩
  · have : ∀ i, IsReduced ((X.affineCover.pullback₁ fst).X i) := fun i => by
      change IsReduced (pullback fst (X.affineCover.f i))
      by_cases hi : Nonempty (X.affineCover.X i)
      · have := key i hi
        infer_instance
      · have : IsEmpty (pullback fst (X.affineCover.f i) : Scheme.{u}) :=
          ⟨fun w => hi ⟨pullback.snd fst (X.affineCover.f i) w⟩⟩
        have : ∀ w : (pullback fst (X.affineCover.f i) : Scheme.{u}),
            _root_.IsReduced ((pullback fst (X.affineCover.f i)).presheaf.stalk w) :=
          fun w => isEmptyElim w
        exact isReduced_of_isReduced_stalk _
    exact IsReduced.of_openCover (𝒰 := X.affineCover.pullback₁ fst)

/-- A nonempty affine chart `Spec B` of an integral `S` gives an integral open `X ×ₖ Spec B`. -/
theorem isIntegral_chart_prod {S : Scheme.{u}} (g : S ⟶ Spec (.of k)) [IsIntegral S]
    {B : CommRingCat.{u}} (v : Spec B ⟶ S) (hv : IsOpenImmersion v) (hB : Nonempty (Spec B)) :
    IsIntegral (pullback (pullback.snd f g) v) := by
  have := hv
  have := hB
  have : IsIntegral (Spec B) := isIntegral_of_isOpenImmersion v
  have : IsDomain B := (affine_isIntegral_iff B).mp inferInstance
  set φ : CommRingCat.of k ⟶ B := Spec.preimage (v ≫ g)
  have hφ : Spec.map φ = v ≫ g := Spec.map_preimage _
  letI : Algebra k B := φ.hom.toAlgebra
  have hP := ((IsPullback.of_hasPullback (pullback.snd f g) v).flip.paste_vert
    (IsPullback.of_hasPullback f g).flip).flip
  rw [← hφ] at hP
  exact isIntegral_of_isPullback_domain f (C := B) hP

/-- `X ×ₖ S` is integral for `X` integral and locally of finite type over `k`, and `S` integral. -/
theorem isIntegral_pullback {S : Scheme.{u}} (g : S ⟶ Spec (.of k)) [IsIntegral S] :
    IsIntegral (pullback f g) := by
  have key : ∀ j, Nonempty (S.affineCover.X j) →
      IsIntegral (pullback (pullback.snd f g) (S.affineCover.f j)) :=
    fun j hj => isIntegral_chart_prod f g (S.affineCover.f j) (S.affineCover.map_prop j) hj
  have hc : ∀ y, Nonempty (S.affineCover.X (S.affineCover.idx y)) := fun y =>
    ⟨(S.affineCover.covers y).choose⟩
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  obtain ⟨y0⟩ := (inferInstance : Nonempty S)
  obtain ⟨w0, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x0 y0
    (Subsingleton.elim _ _)
  have : Nonempty (pullback f g : Scheme.{u}) := ⟨w0⟩
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨irreducibleSpace_of_cover
    (fun y => Set.range (pullback.fst (pullback.snd f g) (S.affineCover.f (S.affineCover.idx y))))
    (fun y => (pullback.fst (pullback.snd f g) _).isOpenEmbedding.isOpen_range)
    (fun y => ?_) (fun w => ?_) (fun y y' => ?_), ?_⟩
  · have := key _ (hc y)
    simpa [Set.image_univ] using ((IrreducibleSpace.isIrreducible_univ _).image _
      (pullback.fst (pullback.snd f g)
        (S.affineCover.f (S.affineCover.idx y))).continuous.continuousOn).isPreirreducible
  · obtain ⟨z, hz⟩ := S.affineCover.covers (pullback.snd f g w)
    obtain ⟨w', hw', -⟩ := Scheme.Pullback.exists_preimage_pullback w z hz.symm
    exact ⟨pullback.snd f g w, w', hw'⟩
  · obtain ⟨y1, ⟨z, hz⟩, ⟨z', hz'⟩⟩ := nonempty_preirreducible_inter
      (S.affineCover.f (S.affineCover.idx y)).isOpenEmbedding.isOpen_range
      (S.affineCover.f (S.affineCover.idx y')).isOpenEmbedding.isOpen_range
      ⟨_, (S.affineCover.covers y)⟩ ⟨_, (S.affineCover.covers y')⟩
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x0 y1
      (Subsingleton.elim _ _)
    obtain ⟨u1, hu1, -⟩ := Scheme.Pullback.exists_preimage_pullback w z (hw.trans hz.symm)
    obtain ⟨u2, hu2, -⟩ := Scheme.Pullback.exists_preimage_pullback w z' (hw.trans hz'.symm)
    exact ⟨w, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
  · have : ∀ j, IsReduced ((S.affineCover.pullback₁ (pullback.snd f g)).X j) := fun j => by
      change IsReduced (pullback (pullback.snd f g) (S.affineCover.f j))
      by_cases hj : Nonempty (S.affineCover.X j)
      · have := key j hj
        infer_instance
      · have : IsEmpty (pullback (pullback.snd f g) (S.affineCover.f j) : Scheme.{u}) :=
          ⟨fun w => hj ⟨pullback.snd (pullback.snd f g) (S.affineCover.f j) w⟩⟩
        have : ∀ w : (pullback (pullback.snd f g) (S.affineCover.f j) : Scheme.{u}),
            _root_.IsReduced ((pullback (pullback.snd f g) (S.affineCover.f j)).presheaf.stalk w) :=
          fun w => isEmptyElim w
        exact isReduced_of_isReduced_stalk _
    exact IsReduced.of_openCover (𝒰 := S.affineCover.pullback₁ (pullback.snd f g))

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_PwInst =====
section

/-!
# S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it

`A^n` is proper over `k`, integral (`isIntegral_pullback`) and locally Noetherian; `A` is a
Noetherian space. The family `famP A D` is proper, and its fibre over the point with coordinates
`a0` is finite once the intersection `Zid A D a0` has finite support (`finite_fibre`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem isIntegral_Pw [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left] (n : ℕ) :
    IsIntegral (Pw A n).left := by
  induction n with
  | zero => exact (inferInstance : IsIntegral (Spec (.of k)))
  | succ n ih =>
    have := ih
    have := isProper_Pw A n
    exact isIntegral_pullback (Pw A n).hom A.hom

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectB_Pen7 =====
section

/-!
# S4-IntersectB, file Pen7: generic translates of a small configuration do not meet (L34, B4)

* `exists_empty_inter`: one cut more than the height bound empties an intersection.
* `mem_range_famP_iff`: a parameter lies in the image of the family exactly when the translated
  intersection is nonempty.
* `exists_open_empty`: if the slot-`0` support has height `< n`, generic translates of
  `X0, E 0, …, E (n-1)` have empty intersection.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section EmptyTop

variable {X : Scheme.{u}} [NoetherianSpace X]

/-- One cut more than the height bound empties the intersection. -/
theorem exists_empty_inter {α : Type*} (m : ℕ) (H : ℕ → α → Set X)
    (hHc : ∀ i a, IsClosed (H i a)) (hH : ∀ i (S : Finset X), ∃ a, ∀ t ∈ S, t ∉ H i a)
    (S0 : Finset X) (hS0 : ∀ t ∈ S0, Order.height t + 1 ≤ m) :
    ∃ a : ℕ → α, (⋃ t ∈ S0, closure {t}) ∩ (⋂ i < m, H i (a i)) = ∅ := by
  classical
  cases m with
  | zero =>
    obtain ⟨a0, -⟩ := hH 0 ∅
    refine ⟨fun _ => a0, ?_⟩
    have hS : S0 = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
      have h := hS0 t ht
      simp at h
    subst hS
    simp
  | succ m =>
    have hS0' : ∀ t ∈ S0, Order.height t ≤ m := fun t ht => by
      have h := hS0 t ht
      push_cast at h
      exact (WithTop.add_le_add_iff_right ENat.one_ne_top).mp h
    obtain ⟨a, S, hsub, hht⟩ := gp_aux m H hHc hH S0 hS0' m le_rfl
    obtain ⟨b, hb⟩ := hH m S
    refine ⟨Function.update a m b, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨hx0, hx⟩ := hx
    have hx' : x ∈ ⋂ i < m, H i (a i) := Set.mem_iInter₂.2 fun i hi => by
      have := Set.mem_iInter₂.1 hx i (Nat.lt_succ_of_lt hi)
      rwa [Function.update_of_ne (Nat.ne_of_lt hi)] at this
    have hxm : x ∈ H m b := by
      have := Set.mem_iInter₂.1 hx m (Nat.lt_succ_self m)
      rwa [Function.update_self] at this
    have hxS := hsub ⟨hx0, hx'⟩
    simp only [Set.mem_iUnion, exists_prop] at hxS
    obtain ⟨t, ht, hxt⟩ := hxS
    have h0 : Order.height t = 0 := by
      have h1 := hht t ht
      by_contra h
      have h3 : (1 : ℕ∞) + m ≤ Order.height t + m := by
        gcongr
        exact Order.one_le_iff_ne_zero.mpr h
      have h2 := h3.trans h1
      norm_cast at h2
      omega
    rw [(isClosed_singleton_of_height_eq_zero t h0).closure_eq, Set.mem_singleton_iff] at hxt
    exact hb t ht (hxt ▸ hxm)

end EmptyTop

section Empty

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- (G1) If the slot-`0` support has height `< n`, generic translates have empty intersection. -/
theorem exists_open_empty (n : ℕ) (X0 : A.left.IdealSheafData) (E : Fin n → A.left.IdealSheafData)
    (hE : ∀ j, (E j).support ≠ ⊤)
    (h0 : ∀ x ∈ (X0.support : Set A.left), Order.height x + 1 ≤ n) :
    ∃ U : Set (Pw A (n + 1)).left, IsOpen U ∧ U.Nonempty ∧
      ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1), pt (Pw A (n + 1)) c ∈ U →
        ((Zid A (Fin.cons X0 E : Fin (n + 1) → A.left.IdealSheafData)
          (fun i => c ≫ proj A (n + 1) i)).support : Set A.left) = ∅ := by
  classical
  have := noetherianSpace_left A
  have := isProper_famP A (Fin.cons X0 E : Fin (n + 1) → A.left.IdealSheafData)
  refine ⟨(Set.range (famP A (Fin.cons X0 E : Fin (n + 1) → A.left.IdealSheafData)))ᶜ,
    (Scheme.Hom.isClosedMap _).isClosed_range.isOpen_compl, ?_, fun c hc => ?_⟩
  · let H : ℕ → (𝟙_ (Over (Spec (.of k))) ⟶ A) → Set A.left := fun i a =>
      if h : i < n then (transl A a).left ⁻¹' (E ⟨i, h⟩).support else ∅
    have hHc : ∀ i a, IsClosed (H i a) := by
      intro i a
      by_cases h : i < n
      · simp only [H, dif_pos h]
        exact (E ⟨i, h⟩).support.isClosed.preimage (transl A a).left.continuous
      · simp only [H, dif_neg h]
        exact isClosed_empty
    have hH : ∀ i (S : Finset A.left), ∃ a, ∀ y ∈ S, y ∉ H i a := by
      intro i S
      by_cases h : i < n
      · have hne : ((E ⟨i, h⟩).support : Set A.left) ≠ Set.univ := fun he =>
          hE ⟨i, h⟩ (TopologicalSpace.Closeds.ext (by rw [he]; rfl))
        obtain ⟨a, ha⟩ := exists_good A S _ (E ⟨i, h⟩).support.isClosed hne
        exact ⟨a, fun y hy => by simp only [H, dif_pos h]; exact ha y hy⟩
      · exact ⟨1, fun y _ => by simp only [H, dif_neg h]; exact Set.notMem_empty y⟩
    obtain ⟨S0, hS0m, hS0⟩ := exists_finset_closure (X0.support : Set A.left) X0.support.isClosed
    obtain ⟨a, ha⟩ := exists_empty_inter n H hHc hH S0 (fun t ht => h0 t (hS0m t ht))
    let a' : Fin (n + 1) → (𝟙_ (Over (Spec (.of k))) ⟶ A) := Fin.cons 1 (fun j => a j)
    refine ⟨pt (Pw A (n + 1)) (ptOf A (n + 1) a'), fun hmem => ?_⟩
    obtain ⟨y, hy⟩ := (mem_range_famP_iff A _ _).mp hmem
    have he : (fun i => ptOf A (n + 1) a' ≫ proj A (n + 1) i) = a' :=
      funext (ptOf_proj A (n + 1) a')
    rw [he, coe_support_Zid, Set.mem_iInter] at hy
    refine (Set.eq_empty_iff_forall_notMem.mp ha) y ⟨?_, Set.mem_iInter₂.2 fun i hi => ?_⟩
    · rw [← hS0]
      simpa [a', transl_one] using hy 0
    · simp only [H, dif_pos hi]
      have h := hy (Fin.succ ⟨i, hi⟩)
      simp only [a', Fin.cons_succ, Fin.val_mk] at h
      exact h
  · by_contra hne
    exact hc ((mem_range_famP_iff A _ c).mpr (Set.nonempty_iff_ne_empty.mpr hne))

end Empty

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacSymB_Reg =====
section

/-!
# S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)

For a Dedekind domain `B` of finite type over an algebraically closed field `k` (not a field), the local ring of
`Sym^g B` at every maximal ideal is a regular local ring of dimension `g`. The maximal ideal is generated modulo `M^2`
by the `g` elementary symmetric functions of the étale coordinate (files Coord, Ker2, Poly), Nakayama gives `g`
generators, and the height chain (file Height) gives dimension `≥ g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Reg

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

omit [Algebra.FiniteType k B] in
open scoped Classical in
/-- The étale coordinate gives a surjection `k[X] → B / K_n`. -/
theorem exists_surj_coord (hB : ¬ IsField B) (a : Fin g → (B →ₐ[k] k)) (n : ℕ) :
    ∃ x : B, Function.Surjective ((Ideal.Quotient.mkₐ k (⨅ ψ ∈ Finset.univ.image a, RingHom.ker ψ ^ n)).comp
      (aeval x : k[X] →ₐ[k] B)) := by
  obtain ⟨x, hx⟩ := exists_coord hB (Finset.univ.image a)
  refine ⟨x, fun y => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ y
  obtain ⟨p, hp⟩ := hx n b
  refine ⟨p, ?_⟩
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq]
  simp only [Submodule.mem_iInf]
  intro ψ hψ
  rw [← neg_sub]
  exact neg_mem (hp ψ hψ)

end Reg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_CdOne_KumVal =====
section

/-!
# S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`

`B_M = integralClosure A M` for an intermediate field `M` of `K̄ / K`.
* `underI h w`: the prime of `B_M` under a prime `w` of `B_L` (`h : M ≤ L`), `mem_underI`, `underI_trans`;
* `val_underI`: for `L ∈ unramSet A K` (unramified over `A`), `v_{under w}(x) = v_w(x)` for `x ∈ M`;
* `log_val_mul`, `finite_log_val_ne_zero`: additivity and finite support of `w ↦ log v_w(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IsDedekindDomain RamanujanPetersson.Kummer

noncomputable section

section Gen

end Gen

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

variable {M M' L : IntermediateField K (AlgebraicClosure K)}

theorem mem_underI (h : M ≤ L) [IsDedekindDomain (integralClosure A M)] [IsDedekindDomain (integralClosure A L)]
    (w : HeightOneSpectrum (integralClosure A L)) (x : integralClosure A M) :
    x ∈ (underI A h w).asIdeal ↔ incl A K h x ∈ w.asIdeal := Iff.rfl

theorem underI_trans (h₁ : M ≤ M') (h₂ : M' ≤ L) [IsDedekindDomain (integralClosure A M)]
    [IsDedekindDomain (integralClosure A M')] [IsDedekindDomain (integralClosure A L)]
    (w : HeightOneSpectrum (integralClosure A L)) :
    underI A h₁ (underI A h₂ w) = underI A (h₁.trans h₂) w := by
  ext1
  ext x
  exact Iff.rfl

/-- **Valuations along an unramified top level**: `v_{under w}(x) = v_w(x)` for `x ∈ M ≤ L ∈ unramSet`. -/
theorem val_underI (h : M ≤ L) (hL : L ∈ unramSet A K)
    (hperf : ∀ (p : Ideal A) [p.IsMaximal], PerfectField p.ResidueField)
    [IsDedekindDomain (integralClosure A M)] [IsFractionRing (integralClosure A M) M]
    [IsDedekindDomain (integralClosure A L)] [IsFractionRing (integralClosure A L) L]
    (w : HeightOneSpectrum (integralClosure A L)) (x : M) :
    (underI A h w).valuation M x = w.valuation L (IntermediateField.inclusion h x) := by
  letI : Algebra (integralClosure A M) (integralClosure A L) := (incl A K h).toRingHom.toAlgebra
  letI : SMul (integralClosure A M) (integralClosure A L) := Algebra.toSMul
  letI : Algebra M L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : Algebra (integralClosure A M) L :=
    ((algebraMap M L).comp (algebraMap (integralClosure A M) M)).toAlgebra
  have : @IsScalarTower (integralClosure A M) M L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : @IsScalarTower (integralClosure A M) (integralClosure A L) L Algebra.toSMul Algebra.toSMul
      Algebra.toSMul := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A (integralClosure A M) (integralClosure A L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
  have : Module.IsTorsionFree (integralClosure A M) (integralClosure A L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : integralClosure A L => ((z : L) : AlgebraicClosure K)) hxy))
  have : Algebra.IsIntegral (integralClosure A M) (integralClosure A L) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := A) x).tower_top⟩
  have he : w.asIdeal.ramificationIdx (integralClosure A M) = 1 := by
    have h1 := ramificationIdx_eq_one A hL hperf w.asIdeal w.ne_bot
    rw [Ideal.ramificationIdx_tower (R := A) (w.under (integralClosure A M)).asIdeal w.asIdeal] at h1
    exact Nat.dvd_one.1 ⟨_, h1.symm.trans (mul_comm _ _)⟩
  have he' : (w.under (integralClosure A M)).asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (integralClosure A M)).ne_bot]
    exact he
  have hval := HeightOneSpectrum.valuation_liesOver L (w.under (integralClosure A M)) w x
  rw [he', pow_one] at hval
  have hu : underI A h w = w.under (integralClosure A M) := by
    ext1
    rfl
  rw [hu]
  exact hval

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumLev =====
section

/-!
# S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent

* `exists_underI_eq`: every prime of `B_M` lies under a prime of `B_L` (`M ≤ L`);
* `hgrp_dvd`: for a Kummer element `b` of a Galois extension `L/E` inside `K_U` (every `σ b / b` an `l`-th power in
  `L`, stated as `σ b = c ^ l * b`) and a finite unramified level `ML ∋ b`, every `τ ∈ Hgrp` changes the valuations of `b` by multiples of `l`;
* `constLevel_le_map`: the constant level `K(𝔽_{p^m})` lies in every `E ⊇ E₀ = constFieldU`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- Every prime of `B_M` lies under a prime of `B_L`. -/
theorem exists_underI_eq {M L : IntermediateField K (AlgebraicClosure K)} (h : M ≤ L)
    [IsDedekindDomain (integralClosure A M)] [IsDedekindDomain (integralClosure A L)]
    (P : HeightOneSpectrum (integralClosure A M)) : ∃ w, underI A h w = P := by
  letI : Algebra (integralClosure A M) (integralClosure A L) := (incl A K h).toRingHom.toAlgebra
  letI : SMul (integralClosure A M) (integralClosure A L) := Algebra.toSMul
  have : IsScalarTower A (integralClosure A M) (integralClosure A L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
  have : Module.IsTorsionFree (integralClosure A M) (integralClosure A L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : integralClosure A L => ((z : L) : AlgebraicClosure K)) hxy))
  have : Algebra.IsIntegral (integralClosure A M) (integralClosure A L) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := A) x).tower_top⟩
  obtain ⟨w, hw⟩ := PicDescent.exists_under_eq (A := integralClosure A M) (B := integralClosure A L) P
  refine ⟨w, ?_⟩
  rw [← hw]
  ext1
  rfl

end

end RamanujanPetersson.CdOne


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

variable {P Q : Type} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  (ρ : Representation k Gf P) (σ : Representation k Gf Q)

theorem coinvProd_mk_tmul (x : P × Q) (m : M) :
    coinvProd τ ρ σ (Coinvariants.mk _ (x ⊗ₜ m)) =
      (Coinvariants.mk _ (x.1 ⊗ₜ m), Coinvariants.mk _ (x.2 ⊗ₜ m)) := rfl

end Prod

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (σ : ∀ i, Representation k Gf (V i))

/-- The `i`-th inclusion as an intertwining map. -/
def singleI (i : ι) : IntertwiningMap (σ i) (repPi σ) :=
  ⟨LinearMap.single k V i, fun g => LinearMap.ext fun v => funext fun j => by
    by_cases h : j = i
    · subst h
      simp [repPi_apply]
    · simp [repPi_apply, Pi.single_eq_of_ne h]⟩

theorem singleI_apply (i : ι) (v : V i) : singleI σ i v = Pi.single i v := rfl

/-- Inverse map of `coinvPi`. -/
def piInv : (∀ i, Coinvariants ((σ i).tprod τ)) →ₗ[k] Coinvariants ((repPi σ).tprod τ) :=
  ∑ i, Coinvariants.map _ _ ((singleI σ i).rTensor τ) ∘ₗ LinearMap.proj i

theorem piInv_apply (y : ∀ i, Coinvariants ((σ i).tprod τ)) :
    piInv τ σ y = ∑ i, Coinvariants.map _ _ ((singleI σ i).rTensor τ) (y i) := by
  simp only [piInv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem piInv_single (i : ι) (y : Coinvariants ((σ i).tprod τ)) :
    piInv τ σ (Pi.single i y) = Coinvariants.map _ _ ((singleI σ i).rTensor τ) y := by
  rw [piInv_apply, Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, map_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

end Pi

end Gen

section Right

variable (k : Type) [CommRing k] (Gf : Type) [Group Gf]

variable {k Gf}

variable {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M)

/-- `(k[Gf] ⊗ M)_{Gf} ≃ M`, `⟦a ⊗ m⟧ ↦ a · m`. -/
def coinvA : Coinvariants ((rRep k Gf).tprod τ) ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift _ (TensorProduct.lift τ.asAlgebraHom.toLinearMap) (lift_rRep_inv τ))
    (Coinvariants.mk _ ∘ₗ TensorProduct.mk k (MonoidAlgebra k Gf) M 1)
    (LinearMap.ext fun m => by
      show τ.asAlgebraHom 1 m = m
      rw [map_one, Module.End.one_apply])
    (Coinvariants.hom_ext (TensorProduct.ext' fun a m => by
      show Coinvariants.mk _ ((1 : MonoidAlgebra k Gf) ⊗ₜ τ.asAlgebraHom a m) = Coinvariants.mk _ (a ⊗ₜ m)
      rw [← mk_mul_tmul, one_mul]))

theorem coinvA_mk_tmul (a : MonoidAlgebra k Gf) (m : M) :
    coinvA τ (Coinvariants.mk _ (a ⊗ₜ m)) = τ.asAlgebraHom a m := rfl

theorem coinvA_symm_apply (m : M) :
    (coinvA τ).symm m = Coinvariants.mk _ ((1 : MonoidAlgebra k Gf) ⊗ₜ m) := rfl

end Right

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type}

theorem isProj_rho1 [Fintype Gf] (hE : IsProj (eRep (Λ := Λ) π Γ)) :
    IsProj (rho1 Λ π Γ S) :=
  isProj_prod hE (isProj_pi fun _ => isProj_rRep)

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_HattoriStallings_Complex =====
section

/-!
# Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)

A bounded complex of projective `R[G]`-modules is a family `ρ i : Representation R G (P i)`
(`i ∈ ℕ`, only `i ≤ N` matters) with equivariant differentials `d i : P i → P (i+1)`.
The Lefschetz number of an endomorphism `φ` is the alternating sum of Hattori–Stallings traces
`lefschetz ρ N φ = ∑_{i ≤ N} (-1)^i hs (φ i)`.

* `lefschetz_sub_eq`, `lefschetz_homotopy`: homotopic maps have the same Lefschetz number.
* `lefschetz_eq_zero_of_contractible`: contractible complexes have Lefschetz number `0`.
* `lefschetz_ses`: additivity on termwise short exact sequences of complexes.
* `lefschetz_coinv`: the twisted trace formula for complexes (SGA 4½ *Rapport*).
* `lefschetz_baseChange`: compatibility with base change (reduction mod `ℓ^m`).
* `lefschetz_trace_inv_comp`, `lefschetz_trace`: `∑ (-1)^i Tr (γ⁻¹ ∘ φ i) = |Z(γ)| · L(φ)[γ]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section Complex

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : ℕ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ i, Module.Free R (P i)] [∀ i, Module.Finite R (P i)]

/-- The Lefschetz number (alternating Hattori–Stallings trace) of an endomorphism `φ` of the
complex `P 0 → ⋯ → P N`. -/
noncomputable def lefschetz (ρ : ∀ i, Representation R G (P i)) (N : ℕ) (φ : ∀ i, P i →ₗ[R] P i) :
    ConjClasses G → R :=
  ∑ i ∈ Finset.range (N + 1), ((-1 : R) ^ i) • hs (ρ i) (φ i)

end Complex

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_CdOne_KumMain =====
section

/-!
# S4-PD (3)(iii)(K), main: the Kummer-closure property of `K_U / E₀` from the divisibility of `Pic(V̄)`

* `PicDivU A K p l`: **`Pic(V̄)` is `l`-divisible at every finite level** -- for every finite `M ≤ K_U` and every
  divisor `D` of `B_M` (finite support), after a constant extension `M·𝔽_{p^m}` some `a ≠ 0` has
  `D + div(a) ≡ 0 mod l`. This is the explicit hypothesis of S4-PD item (3) (discharged by S4-CoreB).
* `kumClosure_of_picDiv`: `PicDivU` gives `KumClosure l E₀ K_U` for `E₀ = constFieldU`: a Kummer element `b` of a
  finite Galois `L/E` becomes an `l`-th power in `K_U` after multiplying by some `a ∈ E^×`.
  Proof: `D(P) = v_{w(P)}(b)` on `B_{ML ∩ E}` is well defined mod `l` (`orbit_dvd`, `hgrp_dvd`); `PicDivU` gives `a`;
  then `a·b` has `l`-divisible valuations on `ML·𝔽_{p^m}` (`val_underI`) and `root_mem_maxUnram_of_dvd` applies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

/-- **`Pic(V̄)/l = 0` at every finite level `M ≤ K_U`**: every divisor `D` of `B_M` becomes, after a constant
extension `M·𝔽_{p^m}`, congruent mod `l` to a principal divisor `-div(a)`. -/
def PicDivU (A K : Type) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (l : ℕ) : Prop :=
  ∀ M : IntermediateField K (AlgebraicClosure K), FiniteDimensional K M → M ≤ maxUnram A K →
    ∀ [IsDedekindDomain (integralClosure A M)] [IsFractionRing (integralClosure A M) M]
      (D : HeightOneSpectrum (integralClosure A M) → ℤ), (Function.support D).Finite →
    ∃ m : ℕ, 0 < m ∧ ∃ a : ↥(M ⊔ constLevel K p m), a ≠ 0 ∧
      ∀ [IsDedekindDomain (integralClosure A ↥(M ⊔ constLevel K p m))]
        [IsFractionRing (integralClosure A ↥(M ⊔ constLevel K p m)) ↥(M ⊔ constLevel K p m)]
        (w : HeightOneSpectrum (integralClosure A ↥(M ⊔ constLevel K p m))),
        (l : ℤ) ∣ D (underI A (le_sup_left : M ≤ M ⊔ constLevel K p m) w) +
          WithZero.log (w.valuation (↥(M ⊔ constLevel K p m)) a)

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_Swan_GlobV =====
section

/-!
# S4-Swan (K2), part 13: the `P`-adic additive valuation and the local data of an inertia group

For a Dedekind domain `S` with fraction field `L` and a height-one prime `P`, `adicAdd P` is the `P`-adic
valuation of `L` as an `AddValuation L (WithTop ℤ)` (`-log` of Mathlib's multiplicative `P.valuation L`).
It has a uniformizer, integral elements are approximated by elements of `S` modulo `P`, and it is invariant
under every automorphism of `S` (compatibly extended to `L`) that stabilizes `P`.

If a finite group `G` is a Galois group for `S / R` (`IsGaloisGroup G R S`) and `S ⧸ P` is finite, every element
of `S` is congruent mod `P` to an element fixed by the inertia group `I = P.inertia G` (the residue field
extension of `S` over `S^I` is trivial: `card_stabilizer_eq_card_inertia_mul_finrank` with stabilizer = inertia
= `I`). Hence `(I, L, adicAdd P)` is local data (`inertiaLocData`), so `Swan.LocData.ramFn` applies.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.Swan

section AdicAdd

section Smul

end Smul

end AdicAdd

section Residue

end Residue

section Inertia

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)]

include R in
/-- The inertia group of `Q` acting on `L` with the `Q`-adic valuation is local data. -/
def inertiaLocData : LocData (Q.asIdeal.inertia G) L where
  v := adicAdd Q
  v_smul σ x := adicAdd_smul Q hc (σ : G)
    (MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer Q.asIdeal σ.2)) x
  faithful σ hσ := by
    have : FaithfulSMul G S := IsGaloisGroup.faithful R
    apply Subtype.ext
    show (σ : G) = 1
    apply eq_of_smul_eq_smul (α := S)
    intro s
    apply IsFractionRing.injective S L
    rw [one_smul, ← hc]
    exact hσ (algebraMap S L s)
  ϖ := Classical.choose (exists_adicAdd_eq_one L Q)
  v_ϖ := Classical.choose_spec (exists_adicAdd_eq_one L Q)
  res x hx := by
    obtain ⟨r, hr⟩ := exists_one_le_adicAdd_sub Q hx
    obtain ⟨a, ha, hra⟩ := exists_inertia_fixed_sub_mem (R := R) (G := G) Q.asIdeal r
    refine ⟨algebraMap S L a, fun σ => ?_, ?_⟩
    · show (σ : G) • algebraMap S L a = _
      rw [hc, ha σ σ.2]
    · have h2 : (1 : WithTop ℤ) ≤ adicAdd Q (algebraMap S L r - algebraMap S L a) := by
        rw [← map_sub]
        exact (one_le_adicAdd_algebraMap_iff Q (r - a)).2 hra
      have e : x - algebraMap S L a =
          (x - algebraMap S L r) + (algebraMap S L r - algebraMap S L a) := by ring
      rw [e]
      exact le_trans (le_min hr h2) ((adicAdd Q).map_add _ _)

theorem inertiaLocData_v : (inertiaLocData (R := R) hc Q).v = adicAdd Q := rfl

end Inertia

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Cone_ResOrb =====
section

/-!
# S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate

Any chart `(A, K, R0)` and a finite level `L ≤ K_U`.
* `smul_inclU_of_fix`, `comap_smul_of_fix`: `Gal(K_U/L)` fixes `B_L`, so conjugate primes have the same trace on `B_L`.
* `exists_fix_smul`: `Gal(K_U/L)` is transitive on the primes of the pro-chart over one prime of `B_L` (profinite).
* `exists_fix_stab`: the stabilizer of `Q` in `Gal(K_U/L)` surjects onto the ring automorphisms of `B ⧸ Q` fixing `B_L`.
* `exists_geo_fix_smul`: if `L ⊇ K(𝔽_{p^k})` and `y ^ (p^k) ≡ y` on `B_L` modulo `Q` (the residue field of `L` at `Q`
  is `𝔽_{p^k}`), two boundary-type primes over the same prime of `B_L` are conjugate under `π₁^geo ∩ Gal(K_U/L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section AbsStab

end AbsStab

section AbsStabFix

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
  (H : Subgroup G) [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]

/-- `exists_stab_mem` with `A' = B^H`. -/
theorem exists_stab_mem_fix {R0 : Type*} [CommRing R0] [Algebra R0 B] [SMulCommClass G R0 B]
    (P : Ideal B) [P.IsPrime] (eR : (B ⧸ P) ≃+* (B ⧸ P))
    (heR : ∀ b : B, (∀ h ∈ H, h • b = b) → eR (Ideal.Quotient.mk P b) = Ideal.Quotient.mk P b) :
    ∃ h ∈ H, h • P = P ∧ ∀ b : B, Ideal.Quotient.mk P (h • b) = eR (Ideal.Quotient.mk P b) := by
  haveI : Algebra.IsInvariant (FixedPoints.subalgebra R0 B H) B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨h, hh, hh'⟩ := exists_stab_mem (A' := FixedPoints.subalgebra R0 B H) H P eR
    (fun a => heR (a : B) fun σ hσ => (a.2 : ∀ g : H, g • (a : B) = a) ⟨σ, hσ⟩)
  exact ⟨h, h.2, hh, hh'⟩

end AbsStabFix

section Chart

end Chart

end

end Residue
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

variable {S S' : Type*} [CommRing S] [IsDedekindDomain S] [CommRing S'] [IsDedekindDomain S']

theorem intValuation_equiv' (e : S ≃+* S') (P : HeightOneSpectrum S) (r : S) :
    (HeightOneSpectrum.equivOfRingEquiv e P).intValuation (e r) = P.intValuation r := by
  refine ZetaSB.eq_of_forall_le_exp_neg_iff (HeightOneSpectrum.intValuation_le_one _ _)
    (HeightOneSpectrum.intValuation_le_one _ _) fun n => ?_
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    mem_equiv_pow_iff']

variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K] [Algebra S' K] [IsFractionRing S' K]

/-- Valuations are transported along a ring isomorphism compatible with the maps to `K`. -/
theorem valuation_equiv' (e : S ≃+* S') (he : ∀ r : S, algebraMap S' K (e r) = algebraMap S K r)
    (P : HeightOneSpectrum S) (f : K) :
    (HeightOneSpectrum.equivOfRingEquiv e P).valuation K f = P.valuation K f := by
  have h1 : ∀ r : S, (HeightOneSpectrum.equivOfRingEquiv e P).valuation K (algebraMap S K r) =
      P.valuation K (algebraMap S K r) := fun r => by
    conv_lhs => rw [← he r]
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      intValuation_equiv']
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) f
  rw [map_div₀, map_div₀, h1, h1]

end Transport

section Level

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ExDef =====
section

/-!
# S4-PD (4), E4X part 1: the divisibility hypothesis for boundary divisors, and Kummer roots from it

* `PicDivX A K R0 p N`: **`Pic⁰(X̄)` is `N`-divisible on boundary divisors** -- for every finite level `M ≤ K_U`
  whose boundary residue fields all have the same size and every boundary divisor `D` of `M` with `Σ D = 0`
  (degree `0`), after a constant extension `M·𝔽_{p^m}` some `a ≠ 0` has `N ∣ v_y(a)` at every finite place `y`
  and `D + div(a) ≡ 0 mod N` at the boundary. Explicit hypothesis of S4-PD item (4) (discharged downstream by
  S4-CoreB, like `CdOne.PicDivU`).
* `exists_root_picDivX`: from `PicDivX`, a unit `α ∈ K_U` with `α ^ N ∈ M ⊔ K(𝔽_{p^(e k)})` for every constant level
  `M ⊔ K(𝔽_{p^(e k)}) ⊇ L·𝔽_{p^m}`, whose boundary valuations are `-D mod N` (Kummer unramified criterion + valuations
  along constant extensions).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CdOne TameInertia IsDedekindDomain

noncomputable section

/-- **`Pic⁰(X̄)/N = 0` on boundary divisors**: at every finite level `M ≤ K_U` whose boundary residue fields all have
`r` elements, every boundary divisor `D` with `Σ D = 0` becomes, after a constant extension `M·𝔽_{p^m}`, congruent
mod `N` to `-div(a)` for some `a ≠ 0` whose finite valuations are all divisible by `N`. -/
def PicDivX (A K R0 : Type) [CommRing A] [Field K] [Algebra A K] [CommRing R0] [IsDedekindDomain R0]
    [Algebra R0 K] [IsFractionRing R0 K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ) : Prop :=
  ∀ M : IntermediateField K (AlgebraicClosure K), FiniteDimensional K M → M ≤ maxUnram A K →
    ∀ [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M] (r : ℕ),
    (∀ w : HeightOneSpectrum (integralClosure R0 M), Nat.card (integralClosure R0 M ⧸ w.asIdeal) = r) →
    ∀ D : HeightOneSpectrum (integralClosure R0 M) → ℤ, (Function.support D).Finite → ∑ᶠ w, D w = 0 →
    ∃ m : ℕ, 0 < m ∧ ∃ a : ↥(M ⊔ constLevel K p m), a ≠ 0 ∧
      (∀ [IsDedekindDomain (integralClosure A ↥(M ⊔ constLevel K p m))]
        [IsFractionRing (integralClosure A ↥(M ⊔ constLevel K p m)) ↥(M ⊔ constLevel K p m)]
        (y : HeightOneSpectrum (integralClosure A ↥(M ⊔ constLevel K p m))),
        (N : ℤ) ∣ WithZero.log (y.valuation ↥(M ⊔ constLevel K p m) a)) ∧
      ∀ [IsDedekindDomain (integralClosure R0 ↥(M ⊔ constLevel K p m))]
        [IsFractionRing (integralClosure R0 ↥(M ⊔ constLevel K p m)) ↥(M ⊔ constLevel K p m)]
        (w : HeightOneSpectrum (integralClosure R0 ↥(M ⊔ constLevel K p m))),
        (N : ℤ) ∣ D (underI R0 (le_sup_left : M ≤ M ⊔ constLevel K p m) w) +
          WithZero.log (w.valuation ↥(M ⊔ constLevel K p m) a)

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobP =====
section

/-!
# S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level

For a morphism of Galois covers `f : CoverHom C C'` with function fields `L ⊆ L'` (compatible with `f`), the
infinity charts form a tower `O_∞ → infChart L → infChart L'` (`infChartAlg`), every place `Q'` of `L'` over `∞`
lies over the place `underInf Q'` of `L`, and the inertia local data at the two places form a `LocData.Tower`
along `f.grpHom` (`infTower`, from `GlobS.inertiaTower`). Hence (`swanInf_comp`, `allBrkInf_comp`):

* `Sw_{Q'}(ρ ∘ f) = Sw_{Q' ∩ L}(ρ)` for every representation `ρ` of the cover group of `C`;
* `ρ ∘ f` has all breaks `x` at `Q'` iff `ρ` has all breaks `x` at `Q' ∩ L` (Herbrand's theorem).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace Swan.LocData

end Swan.LocData

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ChartMap

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L L' : Type) [Field L] [Field L']
  [Algebra (RatFunc Fq) L] [Algebra (RatFunc Fq) L'] [Algebra L L'] [IsScalarTower (RatFunc Fq) L L']

theorem infChartMap_coe (x : infChart Fq L) : (infChartMap Fq L L' x : L') = algebraMap L L' x := rfl

end ChartMap

section Action

end Action

section Level

end Level

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_EtOrth_FovLine =====
section

/-!
# S4-EtOrth, part 10: FOV-LINE

On `A^1_T × A^1_s` (`pullback (A1.toSpecK K) (A1.toSpecK K)`, first factor `T`, second `s`), for `P l ∈ K[T]` and
`M` lisse on `A^1_T` with free closed stalks of positive finite rank,
`lineSh P l M := swap^* (L_psi(P(T) + s·l(T)) ⊗ pr_T^* M)` (the FOV-REL sheaf `fovSh` over `S = A^1_T`, transported by
the swap of the product compactification). Given `LpsiLin` (COUNT, `N = 1`):
* `isZero_rshriek_zero_line`: `R^0 pr_s! lineSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse sheaf on `A^1`);
* `subsingleton_hc_line`: `H^n_c(A^1 × A^1, lineSh) = 0` for `n < 2` (FOV-REL + swap);
* **`fovLine`**: `H^0_c(A^1_s, R^1 pr_s! lineSh) = 0` (LOW1).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtLeray Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]

omit [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ] in
theorem isLisse_lineSh (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)) (hMl : IsLisse Λ M) :
    IsLisse Λ (lineSh Fq K Λ ψ P l' M) :=
  IsLisse.pull _ (IsLisse.tens (isLisse_Lpsi Fq Λ ψ _ _ _) (IsLisse.pull _ hMl))

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineFam =====
section

/-!
# S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`

* `liftT Q` (the function `Q(T)` on `A¹_T × S`), `famSh Fn M := L_ψ(Fn) ⊗ pr_T^* M`;
* `lineMap_fst`, `lineMap_snd`, `lineMap_ι`: `1 × g` on coordinates;
* **`lineFamIso`**: `(1 × g)^* famSh Fn M ≅ lineSh P l M` when `(1 × g)^* Fn = P(T) + s·l(T)`;
* **`fovLine_fam`**: `H⁰_c(A¹_s, g^* R¹ pr_! famSh Fn M) = 0` under that hypothesis;
* `famFn P₀ Q₁ Q₂ z₁ z₂ := P₀(T) + z₁·Q₁(T) + z₂·Q₂(T)` and **`fovLine_famFn`**: the line hypothesis for every line
  `g` with `g^* z_i = a_i + s·b_i` (instances (a), (b) take `P₀ = T^N`, `Q₁ = T`, `Q₂ = T^2` or `T^3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

section Coord

end Coord

section Swap

end Swap

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

/-- **`(1 × g)^*` of a family sheaf**: `(1 × g)^* (L_ψ(Fn) ⊗ pr_T^* M) ≅ lineSh P l M` when
`(1 × g)^* Fn = P(T) + s·l(T)`. -/
def lineFamIso (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : EtSh Λ (A1 K)) (P l' : Γ(A1 K, ⊤))
    (hFn : (lineMap K gS g hg).appTop.hom Fn =
      (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom (linP K (A1.toSpecK K) P l')) :
    (pull (lineMap K gS g hg) Λ).obj (famSh Fq K Λ ψ gS Fn M) ≅ lineSh Fq K Λ ψ P l' M :=
  pullTensIsoGen Λ (lineMap K gS g hg) _ _ ≪≫
    tensorIso
      (pullLpsiIso Fq Λ ψ (lineMap K gS g hg) (ιP Fq K gS) Fn ≪≫
        lpsiCongr Fq Λ ψ (lineMap_ι Fq K gS g hg) hFn ≪≫
        (pullLpsiIso Fq Λ ψ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom (ιP Fq K (A1.toSpecK K))
          (linP K (A1.toSpecK K) P l')).symm)
      (((pullCompIso Λ (lineMap K gS g hg) (pullback.fst (A1.toSpecK K) gS)).app M).symm ≪≫
        (pullCongr Λ (lineMap_fst_swap K gS g hg)).app M ≪≫
        (pullCompIso Λ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom
          (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).app M) ≪≫
    (pullTensIsoGen Λ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom _ _).symm

end Fam

section Line

end Line

end RamanujanPetersson.EtOrth

end

end


