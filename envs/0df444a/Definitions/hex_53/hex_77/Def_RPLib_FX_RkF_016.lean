-- Prove2me | Definitions.hex_53.hex_77.Def_RPLib_FX_RkF_016
-- name    : RPLib_FX_RkF_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T00:02:26.284285+00:00
-- url     : https://prove2.me/theorems/5377ad03-c335-54e4-9de7-2e276fe74c38
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 016
-- statement:
--   File 016 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
--   * `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
--   * `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
--   * `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_72.hex_11.Def_RPLib_FX_RkF_009
import Definitions.hex_4f.hex_ad.Def_RPLib_FX_RkF_010
import Definitions.hex_c0.hex_f5.Def_RPLib_FX_RkF_012
import Definitions.hex_fd.hex_3d.Def_RPLib_FX_RkF_014

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 016

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
* `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
* `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
* `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B3_Frob =====
section

/-!
# S4-EtArith-B3 (b) FROB and the geometric part

`B` a quotient of `A` (`algebraMap A B` onto), `w : O_A → O_B` with `IsPullPt w`, `i_* = iStar w hw`.
* **`isFrobAt_iStar`**: a Frobenius `F` at `M' ⊂ O_B` over `m ⊂ B` goes to the Frobenius at `w⁻¹ M'` over
  `m ∩ A` (`#(A/(m ∩ A)) = #(B/m)`, `card_quot_comap`);
* **`isConj_iStar_of_isFrobAt`**: every Frobenius of `π₁(A)` at a prime over `m ∩ A` is conjugate to `i_* F`;
* `isFrobPt_iStar`: the same for `Lefschetz.IsFrobPt` (points `u : B → Ω` pull back to `u ∘ (A → B)`);
* **`iStar_mem_pi1geo`**: `i_*(π₁geo(C)) ⊆ π₁geo(A)` (`q = p^e`, `e > 0`, `char K = p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz

section Frob

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- **`i_*(π₁geo(C)) ⊆ π₁geo(A)`**: a constant `x` of `K_U` and `y = i_* σ x` have `w`-images equal, and
`d = y - x` has `d ^ (q ^ n) = d`, so `d ≠ 0` would make `w d` a unit. -/
theorem iStar_mem_pi1geo {p e : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e) {σ : Pi1 B L}
    (hσ : σ ∈ pi1geo B L (p ^ e)) : iStar w hw σ ∈ pi1geo A K (p ^ e) := by
  rw [mem_pi1geo]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := hx
  haveI : CharP (maxUnram A K) p := charP_of_injective_algebraMap (algebraMap K (maxUnram A K)).injective p
  set N : ℕ := (p ^ e) ^ n with hN
  have hN1 : 1 < N := Nat.one_lt_pow hn.ne' (Nat.one_lt_pow he.ne' hp.out.one_lt)
  have hxi : IsIntegral A x := by
    refine ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_X, hxn, sub_self]
  let b : proChart A K A := ⟨x, hxi⟩
  have hbN : b ^ N = b := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hxn)
  have hwb : w (iStar w hw σ • b) = w b := by
    rw [iStar_spec]
    apply Subtype.ext
    show σ ((w b : proChart B L B) : maxUnram B L) = (w b : maxUnram B L)
    apply hσ
    refine ⟨n, hn, ?_⟩
    show ((w b : proChart B L B) : maxUnram B L) ^ N = (w b : maxUnram B L)
    rw [← SubmonoidClass.coe_pow, ← map_pow, hbN]
  by_contra hne
  set d : maxUnram A K := iStar w hw σ x - x with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hNp : N = p ^ (e * n) := by rw [hN, ← pow_mul]
  have hdN : d ^ N = d := by
    rw [hd, hNp, sub_pow_char_pow, ← hNp, ← map_pow, hxn]
  have hd1 : d ^ (N - 1) = 1 := by
    have h2 : d ^ (N - 1) * d = 1 * d := by
      rw [← pow_succ, Nat.sub_add_cancel hN1.le, one_mul, hdN]
    exact mul_right_cancel₀ hd0 h2
  have hD1 : (iStar w hw σ • b - b) ^ (N - 1) = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hd1
  have hw1 := congrArg w hD1
  rw [map_pow, map_sub, hwb, sub_self, map_one, zero_pow (by omega)] at hw1
  exact zero_ne_one hw1

end Frob

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_FibBound_B_O3b =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`

`DM = S_M ⧸ ptM` sits in `Ω = maxUnram B L` in two ways: `psi1` and `psi2 g`. Make `Ω` a `DM`-algebra by `psi1`
and `K̄_L := AlgebraicClosure L` a `DM`-algebra by `psi2 g`. `Ω` is algebraic over `DM` (`exists_poly_psi1`). So
`IsAlgClosed.lift` gives a `DM`-algebra map `λ : Ω → K̄_L` with `λ ∘ psi1 = psi2 g`. It fixes `B`, hence `L`, so
it is an `L`-embedding. Restricting to the normal `Ω/L` (`AlgHom.restrictNormal'`) gives `σ ∈ π₁(B)` with
`σ (w (jPt y)) = w (jPt (g • y))`.

* `algHomOfAgree` (generic): an `R`-algebra map that agrees with `algebraMap` on `L` is an `L`-algebra map.
* **`exists_sigma`**: O3' with the extra hypothesis `A → B` onto.
* `O3sStmt` (O3' with `Function.Surjective (algebraMap A B)`), **`o3s_holds : O3sStmt`**.
* **`surjective_of_stab_s`**: if every `g ∈ Gal(M/K)` fixes `ptM`, then `res_M ∘ i_* : π₁(B) → Gal(M/K)` is onto
  (`h = res (i_* σ)` agrees with `g` modulo `ptM`, so `g⁻¹ h` is inertia, trivial by unramifiedness).

The hypothesis `A → B` onto is used only in `exists_poly_psi1` (algebraicity of `Ω` over the image of `DM`); in the
one use (the line `X₀ = s0·X₁`) it is `slopeHom_surjective` (DVR).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

section Generic

end Generic

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (M : IntermediateField K (AlgebraicClosure K)) (hMU : M ≤ maxUnram A K)
-- variable block copied from Def_RP_FibBound_B_Pi.lean

variable [FiniteDimensional K M] [IsGalois K M]

include hw in
/-- **Full decomposition group gives surjectivity of `res_M ∘ i_*`** (surjective `A → B`). -/
theorem surjective_of_stab_s (hsurj : Function.Surjective (algebraMap A B)) (hU : IsUnramifiedSub A K M)
    (hstab : ∀ g : M ≃ₐ[K] M, g • ptM w M hMU = ptM w M hMU) :
    Function.Surjective ((resPt A K hMU).comp (iStar w hw)) := by
  intro g
  obtain ⟨σ, hσ⟩ := exists_sigma w hw M hMU hsurj g (hstab g)
  refine ⟨σ, ?_⟩
  have key : ∀ y, resPt A K hMU (iStar w hw σ) • y - g • y ∈ ptM w M hMU := by
    intro y
    rw [ptM, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_sub, jPt_smul, iStar_spec, hσ, sub_self]
    -- from Def_RP_Lefschetz_PtPro.lean (`jPt_smul`), Def_RP_EtArith_B3_Act.lean (`iStar_spec`)
  have hinert : g⁻¹ * resPt A K hMU (iStar w hw σ) ∈ (ptM w M hMU).inertia (M ≃ₐ[K] M) := by
    refine AddSubgroup.mem_inertia.2 fun y => ?_ -- as in Def_RP_EtArith_B3_SepL.lean (`inertia_S_eq_bot`)
    have h1 := key y
    rw [← hstab g] at h1
    have h2 := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h1
    rwa [smul_sub, inv_smul_smul, ← mul_smul] at h2
  rw [hU _ (ptM_isPrime w M hMU), Subgroup.mem_bot, inv_mul_eq_one] at hinert -- from Def_RP_GalCover.lean
  exact hinert.symm

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Main2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line**, geometric form

Assembly of the unit: O1 by `o1_holds`, O2 by `o2_holds`, O5 by `o5_holds` (O5c), O6 by `o6_holds`, and the
decomposition-group step by `surjective_of_stab_s` (O3b), which needs `A → B` onto: here `A → B` is
`slopeHom K s0`, onto by `slopeHom_surjective` (DVR).

For `K` algebraically closed, `A2 K = K[X₀,X₁]`, and `M / Frac(A2 K)` finite Galois, unramified over `A2 K`, with
`M ≤ maxUnram`:
* **`surjective_resPt_iStar_main`**: on a good slope `s0`, for every pull point `w` of the line, `res_M ∘ i_*` is onto;
* **`goodLine_main`**: a good slope exists. **`goodLine_const_main`**: over `K = k̄` one exists defined over a finite field;
* `exists_pullPt_line2`: the line has pull points; `frob_line2`: Frobenius elements transport along the line.

The form over a finite field (line over `k'`, images of `π₁^geo`) is in Def_RP_FibBound_B_Arith.lean.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

attribute [local instance] RingHom.ker_isPrime
-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps)

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

variable {K : Type} [Field K] [IsAlgClosed K]

-- `locSub` from Def_RP_FibBound_B_Loc.lean, `slopeHom` from Def_RP_FibBound_B_Slope.lean

  -- pattern from Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

/-- **On a good slope, `res_M ∘ i_*` is onto, for every pull point of the line**. Hypotheses `G`, `θ`, `hθ`, `hs` are the good-slope data that `goodLine_main` constructs. -/
theorem surjective_resPt_iStar_main (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))
    [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M] (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (hMU : M ≤ maxUnram (A2 K) (FK2 K)) (G : GoodGen K (Module.finrank (FK2 K) M))
    (θ : integralClosure (A2 K) M) (hθ : aeval θ G.P = 0) (hn : 0 < Module.finrank (FK2 K) M) (s0 : K)
    (hs : NoPMF (Qs0 G.P s0)) [Algebra (A2 K) K[X]] (hAB : algebraMap (A2 K) K[X] = slopeHom K s0)
    (w : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hw : IsPullPt w) :
    Function.Surjective ((resPt (A2 K) (FK2 K) hMU).comp (iStar w hw)) := by
  -- from Def_RP_Lefschetz_PtPro.lean (`resPt`), Def_RP_EtArith_B3_Act.lean (`iStar`, `IsPullPt`)
  have hdeg : 0 < G.P.natDegree := by rw [G.natDegree_eq]; exact hn
  have hP' : (ptM w M hMU).comap (algebraMap (A2 K) (integralClosure (A2 K) M)) =
      RingHom.ker (slopeHom K s0) := by
    rw [comap_ptM w hw M hMU, hAB] -- from Def_RP_FibBound_B_Pi.lean
  obtain ⟨Q, hQmax, hQlies, hQc⟩ :=
    o6_holds M K[X] (slopeHom K s0) (ptM w M hMU) (ptM_isPrime w M hMU) hP' -- from Def_RP_FibBound_B_O6.lean
  have := hQmax
  have := hQlies
  have : (pLoc (RpLine2 s0) (slopeHom K s0)).IsMaximal := pLoc_isMaximal (RpLine2 s0) (slopeHom K s0)
  have hirr : Irreducible (((G.P.map (algebraMap (A2 K) (RpLine2 s0))).map
      (Ideal.Quotient.mk (pLoc (RpLine2 s0) (slopeHom K s0))))) :=
    irreducible_reduction (L := RatFunc K) (RpLine2 s0) (slopeHom K s0) G.P G.monic hdeg
      (noPMF_of_irreducible (irreducible_Qs0_ratFunc G.monic hdeg hs))
    -- from Def_RP_FibBound_B_Res.lean (`irreducible_reduction`), Def_RP_FibBound_B_Fin.lean (`irreducible_Qs0_ratFunc`)
  have hst : MulAction.stabilizer (M ≃ₐ[FK2 K] M) Q = ⊤ :=
    stabilizer_eq_top_S M (RpLine2 s0) (pLoc (RpLine2 s0) (slopeHom K s0)) Q G.P G.monic G.natDegree_eq.symm.le
      θ hθ hirr -- from Def_RP_FibBound_B_Dec.lean
  have hsurj : Function.Surjective (algebraMap (A2 K) K[X]) := by
    rw [hAB]
    exact slopeHom_surjective K s0 -- from Def_RP_FibBound_B_DVR.lean
  refine surjective_of_stab_s w hw M hMU hsurj hU fun g => ?_ -- from Def_RP_FibBound_B_O3b.lean
  rw [← hQc]
  exact smul_comap_eq_of_stab_top M (RpLine2 s0) hst g -- from Def_RP_FibBound_B_Loc.lean

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_SpaceFill_A_Norm =====
section

/-!
# S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`

For a pull point `w` (B3) and `ρ : π₁(A) → G_f`:
* `map_iStar_geo_le`: `ρ i_*(π₁^geo(B)) ≤ ρ(π₁^geo(A))` (B3 `iStar_mem_pi1geo`);
* `inv_conj_mem_geoB`, `inv_conj_mem_geoA`: `ρ i_*(π₁(B))` normalises `ρ i_*(π₁^geo(B))` and
  `ρ(π₁^geo(A))` (`pi1geo_normal`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB3

section Norm

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

theorem map_iStar_geo_le {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) {Gf : Type} [Group Gf]
    (ρ : Pi1 A K →* Gf) : (pi1geo B L (p ^ e)).map (ρ.comp (iStar w hw)) ≤ (pi1geo A K (p ^ e)).map ρ := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨iStar w hw σ, iStar_mem_pi1geo w hw he hσ, rfl⟩
  -- from Def_RP_EtArith_B3_Frob.lean

end Norm

end RamanujanPetersson.SpaceFillA

end


end


