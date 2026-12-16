-- Prove2me | Definitions.hex_33.hex_9a.Def_RPLib_FX_FibB_002
-- name    : RPLib_FX_FibB_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T16:51:10.284474+00:00
-- url     : https://prove2.me/theorems/339a2c3f-0d85-56b0-8141-9c217bde006c
-- title:
--   A good line in the affine plane, library file 002
-- statement:
--   File 002 of the library for the good line in the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--   * `S4.Def_RP_FibBound_B_Trans`: S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`
--   * `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
--   * `S4.Def_RP_FibBound_B_Roots`: S4-FibBound-B, step Roots: monic factors of a polynomial with `n` distinct roots
--   * `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
--   * `S4.Def_RP_FibBound_B_Deg`: S4-FibBound-B, step Deg: degree bounds uniform in the slope
--   * `S4.Def_RP_FibBound_B_Pi`: S4-FibBound-B, step Pi: the prime of a finite cover cut out by a pull point
--   * `S4.Def_RP_FibBound_B_O1`: S4-FibBound-B, second pass: proof of O1 (`(X)`-adic completeness of `R⟦X⟧`)
--   * `S4.Def_RP_FibBound_B_WSub`: S4-FibBound-B, second pass, O2 step 1: the weighted substitution `wsub`
--   * `S4.Def_RP_FibBound_B_WCoef`: S4-FibBound-B, second pass, O2 step 2: coefficients and degree of `wsub`
--   * `S4.Def_RP_FibBound_B_O2`: S4-FibBound-B, second pass: proof of O2 (weighted-degree bound for monic factors)
--   * `S4.Def_RP_FibBound_B_O3a`: S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`
--   * `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
--   * `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
--   * `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
--   * `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--
--   **Formalization note.** One file of a library formalizing a Bertini-type theorem for the étale fundamental group of the affine plane: for a homomorphism $\rho$ from $\pi_1(\mathbb A^2)$ with open kernel there is a line through the origin whose fundamental group has the same image under $\rho$. `goodLine_main` is the case of an algebraically closed base field, `exists_goodLineData` the case of a finite base field $\mathbb F_q$, where the line is defined over a finite extension of $\mathbb F_q$ and the geometric fundamental groups are compared. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The proof is direct: a primitive element of the covering gives a monic polynomial over $K[x, y]$; its restriction to a line of slope $s$ factors over $K[[t]]$, degree bounds for monic factors show that only finitely many slopes are bad, and on a good line the decomposition group is everything. It builds on the fundamental group libraries `RPLib_FX_EtP1_*`, `RPLib_FX_EtArithB1_*` and `RPLib_FX_EtArithB3_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_7d.hex_01.Def_RPLib_FX_EtArithB1_012
import Definitions.hex_a8.hex_00.Def_RPLib_FX_EtArithB3_005

/-!
# A good line in the affine plane, library file 002

Declarations of the formalization of a Bertini-type theorem for the étale fundamental group of the affine
plane: for a homomorphism from pi_1(A^2) with open kernel there is a line through the origin whose fundamental
group has the same image (goodLine_main over an algebraically closed field, exists_goodLineData for the
geometric fundamental groups over a finite field): factorization of a primitive polynomial over power series,
degree bounds for monic factors, finiteness of the bad slopes, decomposition groups along the line, and descent
of the line to a finite field, re-hosted declaration by declaration from the library modules below, on top of
the fundamental group libraries RPLib_FX_EtP1_*, RPLib_FX_EtArithB1_* and RPLib_FX_EtArithB3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
* `S4.Def_RP_FibBound_B_Trans`: S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`
* `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
* `S4.Def_RP_FibBound_B_Roots`: S4-FibBound-B, step Roots: monic factors of a polynomial with `n` distinct roots
* `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
* `S4.Def_RP_FibBound_B_Deg`: S4-FibBound-B, step Deg: degree bounds uniform in the slope
* `S4.Def_RP_FibBound_B_Pi`: S4-FibBound-B, step Pi: the prime of a finite cover cut out by a pull point
* `S4.Def_RP_FibBound_B_O1`: S4-FibBound-B, second pass: proof of O1 (`(X)`-adic completeness of `R⟦X⟧`)
* `S4.Def_RP_FibBound_B_WSub`: S4-FibBound-B, second pass, O2 step 1: the weighted substitution `wsub`
* `S4.Def_RP_FibBound_B_WCoef`: S4-FibBound-B, second pass, O2 step 2: coefficients and degree of `wsub`
* `S4.Def_RP_FibBound_B_O2`: S4-FibBound-B, second pass: proof of O2 (weighted-degree bound for monic factors)
* `S4.Def_RP_FibBound_B_O3a`: S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`
* `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
* `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
* `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
* `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

theorem h0Eval_apply (G : EtSh Λ X) (x : X) (α : H Λ G 0) :
    h0Eval Λ G x α = (((geomPtAt x).stalkF Λ).map (Abelian.Ext.addEquiv₀ α)).hom (oneStalk Λ x) := rfl

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem pi1geo_pow (q : ℕ) {d : ℕ} (hd : 0 < d) : pi1geo A K (q ^ d) = pi1geo A K q := by
  ext σ
  rw [mem_pi1geo, mem_pi1geo]
  simp only [isConst_pow_iff q hd]

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtPro =====
section

/-!
# S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)

* `finite_setOf_pow_eq`, `finite_quot_ker`: points with values in a finite set have finite residue rings.
* `resPt`, `jPt`: restriction `π₁(U) → Gal(L/K)` and the inclusion `O_L → O_{K_U}` (the pro-chart over `A`) for a
  finite unramified Galois level `L`, with `resPt_surjective`, `jPt_smul`.
* `exists_frob_pro`: for a point `w` of the pro-chart with `Fr ∘ w = w` on `A` (finite image), some `F ∈ π₁(U)` has
  `w ∘ F = Fr ∘ w` (finite levels by `hom_smul_trans`, then compactness of `π₁(U)`).
* `IsFrobPt Fr u F` and `exists_isFrobPt`: every point `u` of `A` has a Frobenius element.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtProGen

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

theorem faithfulSMul_proChart : FaithfulSMul A (proChart A K A) := by
  refine (faithfulSMul_iff_algebraMap_injective A _).2 fun x y hxy => ?_
  have h1 : algebraMap A (maxUnram A K) x = algebraMap A (maxUnram A K) y := congrArg Subtype.val hxy
  rw [IsScalarTower.algebraMap_apply A K (maxUnram A K), IsScalarTower.algebraMap_apply A K (maxUnram A K) y] at h1
  exact IsFractionRing.injective A K ((algebraMap K (maxUnram A K)).injective h1)

end PtPro

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B3_Act =====
section

/-!
# S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart

`A` a normal domain (the chart of `A^2`), `K = Frac A`, `B` an `A`-algebra (the curve `C = Spec B ⊂ Spec A`),
`L = Frac B`, `O_A = proChart A K A`, `O_B = proChart B L B`, and `w : O_A → O_B` a ring map restricting to
`A → B` (`IsPullPt w`).
* `splits_minpoly`: `minpoly A b` splits in `O_A`; hence **`smul_mem_range`**: `σ • w b ∈ range w` for `σ ∈ π₁(B)`;
* `resAut w hw σ`: the induced automorphism of `O_A ⧸ ker w` over `A ⧸ (ker w).under A`;
* `exists_stab`: `Stab(Q) ↠ Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (profinite Mathlib theorem; local copy of CP4a's lemma);
* `exists_lift`, `lift_unique`: some unique `δ ∈ π₁(A)` has `w (δ • b) = σ • w b` (trivial inertia);
* **`iStar w hw : π₁(B) →* π₁(A)`** with `iStar_spec` and `iStar_smul_ker` (it lands in the decomposition group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section Act

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

variable (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- `i_* σ` is the only element with `w ∘ δ = σ ∘ w`. -/
theorem eq_iStar_iff (σ : Pi1 B L) (δ : Pi1 A K) : δ = iStar w hw σ ↔ ∀ b, w (δ • b) = σ • w b :=
  ⟨fun h b => h ▸ iStar_spec w hw σ b, fun h => lift_unique w h (iStar_spec w hw σ)⟩

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_FibBound_B_Dec =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group

* **`stabilizer_eq_top_of_irreducible`** (general; `S/R` finite flat with Galois group `G`, `Q` maximal over
  maximal `p`): if `θ ∈ S` is a root mod `Q` of `F̄ = F mod p`, `F̄` irreducible and `|G| ≤ deg F`, then
  `Stab(Q) = G` (`|Stab| = e·f ≥ f ≥ deg F̄ ≥ |G|`).
* **`stabilizer_eq_top_S`**: the instance for `S = integralClosure Rp L0` (SepL setting), with `θ` from
  `integralClosure A L0` and `F ∈ A[T]`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section General

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

end Shortcut

section Instance

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

theorem iO_aeval (θ : integralClosure A L0) (F : A[X]) :
    iO L0 Rp (aeval θ F) = aeval (iO L0 Rp θ) (F.map (algebraMap A Rp)) := by
  have hcomp : (iO L0 Rp).comp (algebraMap A (integralClosure A L0)) =
      (algebraMap Rp (integralClosure Rp L0)).comp (algebraMap A Rp) :=
    RingHom.ext (iO_algebraMap L0 Rp)
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂, hcomp]

end Instance

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Trans =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`

`w : proChart A K A → proChart B L B` is a pull point over `A → B`. Let `i : K_U(A) ≃ K_U(A')`, `k : K_U(B) ≃ K_U(B')`
be ring isomorphisms with `i⁻¹ = j` on `A'` (`j : A' → A`), with `k b` integral over `B'` for `b ∈ B`, and
`k (image of j a) = image of a` for `a ∈ A'` (`A' → B'` another ring map). Then:
* `chartDown`: `i⁻¹` restricted to `proChart A' K' A' → proChart A K A`; `chartUp`: `k` restricted to
  `proChart B L B → proChart B' L' B'`;
* `transW = chartUp ∘ w ∘ chartDown` is a pull point over `A' → B'` (`isPullPt_transW`);
* **`iStar_transW`**: `i_*` of `transW` is the conjugate of `i_*` of `w`.
-/

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh EtArithB3

/-- Integrality moves along a commuting square `R → S`, `E → F`. -/
theorem isIntegral_of_square {R S E F : Type} [CommRing R] [CommRing S] [CommRing E] [CommRing F] [Algebra R E]
    [Algebra S F] (f : E →+* F) (j : R →+* S) (h : ∀ r, f (algebraMap R E r) = algebraMap S F (j r)) {x : E}
    (hx : IsIntegral R x) : IsIntegral S (f x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map j, hp.map j, ?_⟩
  have h1 : (algebraMap S F).comp j = f.comp (algebraMap R E) := RingHom.ext fun r => (h r).symm
  rw [Polynomial.eval₂_map, h1, ← Polynomial.hom_eval₂, hpx, map_zero]

section Down

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K] [CommRing A'] [Field K'] [Algebra A' K']
  (i : maxUnram A K ≃+* maxUnram A' K') (j : A' →+* A)
  (hj : ∀ a, i.symm (algebraMap A' (maxUnram A' K') a) = algebraMap A (maxUnram A K) (j a))

/-- `i⁻¹` on integral elements. -/
def chartDown : proChart A' K' A' →+* proChart A K A where
  toFun x := ⟨i.symm (x : maxUnram A' K'), isIntegral_of_square i.symm.toRingHom j hj x.2⟩
  map_one' := Subtype.ext (map_one i.symm)
  map_mul' _ _ := Subtype.ext (map_mul i.symm _ _)
  map_zero' := Subtype.ext (map_zero i.symm)
  map_add' _ _ := Subtype.ext (map_add i.symm _ _)

theorem chartDown_coe (x : proChart A' K' A') :
    ((chartDown i j hj x : proChart A K A) : maxUnram A K) = i.symm (x : maxUnram A' K') := rfl

theorem chartDown_algebraMap (a : A') :
    chartDown i j hj (algebraMap A' (proChart A' K' A') a) = algebraMap A (proChart A K A) (j a) :=
  Subtype.ext (hj a)

end Down

section Up

variable {B L B' L' : Type} [CommRing B] [Field L] [Algebra B L] [CommRing B'] [Field L'] [Algebra B' L']
  (k : maxUnram B L ≃+* maxUnram B' L') (hk : ∀ b : B, IsIntegral B' (k (algebraMap B (maxUnram B L) b)))

include hk in
theorem isIntegral_up {x : maxUnram B L} (hx : IsIntegral B x) : IsIntegral B' (k x) := by
  let f : B →+* maxUnram B' L' := k.toRingHom.comp (algebraMap B (maxUnram B L))
  let j : B →+* proChart B' L' B' :=
    { toFun := fun b => ⟨f b, hk b⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f a b)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a b) }
  have h1 : IsIntegral (proChart B' L' B') (k x) := isIntegral_of_square k.toRingHom j (fun _ => rfl) hx
  exact isIntegral_trans (R := B') (A := proChart B' L' B') (k x) h1

/-- `k` on integral elements. -/
def chartUp : proChart B L B →+* proChart B' L' B' where
  toFun x := ⟨k (x : maxUnram B L), isIntegral_up k hk x.2⟩
  map_one' := Subtype.ext (map_one k)
  map_mul' _ _ := Subtype.ext (map_mul k _ _)
  map_zero' := Subtype.ext (map_zero k)
  map_add' _ _ := Subtype.ext (map_add k _ _)

theorem chartUp_coe (x : proChart B L B) :
    ((chartUp k hk x : proChart B' L' B') : maxUnram B' L') = k (x : maxUnram B L) := rfl

end Up

section Trans

variable {A K B L A' K' B' L' : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [CommRing A'] [Field K'] [Algebra A' K'] [CommRing B'] [Field L'] [Algebra B' L'] [Algebra A' B']
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (i : maxUnram A K ≃+* maxUnram A' K') (j : A' →+* A)
  (hj : ∀ a, i.symm (algebraMap A' (maxUnram A' K') a) = algebraMap A (maxUnram A K) (j a))
  (k : maxUnram B L ≃+* maxUnram B' L') (hk : ∀ b : B, IsIntegral B' (k (algebraMap B (maxUnram B L) b)))

/-- The transported pull point. -/
def transW : proChart A' K' A' →+* proChart B' L' B' :=
  (chartUp k hk).comp (w.comp (chartDown i j hj))

theorem transW_coe (x : proChart A' K' A') :
    ((transW w i j hj k hk x : proChart B' L' B') : maxUnram B' L') =
      k (w (chartDown i j hj x) : maxUnram B L) := rfl

include hw in
theorem isPullPt_transW (hc : ∀ a : A', k (algebraMap B (maxUnram B L) (algebraMap A B (j a))) =
    algebraMap B' (maxUnram B' L') (algebraMap A' B' a)) : IsPullPt (transW w i j hj k hk) := by
  intro a
  apply Subtype.ext
  rw [transW_coe, chartDown_algebraMap, hw]
  exact hc a

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsDomain A'] [IsFractionRing A' K']
  [IsIntegrallyClosed A']

/-- **`i_*` of the transported pull point.** -/
theorem iStar_transW (hw' : IsPullPt (transW w i j hj k hk)) (σ : Pi1 B L) (σ' : Pi1 B' L')
    (δ' : Pi1 A' K')
    (h : (∀ y, σ' (k y) = k (σ y)) ∧ ∀ x, i.symm (δ' x) = iStar w hw σ (i.symm x)) :
    iStar (transW w i j hj k hk) hw' σ' = δ' := by
  symm
  refine (eq_iStar_iff (transW w i j hj k hk) hw' σ' δ').2 fun b => Subtype.ext ?_
  have h1 : chartDown i j hj (δ' • b) = iStar w hw σ • chartDown i j hj b := Subtype.ext (h.2 b)
  have h2 : ((σ' • transW w i j hj k hk b : proChart B' L' B') : maxUnram B' L') =
      σ' ((transW w i j hj k hk b : proChart B' L' B') : maxUnram B' L') := rfl
  rw [h2, transW_coe, transW_coe, h1, iStar_spec, h.1]
  rfl

end Trans

end RamanujanPetersson.FibBoundB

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

variable (Fq k' : Type) [Field Fq] [Field k'] [Algebra Fq k']

/-- The line `X₀ = s·t`, `X₁ = t` over `k'`, on rings: `𝔽_q[X][X] → k'[t]`. -/
def lineAr (s : k') : Fq[X][X] →+* k'[X] :=
  eval₂RingHom (eval₂RingHom ((C : k' →+* k'[X]).comp (algebraMap Fq k')) (C s * X)) X

theorem lineAr_CC (s : k') (c : Fq) : lineAr Fq k' s (C (C c)) = C (algebraMap Fq k' c) := by
  rw [lineAr, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]

theorem lineAr_CX (s : k') : lineAr Fq k' s (C X) = C s * X := by
  rw [lineAr, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_X]

theorem lineAr_X (s : k') : lineAr Fq k' s X = X := by
  rw [lineAr, coe_eval₂RingHom, eval₂_X]

end LineAr

section Over

variable (p : ℕ) [Fact p.Prime] (Fq k' K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k'] [Fintype k']
  [CharP k' p] [Field K] [IsAlgClosed K] [Algebra Fq k'] [Algebra Fq K] [Algebra k' K] [IsScalarTower Fq k' K]
  [Algebra.IsAlgebraic Fq K] [Algebra.IsAlgebraic k' K]

/-- `iotaA1` on the image of `k'[t]` (as B1's `iotaA1_symm_alg`, with shallow imports). -/
theorem iotaA1_base (a : k'[X]) :
    iotaA1 p k' K (RatFunc K) (algebraMap K[X] (maxUnram K[X] (RatFunc K)) (a.map (algebraMap k' K))) =
      algebraMap k'[X] (maxUnram k'[X] (RatFunc k')) a := by
  apply Subtype.ext
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (maxUnram K[X] (RatFunc K)), iotaA1_algebraMap]
  let := algPK k' K; let := algPF k' K (RatFunc K); let := algRF k' K (RatFunc K)
  have := tower_PRF k' K (RatFunc K)
  have := isAlgebraic_A1 k' K (RatFunc K) p
  have h1 : algebraMap K[X] (RatFunc K) (a.map (algebraMap k' K)) =
      algebraMap (RatFunc k') (RatFunc K) (algebraMap k'[X] (RatFunc k') a) :=
    (IsFractionRing.lift_algebraMap (injective_PF k' K (RatFunc K)) a).symm
  rw [h1]
  exact (phiFK (RatFunc k') (RatFunc K)).commutes _

/-- `iotaA1` sends `K[t]` to elements integral over `k'[t]`. -/
theorem isIntegral_iotaA1 (b : K[X]) :
    IsIntegral k'[X] (iotaA1 p k' K (RatFunc K) (algebraMap K[X] (maxUnram K[X] (RatFunc K)) b)) := by
  let := algPK k' K
  have := isIntegral_A1 k' K
  exact isIntegral_of_square (R := k'[X]) (S := k'[X])
    ((iotaA1 p k' K (RatFunc K)).toRingHom.comp (algebraMap K[X] (maxUnram K[X] (RatFunc K)))) (RingHom.id _)
    (fun r => iotaA1_base p k' K r) (Algebra.IsIntegral.isIntegral b)

end Over

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Roots =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Roots: monic factors of a polynomial with `n` distinct roots

Over a domain `D`, a monic `F` of degree `n` with `n` distinct roots `r_i` is `∏ (T - r_i)`
(`eq_prod_of_roots`), and every monic divisor of `F` is `∏_{i ∈ S} (T - r_i)` with `#S` its degree
(`eq_prod_of_dvd`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {D : Type} [CommRing D] [IsDomain D]

theorem roots_eq_of_roots {n : ℕ} {F : D[X]} (hF : F.Monic) (hn : F.natDegree = n) {r : Fin n → D}
    (hr : Function.Injective r) (hroot : ∀ i, F.IsRoot (r i)) : F.roots = Finset.univ.val.map r := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have hle : Finset.univ.val.map r ≤ F.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map hr Finset.univ.nodup)).2 fun a ha => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (mem_roots hF0).2 (hroot i)
  have hcard : Multiset.card F.roots ≤ Multiset.card (Finset.univ.val.map r) := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hn]
    exact card_roots' F
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

/-- A monic polynomial of degree `n` with `n` distinct roots is the product of the linear factors. -/
theorem eq_prod_of_roots {n : ℕ} {F : D[X]} (hF : F.Monic) (hn : F.natDegree = n) {r : Fin n → D}
    (hr : Function.Injective r) (hroot : ∀ i, F.IsRoot (r i)) : F = ∏ i, (X - C (r i)) := by
  have heq := roots_eq_of_roots hF hn hr hroot
  have hc : Multiset.card F.roots = F.natDegree := by
    rw [heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hn]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF hc]
  rw [heq, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- **Monic divisors are partial products.** -/
theorem eq_prod_of_dvd {n : ℕ} {F G : D[X]} (hF : F.Monic) (hn : F.natDegree = n) {r : Fin n → D}
    (hr : Function.Injective r) (hroot : ∀ i, F.IsRoot (r i)) (hG : G.Monic) (hGF : G ∣ F) :
    ∃ S : Finset (Fin n), G = ∏ i ∈ S, (X - C (r i)) ∧ G.natDegree = S.card := by
  classical
  have hrF := roots_eq_of_roots hF hn hr hroot
  have hF0 : F ≠ 0 := hF.ne_zero
  have hG0 : G ≠ 0 := hG.ne_zero
  obtain ⟨H, hH⟩ := hGF
  have hGH0 : G * H ≠ 0 := hH ▸ hF0
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hGH0
  have h1 : Multiset.card F.roots = n := by
    rw [hrF, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have h2 : F.roots = G.roots + H.roots := by rw [hH, roots_mul hGH0]
  have h3 : F.natDegree = G.natDegree + H.natDegree := by rw [hH, natDegree_mul hG0 hH0]
  have h4 := card_roots' G
  have h5 := card_roots' H
  rw [h2, Multiset.card_add] at h1
  have hGc : Multiset.card G.roots = G.natDegree := by omega
  have hGle : G.roots ≤ Finset.univ.val.map r := hrF ▸ roots.le_of_dvd hF0 ⟨H, hH⟩
  have hnd : (Finset.univ.val.map r).Nodup := Multiset.Nodup.map hr Finset.univ.nodup
  let S : Finset (Fin n) := Finset.univ.filter fun i => r i ∈ G.roots
  have hGS : G.roots = S.val.map r := by
    refine (Multiset.Nodup.ext (Multiset.nodup_of_le hGle hnd) (Multiset.Nodup.map hr S.nodup)).2 fun a => ?_
    constructor
    · intro ha
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hGle ha)
      exact Multiset.mem_map.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ha⟩, rfl⟩
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
      have hi' : i ∈ S := hi
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi'
      exact h2
  refine ⟨S, ?_, ?_⟩
  · conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG hGc]
    rw [hGS, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  · rw [← hGc, hGS, Multiset.card_map, Finset.card_val]

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Hen =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`

* `O1Stmt` (**OPEN O1**): `K[s]⟦b⟧` is `(b)`-adically complete, for any coefficient ring.
* `exists_roots`: Hensel's lemma (Mathlib `HenselianRing`) for a monic `F ∈ R⟦b⟧[T]` whose reduction
  mod `b` is `∏ (T - c_j)` with `c_i - c_j` units: roots `r_i` with constant terms `c_i`.
* `GoodGen K n`: the data of a good generic polynomial (monic, degree `n`, `NoPMF` over `Frac(A2 K)`, split
  with distinct roots over the origin).
* `genRoot`: the `n` roots of `Qhat P = Qs P ∈ K[s]⟦b⟧[T]`, with constant terms `C (c i)`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- **OPEN O1**: `(X)`-adic completeness of power series rings. -/
def O1Stmt : Prop :=
  ∀ (R : Type) [CommRing R], IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries R)

theorem hom_eval {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (p : R[X]) (x : R) :
    g (p.eval x) = (p.map g).eval (g x) := by
  rw [eval_map, eval₂_hom]

theorem eval_derivative_prod {R : Type} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    (derivative (∏ j, (X - C (c j)))).eval (c i) = ∏ j ∈ Finset.univ.erase i, (c i - c j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (c j)) (Finset.mem_univ i), derivative_mul,
    derivative_X_sub_C, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_one, one_mul, eval_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [eval_sub, eval_X, eval_C]

theorem constantCoeff_sub_C_eq_zero {R : Type} [CommRing R] {a : PowerSeries R} {c : R}
    (h : a - PowerSeries.C (R := R) c ∈ Ideal.span {PowerSeries.X}) : PowerSeries.constantCoeff a = c := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h
  exact h

/-- **Hensel roots.** `F ∈ R⟦b⟧[T]` monic with `F mod b = ∏ (T - c_j)`, all `c_i - c_j` (`i ≠ j`) units:
roots `r_i` with constant terms `c_i`. -/
theorem exists_roots (h1 : O1Stmt) {R : Type} [CommRing R] {n : ℕ} (F : (PowerSeries R)[X]) (hF : F.Monic)
    (c : Fin n → R) (hc : ∀ i j, i ≠ j → IsUnit (c i - c j))
    (h0 : F.map (PowerSeries.constantCoeff (R := R)) = ∏ j, (X - C (c j))) :
    ∃ r : Fin n → PowerSeries R, (∀ i, F.IsRoot (r i)) ∧ ∀ i, PowerSeries.constantCoeff (r i) = c i := by
  have := h1 R
  have key : ∀ i, ∃ a : PowerSeries R, F.IsRoot a ∧
      a - PowerSeries.C (R := R) (c i) ∈ Ideal.span {PowerSeries.X} := by
    intro i
    refine HenselianRing.is_henselian F hF (PowerSeries.C (R := R) (c i)) ?_ ?_
    · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hom_eval, h0, PowerSeries.constantCoeff_C,
        eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
    · refine IsUnit.map _ ?_
      rw [PowerSeries.isUnit_iff_constantCoeff, hom_eval, ← derivative_map, h0, PowerSeries.constantCoeff_C,
        eval_derivative_prod]
      exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
        (fun j hj => hc i j (Finset.ne_of_mem_erase hj).symm)
  choose r hr hmem using key
  exact ⟨r, hr, fun i => constantCoeff_sub_C_eq_zero (hmem i)⟩

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Deg =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Deg: degree bounds uniform in the slope

* `natDegree_slopeHom_le`: `deg_b (f(s0·b, b)) ≤ totalDegree f`, for every `s0`;
* `eBound P`: the largest total degree of a coefficient of `P`; `natDegree_coeff_Qs0_le`;
* `O2Stmt` (**OPEN O2**, weighted degree): a monic divisor `G` of a monic `F ∈ K[b][T]` whose coefficients have
  `b`-degree `≤ e` has coefficients of `b`-degree `≤ e · deg_T F`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K]

/-- **OPEN O2**: weighted-degree bound for monic factors. -/
def O2Stmt : Prop :=
  ∀ (K : Type) [Field K] (e : ℕ) (F G : K[X][X]), F.Monic → G.Monic → G ∣ F →
    (∀ k, (F.coeff k).natDegree ≤ e) → ∀ k, (G.coeff k).natDegree ≤ e * F.natDegree

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Pi =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Pi: the prime of a finite cover cut out by a pull point

For a pull point `w : proChart A K A → proChart B L B` and `M ≤ maxUnram A K`:
* `ptM`: the prime `(ker w).comap jPt` of `integralClosure A M`, lying over `ker (A → B)` (`comap_ptM`).

The surjectivity of `res_M ∘ i_*` from a full decomposition group is in Def_RP_FibBound_B_O3b.lean
(`surjective_of_stab_s`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (M : IntermediateField K (AlgebraicClosure K)) (hMU : M ≤ maxUnram A K)

/-- The prime of `integralClosure A M` cut out by the point `w`. -/
def ptM : Ideal (integralClosure A M) := (RingHom.ker w).comap (jPt A K hMU)

theorem ptM_isPrime : (ptM w M hMU).IsPrime := by
  have : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  exact Ideal.comap_isPrime _ _

include hw in
/-- **`ptM` lies over `ker (A → B)`.** -/
theorem comap_ptM [IsNoetherianRing B] [IsIntegrallyClosed B] :
    (ptM w M hMU).comap (algebraMap A (integralClosure A M)) = RingHom.ker (algebraMap A B) := by
  have := faithfulSMul_proChart B L -- from Def_RP_Lefschetz_PtPro.lean
  ext a
  rw [Ideal.mem_comap, ptM, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, jPt_algebraMap, hw a,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective B (proChart B L B))]
  -- from Def_RP_Lefschetz_PtPro.lean (`jPt_algebraMap`), Def_RP_EtArith_B3_Act.lean (`IsPullPt` is `∀ a, …`)

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O1 (`(X)`-adic completeness of `R⟦X⟧`)

* `mem_spanX_pow_smul_top_iff`: `φ ∈ (X)^n • ⊤` iff the first `n` coefficients of `φ` vanish;
* `isHausdorff_X`, `isPrecomplete_X` (limit `PowerSeries.mk fun k => coeff k (f (k + 1))`);
* **`o1_holds : O1Stmt`**.
-/

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- Membership in `(X)^n • ⊤` is vanishing of the first `n` coefficients. -/
theorem mem_spanX_pow_smul_top_iff {R : Type} [CommRing R] (n : ℕ) (φ : PowerSeries R) :
    φ ∈ (Ideal.span {(PowerSeries.X : PowerSeries R)} ^ n • ⊤ :
        Submodule (PowerSeries R) (PowerSeries R)) ↔
      ∀ m, m < n → PowerSeries.coeff m φ = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]

theorem isHausdorff_X (R : Type) [CommRing R] :
    IsHausdorff (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries R) := by
  refine ⟨fun x hx => PowerSeries.ext fun m => ?_⟩
  have h := hx (m + 1)
  rw [SModEq.sub_mem, sub_zero, mem_spanX_pow_smul_top_iff] at h
  rw [h m (Nat.lt_succ_self m), map_zero]

theorem isPrecomplete_X (R : Type) [CommRing R] :
    IsPrecomplete (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries R) := by
  refine ⟨fun f hf => ⟨PowerSeries.mk fun k => PowerSeries.coeff k (f (k + 1)), fun n => ?_⟩⟩
  rw [SModEq.sub_mem, mem_spanX_pow_smul_top_iff]
  intro m hm
  have h1 := @hf (m + 1) n (Nat.lt_iff_add_one_le.1 hm)
  rw [SModEq.sub_mem, mem_spanX_pow_smul_top_iff] at h1
  have h2 := h1 m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h2
  rw [map_sub, PowerSeries.coeff_mk, ← h2, sub_self]

/-- **O1 holds.** -/
theorem o1_holds : O1Stmt := by
  intro R _
  exact { toIsHausdorff := isHausdorff_X R, toIsPrecomplete := isPrecomplete_X R }

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_WSub =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O2 step 1: the weighted substitution `wsub`

For a commutative ring `R` and `e : ℕ`, write `P ∈ R[b][T]` (`R[X][X]`: inner variable `b`, outer `T`).
`wsub e : R[b][T] →+* R[b][T][Z]` sends `b ↦ b·Z`, `T ↦ T·Z^e`. So the monomial `c b^j T^k` goes to
`c b^j T^k Z^(j + e·k)`, and the `Z`-degree of `wsub e P` is the `(1, e)`-weighted degree of `P`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R]

/-- Constants `R → R[b][T][Z]`. -/
abbrev wC : R →+* R[X][X][X] :=
  (C : R[X][X] →+* R[X][X][X]).comp ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))

/-- `R[b] → R[b][T][Z]`, `b ↦ b·Z`. -/
def wIn : R[X] →+* R[X][X][X] :=
  eval₂RingHom wC ((C (C (X : R[X])) : R[X][X][X]) * X)

/-- **The weighted substitution** `b ↦ b·Z`, `T ↦ T·Z^e`. -/
def wsub (e : ℕ) : R[X][X] →+* R[X][X][X] :=
  eval₂RingHom wIn ((C (X : R[X][X]) : R[X][X][X]) * X ^ e)

theorem wsub_monomial (e k j : ℕ) (c : R) :
    wsub e (monomial k (monomial j c)) = monomial (j + e * k) (monomial k (monomial j c)) := by
  rw [wsub, coe_eval₂RingHom, eval₂_monomial, wIn, coe_eval₂RingHom, eval₂_monomial,
    ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, wC, RingHom.comp_apply]
  ring

theorem wsub_eq_sum (e : ℕ) (P : R[X][X]) :
    wsub e P = ∑ k ∈ P.support, ∑ j ∈ (P.coeff k).support,
      monomial (j + e * k) (monomial k (monomial j ((P.coeff k).coeff j))) := by
  conv_lhs => rw [P.as_sum_support, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [(P.coeff k).as_sum_support, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => wsub_monomial e k j _

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_WCoef =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O2 step 2: coefficients and degree of `wsub`

* `coeff_wsub`: the coefficient of `Z^(j+e·k) T^k b^j` in `wsub e P` is the coefficient of `T^k b^j` in `P`;
* `natDegree_wsub_le`, `le_natDegree_wsub` (the `Z`-degree is the weighted degree), `wsub_ne_zero`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R]

theorem coeff_wsub (e : ℕ) (P : R[X][X]) (k j : ℕ) :
    (((wsub e P).coeff (j + e * k)).coeff k).coeff j = (P.coeff k).coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a1 a2 h1 h2 => simp only [map_add, coeff_add, h1, h2]
    | monomial m c =>
      rw [wsub_monomial]
      by_cases hn : n = k
      · rw [← hn]
        by_cases hm : m = j
        · rw [← hm]
          simp only [coeff_monomial_same]
        · have h' : j + e * n ≠ m + e * n := fun h => hm (Nat.add_right_cancel h).symm
          simp only [coeff_monomial_of_ne (monomial n (monomial m c)) h', coeff_monomial_same,
            coeff_monomial_of_ne c (Ne.symm hm), coeff_zero]
      · have hkn : k ≠ n := Ne.symm hn
        by_cases h : m + e * n = j + e * k
        · rw [h]
          simp only [coeff_monomial_same, coeff_monomial_of_ne (monomial m c) hkn, coeff_zero]
        · simp only [coeff_monomial_of_ne (monomial n (monomial m c)) (Ne.symm h),
            coeff_monomial_of_ne (monomial m c) hkn, coeff_zero]

/-- The `Z`-degree of `wsub e P` is at most any bound on the weighted degrees of the monomials of `P`. -/
theorem natDegree_wsub_le (e N : ℕ) (P : R[X][X])
    (h : ∀ k j, (P.coeff k).coeff j ≠ 0 → j + e * k ≤ N) : (wsub e P).natDegree ≤ N := by
  rw [wsub_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_monomial_le _).trans (h k j (mem_support_iff.1 hj))

theorem le_natDegree_wsub (e : ℕ) (P : R[X][X]) (k j : ℕ) (h : (P.coeff k).coeff j ≠ 0) :
    j + e * k ≤ (wsub e P).natDegree :=
  le_natDegree_of_ne_zero fun h0 => h (by rw [← coeff_wsub e P k j, h0, coeff_zero, coeff_zero])

theorem wsub_ne_zero [Nontrivial R] (e : ℕ) {P : R[X][X]} (hP : P.Monic) : wsub e P ≠ 0 := by
  intro h0
  have h := coeff_wsub e P P.natDegree 0
  rw [h0, coeff_zero, coeff_zero, coeff_zero, hP.coeff_natDegree, coeff_one_zero] at h
  exact zero_ne_one h

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O2 (weighted-degree bound for monic factors)

`F = G · H` with `F, G` monic in `R[b][T]`, `R` a domain. Apply the ring map `wsub e`. Then
`deg_Z (wsub F) = deg_Z (wsub G) + deg_Z (wsub H)` (domain, both nonzero because monic), and
`deg_Z (wsub F) ≤ e · deg_T F`. A nonzero coefficient `b^j` of `T^k` in `G` gives `j + e·k ≤ deg_Z (wsub G)`.

* `natDegree_coeff_le_of_dvd` (generic, `[CommRing R] [IsDomain R]`);
* **`o2_holds : O2Stmt`**.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R] [IsDomain R]

/-- The `Z`-degree of `wsub e F` is at most `e · deg_T F` when `F` is monic with coefficients of `b`-degree `≤ e`. -/
theorem natDegree_wsub_monic_le (e : ℕ) {F : R[X][X]} (hF : F.Monic)
    (he : ∀ k, (F.coeff k).natDegree ≤ e) : (wsub e F).natDegree ≤ e * F.natDegree := by
  refine natDegree_wsub_le e _ F fun k' j hj => ?_
  rcases lt_trichotomy k' F.natDegree with hlt | heq | hgt
  · have hj' : j ≤ e := (le_natDegree_of_ne_zero hj).trans (he k')
    calc j + e * k' ≤ e + e * k' := Nat.add_le_add_right hj' _
      _ = e * (k' + 1) := by ring
      _ ≤ e * F.natDegree := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
  · rw [heq] at hj ⊢
    rw [hF.coeff_natDegree] at hj
    have hj0 : j ≤ 0 := (le_natDegree_of_ne_zero hj).trans natDegree_one.le
    have hj00 : j = 0 := Nat.le_zero.1 hj0
    subst hj00
    exact (zero_add _).le
  · exfalso
    exact hj (by rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_zero])

/-- **Weighted-degree bound** (generic form of O2). -/
theorem natDegree_coeff_le_of_dvd (e : ℕ) {F G : R[X][X]} (hF : F.Monic) (hG : G.Monic) (hGF : G ∣ F)
    (he : ∀ k, (F.coeff k).natDegree ≤ e) (k : ℕ) :
    (G.coeff k).natDegree ≤ e * F.natDegree := by
  obtain ⟨H, hH⟩ := hGF
  have hHm : H.Monic := hG.of_mul_monic_left (by rw [← hH]; exact hF)
  have hmul : (wsub e F).natDegree = (wsub e G).natDegree + (wsub e H).natDegree := by
    rw [hH, map_mul, Polynomial.natDegree_mul (wsub_ne_zero e hG) (wsub_ne_zero e hHm)]
  by_cases hk : G.coeff k = 0
  · rw [hk, natDegree_zero]
    exact Nat.zero_le _
  · have h1 := le_natDegree_wsub e G k (G.coeff k).natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hk)
    calc (G.coeff k).natDegree ≤ (G.coeff k).natDegree + e * k := Nat.le_add_right _ _
      _ ≤ (wsub e G).natDegree := h1
      _ ≤ (wsub e F).natDegree := by rw [hmul]; exact Nat.le_add_right _ _
      _ ≤ e * F.natDegree := natDegree_wsub_monic_le e hF he

/-- **O2 holds.** -/
theorem o2_holds : O2Stmt := by
  intro K _ e F G hF hG hGF he k
  exact natDegree_coeff_le_of_dvd e hF hG hGF he k

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O3a =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`

Setting of Pi (REPLY_022): `w : proChart A K A → proChart B L B` is a pull point, and `M ≤ maxUnram A K` is finite
Galois. Write `Ω := maxUnram B L`, `S_M := integralClosure A M`, `DM := S_M ⧸ ptM`.
* `phiM : S_M → Ω`, `y ↦ w (jPt y)`. Its kernel is `ptM` (`mem_ptM_iff`). On `A` it is `A → B → Ω`
  (`phiM_algebraMap`).
* `psi1 : DM → Ω` (induced by `phiM`). For `g` with `g • ptM = ptM`, `psi2 g : DM → Ω` is induced by
  `phiM ∘ g`. Both are injective.
* `exists_poly_psi1`: when `A → B` is onto, every `x ∈ Ω` is a root of a nonzero polynomial over `DM` (via `psi1`).
  (`x` is algebraic over `L = Frac B`, hence over `B`; lift the coefficients to `A`, then map to `DM`.)
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (M : IntermediateField K (AlgebraicClosure K)) (hMU : M ≤ maxUnram A K)
-- variable block copied from Def_RP_FibBound_B_Pi.lean

/-- `y ↦ w (jPt y)`, read in the field `Ω = maxUnram B L`. -/
def phiM : integralClosure A M →+* maxUnram B L :=
  (algebraMap (proChart B L B) (maxUnram B L)).comp (w.comp (jPt A K hMU))
  -- from Def_RP_CurveCoh_Curve.lean (`proChart`), Def_RP_Lefschetz_PtPro.lean (`jPt`),
  -- Def_RP_GalCover.lean (`maxUnram`)

theorem algebraMap_proChart_injective :
    Function.Injective (algebraMap (proChart B L B) (maxUnram B L)) :=
  Subtype.val_injective
  -- CHECK: the `algebraMap` of the subalgebra `integralClosure B Ω` into `Ω` is `Subtype.val` by `rfl`.
  -- Fallback: `fun x y h => Subtype.ext h`.

theorem mem_ptM_iff (y : integralClosure A M) : y ∈ ptM w M hMU ↔ phiM w M hMU y = 0 := by
  rw [ptM, Ideal.mem_comap, RingHom.mem_ker, phiM, RingHom.comp_apply, RingHom.comp_apply,
    map_eq_zero_iff _ algebraMap_proChart_injective]
  -- `ptM` from Def_RP_FibBound_B_Pi.lean

include hw in
theorem phiM_algebraMap (a : A) :
    phiM w M hMU (algebraMap A (integralClosure A M) a) = algebraMap B (maxUnram B L) (algebraMap A B a) := by
  rw [phiM, RingHom.comp_apply, RingHom.comp_apply, jPt_algebraMap, hw a]
  -- from Def_RP_Lefschetz_PtPro.lean (`jPt_algebraMap`), Def_RP_EtArith_B3_Act.lean (`IsPullPt`)
  exact (IsScalarTower.algebraMap_apply B (proChart B L B) (maxUnram B L) _).symm
  -- CHECK: `IsScalarTower B (integralClosure B Ω) Ω` is Mathlib's subalgebra instance; fallback `rfl`.

/-- The residue ring of `ptM`. -/
abbrev DM : Type := integralClosure A M ⧸ ptM w M hMU

/-- `DM → Ω` induced by `phiM`. -/
def psi1 : DM w M hMU →+* maxUnram B L :=
  Ideal.Quotient.lift (ptM w M hMU) (phiM w M hMU) fun a ha => (mem_ptM_iff w M hMU a).1 ha

theorem psi1_mk (y : integralClosure A M) :
    psi1 w M hMU (Ideal.Quotient.mk (ptM w M hMU) y) = phiM w M hMU y :=
  Ideal.Quotient.lift_mk _ _ _

theorem psi1_injective : Function.Injective (psi1 w M hMU) :=
  RingHom.lift_injective_of_ker_le_ideal _ _ fun a ha => (mem_ptM_iff w M hMU a).2 (RingHom.mem_ker.1 ha)
  -- from Mathlib RingTheory.Ideal.Quotient.Operations (`lift_injective_of_ker_le_ideal (I) {f} (H) (hI : ker f ≤ I)`)

/-- `DM → Ω` induced by `phiM ∘ g`, for `g` in the decomposition group of `ptM`. -/
def psi2 (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) : DM w M hMU →+* maxUnram B L :=
  Ideal.Quotient.lift (ptM w M hMU)
    ((phiM w M hMU).comp (MulSemiringAction.toRingHom (M ≃ₐ[K] M) (integralClosure A M) g)) fun a ha => by
      rw [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, ← mem_ptM_iff, ← hg]
      exact Ideal.smul_mem_pointwise_smul g a _ ha
      -- from Mathlib Algebra.Ring.Action.Basic (`MulSemiringAction.toRingHom`, simps `toRingHom_apply`),
      -- Mathlib RingTheory.Ideal.Pointwise (`Ideal.smul_mem_pointwise_smul (m) (r) (S) : r ∈ S → m • r ∈ m • S`)

theorem psi2_mk (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) (y : integralClosure A M) :
    psi2 w M hMU g hg (Ideal.Quotient.mk (ptM w M hMU) y) = phiM w M hMU (g • y) :=
  Ideal.Quotient.lift_mk _ _ _

theorem psi2_injective (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) :
    Function.Injective (psi2 w M hMU g hg) :=
  RingHom.lift_injective_of_ker_le_ideal _ _ fun a ha => by
    have h1 : phiM w M hMU (g • a) = 0 := RingHom.mem_ker.1 ha
    rw [← mem_ptM_iff, ← hg] at h1
    exact Ideal.smul_mem_pointwise_smul_iff.1 h1
    -- from Mathlib RingTheory.Ideal.Pointwise (`Ideal.smul_mem_pointwise_smul_iff : a • x ∈ a • S ↔ x ∈ S`)

include hw in
theorem psi1_comp :
    (psi1 w M hMU).comp ((Ideal.Quotient.mk (ptM w M hMU)).comp (algebraMap A (integralClosure A M))) =
      (algebraMap B (maxUnram B L)).comp (algebraMap A B) := by
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply]
  rw [psi1_mk, phiM_algebraMap w hw]

theorem algebraMap_B_Omega_injective : Function.Injective (algebraMap B (maxUnram B L)) := by
  rw [IsScalarTower.algebraMap_eq B L (maxUnram B L), RingHom.coe_comp]
  exact (algebraMap L (maxUnram B L)).injective.comp (IsFractionRing.injective B L)

include hw in
/-- **Algebraicity of `Ω` over `DM`** (needs `A → B` onto). -/
theorem exists_poly_psi1 (hsurj : Function.Surjective (algebraMap A B)) (x : maxUnram B L) :
    ∃ p : (DM w M hMU)[X], p ≠ 0 ∧ p.eval₂ (psi1 w M hMU) x = 0 := by
  have hx : IsAlgebraic L x := Algebra.IsAlgebraic.isAlgebraic x
  -- CHECK: `Algebra.IsAlgebraic L (maxUnram B L)` from `IntermediateField.isAlgebraic_tower_bot` and the algebraic
  -- closure. Fallback: `(Algebra.IsIntegral.isIntegral x).isAlgebraic` (`maxUnram_isGalois` gives integrality).
  obtain ⟨p, hp0, hpx⟩ := (IsFractionRing.isAlgebraic_iff B L (maxUnram B L) (x := x)).2 hx
  -- from Mathlib RingTheory.Localization.Integral (`IsFractionRing.isAlgebraic_iff (A K C) : IsAlgebraic A x ↔ IsAlgebraic K x`)
  obtain ⟨q, hq⟩ := Polynomial.map_surjective (algebraMap A B) hsurj p
  have key : (q.map ((Ideal.Quotient.mk (ptM w M hMU)).comp (algebraMap A (integralClosure A M)))).map
      (psi1 w M hMU) = p.map (algebraMap B (maxUnram B L)) := by
    rw [Polynomial.map_map, psi1_comp w hw, ← Polynomial.map_map, hq]
  refine ⟨q.map ((Ideal.Quotient.mk (ptM w M hMU)).comp (algebraMap A (integralClosure A M))), fun h0 => hp0 ?_, ?_⟩
  · apply Polynomial.map_injective _ (algebraMap_B_Omega_injective (B := B) (L := L))
    rw [← key, h0, Polynomial.map_zero, Polynomial.map_zero]
  · rw [← Polynomial.eval_map, key, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpx

end RamanujanPetersson.FibBoundB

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

/-- An `R`-algebra map `E → E'` that agrees with `algebraMap` on `L` is an `L`-algebra map. -/
def algHomOfAgree {R L E E' : Type} [CommSemiring R] [CommSemiring L] [Semiring E] [Semiring E']
    [Algebra R E] [Algebra R E'] [Algebra L E] [Algebra L E'] (φ : E →ₐ[R] E')
    (h : ∀ x : L, φ (algebraMap L E x) = algebraMap L E' x) : E →ₐ[L] E' :=
  { toRingHom := φ.toRingHom, commutes' := h }

theorem algHomOfAgree_apply {R L E E' : Type} [CommSemiring R] [CommSemiring L] [Semiring E] [Semiring E']
    [Algebra R E] [Algebra R E'] [Algebra L E] [Algebra L E'] (φ : E →ₐ[R] E')
    (h : ∀ x : L, φ (algebraMap L E x) = algebraMap L E' x) (x : E) : algHomOfAgree φ h x = φ x :=
  rfl

end Generic

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (M : IntermediateField K (AlgebraicClosure K)) (hMU : M ≤ maxUnram A K)
-- variable block copied from Def_RP_FibBound_B_Pi.lean

include hw in
set_option synthInstance.maxHeartbeats 100000 in
/-- **O3' (surjective form).** -/
theorem exists_sigma (hsurj : Function.Surjective (algebraMap A B)) [FiniteDimensional K M] [IsGalois K M]
    (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) :
    ∃ σ : Pi1 B L, ∀ y, σ • w (jPt A K hMU y) = w (jPt A K hMU (g • y)) := by
  have := ptM_isPrime w M hMU -- from Def_RP_FibBound_B_Pi.lean
  let : Algebra (DM w M hMU) (maxUnram B L) := (psi1 w M hMU).toAlgebra
  let : Algebra (DM w M hMU) (AlgebraicClosure L) :=
    ((algebraMap (maxUnram B L) (AlgebraicClosure L)).comp (psi2 w M hMU g hg)).toAlgebra
  have e1 : algebraMap (DM w M hMU) (maxUnram B L) = psi1 w M hMU := rfl
  have e2 : algebraMap (DM w M hMU) (AlgebraicClosure L) =
      (algebraMap (maxUnram B L) (AlgebraicClosure L)).comp (psi2 w M hMU g hg) := rfl
  have : Module.IsTorsionFree (DM w M hMU) (maxUnram B L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (by rw [e1]; exact psi1_injective w M hMU)
  have : Module.IsTorsionFree (DM w M hMU) (AlgebraicClosure L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (by
      rw [e2]
      exact (algebraMap (maxUnram B L) (AlgebraicClosure L)).injective.comp (psi2_injective w M hMU g hg))
  -- from Mathlib Algebra.Algebra.Basic (`Module.isTorsionFree_iff_algebraMap_injective`, domains)
  have : Algebra.IsAlgebraic (DM w M hMU) (maxUnram B L) := ⟨fun x => by
    obtain ⟨p, hp0, hpx⟩ := exists_poly_psi1 w hw M hMU hsurj x
    exact ⟨p, hp0, by rw [Polynomial.aeval_def, e1]; exact hpx⟩⟩
  obtain ⟨lam, -⟩ : ∃ _ : maxUnram B L →ₐ[DM w M hMU] AlgebraicClosure L, True := ⟨IsAlgClosed.lift, trivial⟩
  -- from Mathlib FieldTheory.IsAlgClosed.Basic (`IsAlgClosed.lift : S →ₐ[R] M`, `[IsDomain R] [IsDomain S]
  -- [IsTorsionFree R S] [IsTorsionFree R M] [Algebra.IsAlgebraic R S] [IsAlgClosed M]`)
  have hlam : ∀ z : DM w M hMU, lam (psi1 w M hMU z) =
      algebraMap (maxUnram B L) (AlgebraicClosure L) (psi2 w M hMU g hg z) := fun z => by
    rw [← e1, AlgHom.commutes, e2, RingHom.comp_apply]
  have hB : ∀ b : B, lam (algebraMap B (maxUnram B L) b) = algebraMap B (AlgebraicClosure L) b := fun b => by
    obtain ⟨a, rfl⟩ := hsurj b
    rw [← phiM_algebraMap w hw M hMU a, ← psi1_mk w M hMU, hlam, psi2_mk, smul_algebraMap,
      phiM_algebraMap w hw M hMU a]
    -- from Mathlib Algebra.Algebra.Defs (`smul_algebraMap (a) (r) [SMulCommClass α R A]`); the class
    -- `SMulCommClass (M ≃ₐ[K] M) A M` is `algEquiv_smulCommClass` (Def_RP_GalCover.lean)
    rfl
  have hL : lam.toRingHom.comp (algebraMap L (maxUnram B L)) = algebraMap L (AlgebraicClosure L) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b => ?_)
    -- from Mathlib RingTheory.Localization.Defs (`IsLocalization.ringHom_ext (M) ⦃j k⦄ (h)`)
    simp only [RingHom.comp_apply]
    change lam (algebraMap L (maxUnram B L) (algebraMap B L b)) = algebraMap L (AlgebraicClosure L) (algebraMap B L b)
    rw [← IsScalarTower.algebraMap_apply B L (maxUnram B L), hB, IsScalarTower.algebraMap_apply B L (AlgebraicClosure L)]
  have hL' : ∀ x : L, lam (algebraMap L (maxUnram B L) x) = algebraMap L (AlgebraicClosure L) x :=
    fun x => RingHom.congr_fun hL x
  have hσ : ∀ z : maxUnram B L, algebraMap (maxUnram B L) (AlgebraicClosure L)
      ((algHomOfAgree lam hL').restrictNormal' (maxUnram B L) z) = lam z := fun z => by
    show algebraMap (maxUnram B L) (AlgebraicClosure L)
      ((algHomOfAgree lam hL').restrictNormal (maxUnram B L) z) = lam z
    rw [AlgHom.restrictNormal_commutes]
    exact algHomOfAgree_apply lam hL' z
    -- from Mathlib FieldTheory.Normal.Defs (`AlgHom.restrictNormal'` is `AlgEquiv.ofBijective (restrictNormal ϕ E) _`,
    -- `AlgHom.restrictNormal_commutes`); `Normal L (maxUnram B L)` from `maxUnram_isGalois` (Def_RP_GalCover.lean)
  refine ⟨(algHomOfAgree lam hL').restrictNormal' (maxUnram B L), fun y => ?_⟩
  apply Subtype.ext
  show (algHomOfAgree lam hL').restrictNormal' (maxUnram B L) (phiM w M hMU y) = phiM w M hMU (g • y)
  -- CHECK: the `Pi1 B L`-action on `proChart B L B = integralClosure B Ω` is `σ • z = ⟨σ z, _⟩`
  -- (`integralClosure.coe_smul`, `AlgEquiv.smul_def`, both `rfl`), and `phiM y` is `↑(w (jPt y))` by `rfl`.
  -- Fallback: `rw [integralClosure.coe_smul, AlgEquiv.smul_def]` before `show`.
  apply (algebraMap (maxUnram B L) (AlgebraicClosure L)).injective
  rw [hσ, ← psi1_mk w M hMU y, hlam, psi2_mk]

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

-- ===== S4.Def_RP_FibBound_B_O5c1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

section Generic

/-- A monic `P` of degree `n` whose image in a domain `D` has `n` distinct roots `ι (c j)`, `c j ∈ k`, reduces over
`k` to `∏ (T - c j)`. -/
theorem map_eq_prod_of_roots {R k D : Type} [CommRing R] [Field k] [CommRing D] [IsDomain D] {P : R[X]}
    (hP : P.Monic) (ev : R →+* k) (ι : k →+* D) (φ : R →+* D) (hφ : ι.comp ev = φ) {n : ℕ} (c : Fin n → k)
    (hc : Function.Injective c) (hn : P.natDegree = n) (hroot : ∀ j, P.eval₂ φ (ι (c j)) = 0) :
    P.map ev = ∏ j, (X - C (c j)) := by
  have hprod : P.map φ = ∏ j, (X - C (ι (c j))) :=
    eq_prod_of_roots (hP.map _) (by rw [hP.natDegree_map, hn]) (ι.injective.comp hc) fun j => by
      rw [IsRoot.def, eval_map, hroot j]
  apply Polynomial.map_injective ι ι.injective
  rw [Polynomial.map_map, hφ, hprod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

end Generic

section Theta

  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_algHom_apply : aeval (f x) p = f (aeval x p)`)

  -- from Mathlib FieldTheory.Galois.Basic (`IsGalois.fixedField_fixingSubgroup (K)`, `IntermediateField.fixedField_bot`)

  -- from Mathlib FieldTheory.Minpoly.IsIntegrallyClosed (`minpoly.isIntegrallyClosed_eq_field_fractions' (K) (hs)`),
  -- Mathlib FieldTheory.IntermediateField.Adjoin.Basic (`adjoin.finrank (hx)`, `finrank_top'`)
  -- CHECK: `IsIntegrallyClosed (A2 K)` from Mathlib's UFD instance (`MvPolynomial` over a field is a UFD;
  -- `UniqueFactorizationMonoid.instIsIntegrallyClosed`, RingTheory.Polynomial.RationalRoot)

  -- from Def_RP_FibBound_B_NoPMF.lean (`NoPMF`, `noPMF_of_irreducible`)

end Theta

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O6 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)

Generic form (rule 4). `A ⊂ K = Frac A` is integrally closed, `L0 / K` is finite Galois inside `K̄`,
`f : A → B` with `B` a domain, and `Rp ⊂ K` is a localization of `A` at `ker f` (in use: `locSub K (ker f)`).
For a prime `P'` of `integralClosure A L0` over `ker f`:
1. `pLoc = (ker f)·Rp` is maximal (Res). Going up gives a maximal `Q0` of `integralClosure Rp L0` over `pLoc`.
2. `Q0.comap iO` is a prime of `integralClosure A L0` over `ker f` (`comap_pLoc`, `iO_comp_algebraMap`).
3. `Gal(L0/K)` acts transitively on the primes of `integralClosure A L0` over `ker f`
   (`IsGaloisGroup.of_isFractionRing`, `Algebra.IsInvariant.exists_smul_of_under_eq`). So `P' = g • Q0.comap iO`.
4. `Q := g • Q0` lies over `pLoc`, so it is maximal (integral extension), and `Q.comap iO = P'` (`smul_comap_iO`).

* `algebraMap_Rp_S_injective`, `iO_comp_algebraMap`, `comap_pLoc`;
* `exists_max_over_of_isLocalization` (generic);
* **`o6_holds : O6Stmt`**.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

attribute [local instance] RingHom.ker_isPrime

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section Generic

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

/-- Copy of `EtArithB3.algebraMap_S_injective` without the Galois/Dedekind hypotheses (which it does not use). -/
theorem algebraMap_Rp_S_injective : Function.Injective (algebraMap Rp (integralClosure Rp L0)) := by
  intro x y hxy
  have h := congrArg (fun z : integralClosure Rp L0 => (z : L0)) hxy
  change algebraMap Rp L0 x = algebraMap Rp L0 y at h
  rw [IsScalarTower.algebraMap_apply Rp K L0 x, IsScalarTower.algebraMap_apply Rp K L0 y] at h
  exact Subtype.ext ((algebraMap K L0).injective h)
  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`; same text)

theorem iO_comp_algebraMap :
    (iO L0 Rp).comp (algebraMap A (integralClosure A L0)) =
      (algebraMap Rp (integralClosure Rp L0)).comp (algebraMap A Rp) :=
  RingHom.ext fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, iO_algebraMap]
  -- from Def_RP_EtArith_B3_SepL.lean (`iO`, `iO_algebraMap`)

  -- from Mathlib RingTheory.Localization.Ideal
  -- (`IsLocalization.under_map_of_isPrime_disjoint (M) (S) (hI : I.IsPrime) (hM : Disjoint ↑M ↑I) : (I.map _).under R = I`)

  -- `smul_comap_iO` from Def_RP_FibBound_B_Loc.lean

end Generic

  -- `locSub` from Def_RP_FibBound_B_Loc.lean; its `IsLocalization` instance is Mathlib's
  -- `Localization.isLocalization_ofField`

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Range =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)

* `range_comp_eq_of_surj`: if `π : π₁(A) → G` factors through a finite level `M` and `res_M ∘ j` is onto, then
  `π ∘ j` and `π` have the same image;
* **`goodLine_range`**: over `K = k̄` (`k` finite), every `ρ : π₁(A²_K) → G` with open kernel has a slope `s0`,
  defined over a finite field, with `ρ(i_* π₁(ℓ)) = ρ(π₁(A²_K))` for the line `ℓ : X₀ = s0·X₁` and every pull point.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3

/-- Surjectivity onto one finite level gives equality of images. -/
theorem range_comp_eq_of_surj {A K : Type} [CommRing A] [Field K] [Algebra A K]
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K) [Normal K M]
    {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hker : ∀ σ, resPt A K hMU σ = 1 → π σ = 1)
    {P : Type} [Group P] (j : P →* Pi1 A K) (hj : Function.Surjective ((resPt A K hMU).comp j)) :
    (π.comp j).range = π.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    exact ⟨j σ, rfl⟩
  rintro _ ⟨σ, rfl⟩
  obtain ⟨τ, hτ⟩ := hj (resPt A K hMU σ)
  exact ⟨τ, pi_eq_of_resPt_eq hMU π hker hτ⟩

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Arith =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line over a finite field**

`𝔽_q` finite of characteristic `p`, `ρ : π₁(𝔸²_{𝔽_q}) → G` with open kernel (`𝔸² = Spec 𝔽_q[X][X]`, `F2 = Frac`).
* `GoodLineData p Fq ρ`: a finite field `k' ⊇ 𝔽_q`, `s ∈ k'`, the line `lineAr Fq k' s : 𝔽_q[X][X] → k'[t]` (inner variable
  to `s·t`, outer variable to `t`), a pull point `w` of it, and
  `ρ(i_* π₁^geo(𝔸¹_{k'})) = ρ(π₁^geo(𝔸²_{𝔽_q}))` (`image_eq`);
* **`exists_goodLineData`**: such a line exists for every `ρ` with open kernel;
* `GoodLineData.image_eq_pow` (the same with `π₁^geo` written for any powers of `p`), `GoodLineData.isFrobPt`
  (Frobenius elements at points of the line are Frobenius elements at points of `𝔸²`).

Proof: `goodLine_range` (Range) for `ρ ∘ geoC` over `K = 𝔽̄_q` gives a constant slope `s0`; `k' = 𝔽_q(s0)`; the pull point
over `K` is moved to `k'` by `wLine` (LineA), and `iStar_wLine` compares the images.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtArithB3 EtPi1Geo

section Data

end Data

section Image

variable (p : ℕ) [Fact p.Prime] (Fq k' K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k'] [Fintype k']
  [CharP k' p] [Field K] [IsAlgClosed K] [Algebra Fq k'] [Algebra Fq K] [Algebra k' K] [IsScalarTower Fq k' K]
  [Algebra.IsAlgebraic Fq K] [Algebra.IsAlgebraic k' K]

variable {Gf : Type} [Group Gf] [Algebra Fq[X][X] k'[X]]

/-- `π₁^geo` written with `#k'` or with `p`. -/
theorem pi1geo_card {A F : Type} [CommRing A] [Field F] [Algebra A F] :
    pi1geo A F (Fintype.card Fq) = pi1geo A F p := by
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq p
  rw [hn, pi1geo_pow A F p n.pos]

end Image

end RamanujanPetersson.FibBoundB

end

end


