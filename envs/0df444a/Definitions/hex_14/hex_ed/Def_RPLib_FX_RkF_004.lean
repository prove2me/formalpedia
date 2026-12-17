-- Prove2me | Definitions.hex_14.hex_ed.Def_RPLib_FX_RkF_004
-- name    : RPLib_FX_RkF_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:18:46.674417+00:00
-- url     : https://prove2.me/theorems/14ed803a-7824-5041-bda9-8fcd2a7df7cf
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 004
-- statement:
--   File 004 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
--   * `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
--   * `S4.Def_RP_FibBound_B_Trans`: S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`
--   * `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
--   * `S4.Def_RP_FibBound_B_Pi`: S4-FibBound-B, step Pi: the prime of a finite cover cut out by a pull point
--   * `S4.Def_RP_FibBound_B_O3a`: S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 004

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
* `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
* `S4.Def_RP_FibBound_B_Trans`: S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`
* `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
* `S4.Def_RP_FibBound_B_Pi`: S4-FibBound-B, step Pi: the prime of a finite cover cut out by a pull point
* `S4.Def_RP_FibBound_B_O3a`: S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`
-/

set_option autoImplicit false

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

/-- `w : O_A → O_B` restricts to `A → B` on constants of the charts. -/
def IsPullPt (w : proChart A K A →+* proChart B L B) : Prop :=
  ∀ a : A, w (algebraMap A _ a) = algebraMap B _ (algebraMap A B a)

/-- `π₁(B)` fixes `B` inside `O_B`. -/
theorem smul_algebraMap_B (σ : Pi1 B L) (c : B) :
    σ • algebraMap B (proChart B L B) c = algebraMap B (proChart B L B) c := by
  apply Subtype.ext
  show σ (algebraMap B (maxUnram B L) c) = algebraMap B (maxUnram B L) c
  rw [IsScalarTower.algebraMap_apply B L (maxUnram B L), AlgEquiv.commutes]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- The monic `minpoly A b` of `b ∈ O_A` splits in `O_A`. -/
theorem splits_minpoly (b : proChart A K A) :
    ((minpoly A (b : maxUnram A K)).map (algebraMap A (proChart A K A))).Splits := by
  have hb : IsIntegral A (b : maxUnram A K) := b.2
  have hK : minpoly K (b : maxUnram A K) = (minpoly A (b : maxUnram A K)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hb
  have hsp : ((minpoly A (b : maxUnram A K)).map (algebraMap A (maxUnram A K))).Splits := by
    have h := Normal.splits (inferInstance : Normal K (maxUnram A K)) (b : maxUnram A K)
    rwa [hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  refine Splits.of_splits_map_of_injective (i := algebraMap (proChart A K A) (maxUnram A K))
    Subtype.val_injective ?_ fun r hr => ?_
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
    have hr0 : aeval r (minpoly A (b : maxUnram A K)) = 0 := by
      rw [mem_roots', IsRoot.def, eval_map_algebraMap] at hr
      exact hr.2
    have hri : IsIntegral A r := ⟨_, minpoly.monic hb, by rwa [← aeval_def]⟩
    exact ⟨⟨r, hri⟩, rfl⟩

/-- `aeval b (minpoly A b) = 0` inside `O_A`. -/
theorem aeval_minpoly_O (b : proChart A K A) : aeval b (minpoly A (b : maxUnram A K)) = 0 := by
  apply Subtype.val_injective
  rw [Polynomial.aeval_subalgebra_coe]
  exact minpoly.aeval A _

/-- Evaluation through `w` of an `A`-polynomial. -/
theorem eval_map_w (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (f : A[X]) (b : proChart A K A) :
    (f.map (algebraMap A B)).eval₂ (algebraMap B (proChart B L B)) (w b) = w (aeval b f) := by
  rw [eval₂_map, aeval_def, hom_eval₂]
  congr 1
  exact (RingHom.ext fun a => hw a).symm

omit [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] in
/-- A root of the image of a split monic polynomial over a domain lies in the image. -/
theorem mem_range_of_splits {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] {f : R[X]}
    (hf : f.Splits) (hm : f.Monic) (i : R →+* S) {x : S} (hx : (f.map i).eval x = 0) : x ∈ i.range := by
  rw [hf.eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod, Multiset.map_map, eval_multiset_prod,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hx
  obtain ⟨r, -, hr⟩ := hx
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hr
  exact ⟨r, (sub_eq_zero.1 hr).symm⟩

/-- **`π₁(B)` preserves the image of `w`**: `σ • w b` is a root of `minpoly A b`, which splits in `O_A`. -/
theorem smul_mem_range (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L)
    (b : proChart A K A) : σ • w b ∈ w.range := by
  have hb : IsIntegral A (b : maxUnram A K) := b.2
  refine mem_range_of_splits (splits_minpoly b) ((minpoly.monic hb).map _) w ?_
  let φ : proChart B L B →+* proChart B L B := MulSemiringAction.toRingHom (Pi1 B L) (proChart B L B) σ
  have hφ : φ.comp (algebraMap B (proChart B L B)) = algebraMap B (proChart B L B) :=
    RingHom.ext fun c => smul_algebraMap_B σ c
  have h1 : ((minpoly A (b : maxUnram A K)).map (algebraMap A B)).eval₂ (algebraMap B (proChart B L B))
      (w b) = 0 := by
    rw [eval_map_w w hw, aeval_minpoly_O, map_zero]
  have h2 := hom_eval₂ ((minpoly A (b : maxUnram A K)).map (algebraMap A B)) (algebraMap B (proChart B L B)) φ (w b)
  rw [hφ, h1, map_zero] at h2
  rw [eval_map, eval₂_map]
  have h3 : w.comp (algebraMap A (proChart A K A)) = (algebraMap B (proChart B L B)).comp (algebraMap A B) :=
    RingHom.ext fun a => hw a
  rw [h3, ← eval₂_map]
  exact h2.symm

theorem quotientKerEquivRange_mk (w : proChart A K A →+* proChart B L B) (b : proChart A K A) :
    ((RingHom.quotientKerEquivRange w (Ideal.Quotient.mk _ b) : w.range) : proChart B L B) = w b := rfl

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbL =====
section

/-!
# S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)

* `rangeAutG`, `resAutG`, **`exists_lift_fin`**: for a finite group `G` acting on `R` with
  `Algebra.IsInvariant A R G`, a ring map `φ : R → T` into a domain and a ring automorphism `τ` of `T`
  preserving `φ(R)` and fixing `φ(A)`, some `g ∈ G` has `φ (g • y) = τ (φ y)` (Mathlib's
  `Ideal.Quotient.stabilizerHom_surjective`);
* `splits_minpoly_O0`, `aeval_minpoly_O0`: for `L0` Galois over `K`, `minpoly A y` splits in
  `integralClosure A L0`;
* `aeval_psi_minpoly`, **`mem_range_of_aeval`**: for `ψ0 : integralClosure A L0 → Ω` compatible with
  `A → B → L → Ω`, every root in `Ω` of `minpoly A y` (pushed to `L`) is in the range of `ψ0`;
  `algHom_mem_range`: so `σ (ψ0 y) ∈ range ψ0` for every `L`-algebra map `σ : Ω → Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section LiftFin

end LiftFin

section Roots

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [IsGalois K L0]

/-- `minpoly A y` splits in `integralClosure A L0`. -/
theorem splits_minpoly_O0 (y : integralClosure A L0) :
    ((minpoly A (y : L0)).map (algebraMap A (integralClosure A L0))).Splits := by
  have hy : IsIntegral A (y : L0) := y.2
  have hK : minpoly K (y : L0) = (minpoly A (y : L0)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hy
  have hsp : ((minpoly A (y : L0)).map (algebraMap A L0)).Splits := by
    have h := Normal.splits (inferInstance : Normal K L0) (y : L0)
    rwa [hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  refine Splits.of_splits_map_of_injective (i := algebraMap (integralClosure A L0) L0)
    Subtype.val_injective ?_ fun r hr => ?_
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
    have hr0 : aeval r (minpoly A (y : L0)) = 0 := by
      rw [mem_roots', IsRoot.def, eval_map_algebraMap] at hr
      exact hr.2
    have hri : IsIntegral A r := ⟨_, minpoly.monic hy, by rwa [← aeval_def]⟩
    exact ⟨⟨r, hri⟩, rfl⟩

theorem aeval_minpoly_O0 (y : integralClosure A L0) : aeval y (minpoly A (y : L0)) = 0 := by
  apply Subtype.val_injective
  rw [Polynomial.aeval_subalgebra_coe]
  exact minpoly.aeval A _

variable {Ω : Type} [Field Ω] [Algebra L Ω] (ψ0 : integralClosure A L0 →+* Ω)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) = algebraMap L Ω (algebraMap B L (algebraMap A B a)))

include hψ0

theorem psi_comp_algebraMap :
    ψ0.comp (algebraMap A (integralClosure A L0)) =
      (algebraMap L Ω).comp ((algebraMap B L).comp (algebraMap A B)) :=
  RingHom.ext hψ0

/-- `ψ0 y` is a root of `minpoly A y` pushed to `L`. -/
theorem aeval_psi_minpoly (y : integralClosure A L0) :
    aeval (ψ0 y) ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
  rw [aeval_def, eval₂_map, ← psi_comp_algebraMap L0 ψ0 hψ0, ← hom_eval₂, ← aeval_def,
    aeval_minpoly_O0, map_zero]

/-- **Roots lie in the range**: a root in `Ω` of `minpoly A y` (pushed to `L`) is some `ψ0 y'`. -/
theorem mem_range_of_aeval (y : integralClosure A L0) {r : Ω}
    (hr : aeval r ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0) :
    r ∈ ψ0.range := by
  have hy : IsIntegral A (y : L0) := y.2
  refine mem_range_of_splits (splits_minpoly_O0 L0 y) ((minpoly.monic hy).map _) ψ0 ?_
  rw [Polynomial.map_map, psi_comp_algebraMap L0 ψ0 hψ0, ← Polynomial.map_map, eval_map_algebraMap]
  exact hr

/-- `L`-algebra maps `Ω → Ω` preserve the range of `ψ0`. -/
theorem algHom_mem_range (σ : Ω →ₐ[L] Ω) (y : integralClosure A L0) : σ (ψ0 y) ∈ ψ0.range := by
  refine mem_range_of_aeval L0 ψ0 hψ0 y ?_
  rw [Polynomial.aeval_algHom_apply, aeval_psi_minpoly L0 ψ0 hψ0, map_zero]

end Roots

end RamanujanPetersson.EtArithB3

end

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

theorem isIntegral_psi (y : integralClosure A L0) : IsIntegral B (ψ0 y) := by
  have hy : IsIntegral A (y : L0) := y.2
  refine ⟨(minpoly A (y : L0)).map (algebraMap A B), (minpoly.monic hy).map _, ?_⟩
  have h := aeval_psi_minpoly L0 ψ0 hψ0 y
  rw [aeval_def, eval₂_map] at h
  rw [eval₂_map, IsScalarTower.algebraMap_eq B L (AlgebraicClosure L), RingHom.comp_assoc]
  exact h

end EmbU

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbW =====
section

/-!
# S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`

`A → B` onto with kernel `P`, `A` a noetherian normal domain, `A_P` a DVR (consumers: `P = (f)` in
`k'[T₁, T₂]`).
* `exists_psi`: a ring map `ψ : O_A → L̄` compatible with `A → B → L` (a prime `Q₁` of `O_A` over `P`,
  then `IsAlgClosed.lift` of the integral `B`-domain `O_A ⧸ Q₁`);
* `psi_mem_maxUnram`: `ψ(O_A) ⊆ L_U = maxUnram B L` (each `x` lies in a finite level `L0`, and
  `L(ψ(O_{L0})) ∈ unramSet B L` by EmbU);
* `wOf`, **`exists_pullPt`**: a ring map `w : O_A → O_B` with `IsPullPt w` (the input of Act/Cont/Frob).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section EmbW

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra A B]

theorem algebraMap_O_injective : Function.Injective (algebraMap A (proChart A K A)) := by
  intro x y h
  have h1 := congrArg (fun z : proChart A K A => ((z : maxUnram A K) : AlgebraicClosure K)) h
  change algebraMap A (AlgebraicClosure K) x = algebraMap A (AlgebraicClosure K) y at h1
  rw [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K) x,
    IsScalarTower.algebraMap_apply A K (AlgebraicClosure K) y] at h1
  exact IsFractionRing.injective A K ((algebraMap K _).injective h1)

/-- `B ≅ A ⧸ P → O_A ⧸ Q₁`. -/
def betaQ (hs : Function.Surjective (algebraMap A B)) (Q1 : Ideal (proChart A K A))
    (hQ1 : RingHom.ker (algebraMap A B) ≤ Q1.comap (algebraMap A (proChart A K A))) :
    B →+* proChart A K A ⧸ Q1 :=
  (Ideal.quotientMap Q1 (algebraMap A (proChart A K A)) hQ1).comp
    (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom

theorem betaQ_algebraMap (hs : Function.Surjective (algebraMap A B)) (Q1 : Ideal (proChart A K A))
    (hQ1 : RingHom.ker (algebraMap A B) ≤ Q1.comap (algebraMap A (proChart A K A))) (a : A) :
    betaQ hs Q1 hQ1 (algebraMap A B a) = Ideal.Quotient.mk Q1 (algebraMap A _ a) := by
  have e : (RingHom.quotientKerEquivOfSurjective hs).symm (algebraMap A B a) =
      Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  show Ideal.quotientMap Q1 (algebraMap A (proChart A K A)) hQ1
    ((RingHom.quotientKerEquivOfSurjective hs).symm (algebraMap A B a)) = _
  rw [e, Ideal.quotientMap_mk]

theorem betaQ_injective (hs : Function.Surjective (algebraMap A B)) (Q1 : Ideal (proChart A K A))
    (hQ1 : Q1.comap (algebraMap A (proChart A K A)) = RingHom.ker (algebraMap A B)) :
    Function.Injective (betaQ hs Q1 hQ1.ge) := by
  have h1 : Function.Injective (Ideal.quotientMap Q1 (algebraMap A (proChart A K A)) hQ1.ge) :=
    Ideal.quotientMap_injective' hQ1.le
  exact h1.comp (RingHom.quotientKerEquivOfSurjective hs).symm.injective

/-- **A point `ψ : O_A → L̄` over `A → B → L`.** -/
theorem exists_psi (hs : Function.Surjective (algebraMap A B)) :
    ∃ ψ : proChart A K A →+* AlgebraicClosure L, ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)) := by
  have hbot : (⊥ : Ideal (proChart A K A)).comap (algebraMap A (proChart A K A)) ≤
      RingHom.ker (algebraMap A B) := fun a ha => by
    have h0 : algebraMap A (proChart A K A) a = algebraMap A (proChart A K A) 0 := by
      rw [map_zero]
      exact Ideal.mem_bot.mp (Ideal.mem_comap.mp ha)
    rw [algebraMap_O_injective h0]
    exact zero_mem _
  haveI : (RingHom.ker (algebraMap A B)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q1, -, hQ1p, hQ1⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker (algebraMap A B)) ⊥ hbot
  letI : Algebra B (proChart A K A ⧸ Q1) := (betaQ hs Q1 hQ1.ge).toAlgebra
  have hc : (algebraMap B (proChart A K A ⧸ Q1)).comp (algebraMap A B) =
      (Ideal.Quotient.mk Q1).comp (algebraMap A (proChart A K A)) :=
    RingHom.ext fun a => betaQ_algebraMap hs Q1 hQ1.ge a
  haveI : Module.IsTorsionFree B (proChart A K A ⧸ Q1) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (betaQ_injective hs Q1 hQ1)
  haveI : Module.IsTorsionFree B (AlgebraicClosure L) := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2 ?_
    rw [IsScalarTower.algebraMap_eq B L (AlgebraicClosure L)]
    exact (algebraMap L _).injective.comp (IsFractionRing.injective B L)
  haveI : Algebra.IsIntegral B (proChart A K A ⧸ Q1) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx : IsIntegral A (x : maxUnram A K) := x.2
    refine ⟨(minpoly A (x : maxUnram A K)).map (algebraMap A B), (minpoly.monic hx).map _, ?_⟩
    rw [eval₂_map, hc, ← hom_eval₂, ← aeval_def, aeval_minpoly_O, map_zero]⟩
  haveI : Algebra.IsAlgebraic B (proChart A K A ⧸ Q1) := Algebra.IsIntegral.isAlgebraic
  let ψD : (proChart A K A ⧸ Q1) →ₐ[B] AlgebraicClosure L := IsAlgClosed.lift
  refine ⟨ψD.toRingHom.comp (Ideal.Quotient.mk Q1), fun a => ?_⟩
  show ψD (Ideal.Quotient.mk Q1 (algebraMap A _ a)) = _
  rw [← betaQ_algebraMap hs Q1 hQ1.ge a]
  exact (ψD.commutes (algebraMap A B a)).trans
    (IsScalarTower.algebraMap_apply B L (AlgebraicClosure L) _)

/-- The inclusion `integralClosure A L0 → O_A` for `L0 ≤ K_U`. -/
def jO (L0 : IntermediateField K (AlgebraicClosure K)) (hle : L0 ≤ maxUnram A K) :
    integralClosure A L0 →+* proChart A K A where
  toFun y := ⟨IntermediateField.inclusion hle (y : L0), IsIntegral.map (IntermediateField.inclusion hle) y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (IntermediateField.inclusion hle) (x : L0) y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (IntermediateField.inclusion hle) (x : L0) y)

variable (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp] [IsLocalRing Rp] [IsDedekindDomain Rp]

/-- The inclusion `K_U(B) → L̄` over `B`. -/
def valMU : maxUnram B L →ₐ[B] AlgebraicClosure L :=
  { (maxUnram B L).val.toRingHom with commutes' := fun _ => rfl }

omit [IsDomain B] [IsFractionRing B L] in
theorem isIntegral_psi_O (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (x : proChart A K A) : IsIntegral B (ψ x) := by
  have hx : IsIntegral A (x : maxUnram A K) := x.2
  refine ⟨(minpoly A (x : maxUnram A K)).map (algebraMap A B), (minpoly.monic hx).map _, ?_⟩
  have hc : ψ.comp (algebraMap A (proChart A K A)) =
      (algebraMap L (AlgebraicClosure L)).comp ((algebraMap B L).comp (algebraMap A B)) :=
    RingHom.ext hψ
  rw [eval₂_map, IsScalarTower.algebraMap_eq B L (AlgebraicClosure L), RingHom.comp_assoc, ← hc,
    ← hom_eval₂, ← aeval_def, aeval_minpoly_O, map_zero]

end EmbW

section Exists

end Exists

end RamanujanPetersson.EtArithB3

end

end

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

omit [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] in
include hw in
/-- Frobenius elements at points (`Lefschetz.IsFrobPt`) pull back along `i_*`. -/
theorem isFrobPt_iStar' {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : B →+* Ω) {F : Pi1 B L} {δ : Pi1 A K}
    (hδ : ∀ b, w (δ • b) = F • w b) (hF : IsFrobPt B L Fr u F) :
    IsFrobPt A K Fr (u.comp (algebraMap A B)) δ := by
  obtain ⟨v, hv, hvF⟩ := hF
  refine ⟨v.comp w, RingHom.ext fun a => ?_, fun b => ?_⟩
  · show v (w (algebraMap A _ a)) = u (algebraMap A B a)
    rw [hw a, ← hv]
    rfl
  · show v (w (δ • b)) = Fr (v (w b))
    rw [hδ]
    exact hvF (w b)

end Frob

end RamanujanPetersson.EtArithB3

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

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3 EtPi1Geo

section LineAr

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


