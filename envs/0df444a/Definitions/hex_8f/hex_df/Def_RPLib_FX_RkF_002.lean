-- Prove2me | Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
-- name    : RPLib_FX_RkF_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:16:33.155379+00:00
-- url     : https://prove2.me/theorems/8fdf34c4-e274-5023-b27e-c64ba98cef30
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 002
-- statement:
--   File 002 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_InstA2`: S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`
--   * `S4.Def_RP_FibBound_B_Slope`: S4-FibBound-B (route L), step Slope: lines of slope `s0` through the origin of `A²`
--   * `S4.Def_RP_FibBound_B_NoPMF`: S4-FibBound-B, step NoPMF: "no proper monic factor"
--   * `S4.Def_RP_FibBound_B_Gen`: S4-FibBound-B, step Gen (L1): generic irreducibility along the slope family
--   * `S4.Def_RP_FibBound_B_Mv`: S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`
--   * `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
--   * `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
--   * `S4.Def_RP_FibBound_B_Desc`: S4-FibBound-B, step Desc: descending bounded power-series factors to polynomials
--   * `S4.Def_RP_FibBound_B_Bad1`: S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products
--   * `S4.Def_RP_FibBound_B_Deg`: S4-FibBound-B, step Deg: degree bounds uniform in the slope
--   * `S4.Def_RP_FibBound_B_Bad2`: S4-FibBound-B, step Bad2: finitely many bad slopes
--   * `S4.Def_RP_FibBound_B_Fin`: S4-FibBound-B, step Fin: a good slope defined over a finite field
--   * `S4.Def_RP_FibBound_B_DVR`: S4-FibBound-B, step DVR: the line `X₀ = s0·X₁` is a regular height-one prime of `A²`
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--   * `S4.Def_RP_FibBound_B_Res`: S4-FibBound-B, step Res: the residue field of `A_(ker f)` maps to `Frac B`
--   * `S4.Def_RP_FibBound_B_Loc`: S4-FibBound-B, step Loc: primes over a height-one prime after localization
--   * `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
--   * `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
--   * `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
--   * `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
--   * `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_bc.hex_91.Def_RPLib_FX_Lisse2D_080

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 002

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_InstA2`: S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`
* `S4.Def_RP_FibBound_B_Slope`: S4-FibBound-B (route L), step Slope: lines of slope `s0` through the origin of `A²`
* `S4.Def_RP_FibBound_B_NoPMF`: S4-FibBound-B, step NoPMF: "no proper monic factor"
* `S4.Def_RP_FibBound_B_Gen`: S4-FibBound-B, step Gen (L1): generic irreducibility along the slope family
* `S4.Def_RP_FibBound_B_Mv`: S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`
* `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
* `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
* `S4.Def_RP_FibBound_B_Desc`: S4-FibBound-B, step Desc: descending bounded power-series factors to polynomials
* `S4.Def_RP_FibBound_B_Bad1`: S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products
* `S4.Def_RP_FibBound_B_Deg`: S4-FibBound-B, step Deg: degree bounds uniform in the slope
* `S4.Def_RP_FibBound_B_Bad2`: S4-FibBound-B, step Bad2: finitely many bad slopes
* `S4.Def_RP_FibBound_B_Fin`: S4-FibBound-B, step Fin: a good slope defined over a finite field
* `S4.Def_RP_FibBound_B_DVR`: S4-FibBound-B, step DVR: the line `X₀ = s0·X₁` is a regular height-one prime of `A²`
* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
* `S4.Def_RP_FibBound_B_Res`: S4-FibBound-B, step Res: the residue field of `A_(ker f)` maps to `Frac B`
* `S4.Def_RP_FibBound_B_Loc`: S4-FibBound-B, step Loc: primes over a height-one prime after localization
* `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
* `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
* `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
* `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
* `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
-/

set_option autoImplicit false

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

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X][X] FK]
  [IsFractionRing k[X][X] FK]

/-- `𝔽_q[X] → k[X]` coefficientwise (local use only). -/
abbrev alg1 : Algebra Fq[X] k[X] := Polynomial.algebra Fq k

/-- `𝔽_q[X][Y] → k[X][Y]` coefficientwise (local use only). -/
abbrev algPK2 : Algebra Fq[X][X] k[X][X] := @Polynomial.algebra Fq[X] k[X] _ _ (alg1 Fq k)

/-- `F2 = Frac 𝔽_q[X][Y]`. -/
abbrev F2 : Type := FractionRing Fq[X][X]

/-- The coefficientwise map `𝔽_q[X][Y] → k[X][Y]`. -/
abbrev mapPK2 : Fq[X][X] →+* k[X][X] := mapRingHom (mapRingHom (algebraMap Fq k))

theorem injective_PF2 : Function.Injective ((algebraMap k[X][X] FK).comp (mapPK2 Fq k)) :=
  (IsFractionRing.injective k[X][X] FK).comp (map_injective _ (map_injective _ (algebraMap Fq k).injective))

/-- `𝔽_q[X][Y] → FK` through `k[X][Y]` (local use only). -/
abbrev algPF2 : Algebra Fq[X][X] FK := ((algebraMap k[X][X] FK).comp (mapPK2 Fq k)).toAlgebra

/-- `F2 → FK` (local use only). -/
abbrev algRF2 : Algebra (F2 Fq) FK :=
  (IsFractionRing.lift (K := F2 Fq) (injective_PF2 Fq k FK)).toAlgebra

/-- `k → FK` (local use only). -/
abbrev algKF2 : Algebra k FK := ((algebraMap k[X][X] FK).comp (C.comp C)).toAlgebra

theorem algRF2_alg (a : Fq[X][X]) : letI := algRF2 Fq k FK
    algebraMap (F2 Fq) FK (algebraMap Fq[X][X] (F2 Fq) a) = algebraMap k[X][X] FK (mapPK2 Fq k a) := by
  letI := algRF2 Fq k FK
  exact IsFractionRing.lift_algebraMap _ a

theorem tower_PRF2 : letI := algRF2 Fq k FK; letI := algPF2 Fq k FK; IsScalarTower Fq[X][X] (F2 Fq) FK := by
  letI := algRF2 Fq k FK; letI := algPF2 Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := F2 Fq) (injective_PF2 Fq k FK) a).symm

omit [IsFractionRing k[X][X] FK] in
theorem tower_PKF2 : letI := algPK2 Fq k; letI := algPF2 Fq k FK; IsScalarTower Fq[X][X] k[X][X] FK := by
  letI := algPK2 Fq k; letI := algPF2 Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algRF2_X : letI := algRF2 Fq k FK
    algebraMap (F2 Fq) FK (algebraMap Fq[X][X] (F2 Fq) X) = algebraMap k[X][X] FK X := by
  rw [algRF2_alg, coe_mapRingHom, map_X]

theorem algRF2_CX : letI := algRF2 Fq k FK
    algebraMap (F2 Fq) FK (algebraMap Fq[X][X] (F2 Fq) (C X)) = algebraMap k[X][X] FK (C X) := by
  rw [algRF2_alg, coe_mapRingHom, map_C, coe_mapRingHom, map_X]

/-- `FK = F2(k)`. -/
theorem mem_adjoin_A2 (y : FK) : letI := algRF2 Fq k FK; letI := algKF2 k FK
    y ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
  letI := algRF2 Fq k FK; letI := algKF2 k FK
  have hX : algebraMap k[X][X] FK X ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    rw [← algRF2_X Fq k FK]
    exact IntermediateField.algebraMap_mem _ _
  have hCX : algebraMap k[X][X] FK (C X) ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    rw [← algRF2_CX Fq k FK]
    exact IntermediateField.algebraMap_mem _ _
  have hk : ∀ c : k, algebraMap k[X][X] FK (C (C c)) ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) :=
    fun c => subset_adjoin _ _ ⟨c, rfl⟩
  have hpoly1 : ∀ g : k[X], algebraMap k[X][X] FK (C g) ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    intro g
    rw [g.as_sum_range_C_mul_X_pow, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow]
    exact mul_mem (hk _) (pow_mem hCX _)
  have hpoly : ∀ f : k[X][X], algebraMap k[X][X] FK f ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    intro f
    rw [f.as_sum_range_C_mul_X_pow, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_mem (hpoly1 _) (pow_mem hX _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X][X]) y
  exact div_mem (hpoly a) (hpoly b)

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] [Finite Fq] in
theorem charP_F2 : CharP (F2 Fq) p :=
  charP_of_injective_ringHom (f := (algebraMap Fq[X][X] (F2 Fq)).comp ((C : Fq[X] →+* Fq[X][X]).comp C))
    ((IsFractionRing.injective Fq[X][X] (F2 Fq)).comp (C_injective.comp C_injective)) p

omit [Fact p.Prime] in
theorem hgen_A2 [Algebra.IsAlgebraic Fq k] : letI := algRF2 Fq k FK
    ∀ c : FK, c ∈ adjoin (F2 Fq) {x : FK | IsConst p x} := by
  letI := algRF2 Fq k FK; letI := algKF2 k FK
  exact hgen_of p (F2 Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A2 Fq k FK)

include p in
theorem isAlgebraic_A2 [Algebra.IsAlgebraic Fq k] : letI := algRF2 Fq k FK
    Algebra.IsAlgebraic (F2 Fq) FK := by
  letI := algRF2 Fq k FK; letI := algKF2 k FK
  exact isAlgebraic_of p (F2 Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A2 Fq k FK)

omit [IsFractionRing k[X][X] FK] [Fact p.Prime] [Finite Fq] [CharP Fq p] in
theorem isIntegral_A2 [Algebra.IsAlgebraic Fq k] : letI := algPK2 Fq k; Algebra.IsIntegral Fq[X][X] k[X][X] := by
  letI := alg1 Fq k; letI := algPK2 Fq k
  infer_instance

omit [IsFractionRing k[X][X] FK] in
theorem hcl_A2 [IsAlgClosed k] :
    ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKF2 k FK
  hcl_of_isAlgClosed p FK k

end A2

section CmpA2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X][X] FK] [IsFractionRing k[X][X] FK]

/-- **PI1-CMP for `A²`**: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], F2)`, conjugation by `iotaA2`. -/
def cmpA2 : Pi1 k[X][X] FK ≃ₜ* pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq) :=
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  cmp p Fq[X][X] (F2 Fq) FK k[X][X] (Fintype.card Fq) (hgen_A2 Fq k FK p) (hq_A1 Fq p) (hcl_A2 k FK p)

/-- The `F2`-embedding `FK → F̄2` (`phiFK`). -/
def phiA2 : FK →+* AlgebraicClosure (F2 Fq) :=
  letI := algRF2 Fq k FK
  haveI := isAlgebraic_A2 Fq k FK p
  (phiFK (F2 Fq) FK).toRingHom

end CmpA2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_FibBound_B_Slope =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L), step Slope: lines of slope `s0` through the origin of `A²`

`A2 K = K[X₀,X₁]`.
* `slopeHom K s0 : A2 K → K[b]`, `X₀ ↦ s0·b`, `X₁ ↦ b` (the line through `0` with direction `(s0, 1)`);
* `genSlope K : A2 K → K[s][b]`, `X₀ ↦ s·b`, `X₁ ↦ b` (the generic slope; inner variable `s`, outer `b`);
* `evalS K s0 : K[s][b] → K[b]` (`s ↦ s0` coefficientwise), with **`evalS_comp_genSlope`**;
* `Qs P`, `Qs0 P s0`: the images of `P ∈ A2 K[T]`, and `eval_zero_comp_genSlope` (the fibre `b = 0` is the origin).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- The coordinate ring `K[X₀,X₁]` of `A²_K`. -/
abbrev A2 (K : Type) [Field K] : Type := MvPolynomial (Fin 2) K

variable (K : Type) [Field K]

/-- The line of slope `s0` through the origin: `X₀ ↦ s0·b`, `X₁ ↦ b`. -/
def slopeHom (s0 : K) : A2 K →+* K[X] :=
  MvPolynomial.eval₂Hom C ![C s0 * X, X]

/-- The generic slope `A2 K → K[s][b]`: `X₀ ↦ s·b`, `X₁ ↦ b` (`s` is the inner variable). -/
def genSlope : A2 K →+* K[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X * X, X]

/-- Specialise the slope variable: `K[s][b] → K[b]`, `s ↦ s0`. -/
def evalS (s0 : K) : K[X][X] →+* K[X] :=
  Polynomial.mapRingHom (Polynomial.evalRingHom s0)

theorem slopeHom_C (s0 c : K) : slopeHom K s0 (MvPolynomial.C c) = C c :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem slopeHom_X0 (s0 : K) : slopeHom K s0 (MvPolynomial.X 0) = C s0 * X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem slopeHom_X1 (s0 : K) : slopeHom K s0 (MvPolynomial.X 1) = X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem genSlope_C (c : K) : genSlope K (MvPolynomial.C c) = C (C c) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem genSlope_X0 : genSlope K (MvPolynomial.X 0) = C X * X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem genSlope_X1 : genSlope K (MvPolynomial.X 1) = X :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- **Specialising the generic slope gives the line of slope `s0`.** -/
theorem evalS_comp_genSlope (s0 : K) : (evalS K s0).comp (genSlope K) = slopeHom K s0 := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [RingHom.comp_apply, genSlope_C, slopeHom_C, evalS, coe_mapRingHom, map_C, coe_evalRingHom, eval_C]
  · rw [RingHom.comp_apply, genSlope_X0, slopeHom_X0, evalS, coe_mapRingHom, Polynomial.map_mul, map_C,
      map_X, coe_evalRingHom, eval_X]
  · rw [RingHom.comp_apply, genSlope_X1, slopeHom_X1, evalS, coe_mapRingHom, map_X]

/-- **The fibre `b = 0` of the generic slope is the origin:** `(genSlope f)(b = 0) = C (f(0,0))`. -/
theorem eval_zero_comp_genSlope :
    (Polynomial.evalRingHom (0 : K[X])).comp (genSlope K) = C.comp (MvPolynomial.eval (0 : Fin 2 → K)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [RingHom.comp_apply, RingHom.comp_apply, genSlope_C, coe_evalRingHom, eval_C, MvPolynomial.eval_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, genSlope_X0, coe_evalRingHom, eval_mul, eval_X, mul_zero,
      MvPolynomial.eval_X, Pi.zero_apply, map_zero]
  · rw [RingHom.comp_apply, RingHom.comp_apply, genSlope_X1, coe_evalRingHom, eval_X, MvPolynomial.eval_X,
      Pi.zero_apply, map_zero]

variable {K}

/-- The generic slope image `P(s·b, b; T) ∈ K[s][b][T]` of `P ∈ A2 K[T]`. -/
def Qs (P : (A2 K)[X]) : K[X][X][X] := P.map (genSlope K)

/-- The image `P(s0·b, b; T) ∈ K[b][T]` of `P` on the line of slope `s0`. -/
def Qs0 (P : (A2 K)[X]) (s0 : K) : K[X][X] := P.map (slopeHom K s0)

theorem Qs_map_evalS (P : (A2 K)[X]) (s0 : K) : (Qs P).map (evalS K s0) = Qs0 P s0 := by
  rw [Qs, Qs0, Polynomial.map_map, evalS_comp_genSlope]

theorem Qs_monic {P : (A2 K)[X]} (hP : P.Monic) : (Qs P).Monic := hP.map _

theorem Qs0_monic {P : (A2 K)[X]} (hP : P.Monic) (s0 : K) : (Qs0 P s0).Monic := hP.map _

theorem natDegree_Qs {P : (A2 K)[X]} (hP : P.Monic) : (Qs P).natDegree = P.natDegree :=
  hP.natDegree_map _

theorem natDegree_Qs0 {P : (A2 K)[X]} (hP : P.Monic) (s0 : K) : (Qs0 P s0).natDegree = P.natDegree :=
  hP.natDegree_map _

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_NoPMF =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step NoPMF: "no proper monic factor"

`NoPMF F`: every monic divisor of `F` has degree `0` or `deg F`. For monic `F` of positive degree over any
domain this is irreducibility (`irreducible_of_noPMF`); it pulls back along every ring map
(`NoPMF.of_map`), which is all the descent the unit needs (no Gauss lemma for the pull-back direction).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- `F` has no monic divisor of degree strictly between `0` and `deg F`. -/
def NoPMF {R : Type} [CommRing R] (F : R[X]) : Prop :=
  ∀ G : R[X], G.Monic → G ∣ F → G.natDegree = 0 ∨ G.natDegree = F.natDegree

/-- **`NoPMF` pulls back** along any ring map to a nontrivial ring, for monic `F`. -/
theorem NoPMF.of_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {F : R[X]}
    (hF : F.Monic) (h : NoPMF (F.map f)) : NoPMF F := by
  intro G hG hGF
  have h1 := h (G.map f) (hG.map f) (Polynomial.map_dvd f hGF)
  rwa [hG.natDegree_map f, hF.natDegree_map f] at h1

/-- Irreducible polynomials over a domain have `NoPMF`. -/
theorem noPMF_of_irreducible {R : Type} [CommRing R] [IsDomain R] {F : R[X]} (hF : Irreducible F) :
    NoPMF F := by
  intro G hG ⟨H, hH⟩
  rcases hF.isUnit_or_isUnit hH with hu | hu
  · exact Or.inl (natDegree_eq_zero_of_isUnit hu)
  · right
    rw [hH, natDegree_mul hG.ne_zero hu.ne_zero, natDegree_eq_zero_of_isUnit hu, add_zero]

/-- **Monic, positive degree and `NoPMF` give irreducibility**, over any domain. -/
theorem irreducible_of_noPMF {R : Type} [CommRing R] [IsDomain R] {F : R[X]} (hm : F.Monic)
    (hd : 0 < F.natDegree) (h : NoPMF F) : Irreducible F := by
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h1 => by rw [h1, natDegree_one] at hd; exact lt_irrefl 0 hd, fun f g hf hg hfg => ?_⟩
  rcases h f hf ⟨g, hfg.symm⟩ with h0 | h0
  · exact Or.inl h0
  · right
    have h2 := hf.natDegree_mul hg
    rw [hfg, h0] at h2
    omega

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Gen =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Gen (L1): generic irreducibility along the slope family

`K(s, b) = K(X₀, X₁)` through `s = X₀/X₁`, `b = X₁`: the ring map `psi : K[s][b] → FK2 K` with
`psi ∘ genSlope = algebraMap`. Hence **`noPMF_Qs`**: if `P` has `NoPMF` over `FK2 K = Frac(A2 K)`, then the
generic slope image `Qs P` has `NoPMF` over `K[s][b]` (pull-back along `psi`). No algebraic closure of `K(s)`
is needed.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- The function field `K(X₀, X₁)` of `A²`. -/
abbrev FK2 (K : Type) [Field K] : Type := FractionRing (A2 K)

variable (K : Type) [Field K]

/-- The coordinate functions `X₀, X₁` in `FK2 K`. -/
def xK (i : Fin 2) : FK2 K := algebraMap (A2 K) (FK2 K) (MvPolynomial.X i)

/-- Constants. -/
def cK : K →+* FK2 K := (algebraMap (A2 K) (FK2 K)).comp MvPolynomial.C

/-- `K[s][b] → K(X₀, X₁)`, `s ↦ X₀/X₁`, `b ↦ X₁`. -/
def psi : K[X][X] →+* FK2 K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (cK K) (xK K 0 / xK K 1)) (xK K 1)

theorem xK_one_ne_zero : xK K 1 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (A2 K) (FK2 K))).2 (MvPolynomial.X_ne_zero 1)

/-- **`psi ∘ genSlope = algebraMap A2 FK2`.** -/
theorem psi_comp_genSlope : (psi K).comp (genSlope K) = algebraMap (A2 K) (FK2 K) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [RingHom.comp_apply, genSlope_C, psi, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, cK,
      RingHom.comp_apply]
  · rw [RingHom.comp_apply, genSlope_X0, psi, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X,
      coe_eval₂RingHom, eval₂_X, div_mul_cancel₀ _ (xK_one_ne_zero K)]
    rfl
  · rw [RingHom.comp_apply, genSlope_X1, psi, coe_eval₂RingHom, eval₂_X]
    rfl

variable {K}

/-- **(L1) Generic `NoPMF`:** `NoPMF` of `P` over `Frac(A2 K)` gives `NoPMF` of `Qs P` over `K[s][b]`. -/
theorem noPMF_Qs {P : (A2 K)[X]} (hP : P.Monic) (h : NoPMF (P.map (algebraMap (A2 K) (FK2 K)))) :
    NoPMF (Qs P) := by
  refine NoPMF.of_map (psi K) (Qs_monic hP) ?_
  rwa [Qs, Polynomial.map_map, psi_comp_genSlope]

end RamanujanPetersson.FibBoundB

end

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

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- The generic `A`-algebra structure on `K_U(A)`; instance search does not find it when `K` is a `FractionRing`
(the `SMul` is found through `OreLocalization`; as `algMU` in Def_RP_EtArith_B3_CvD2.lean). -/
abbrev algMUgen : Algebra A (maxUnram A K) := inferInstance

/-- `A → K_U(A)` is `A → K → K_U(A)`. -/
theorem algMUgen_apply (a : A) : algebraMap A (maxUnram A K) a = algebraMap K (maxUnram A K) (algebraMap A K a) :=
  IsScalarTower.algebraMap_apply A K (maxUnram A K) a

end GenInst

scoped instance (priority := high) algMU_F2 (Fq : Type) [Field Fq] : Algebra Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) :=
  algMUgen Fq[X][X] (F2 Fq)

scoped instance (priority := high) algMU_FK2 (K : Type) [Field K] : Algebra (A2 K) (maxUnram (A2 K) (FK2 K)) :=
  algMUgen (A2 K) (FK2 K)

section Model

variable (K : Type) [Field K]

/-- `K[X][X] → A2 K`, inner variable to `X₀`, outer variable to `X₁`. -/
def polyMvHom : K[X][X] →+* A2 K :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

/-- The inverse of `polyMvHom`. -/
def mvPolyHom : A2 K →+* K[X][X] := MvPolynomial.eval₂Hom ((C : K[X] →+* K[X][X]).comp C) ![C X, X]

theorem polyMvHom_CC (c : K) : polyMvHom K (C (C c)) = MvPolynomial.C c := by
  rw [polyMvHom, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C]

theorem polyMvHom_CX : polyMvHom K (C X) = MvPolynomial.X 0 := by
  rw [polyMvHom, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_X]

theorem polyMvHom_X : polyMvHom K X = MvPolynomial.X 1 := by
  rw [polyMvHom, coe_eval₂RingHom, eval₂_X]

theorem mvPolyHom_C (c : K) : mvPolyHom K (MvPolynomial.C c) = C (C c) := by
  rw [mvPolyHom, MvPolynomial.eval₂Hom_C]
  rfl

theorem mvPolyHom_X0 : mvPolyHom K (MvPolynomial.X 0) = C X := by
  rw [mvPolyHom, MvPolynomial.eval₂Hom_X']
  rfl

theorem mvPolyHom_X1 : mvPolyHom K (MvPolynomial.X 1) = X := by
  rw [mvPolyHom, MvPolynomial.eval₂Hom_X']
  rfl

/-- `K[X][X] ≃+* A2 K`. -/
def polyMv : K[X][X] ≃+* A2 K :=
  RingEquiv.ofRingHom (polyMvHom K) (mvPolyHom K)
    (MvPolynomial.ringHom_ext
      (fun c => by rw [RingHom.comp_apply, mvPolyHom_C, polyMvHom_CC, RingHom.id_apply])
      (Fin.forall_fin_two.2
        ⟨by rw [RingHom.comp_apply, mvPolyHom_X0, polyMvHom_CX, RingHom.id_apply],
          by rw [RingHom.comp_apply, mvPolyHom_X1, polyMvHom_X, RingHom.id_apply]⟩))
    (Polynomial.ringHom_ext'
      (Polynomial.ringHom_ext
        (fun c => by
          rw [RingHom.comp_apply, RingHom.comp_apply, polyMvHom_CC, mvPolyHom_C]
          rfl)
        (by
          rw [RingHom.comp_apply, RingHom.comp_apply, polyMvHom_CX, mvPolyHom_X0]
          rfl))
      (by rw [RingHom.comp_apply, polyMvHom_X, mvPolyHom_X1, RingHom.id_apply]))

theorem polyMv_apply (f : K[X][X]) : polyMv K f = polyMvHom K f := rfl

/-- `K[X][X] → FK2 K` through `A2 K` (local use only). -/
abbrev algPolyFK2 : Algebra K[X][X] (FK2 K) :=
  ((algebraMap (A2 K) (FK2 K)).comp (polyMv K).toRingHom).toAlgebra

/-- `FK2 K` is a fraction field of `K[X][X]`. -/
theorem isFractionRing_poly : letI := algPolyFK2 K; IsFractionRing K[X][X] (FK2 K) :=
  (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (R := A2 K) (S := FK2 K) (polyMv K).symm).1 inferInstance

/-- Generic form of `maxUnram_mv` (`F` an abstract field). -/
theorem maxUnram_mv_gen (F : Type) [Field F] [Algebra (A2 K) F] [Algebra K[X][X] F]
    (h : ∀ x, algebraMap K[X][X] F x = algebraMap (A2 K) F (polyMv K x)) :
    maxUnram (A2 K) F = maxUnram K[X][X] F := by
  let : Algebra K[X][X] (A2 K) := (polyMv K).toRingHom.toAlgebra
  have : IsScalarTower K[X][X] (A2 K) F := IsScalarTower.of_algebraMap_eq h
  have : Algebra.IsIntegral K[X][X] (A2 K) := ⟨fun x => by
    obtain ⟨y, rfl⟩ := (polyMv K).surjective x
    exact isIntegral_algebraMap (R := K[X][X]) (A := A2 K) (x := y)⟩
  exact maxUnram_eq_tower K[X][X] (A2 K) F

/-- **Both models of `A²` have the same `K_U`.** -/
theorem maxUnram_mv : letI := algPolyFK2 K; maxUnram (A2 K) (FK2 K) = maxUnram K[X][X] (FK2 K) :=
  letI := algPolyFK2 K
  maxUnram_mv_gen K (FK2 K) fun _ => rfl

end Model

section Cmp

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
  [Algebra Fq K] [Algebra.IsAlgebraic Fq K]

/-- `𝔽_q[X][X] → A2 K`. -/
def jMv : Fq[X][X] →+* A2 K := (polyMv K).toRingHom.comp (mapPK2 Fq K)

theorem jMv_CC (c : Fq) : jMv Fq K (C (C c)) = MvPolynomial.C (algebraMap Fq K c) := by
  show polyMvHom K (mapRingHom (mapRingHom (algebraMap Fq K)) (C (C c))) = _
  rw [coe_mapRingHom, map_C, coe_mapRingHom, map_C, polyMvHom_CC]

theorem jMv_CX : jMv Fq K (C X) = MvPolynomial.X 0 := by
  show polyMvHom K (mapRingHom (mapRingHom (algebraMap Fq K)) (C X)) = _
  rw [coe_mapRingHom, map_C, coe_mapRingHom, map_X, polyMvHom_CX]

theorem jMv_X : jMv Fq K X = MvPolynomial.X 1 := by
  show polyMvHom K (mapRingHom (mapRingHom (algebraMap Fq K)) X) = _
  rw [coe_mapRingHom, map_X, polyMvHom_X]

/-- **`π₁(A2 K) ≃ₜ* π₁^geo(𝔽_q[X][X])`.** -/
def geoC : Pi1 (A2 K) (FK2 K) ≃ₜ* pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq) :=
  letI := algPolyFK2 K
  haveI := isFractionRing_poly K
  (pi1Congr (maxUnram_mv K)).trans (cmpA2 p Fq K (FK2 K))

end Cmp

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

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtPi1Geo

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

/-- Over `K`, `lineAr s` is `slopeHom K s`. -/
theorem slopeHom_jMv (s : k') (a : Fq[X][X]) :
    slopeHom K (algebraMap k' K s) (jMv Fq K a) = (lineAr Fq k' s a).map (algebraMap k' K) := by
  have h : (slopeHom K (algebraMap k' K s)).comp (jMv Fq K) =
      (mapRingHom (algebraMap k' K)).comp (lineAr Fq k' s) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp only [RingHom.comp_apply]
      rw [jMv_CC, lineAr_CC, slopeHom_C, coe_mapRingHom, map_C, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply]
      rw [jMv_CX, lineAr_CX, slopeHom_X0, coe_mapRingHom, Polynomial.map_mul, map_C, map_X]
    · simp only [RingHom.comp_apply]
      rw [jMv_X, lineAr_X, slopeHom_X1, coe_mapRingHom, map_X]
  exact RingHom.congr_fun h a

end Over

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

/-- Polynomials into power series, as a ring map. -/
abbrev coeR (R : Type) [CommRing R] : R[X] →+* PowerSeries R :=
  Polynomial.coeToPowerSeries.ringHom

theorem coeR_injective (R : Type) [CommRing R] : Function.Injective (coeR R) := by
  intro x y h
  rw [coeR, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply] at h
  exact Polynomial.coe_injective R h

/-- **Good generic data** for route L: `P ∈ A2 K[T]` monic of degree `n`, `NoPMF` over `Frac(A2 K)`, and over
the origin `P(0,0;T) = ∏ (T - c_j)` with distinct `c_j ∈ K`. -/
structure GoodGen (K : Type) [Field K] (n : ℕ) where
  P : (A2 K)[X]
  monic : P.Monic
  natDegree_eq : P.natDegree = n
  noPMF : NoPMF (P.map (algebraMap (A2 K) (FK2 K)))
  c : Fin n → K
  c_inj : Function.Injective c
  origin : P.map (MvPolynomial.eval (0 : Fin 2 → K)) = ∏ j, (X - C (c j))

variable {K : Type} [Field K] {n : ℕ}

/-- `Qs P` with coefficients in `K[s]⟦b⟧`. -/
def Qhat (P : (A2 K)[X]) : (PowerSeries K[X])[X] := (Qs P).map (coeR K[X])

theorem Qhat_monic {P : (A2 K)[X]} (hP : P.Monic) : (Qhat P).Monic := (Qs_monic hP).map _

theorem natDegree_Qhat {P : (A2 K)[X]} (hP : P.Monic) : (Qhat P).natDegree = P.natDegree := by
  rw [Qhat, (Qs_monic hP).natDegree_map, natDegree_Qs hP]

theorem constantCoeff_comp_coeR :
    (PowerSeries.constantCoeff (R := K[X])).comp (coeR K[X]) = Polynomial.evalRingHom (0 : K[X]) := by
  refine RingHom.ext fun q => ?_
  rw [RingHom.comp_apply, coeR, Polynomial.coeToPowerSeries.ringHom_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coe_evalRingHom,
    coeff_zero_eq_eval_zero]

theorem Qhat_map_constantCoeff (G : GoodGen K n) :
    (Qhat G.P).map (PowerSeries.constantCoeff (R := K[X])) = ∏ j, (X - C (C (G.c j))) := by
  rw [Qhat, Qs, Polynomial.map_map, Polynomial.map_map, constantCoeff_comp_coeR,
    eval_zero_comp_genSlope, ← Polynomial.map_map, G.origin, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [Polynomial.map_sub, map_X, map_C]

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Desc =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Desc: descending bounded power-series factors to polynomials

* `coe_trunc_eq`: a power series with no coefficient beyond degree `D` is the polynomial `trunc (D+1)`;
* `exists_lift_monic`: a monic `G' ∈ R⟦b⟧[T]` all of whose coefficients have degree `≤ D` is `G.map coe` for a
  monic `G ∈ R[b][T]` (Mathlib `Polynomial.lifts`);
* `dvd_of_map_dvd`: divisibility by a monic polynomial descends along an injective ring map.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R]

theorem coe_trunc_eq {D : ℕ} {a : PowerSeries R} (h : ∀ j, D < j → PowerSeries.coeff (R := R) j a = 0) :
    ((PowerSeries.trunc (D + 1) a : R[X]) : PowerSeries R) = a := by
  refine PowerSeries.ext fun j => ?_
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases hj : j < D + 1
  · rw [if_pos hj]
  · rw [if_neg hj, h j (by omega)]

/-- **Bounded monic factors descend.** -/
theorem exists_lift_monic {D : ℕ} {G' : (PowerSeries R)[X]} (hG' : G'.Monic)
    (h : ∀ k j, D < j → PowerSeries.coeff (R := R) j (G'.coeff k) = 0) :
    ∃ G : R[X][X], G.map (coeR R) = G' ∧ G.Monic := by
  have hl : G' ∈ Polynomial.lifts (coeR R) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun k => ⟨PowerSeries.trunc (D + 1) (G'.coeff k), by
      rw [coeR, Polynomial.coeToPowerSeries.ringHom_apply]
      exact coe_trunc_eq (h k)⟩
  obtain ⟨G, hGm, -, hG⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hG'
  exact ⟨G, hGm, hG⟩

/-- Divisibility by a monic polynomial descends along an injective ring map. -/
theorem dvd_of_map_dvd {S : Type} [CommRing S] (f : R →+* S) (hf : Function.Injective f) {G F : R[X]}
    (hG : G.Monic) (h : G.map f ∣ F.map f) : G ∣ F := by
  rw [← modByMonic_eq_zero_iff_dvd hG]
  have h2 : (F %ₘ G).map f = 0 := by
    rw [map_modByMonic f hG, modByMonic_eq_zero_iff_dvd (hG.map f)]
    exact h
  exact (Polynomial.map_eq_zero_iff hf).1 h2

/-- The partial products `∏_{i ∈ S} (T - r_i)`. -/
def RS {D : Type} [CommRing D] {n : ℕ} (r : Fin n → D) (S : Finset (Fin n)) : D[X] := ∏ i ∈ S, (X - C (r i))

theorem RS_monic {D : Type} [CommRing D] {n : ℕ} (r : Fin n → D) (S : Finset (Fin n)) : (RS r S).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)

theorem natDegree_RS {D : Type} [CommRing D] [Nontrivial D] {n : ℕ} (r : Fin n → D) (S : Finset (Fin n)) :
    (RS r S).natDegree = S.card := by
  rw [RS, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem RS_dvd_univ {D : Type} [CommRing D] {n : ℕ} (r : Fin n → D) (S : Finset (Fin n)) :
    RS r S ∣ RS r Finset.univ :=
  Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.subset_univ S)

theorem RS_map {D E : Type} [CommRing D] [CommRing E] (f : D →+* E) {n : ℕ} (r : Fin n → D)
    (S : Finset (Fin n)) : (RS r S).map f = RS (fun i => f (r i)) S := by
  rw [RS, RS, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub, map_X, map_C]

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Bad1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products

* `evalPS s0 : K[s]⟦b⟧ → K⟦b⟧` (`s ↦ s0` coefficientwise), `Qhat_map_evalPS`;
* the specialised roots `specRoot` of `(Qs0 P s0).map coe` are injective, with constant terms `c i`;
* `gcoef r S k j ∈ K[s]`: the `b^j`-coefficient of the `T^k`-coefficient of `∏_{i ∈ S} (T - r_i)`, and
  `coeff_specRS` (specialisation evaluates `gcoef` at `s0`);
* **`genProper`**: for `0 < #S < n`, some `gcoef S k j` with `j > D` is nonzero (otherwise the partial product
  descends to a proper monic factor of `Qs P`, contradicting `noPMF_Qs`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

/-- Specialise the slope variable in power series: `K[s]⟦b⟧ → K⟦b⟧`. -/
def evalPS (s0 : K) : PowerSeries K[X] →+* PowerSeries K := PowerSeries.map (Polynomial.evalRingHom s0)

theorem coeff_evalPS (s0 : K) (j : ℕ) (a : PowerSeries K[X]) :
    PowerSeries.coeff (R := K) j (evalPS s0 a) = (PowerSeries.coeff (R := K[X]) j a).eval s0 := by
  rw [evalPS, PowerSeries.coeff_map, coe_evalRingHom]

theorem evalPS_comp_coeR (s0 : K) : (evalPS s0).comp (coeR K[X]) = (coeR K).comp (evalS K s0) := by
  refine RingHom.ext fun q => PowerSeries.ext fun j => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_evalPS, coeR, coeR, coeToPowerSeries.ringHom_apply,
    coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.coeff_coe, evalS, coe_mapRingHom,
    Polynomial.coeff_map, coe_evalRingHom]

theorem Qhat_map_evalPS (P : (A2 K)[X]) (s0 : K) :
    (Qhat P).map (evalPS s0) = (Qs0 P s0).map (coeR K) := by
  rw [Qhat, Polynomial.map_map, evalPS_comp_coeR, ← Polynomial.map_map, Qs_map_evalS]

theorem constantCoeff_evalPS (s0 : K) (a : PowerSeries K[X]) :
    PowerSeries.constantCoeff (evalPS s0 a) = (PowerSeries.constantCoeff a).eval s0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalPS,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `b^j`-coefficient of the `T^k`-coefficient of the generic partial product. -/
def gcoef (r : Fin n → PowerSeries K[X]) (S : Finset (Fin n)) (k j : ℕ) : K[X] :=
  PowerSeries.coeff (R := K[X]) j ((RS r S).coeff k)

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

/-- **`deg_b (slopeHom s0 f) ≤ totalDegree f`** (uniformly in `s0`). -/
theorem natDegree_slopeHom_le (s0 : K) (f : A2 K) : (slopeHom K s0 f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
  rw [slopeHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  refine le_trans (add_le_add natDegree_pow_le natDegree_pow_le) ?_
  have e0 : (C s0 * X : K[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have e1 : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
  calc m 0 * (![C s0 * X, X] 0).natDegree + m 1 * (![C s0 * X, X] 1).natDegree ≤ m 0 * 1 + m 1 * 1 :=
        add_le_add (Nat.mul_le_mul_left _ e0) (Nat.mul_le_mul_left _ e1)
    _ ≤ f.totalDegree := by omega

/-- The largest total degree of a coefficient of `P`. -/
def eBound (P : (A2 K)[X]) : ℕ := P.support.sup fun k => (P.coeff k).totalDegree

/-- **Every coefficient of `Qs0 P s0` has `b`-degree `≤ eBound P`**, for every slope `s0`. -/
theorem natDegree_coeff_Qs0_le (P : (A2 K)[X]) (s0 : K) (k : ℕ) :
    ((Qs0 P s0).coeff k).natDegree ≤ eBound P := by
  rw [Qs0, coeff_map]
  by_cases hk : k ∈ P.support
  · exact (natDegree_slopeHom_le s0 _).trans (Finset.le_sup (f := fun k => (P.coeff k).totalDegree) hk)
  · rw [Polynomial.notMem_support_iff.1 hk, map_zero, natDegree_zero]
    exact Nat.zero_le _

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Bad2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Bad2: finitely many bad slopes

`BadSlope P = {s0 | ¬ NoPMF (Qs0 P s0)}`. A proper monic factor of `Qs0 P s0` is a specialised partial product
`∏_{i ∈ S} (T - specRoot i)` (step Roots) whose coefficients have `b`-degree `≤ eBound P · n` (O2), so `s0` is a
root of the nonzero `badPoly S = gcoef S k j` (`j > eBound P · n`, from `genProper`). **`finite_badSlopes`.**
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

/-- The bad slopes. -/
def BadSlope (P : (A2 K)[X]) : Set K := {s0 | ¬ NoPMF (Qs0 P s0)}

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Fin =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Fin: a good slope defined over a finite field

* **`exists_goodSlope`**: over an infinite field some slope `s0` has `NoPMF (Qs0 P s0)`;
* **`exists_goodSlope_const`**: over `K = k̄` (`k` finite of characteristic `p`) the good slope is a constant
  (`CurveCoh.IsConst`), i.e. the good line is defined over a finite field;
* `irreducible_Qs0_ratFunc`: a good slope gives an irreducible `Qs0 P s0` over `K(b)` (Gauss).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

/-- **Gauss:** a good slope gives an irreducible `Qs0 P s0` over `K(b)`. -/
theorem irreducible_Qs0_ratFunc {P : (A2 K)[X]} (hP : P.Monic) (hn : 0 < P.natDegree) {s0 : K}
    (h : NoPMF (Qs0 P s0)) : Irreducible ((Qs0 P s0).map (algebraMap K[X] (RatFunc K))) := by
  have hm := Qs0_monic hP s0
  have hirr : Irreducible (Qs0 P s0) := irreducible_of_noPMF hm (by rwa [natDegree_Qs0 hP]) h
  exact (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).1 hirr

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_DVR =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step DVR: the line `X₀ = s0·X₁` is a regular height-one prime of `A²`

* `slopeHom_surjective`;
* `ker_slopeHom`: `ker (slopeHom s0) = (X₀ - s0·X₁)`, through the coordinate change `τ' : X₀ ↦ X₀ + s0·X₁` with
  `slopeHom = ev0 ∘ τ'` (`ev0 : X₀ ↦ 0, X₁ ↦ b`) and `ker ev0 = (X₀)` (`MvPolynomial.finSuccEquiv`);
* **`isDVR_line`**: `A2_(𝔮)` is a discrete valuation ring, `𝔮 = ker (slopeHom s0)` (maximal ideal principal).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps).
-- The statements below use `(RingHom.ker f).primeCompl` / `Localization.AtPrime (RingHom.ker _)`, which need it.
attribute [local instance] RingHom.ker_isPrime

variable (K : Type) [Field K]

theorem slopeHom_surjective (s0 : K) : Function.Surjective (slopeHom K s0) := by
  have h : (slopeHom K s0).comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, slopeHom_C, RingHom.id_apply]
    · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, slopeHom_X1, RingHom.id_apply]
  intro q
  refine ⟨Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1) q, ?_⟩
  have hq := RingHom.congr_fun h q
  rwa [RingHom.comp_apply, RingHom.id_apply] at hq

/-- `ev0 : A2 K → K[b]`, `X₀ ↦ 0`, `X₁ ↦ b`. -/
def ev0 : A2 K →+* K[X] := MvPolynomial.eval₂Hom C ![0, X]

/-- The coordinate change `X₀ ↦ X₀ + s0·X₁`, `X₁ ↦ X₁`. -/
def tauInv (s0 : K) : A2 K →+* A2 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 + MvPolynomial.C s0 * MvPolynomial.X 1, MvPolynomial.X 1]

/-- The coordinate change `X₀ ↦ X₀ - s0·X₁`, `X₁ ↦ X₁`. -/
def tau (s0 : K) : A2 K →+* A2 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 - MvPolynomial.C s0 * MvPolynomial.X 1, MvPolynomial.X 1]

/-- The equation of the line. -/
def piLine (s0 : K) : A2 K := MvPolynomial.X 0 - MvPolynomial.C s0 * MvPolynomial.X 1

theorem ev0_comp_tauInv (s0 : K) : (ev0 K).comp (tauInv K s0) = slopeHom K s0 := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [RingHom.comp_apply, tauInv, MvPolynomial.eval₂Hom_C, ev0, MvPolynomial.eval₂Hom_C, slopeHom_C]
  · rw [RingHom.comp_apply, tauInv, MvPolynomial.eval₂Hom_X', slopeHom_X0]
    show ev0 K (MvPolynomial.X 0 + MvPolynomial.C s0 * MvPolynomial.X 1) = C s0 * X
    rw [map_add, map_mul, ev0, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    show (0 : K[X]) + C s0 * X = C s0 * X -- CHECK: `![0, X] 0 = 0`, `![0, X] 1 = X` by defeq
    rw [zero_add]
  · rw [RingHom.comp_apply, tauInv, MvPolynomial.eval₂Hom_X', slopeHom_X1]
    show ev0 K (MvPolynomial.X 1) = X
    rw [ev0, MvPolynomial.eval₂Hom_X']
    rfl

theorem tau_comp_tauInv (s0 : K) : (tau K s0).comp (tauInv K s0) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [RingHom.comp_apply, tauInv, MvPolynomial.eval₂Hom_C, tau, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  · rw [RingHom.comp_apply, tauInv, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    show tau K s0 (MvPolynomial.X 0 + MvPolynomial.C s0 * MvPolynomial.X 1) = MvPolynomial.X 0
    rw [map_add, map_mul, tau, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    show MvPolynomial.X 0 - MvPolynomial.C s0 * MvPolynomial.X 1 + MvPolynomial.C s0 * MvPolynomial.X 1 =
      (MvPolynomial.X 0 : A2 K)
    rw [sub_add_cancel]
  · rw [RingHom.comp_apply, tauInv, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    show tau K s0 (MvPolynomial.X 1) = MvPolynomial.X 1
    rw [tau, MvPolynomial.eval₂Hom_X']
    rfl

theorem tau_X0 (s0 : K) : tau K s0 (MvPolynomial.X 0) = piLine K s0 := by
  rw [tau, MvPolynomial.eval₂Hom_X']
  rfl

/-- The variable `X₁` is transcendental: `MvPolynomial (Fin 1) K → K[b]`, `X ↦ b`, is injective. -/
theorem aeval_X_injective :
    Function.Injective (MvPolynomial.aeval (R := K) (fun _ : Fin 1 => (X : K[X]))) := by
  have h : AlgebraicIndependent K (fun _ : Fin 1 => (X : K[X])) :=
    algebraicIndependent_unique_type_iff.2 (Polynomial.transcendental_X K)
  exact algebraicIndependent_iff_injective_aeval.1 h

/-- `ev0 = ψ₁ ∘ (eval at X₀ = 0) ∘ finSuccEquiv`. -/
theorem ev0_eq (g : A2 K) :
    ev0 K g = MvPolynomial.aeval (R := K) (fun _ : Fin 1 => (X : K[X]))
      ((MvPolynomial.finSuccEquiv K 1 g).eval 0) := by
  -- both sides are ring maps in `g`; compare on generators
  let φ : A2 K →+* K[X] := (MvPolynomial.aeval (R := K) (fun _ : Fin 1 => (X : K[X]))).toRingHom.comp
    ((Polynomial.evalRingHom 0).comp (MvPolynomial.finSuccEquiv K 1).toRingEquiv.toRingHom)
  have h : ev0 K = φ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [ev0, MvPolynomial.eval₂Hom_C]
      show C c = MvPolynomial.aeval (R := K) (fun _ : Fin 1 => (X : K[X]))
        ((MvPolynomial.finSuccEquiv K 1 (MvPolynomial.C c)).eval 0)
      rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, eval_C, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq]
    · rw [ev0, MvPolynomial.eval₂Hom_X']
      show (0 : K[X]) = MvPolynomial.aeval _ ((MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)).eval 0)
      rw [MvPolynomial.finSuccEquiv_X_zero, eval_X, map_zero]
    · rw [ev0, MvPolynomial.eval₂Hom_X']
      show (X : K[X]) = MvPolynomial.aeval _ ((MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (Fin.succ 0))).eval 0)
      -- CHECK: `(1 : Fin 2) = Fin.succ 0` by `rfl` inside `show`
      rw [MvPolynomial.finSuccEquiv_X_succ, eval_C, MvPolynomial.aeval_X]
  exact RingHom.congr_fun h g

theorem X0_dvd_of_ev0 {g : A2 K} (hg : ev0 K g = 0) : (MvPolynomial.X 0 : A2 K) ∣ g := by
  rw [ev0_eq, ← map_zero (MvPolynomial.aeval (R := K) (fun _ : Fin 1 => (X : K[X])))] at hg
  have h0 := aeval_X_injective K hg
  have hX : (X : (MvPolynomial (Fin 1) K)[X]) ∣ MvPolynomial.finSuccEquiv K 1 g := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact h0
  obtain ⟨q, hq⟩ := hX
  refine ⟨(MvPolynomial.finSuccEquiv K 1).symm q, ?_⟩
  apply (MvPolynomial.finSuccEquiv K 1).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero, hq]

/-- **`ker (slopeHom s0) = (X₀ - s0·X₁)`.** -/
theorem mem_ker_slopeHom_iff (s0 : K) (g : A2 K) : slopeHom K s0 g = 0 ↔ piLine K s0 ∣ g := by
  constructor
  · intro hg
    rw [← ev0_comp_tauInv, RingHom.comp_apply] at hg
    obtain ⟨q, hq⟩ := X0_dvd_of_ev0 K hg
    refine ⟨tau K s0 q, ?_⟩
    have h := congrArg (tau K s0) hq
    rw [← RingHom.comp_apply (tau K s0) (tauInv K s0), tau_comp_tauInv, RingHom.id_apply, map_mul, tau_X0] at h
    exact h
  · rintro ⟨q, rfl⟩
    rw [map_mul, piLine, map_sub, map_mul, slopeHom_X0, slopeHom_C, slopeHom_X1, sub_self, zero_mul]

theorem ker_slopeHom (s0 : K) : RingHom.ker (slopeHom K s0) = Ideal.span {piLine K s0} := by
  ext g
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mem_ker_slopeHom_iff]

theorem piLine_ne_zero (s0 : K) : piLine K s0 ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![(1 : K), 0]) h
  rw [piLine, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero] at h1
  simp at h1 -- CHECK: `![1, 0] 0 = 1`, `![1, 0] 1 = 0` then `1 - s0 * 0 = 0` is `False`

/-- **The local ring of `A²` at the line is a DVR.** -/
theorem isDVR_line (s0 : K) :
    IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (slopeHom K s0))) := by
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (slopeHom K s0))) =
      Ideal.span {algebraMap (A2 K) (Localization.AtPrime (RingHom.ker (slopeHom K s0))) (piLine K s0)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,
      congrArg (Ideal.map (algebraMap (A2 K) (Localization.AtPrime (RingHom.ker (slopeHom K s0)))))
        (ker_slopeHom K s0), Ideal.map_span, Set.image_singleton]
    -- CHECK: `Localization.AtPrime.map_eq_maximalIdeal` matched against `maximalIdeal (Localization.AtPrime _)`
    -- (the abbreviation unfolds reducibly); no `set`, so `ker_slopeHom` is not rewritten inside types
  have hinj : Function.Injective
      (algebraMap (A2 K) (Localization.AtPrime (RingHom.ker (slopeHom K s0)))) :=
    IsLocalization.injective _ (RingHom.ker (slopeHom K s0)).primeCompl_le_nonZeroDivisors
    -- CHECK: explicitness of `S` in `IsLocalization.injective`; fallback `IsLocalization.injective (M := _) ..`
  have hnf : ¬ IsField (Localization.AtPrime (RingHom.ker (slopeHom K s0))) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot, map_eq_zero_iff _ hinj]
    exact piLine_ne_zero K s0
  have hpr : (IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (slopeHom K s0)))).IsPrincipal :=
    ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 4).2 hpr
  -- CHECK: index 4 of Mathlib's `IsDiscreteValuationRing.TFAE` is `(maximalIdeal R).IsPrincipal`

end RamanujanPetersson.FibBoundB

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

open scoped Pointwise

section General

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

variable {K : Type} [Field K] (L0 : IntermediateField K (AlgebraicClosure K))
  {R : Type} [CommRing R] [Algebra R K] [Algebra R L0] [IsScalarTower R K L0]

/-- Shortcut: `Gal(L0/K)` commutes with scalars from `R` on `L0`. -/
scoped instance (priority := high) smulCommClass_gal :
    SMulCommClass (L0 ≃ₐ[K] L0) R L0 :=
  RamanujanPetersson.algEquiv_smulCommClass R K L0

/-- Shortcut: `Gal(L0/K)` acts on `integralClosure R L0` (Mathlib's instance). -/
scoped instance (priority := high) mulSemiringAction_intClos :
    MulSemiringAction (L0 ≃ₐ[K] L0) (integralClosure R L0) :=
  inferInstance

/-- Shortcut: the pointwise action of `Gal(L0/K)` on ideals of `integralClosure R L0`. -/
scoped instance (priority := high) distribMulAction_ideal_intClos :
    DistribMulAction (L0 ≃ₐ[K] L0) (Ideal (integralClosure R L0)) :=
  Ideal.pointwiseDistribMulAction

/-- Shortcut: the `MulAction` used by `MulAction.stabilizer`. -/
scoped instance (priority := high) mulAction_ideal_intClos :
    MulAction (L0 ≃ₐ[K] L0) (Ideal (integralClosure R L0)) :=
  DistribMulAction.toMulAction

end Shortcut

section Instance

end Instance

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Res =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Res: the residue field of `A_(ker f)` maps to `Frac B`

General form (rule 4): `f : A → B` with `B` a domain, `L = Frac B`, `Rp` any localization of `A` at
`ker f` (in use: `Localization.subalgebra.ofField` inside `Frac A`), `pLoc = (ker f)·Rp`.
* `phi : Rp ⧸ pLoc → L` with `phi ∘ mk ∘ algebraMap = algebraMap ∘ f` (`phi_comp`);
* **`irreducible_reduction`**: if `(F.map f)` has `NoPMF` over `L`, the reduction of `F` modulo `pLoc` is
  irreducible over the residue field (pull-back of `NoPMF`, no Gauss lemma needed here).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps).
-- The statements below use `(RingHom.ker f).primeCompl` / `Localization.AtPrime (RingHom.ker _)`, which need it.
attribute [local instance] RingHom.ker_isPrime

variable {A B L : Type} (Rp : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [CommRing Rp] [Algebra A Rp] (f : A →+* B)
  [IsLocalization (RingHom.ker f).primeCompl Rp]

/-- The extension of `ker f` to its localization. -/
def pLoc : Ideal Rp := (RingHom.ker f).map (algebraMap A Rp)

theorem pLoc_isMaximal : (pLoc Rp f).IsMaximal := by
  have := IsLocalization.AtPrime.isLocalRing Rp (RingHom.ker f)
  -- CHECK: argument explicitness of `IsLocalization.AtPrime.isLocalRing`
  rw [pLoc, IsLocalization.AtPrime.map_eq_maximalIdeal]
  exact IsLocalRing.maximalIdeal.isMaximal Rp

theorem isUnit_of_primeCompl (y : (RingHom.ker f).primeCompl) : IsUnit (((algebraMap B L).comp f) y) := by
  refine Ne.isUnit ?_
  rw [RingHom.comp_apply, Ne, map_eq_zero_iff _ (IsFractionRing.injective B L), ← RingHom.mem_ker]
  exact y.2

/-- `Rp → L` extending `algebraMap ∘ f`. -/
def phi0 : Rp →+* L :=
  IsLocalization.lift (M := (RingHom.ker f).primeCompl) (S := Rp) (isUnit_of_primeCompl (L := L) f)

theorem phi0_algebraMap (a : A) : phi0 (L := L) Rp f (algebraMap A Rp a) = algebraMap B L (f a) :=
  IsLocalization.lift_eq _ a

theorem pLoc_le_ker : pLoc Rp f ≤ RingHom.ker (phi0 (L := L) Rp f) := by
  rw [pLoc, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker, phi0_algebraMap, RingHom.mem_ker.1 ha, map_zero]

/-- The residue map `Rp ⧸ pLoc → L`. -/
def phi : Rp ⧸ pLoc Rp f →+* L :=
  Ideal.Quotient.lift (pLoc Rp f) (phi0 Rp f) fun _ hx => RingHom.mem_ker.1 (pLoc_le_ker (L := L) Rp f hx)

theorem phi_comp :
    (phi (L := L) Rp f).comp ((Ideal.Quotient.mk (pLoc Rp f)).comp (algebraMap A Rp)) =
      (algebraMap B L).comp f := by
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, phi, Ideal.Quotient.lift_mk, phi0_algebraMap, RingHom.comp_apply]

attribute [local instance] Ideal.Quotient.field in
/-- **Irreducible reduction** of `F` modulo `pLoc` from `NoPMF` over `Frac B`. -/
theorem irreducible_reduction [(pLoc Rp f).IsMaximal] (F : A[X]) (hF : F.Monic) (hd : 0 < F.natDegree)
    (h : NoPMF ((F.map f).map (algebraMap B L))) :
    Irreducible ((F.map (algebraMap A Rp)).map (Ideal.Quotient.mk (pLoc Rp f))) := by
  have hm : ((F.map (algebraMap A Rp)).map (Ideal.Quotient.mk (pLoc Rp f))).Monic := (hF.map _).map _
  refine irreducible_of_noPMF hm ?_ (NoPMF.of_map (phi (L := L) Rp f) hm ?_)
  · rwa [Polynomial.map_map, hF.natDegree_map]
  · rw [Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc, phi_comp, ← Polynomial.map_map]
    exact h

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Loc =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Loc: primes over a height-one prime after localization

* `locSub K 𝔮`: the localization `A_𝔮` inside `K = Frac A` (as in `exists_pullPt`);
* `O6Stmt` (proved in Def_RP_FibBound_B_O6.lean, `o6_holds`): a prime `P'` of `integralClosure A L0` over `ker f` is `Q.comap iO` for a maximal `Q` of
  `integralClosure (locSub K (ker f)) L0` over `pLoc`;
* `smul_comap_iO`, **`smul_comap_eq_of_stab_top`**: `iO` is equivariant, so a full stabilizer upstairs fixes
  `Q.comap iO`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps).
-- The statements below use `(RingHom.ker f).primeCompl` / `Localization.AtPrime (RingHom.ker _)`, which need it.
attribute [local instance] RingHom.ker_isPrime

open scoped Pointwise

/-- The localization of `A` at the prime `𝔮`, inside `K = Frac A`. -/
abbrev locSub {A : Type} (K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (𝔮 : Ideal A) [𝔮.IsPrime] : Subalgebra A K :=
  Localization.subalgebra.ofField K 𝔮.primeCompl 𝔮.primeCompl_le_nonZeroDivisors
  -- as in Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

-- O6 is PROVED in Def_RP_FibBound_B_O6.lean (`o6_holds`), by going up in
-- `integralClosure (locSub K (ker f)) L0` over the maximal `pLoc`, then Galois transitivity
-- (`Algebra.IsInvariant.exists_smul_of_under_eq`) on the primes of `integralClosure A L0` over `ker f`.
  -- from Def_RP_EtArith_B3_SepL.lean (`iO`); `pLoc` from Def_RP_FibBound_B_Res.lean
  -- CHECK: the instance `IsLocalization (ker f).primeCompl (locSub K (ker f))` is Mathlib's
  -- `Localization.isLocalization_ofField` (verified, v4.33); the prime instance comes from the local attribute

section Equiv

  -- CHECK: Mathlib `Ideal.mem_pointwise_smul_iff_inv_smul_mem : x ∈ a • S ↔ a⁻¹ • x ∈ S` (group action)

end Equiv

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5a =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs

`K` is a field, `M / FK2 K` an intermediate field of the algebraic closure, `S := integralClosure (A2 K) M`.
* `m0 K = ker (eval at 0)`, the origin of `A²`, maximal (`m0_isMaximal`); `exists_max_over_m0` (going up);
* `ιM : K → S ⧸ 𝔐` (constants), injective for maximal `𝔐`;
* for `𝔐` over `m0`: `mk_algebraMap_eq_const` (`a ≡ a(0)` modulo `𝔐`), `ιM_comp`;
* **`res_eq_const`** (`K = K̄`): every residue class of `S ⧸ 𝔐` is a constant (`S` integral over `A2 K`; the
  reduction mod `m0` of a monic equation splits over `K`; Def_RP_EtArith_B3_Act.lean `mem_range_of_splits`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover

variable (K : Type) [Field K] (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))

/-- The origin of `A²_K`. -/
def m0 : Ideal (A2 K) := RingHom.ker (MvPolynomial.eval (0 : Fin 2 → K))
-- `A2` from Def_RP_FibBound_B_Slope.lean, `FK2` from Def_RP_FibBound_B_Gen.lean

  -- from Mathlib RingTheory.Ideal.Maps (`RingHom.ker_isMaximal_of_surjective (f) (hf)`),
  -- Mathlib Algebra.MvPolynomial.Eval (`MvPolynomial.eval_C : ∀ a, eval f (C a) = a`)

theorem algebraMap_A2_S_injective : Function.Injective (algebraMap (A2 K) (integralClosure (A2 K) M)) := by
  intro x y hxy
  have h := congrArg (fun z : integralClosure (A2 K) M => (z : M)) hxy
  change algebraMap (A2 K) M x = algebraMap (A2 K) M y at h
  rw [IsScalarTower.algebraMap_apply (A2 K) (FK2 K) M x, IsScalarTower.algebraMap_apply (A2 K) (FK2 K) M y] at h
  exact IsFractionRing.injective (A2 K) (FK2 K) ((algebraMap (FK2 K) M).injective h)
  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`)

  -- from Mathlib RingTheory.Ideal.GoingUp (`Ideal.exists_ideal_over_maximal_of_isIntegral`);
  -- `Algebra.IsIntegral (A2 K) (integralClosure (A2 K) M)` is Mathlib's `integralClosure.AlgebraIsIntegral`

variable (𝔐 : Ideal (integralClosure (A2 K) M))

/-- Constants `K → S ⧸ 𝔐`. -/
def ιM : K →+* integralClosure (A2 K) M ⧸ 𝔐 :=
  (Ideal.Quotient.mk 𝔐).comp ((algebraMap (A2 K) (integralClosure (A2 K) M)).comp MvPolynomial.C)

  -- from Mathlib RingTheory.Ideal.Quotient.Defs (`Ideal.Quotient.eq : mk I x = mk I y ↔ x - y ∈ I`)

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5b =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin

`K = K̄`, `M / FK2 K` finite Galois and unramified over `A2 K`, `G = Gal(M / FK2 K)`, `𝔐` maximal over `m0`.
* `eq_one_of_smul_eq`: the decomposition group of `𝔐` is trivial. An element fixing `𝔐` acts trivially on
  `S ⧸ 𝔐 = K` (`res_eq_const`), so it is inertia, and inertia is trivial (`IsUnramifiedSub`).
* `pairwise_coprime`: the conjugates `h • 𝔐` are pairwise distinct maximal ideals, hence pairwise coprime.
* `dG : G → K` injective (`K` is infinite).
* **`exists_theta`** (CRT, `Ideal.exists_forall_sub_mem_ideal`): `θ ∈ S` with `θ ≡ dG h (mod h • 𝔐)`. Then
  `g • θ ≡ dG g⁻¹ (mod 𝔐)`, and `g • θ = θ` forces `g = 1`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

variable (K : Type) [Field K] [IsAlgClosed K] (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

/-- An injection `Gal(M / FK2 K) → K` (`K` is infinite). -/
def dG (h : M ≃ₐ[FK2 K] M) : K :=
  Infinite.natEmbedding K ((Finite.equivFin (M ≃ₐ[FK2 K] M) h : Fin _) : ℕ)
  -- from Mathlib Data.Fintype.EquivFin (`Infinite.natEmbedding`), Mathlib Data.Finite.Defs (`Finite.equivFin`)
  -- CHECK: `Infinite K` from `IsAlgClosed K` (Mathlib instance) and `Finite (M ≃ₐ[FK2 K] M)` (finite-dimensional)

variable {M} {𝔐 : Ideal (integralClosure (A2 K) M)} [𝔐.IsMaximal]

  -- from Mathlib RingTheory.Ideal.GoingUp; `(h • 𝔐).IsPrime` is Mathlib's `Ideal.IsPrime.smul`

/-- `smul_sub_const_mem` for a general action; it keeps the instance search of the next lemma short. -/
theorem smul_sub_mem_aux {Gr S : Type} [Group Gr] [CommRing S] [MulSemiringAction Gr S] (g : Gr) (x c : S) (J : Ideal S)
    (h : x - c ∈ J) (hc : g • c = c) : g • x - c ∈ g • J := by
  have h1 : g • (x - c) ∈ g • J := Ideal.smul_mem_pointwise_smul g _ J h
  rwa [smul_sub, hc] at h1

set_option maxHeartbeats 1000000 in
omit [IsAlgClosed K] [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M] [𝔐.IsMaximal] in
/-- Translating a congruence to a constant: `x ≡ c (mod J)` gives `g • x ≡ c (mod g • J)`. -/
theorem smul_sub_const_mem (g : M ≃ₐ[FK2 K] M) (x : integralClosure (A2 K) M) (c : A2 K)
    (J : Ideal (integralClosure (A2 K) M)) (h : x - algebraMap (A2 K) (integralClosure (A2 K) M) c ∈ J) :
    g • x - algebraMap (A2 K) (integralClosure (A2 K) M) c ∈ g • J := by
  exact smul_sub_mem_aux g x _ J h (smul_algebraMap g c)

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

end Generic

section Theta

variable (K : Type) [Field K] [IsAlgClosed K] {M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K))}
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_algHom_apply : aeval (f x) p = f (aeval x p)`)

theorem adjoin_theta_eq_top (θ : integralClosure (A2 K) M)
    (hfix : ∀ g : M ≃ₐ[FK2 K] M, g • θ = θ → g = 1) :
    IntermediateField.adjoin (FK2 K) {(θ : M)} = ⊤ := by
  have hfx : IntermediateField.fixingSubgroup (IntermediateField.adjoin (FK2 K) {(θ : M)}) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine hfix g (Subtype.ext ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg (θ : M)
      (IntermediateField.mem_adjoin_simple_self (FK2 K) (θ : M))
    -- from Mathlib FieldTheory.Galois.Basic (`IntermediateField.mem_fixingSubgroup_iff (K) (σ)`),
    -- Mathlib FieldTheory.IntermediateField.Adjoin.Defs (`mem_adjoin_simple_self (F) (α)`)
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin (FK2 K) {(θ : M)}), hfx,
    IntermediateField.fixedField_bot]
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

open scoped Pointwise

section Generic

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`; same text)

  -- from Def_RP_EtArith_B3_SepL.lean (`iO`, `iO_algebraMap`)

variable {B : Type} [CommRing B] [IsDomain B] (f : A →+* B) [IsLocalization (RingHom.ker f).primeCompl Rp]

theorem comap_pLoc : (pLoc Rp f).comap (algebraMap A Rp) = RingHom.ker f := by
  -- from Def_RP_FibBound_B_Res.lean (`pLoc`)
  have disj : Disjoint ((RingHom.ker f).primeCompl : Set A) (RingHom.ker f) :=
    Set.disjoint_left.2 fun _ hx hx' => hx hx'
  -- CHECK: `hx : x ∈ ↑(ker f).primeCompl` unfolds to `x ∉ ker f` when applied. Fallback (Mathlib's own pattern in
  -- RingTheory.Localization.AtPrime.Basic): `by simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left]`
  exact IsLocalization.under_map_of_isPrime_disjoint (RingHom.ker f).primeCompl Rp (RingHom.ker_isPrime f) disj
  -- from Mathlib RingTheory.Localization.Ideal
  -- (`IsLocalization.under_map_of_isPrime_disjoint (M) (S) (hI : I.IsPrime) (hM : Disjoint ↑M ↑I) : (I.map _).under R = I`)

  -- `smul_comap_iO` from Def_RP_FibBound_B_Loc.lean

end Generic

  -- `locSub` from Def_RP_FibBound_B_Loc.lean; its `IsLocalization` instance is Mathlib's
  -- `Localization.isLocalization_ofField`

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

open RamanujanPetersson GalCover CurveCoh Lefschetz
open scoped Pointwise

variable {K : Type} [Field K] [IsAlgClosed K]

/-- The localization of `A2 K` at the line, inside `FK2 K`. -/
abbrev RpLine2 (s0 : K) : Subalgebra (A2 K) (FK2 K) := locSub (FK2 K) (RingHom.ker (slopeHom K s0))
-- `locSub` from Def_RP_FibBound_B_Loc.lean, `slopeHom` from Def_RP_FibBound_B_Slope.lean

instance isDVR_RpLine2 (s0 : K) : IsDiscreteValuationRing (RpLine2 s0) := by
  have := isDVR_line K s0 -- from Def_RP_FibBound_B_DVR.lean
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv (RingHom.ker (slopeHom K s0)).primeCompl
      (Localization.AtPrime (RingHom.ker (slopeHom K s0))) _)
  -- pattern from Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

end RamanujanPetersson.FibBoundB

end

end


