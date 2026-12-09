-- Prove2me | Definitions.hex_27.hex_21.Def_RPLib_FX_EtArithC2_011
-- name    : RPLib_FX_EtArithC2_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:16:15.854806+00:00
-- url     : https://prove2.me/theorems/2721c94a-b431-5036-9e2a-1b6282682e08
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 011
-- statement:
--   File 011 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Punct_RfL`: S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`
--   * `S4.Def_RP_EtPi1Punct_InstG`: S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`
--   * `S4.Def_RP_EtPi1Punct_CmpG`: S4-EtPi1Punct (a): `cmpG : π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)` and the field identification `iotaG`
--   * `S4.Def_RP_EtArith_C1_SigU`: S4-EtArith-C1, U1 (SigU): PI1-SIGMA (i) on the punctured line `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_FrobU`: S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_RfU`: S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_7a.hex_7b.Def_RPLib_FX_EtArithC2_002
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 011

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Punct_RfL`: S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`
* `S4.Def_RP_EtPi1Punct_InstG`: S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`
* `S4.Def_RP_EtPi1Punct_CmpG`: S4-EtPi1Punct (a): `cmpG : π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)` and the field identification `iotaG`
* `S4.Def_RP_EtArith_C1_SigU`: S4-EtArith-C1, U1 (SigU): PI1-SIGMA (i) on the punctured line `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_FrobU`: S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_RfU`: S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1Punct_RfL =====
section

/-!
# S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`

`Fg k g` is `k(T)` over `k(x)`, `x = T + 1/g`. With the `T`-structure **`tMap : k[T] → Fg k g`** (not an instance):
* `tF = T` is integral over `k[x]` (**`isIntegral_tF`**: `g(T)(x - T) = 1`, leading coefficient `-lc(g)` a unit),
  so is `1/g = x - T`; hence **`rhoR : k[T]_g →+* R_fin`** (`IsLocalization.Away.lift`), `rhoR_algebraMap`;
* the local algebras **`algAR`** (`k[T]_g → R_fin`) and **`algAF`** (`k[T]_g → Fg k g` through `R_fin`),
  `tower_AR`, **`isFractionRing_AF`**, **`isIntegral_AR`** (`R_fin` is integral over `k[T]_g`: `x = T + 1/g`);
* **`hUg : maxUnram k[T]_g (Fg k g) = maxUnram R_fin (Fg k g)`** (`maxUnram_eq_tower`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz

variable {k : Type} [Field k] (g : k[X])

theorem aeval_polyT {g : k[X]} (hg : g ≠ 0) : aeval (tF g) (polyT g) = 0 := by
  rw [polyT, aeval_sub, aeval_mul, aeval_map_algebraMap, aeval_sub, aeval_C, aeval_X, aeval_one, aeval_tF,
    algebraMap_X_Fg, add_sub_cancel_left, mul_inv_cancel₀ (tMap_ne_zero hg), sub_self]

/-- **`T` is integral over `k[x]`.** -/
theorem isIntegral_tF {g : k[X]} (hg : g ≠ 0) : IsIntegral k[X] (tF g) := by
  have h := isIntegral_leadingCoeff_smul (polyT g) (tF g) (aeval_polyT hg)
  rw [leadingCoeff_polyT hg] at h
  have ha : (-g.leadingCoeff) ≠ 0 := neg_ne_zero.2 (leadingCoeff_ne_zero.2 hg)
  have h2 := h.smul (C (-g.leadingCoeff)⁻¹)
  rwa [smul_smul, ← C_mul, inv_mul_cancel₀ ha, C_1, one_smul] at h2

theorem inv_tMap_eq : (tMap g g)⁻¹ = algebraMap k[X] (Fg k g) X - tF g := by
  rw [algebraMap_X_Fg, add_sub_cancel_left]

/-- **`1/g` is integral over `k[x]`.** -/
theorem isIntegral_inv_tMap {g : k[X]} (hg : g ≠ 0) : IsIntegral k[X] (tMap g g)⁻¹ := by
  rw [inv_tMap_eq]
  exact isIntegral_algebraMap.sub (isIntegral_tF hg)

theorem isIntegral_tMap {g : k[X]} (hg : g ≠ 0) (P : k[X]) : IsIntegral k[X] (tMap g P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [tMap_C, IsScalarTower.algebraMap_apply k k[X] (Fg k g)]
    exact isIntegral_algebraMap
  | add P Q hP hQ => rw [map_add]; exact hP.add hQ
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, tMap_X]
    exact h.mul (isIntegral_tF hg)

variable [Fintype k] [DecidableEq (RatFunc k)] {g}

/-- `k[T] → R_fin`, `T ↦ T`. -/
def tR (hg : g ≠ 0) : k[X] →+* Rfin k (Fg k g) :=
  (tMap g).codRestrict (integralClosure k[X] (Fg k g)) (isIntegral_tMap hg)

theorem coe_tR (hg : g ≠ 0) (P : k[X]) : ((tR hg P : Rfin k (Fg k g)) : Fg k g) = tMap g P := rfl

/-- `1/g` in `R_fin`. -/
def invR (hg : g ≠ 0) : Rfin k (Fg k g) := ⟨(tMap g g)⁻¹, isIntegral_inv_tMap hg⟩

theorem tR_mul_invR (hg : g ≠ 0) : tR hg g * invR hg = 1 :=
  Subtype.ext (mul_inv_cancel₀ (tMap_ne_zero hg))

theorem isUnit_tR (hg : g ≠ 0) : IsUnit (tR hg g) := IsUnit.of_mul_eq_one _ (tR_mul_invR hg)

/-- **`k[T]_g → R_fin`**. -/
def rhoR (hg : g ≠ 0) : Localization.Away g →+* Rfin k (Fg k g) := IsLocalization.Away.lift g (isUnit_tR hg)

theorem rhoR_algebraMap (hg : g ≠ 0) (P : k[X]) :
    rhoR hg (algebraMap k[X] (Localization.Away g) P) = tR hg P :=
  IsLocalization.Away.lift_eq g (isUnit_tR hg) P

theorem rhoR_invSelf (hg : g ≠ 0) : rhoR hg (IsLocalization.Away.invSelf g) = invR hg := by
  have h := congrArg (rhoR hg) (IsLocalization.Away.mul_invSelf (S := Localization.Away g) g)
  rw [map_mul, map_one, rhoR_algebraMap] at h
  have h2 := tR_mul_invR hg
  exact (isUnit_tR hg).mul_left_cancel (h.trans h2.symm)

/-- `k[T]_g → R_fin` as an algebra (local use only). -/
abbrev algAR (hg : g ≠ 0) : Algebra (Localization.Away g) (Rfin k (Fg k g)) := (rhoR hg).toAlgebra

/-- `k[T]_g → Fg k g` through `R_fin` (local use only). -/
abbrev algAF (hg : g ≠ 0) : Algebra (Localization.Away g) (Fg k g) :=
  ((algebraMap (Rfin k (Fg k g)) (Fg k g)).comp (rhoR hg)).toAlgebra

theorem tower_AR (hg : g ≠ 0) : letI := algAR hg; letI := algAF hg
    IsScalarTower (Localization.Away g) (Rfin k (Fg k g)) (Fg k g) := by
  letI := algAR hg; letI := algAF hg
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algAF_algebraMap (hg : g ≠ 0) (P : k[X]) : letI := algAF hg
    algebraMap (Localization.Away g) (Fg k g) (algebraMap k[X] (Localization.Away g) P) = tMap g P := by
  letI := algAF hg
  show ((rhoR hg (algebraMap k[X] (Localization.Away g) P) : Rfin k (Fg k g)) : Fg k g) = _
  rw [rhoR_algebraMap, coe_tR]

/-- **`Fg k g = Frac k[T]_g`** for the `T`-structure. -/
theorem isFractionRing_AF (hg : g ≠ 0) : letI := algAF hg; IsFractionRing (Localization.Away g) (Fg k g) := by
  letI := algAF hg
  letI : Algebra (Localization.Away g) (RatFunc k) :=
    ((Fg.toF0 k g).toRingEquiv.toRingHom.comp (algebraMap (Localization.Away g) (Fg k g))).toAlgebra
  haveI : IsScalarTower k[X] (Localization.Away g) (RatFunc k) := IsScalarTower.of_algebraMap_eq fun P => by
    show _ = Fg.toF0 k g (algebraMap (Localization.Away g) (Fg k g) (algebraMap k[X] (Localization.Away g) P))
    rw [algAF_algebraMap, tMap_apply, AlgEquiv.apply_symm_apply]
  haveI : IsFractionRing (Localization.Away g) (RatFunc k) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers g) (Localization.Away g)
      (RatFunc k)
  let e : RatFunc k ≃ₐ[Localization.Away g] Fg k g :=
    { (Fg.toF0 k g).symm.toRingEquiv with commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (Localization.Away g)) e

/-- The `x`-structure of `k[T]_g`: `x ↦ T + 1/g` (local use only). -/
def xL : k[X] →+* Localization.Away g :=
  eval₂RingHom ((algebraMap k[X] (Localization.Away g)).comp C)
    (algebraMap k[X] (Localization.Away g) X + IsLocalization.Away.invSelf g)

theorem rhoR_comp_xL (hg : g ≠ 0) : (rhoR hg).comp (xL (g := g)) = algebraMap k[X] (Rfin k (Fg k g)) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · apply Subtype.ext
    rw [RingHom.comp_apply, xL, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, rhoR_algebraMap, coe_tR, tMap_C]
    show _ = algebraMap k[X] (Fg k g) (C a)
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  · apply Subtype.ext
    rw [RingHom.comp_apply, xL, coe_eval₂RingHom, eval₂_X, map_add, rhoR_algebraMap, rhoR_invSelf]
    show tMap g X + (tMap g g)⁻¹ = algebraMap k[X] (Fg k g) X
    rw [tMap_X, algebraMap_X_Fg]

/-- **`R_fin` is integral over `k[T]_g`.** -/
theorem isIntegral_AR (hg : g ≠ 0) : letI := algAR hg
    Algebra.IsIntegral (Localization.Away g) (Rfin k (Fg k g)) := by
  letI := algAR hg
  refine ⟨fun r => ?_⟩
  obtain ⟨P, hP, hPr⟩ := integralClosure.isIntegral r
  refine ⟨P.map (xL (g := g)), hP.map _, ?_⟩
  rw [eval₂_map]
  show eval₂ ((rhoR hg).comp (xL (g := g))) r P = 0
  rw [rhoR_comp_xL]
  exact hPr

/-- **`K_U(k[T]_g) = K_U(R_fin)`** in `Fg k g‾`. -/
theorem hUg (hg : g ≠ 0) : letI := algAF hg
    maxUnram (Localization.Away g) (Fg k g) = maxUnram (Rfin k (Fg k g)) (Fg k g) := by
  letI := algAR hg; letI := algAF hg
  haveI := tower_AR hg; haveI := isIntegral_AR hg
  exact (maxUnram_eq_tower (Localization.Away g) (Rfin k (Fg k g)) (Fg k g)).symm

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_InstG =====
section

/-!
# S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`

`K` algebraic over the finite field `k`, **`AK K g = K[T]_g`** (`g` mapped to `K[X]`), `FK` any fraction field of
`AK`. Local algebras (never instances): **`algLA`** (`k[T]_g → K[T]_g`, `IsLocalization.Away.map`), `algKF`
(`K → FK`), `algLF` (`k[T]_g → FK`), **`algFF`** (`Fg k g → FK`, `IsFractionRing.lift` for `RfL.algAF`).
Facts: `algLA_algebraMap`, `injective_LA`, `tower_LFF`, `tower_LAF`, **`algFF_tMap`** (`P(T) ↦ P(T)`),
**`mem_adjoin_G`** (`FK = Fg(K)`), `hgen_G`, `isAlgebraic_G`, `hcl_G`, **`isIntegral_LA`**, `charP_Fg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz CurveCoh EtPi1Geo

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (g : k[X])

variable (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]

variable [Fintype k] [DecidableEq (RatFunc k)] {g}

/-- `Fg k g → FK`, `T ↦ T` (local use only). -/
abbrev algFF (hg : g ≠ 0) : Algebra (Fg k g) FK :=
  letI := algAF hg
  haveI := isFractionRing_AF hg
  (IsFractionRing.lift (A := Localization.Away g) (K := Fg k g) (injective_LF K g FK)).toAlgebra

theorem tower_LFF (hg : g ≠ 0) : letI := algAF hg; letI := algFF K FK hg; letI := algLF K g FK
    IsScalarTower (Localization.Away g) (Fg k g) FK := by
  letI := algAF hg; letI := algFF K FK hg; letI := algLF K g FK
  haveI := isFractionRing_AF hg
  exact IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap (injective_LF K g FK) a).symm

/-- **`Fg k g → FK` is `P(T) ↦ P(T)`.** -/
theorem algFF_tMap (hg : g ≠ 0) (P : k[X]) : letI := algFF K FK hg
    algebraMap (Fg k g) FK (tMap g P) = algebraMap (AK K g) FK (algebraMap K[X] (AK K g) (P.map (algebraMap k K))) := by
  letI := algAF hg; letI := algFF K FK hg; letI := algLA K g
  haveI := isFractionRing_AF hg
  rw [← algAF_algebraMap hg P, ← algLA_algebraMap K g P]
  exact IsFractionRing.lift_algebraMap (injective_LF K g FK) _

theorem algFF_tF (hg : g ≠ 0) : letI := algFF K FK hg
    algebraMap (Fg k g) FK (tF g) = algebraMap (AK K g) FK (algebraMap K[X] (AK K g) X) := by
  rw [← tMap_X, algFF_tMap, Polynomial.map_X]

/-- **`FK = Fg(K)`**. -/
theorem mem_adjoin_G (hg : g ≠ 0) (y : FK) : letI := algFF K FK hg; letI := algKF K g FK
    y ∈ adjoin (Fg k g) (Set.range (algebraMap K FK)) := by
  letI := algFF K FK hg; letI := algKF K g FK
  have hX : algebraMap (AK K g) FK (algebraMap K[X] (AK K g) X) ∈ adjoin (Fg k g) (Set.range (algebraMap K FK)) := by
    rw [← algFF_tF K FK hg]
    exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ Q : K[X], algebraMap (AK K g) FK (algebraMap K[X] (AK K g) Q) ∈
      adjoin (Fg k g) (Set.range (algebraMap K FK)) := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C c => exact subset_adjoin _ _ ⟨c, rfl⟩
    | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact mul_mem h hX
  have hAK : ∀ a : AK K g, algebraMap (AK K g) FK a ∈ adjoin (Fg k g) (Set.range (algebraMap K FK)) := by
    intro a
    obtain ⟨⟨Q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (g.map (algebraMap k K))) a
    have hs : algebraMap (AK K g) FK (algebraMap K[X] (AK K g) s) ≠ 0 :=
      ((IsLocalization.map_units (AK K g) s).map (algebraMap (AK K g) FK)).ne_zero
    have h := congrArg (algebraMap (AK K g) FK) (IsLocalization.mk'_spec (AK K g) Q s)
    rw [map_mul] at h
    rw [eq_div_of_mul_eq hs h]
    exact div_mem (hpoly Q) (hpoly s)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := AK K g) y
  exact div_mem (hAK a) (hAK b)

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra.IsAlgebraic k K]

theorem hgen_G (hg : g ≠ 0) : letI := algFF K FK hg
    ∀ c : FK, c ∈ adjoin (Fg k g) {x : FK | IsConst p x} := by
  letI := algFF K FK hg; letI := algKF K g FK
  exact hgen_of p (Fg k g) FK K (isConst_A1 k K p) (mem_adjoin_G K FK hg)

include p in
theorem isAlgebraic_G (hg : g ≠ 0) : letI := algFF K FK hg; Algebra.IsAlgebraic (Fg k g) FK := by
  letI := algFF K FK hg; letI := algKF K g FK
  exact isAlgebraic_of p (Fg k g) FK K (isConst_A1 k K p) (mem_adjoin_G K FK hg)

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_CmpG =====
section

/-!
# S4-EtPi1Punct (a): `cmpG : π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)` and the field identification `iotaG`

* `geoCongrOf h q : π₁^geo(A, K) ≃ₜ* π₁^geo(B, K)` for `K_U(A) = K_U(B)` (`pi1Congr` restricted), `coe_geoCongrOf`;
* **`cmpG`** = `cmp` for `A' = k[T]_g` (InstG's local algebras) followed by `geoCongrOf hUg`;
* **`iotaG : maxUnram (K[T]_g) FK ≃+* maxUnram R_fin (Fg k g)`** (values of `iota`, through `iota0G`/`iotaInvG`),
  `iotaG_apply`, `coe_iotaG`, `iota0G_apply`;
* **`rG σ`** (`= cmpG σ` in `π₁(R_fin)`) with **`hrG : iotaG (σ y) = rG σ (iotaG y)`**;
* restriction lemmas **`iotaG_tMap`** (`ι(P(T)) = P(T)`) and `iotaG_isConst` (constants go to constants).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz CurveCoh EtPi1Geo

section GeoCongr

end GeoCongr

section CmpG

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]

/-- **PI1-CMP for `U = A¹ ∖ Z(g)`**: `π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)`. -/
def cmpG : Pi1 (AK K g) FK ≃ₜ* pi1geo (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) :=
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  (cmp p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg) (hq_A1 k p)
    (hcl_G K FK p (g := g))).trans (geoCongrOf (hUg hg) (Fintype.card k))

end CmpG

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtArith_C1_SigU =====
section

/-!
# S4-EtArith-C1, U1 (SigU): PI1-SIGMA (i) on the punctured line `U = A¹ ∖ Z(g)`

`k = 𝔽_q`, `g ≠ 0`, `K ⊇ k` algebraically closed, `U = Spec K[T]_G` (`G = g.map _`), `Fg k g` the function
field of `k[T]_g` (EtPi1Punct). For `φ ∈ π₁(R_fin, Fg k g)` (transported to `π₁(k[T]_g)` by `pi1Congr hUg⁻¹`):
* `sigTU φ`: `σ̃ = ι⁻¹ ∘ φ ∘ ι` on `maxUnram K[T]_G FK` (B1's generic `sigT`);
* `adSigU φ`: `Ad(σ̃)` on `π₁(K[T]_G)`, `adSigU_apply`;
* **`cmpG_adSigU`**: `cmpG (σ̃ g σ̃⁻¹) = φ · cmpG g · φ⁻¹` in `π₁(R_fin, Fg k g)`;
* `adPi_sigTU`: FibSig's `Ad(s)` for `s = sigTU φ` is `adSigU φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArithC1

open Places Lefschetz CurveCoh EtPi1Geo EtPi1Punct EtArithB1

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]

/-- **`σ̃` on `maxUnram K[T]_G FK`** for `φ ∈ π₁(R_fin, Fg k g)`: B1's `sigT` at `pi1Congr⁻¹ φ`. -/
def sigTU (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) : maxUnram (AK K g) FK ≃+* maxUnram (AK K g) FK :=
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  (sigT p (Localization.Away g) (Fg k g) FK (AK K g) (hgen_G K FK p hg)
    ((pi1Congr (hUg hg)).symm φ)).toRingEquiv

/-- **`Ad(σ̃)` on `π₁(K[T]_G)`** (B1's `adSig`). -/
def adSigU (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) : Pi1 (AK K g) FK ≃ₜ* Pi1 (AK K g) FK :=
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  adSig p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg) (hq_A1 k p)
    (hcl_G K FK p (g := g)) ((pi1Congr (hUg hg)).symm φ)

theorem adSigU_apply (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (x : Pi1 (AK K g) FK) (y : maxUnram (AK K g) FK) :
    adSigU p hg K FK φ x y = sigTU p hg K FK φ (x ((sigTU p hg K FK φ).symm y)) := by
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  have h := adSig_apply p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg)
    (hq_A1 k p) (hcl_G K FK p (g := g)) ((pi1Congr (hUg hg)).symm φ) x y
  rw [← sigT_symm_eq] at h
  exact h

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C2_FrobU =====
section

/-!
# S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`

For a lisse Weil sheaf `(G, φ_G)` on `U = Spec K[T]_G` with C1's arithmetic representation `rhoArU` and a `K`-point
`x` of `U` over `F_(q^r)` (orbit points separable with closed centres), with `placeU x : k[T]_g → K` its place:
* **`exists_frobWordU`**: the explicit Frobenius word (B1's chain, through the generic `jBG`) is a Frobenius
  element at `placeU x` in `π₁(k[T]_g)` and `rhoArU` of it is `spKL x ∘ arithPt x ∘ spKL x⁻¹`;
* **`isConj_rhoArU_of_isFrobPt`**: for EVERY Frobenius element `F ∈ π₁(R_fin, Fg k g)` at a point `u` of `R_fin`
  restricting to `placeU x`, `rhoArU F` is conjugate to the transported stalk Frobenius.
This is B1's `CurvE` (`exists_frobWord`, `isConj_rhoArA1_of_isFrobPt`) for `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct
  RamanujanPetersson.EtArithC1

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
  [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
  (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
  (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
    algebraMap FK (maxUnram (AK K g) FK) (τK c))
  (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)

/-- `σ̃ = sigTU φ` is `ι⁻¹ ∘ φ' ∘ ι` for `φ' = φ` viewed in `π₁(k[T]_g)` (generic Sig layer). -/
theorem sigTU_apply' (y : maxUnram (AK K g) FK) :
    letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
    haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
    haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
    haveI := isIntegral_LA K p (g := g)
    sigTU p hg K FK φ y = (iota p (Localization.Away g) (Fg k g) FK (AK K g) (hgen_G K FK p hg)).symm
      ((pi1Congr (hUg hg)).symm φ (iota p (Localization.Away g) (Fg k g) FK (AK K g) (hgen_G K FK p hg) y)) :=
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  sigT_apply p (Localization.Away g) (Fg k g) FK (AK K g) (hgen_G K FK p hg) ((pi1Congr (hUg hg)).symm φ) y

/-- `cmpG = pi1Congr ∘ cmp` (generic Sig layer). -/
theorem cmpG_coe (σ : Pi1 (AK K g) FK) :
    letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
    haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
    haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
    haveI := isIntegral_LA K p (g := g)
    (cmpG p hg K FK σ : Pi1 (Rfin k (Fg k g)) (Fg k g)) =
      pi1Congr (hUg hg) (cmp p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg)
        (hq_A1 k p) (hcl_G K FK p (g := g)) σ : Pi1 (Localization.Away g) (Fg k g)) :=
  rfl

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_RfU =====
section

/-!
# S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`

`rhoR hg : k[T]_g → R_fin(Fg k g)` (S4-EtPi1Punct) is bijective (`k[T]_g` is integrally closed and `R_fin` is
integral over it). Hence a ring map `u : R_fin → Ω` that is the structure map on `k` is `uU a` for
`a = u(T)` with `g(a) ≠ 0`; `iotaSU` embeds the constants `kStar` into an algebraically closed `Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithC2

open Polynomial Places Lefschetz RamanujanPetersson.EtPi1Punct

variable {k : Type} [Field k] [Fintype k] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0)

theorem rhoR_bijective : Function.Bijective (rhoR hg) := by
  letI := algAR hg; letI := algAF hg
  haveI := tower_AR hg; haveI := isIntegral_AR hg; haveI := isDomain_away hg; haveI := isFractionRing_AF hg
  haveI : IsIntegrallyClosed (Localization.Away g) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away g) (Submonoid.powers g)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  refine ⟨fun x y h => ?_, fun r => ?_⟩
  · apply IsFractionRing.injective (Localization.Away g) (Fg k g)
    show ((rhoR hg x : Rfin k (Fg k g)) : Fg k g) = ((rhoR hg y : Rfin k (Fg k g)) : Fg k g)
    rw [h]
  · have hr : IsIntegral (Localization.Away g) (r : Fg k g) :=
      (Algebra.IsIntegral.isIntegral (R := Localization.Away g) r).map
        (IsScalarTower.toAlgHom (Localization.Away g) (Rfin k (Fg k g)) (Fg k g))
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Localization.Away g) (K := Fg k g)).1 hr
    exact ⟨y, Subtype.ext hy⟩

/-- **`k[T]_g ≃ R_fin(Fg k g)`.** -/
def rfinU : Localization.Away g ≃+* Rfin k (Fg k g) := RingEquiv.ofBijective (rhoR hg) (rhoR_bijective hg)

theorem rfinU_apply (y : Localization.Away g) : rfinU hg y = rhoR hg y := rfl

theorem tR_C (c : k) : tR hg (C c) = algebraMap k (Rfin k (Fg k g)) c :=
  Subtype.ext (by rw [coe_tR, tMap_C]; rfl)

/-- Ring maps out of `R_fin(Fg k g)` are determined by `T` and the constants. -/
theorem rfinU_hom_ext {Ω : Type} [Semiring Ω] {u v : Rfin k (Fg k g) →+* Ω}
    (hc : ∀ c : k, u (algebraMap k _ c) = v (algebraMap k _ c)) (hX : u (tR hg X) = v (tR hg X)) : u = v := by
  have h : u.comp (rhoR hg) = v.comp (rhoR hg) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · simp only [RingHom.comp_apply, rhoR_algebraMap, tR_C]
      exact hc c
    · simp only [RingHom.comp_apply, rhoR_algebraMap]
      exact hX
  ext x
  obtain ⟨y, rfl⟩ := (rhoR_bijective hg).2 x
  exact RingHom.congr_fun h y

variable {Ω : Type} [Field Ω] [Algebra k Ω]

/-- **The `R_fin`-point `a` of `U`** (`g(a) ≠ 0`): `T ↦ a`. -/
def uU (a : Ω) (ha : (g.map (algebraMap k Ω)).eval a ≠ 0) : Rfin k (Fg k g) →+* Ω :=
  (IsLocalization.Away.lift g (isUnit_evalG ha)).comp (rfinU hg).symm.toRingHom

theorem uU_rhoR (a : Ω) (ha : (g.map (algebraMap k Ω)).eval a ≠ 0) (y : Localization.Away g) :
    uU hg a ha (rhoR hg y) = IsLocalization.Away.lift g (isUnit_evalG ha) y := by
  show IsLocalization.Away.lift g (isUnit_evalG ha) ((rfinU hg).symm (rfinU hg y)) = _
  rw [RingEquiv.symm_apply_apply]

theorem uU_tR (a : Ω) (ha : (g.map (algebraMap k Ω)).eval a ≠ 0) (P : k[X]) :
    uU hg a ha (tR hg P) = P.eval₂ (algebraMap k Ω) a := by
  rw [← rhoR_algebraMap, uU_rhoR, IsLocalization.Away.lift_eq]
  rfl

theorem uU_X (a : Ω) (ha : (g.map (algebraMap k Ω)).eval a ≠ 0) : uU hg a ha (tR hg X) = a := by
  rw [uU_tR, eval₂_X]

theorem uU_compat (a : Ω) (ha : (g.map (algebraMap k Ω)).eval a ≠ 0) :
    (uU hg a ha).comp (algebraMap k (Rfin k (Fg k g))) = algebraMap k Ω := by
  ext c
  rw [RingHom.comp_apply, ← tR_C hg, uU_tR, eval₂_C]

/-- A point `u` of `R_fin` that is the structure map on `k` has `g(u(T)) ≠ 0`. -/
theorem evalG_ne_zero (u : Rfin k (Fg k g) →+* Ω) (hc : u.comp (algebraMap k (Rfin k (Fg k g))) = algebraMap k Ω) :
    (g.map (algebraMap k Ω)).eval (u (tR hg X)) ≠ 0 := by
  have h1 : u (tR hg g) = (g.map (algebraMap k Ω)).eval (u (tR hg X)) := by
    have : u.comp (tR hg) = eval₂RingHom (algebraMap k Ω) (u (tR hg X)) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · rw [RingHom.comp_apply, tR_C, coe_eval₂RingHom, eval₂_C, ← RingHom.comp_apply, hc]
      · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rw [← RingHom.comp_apply, this, coe_eval₂RingHom, eval_map]
  rw [← h1]
  intro h0
  have h2 := congrArg u (tR_mul_invR hg)
  rw [map_mul, h0, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem eq_uU (u : Rfin k (Fg k g) →+* Ω) (hc : u.comp (algebraMap k (Rfin k (Fg k g))) = algebraMap k Ω) :
    u = uU hg (u (tR hg X)) (evalG_ne_zero hg u hc) := by
  refine rfinU_hom_ext hg (fun c => ?_) ?_
  · rw [← RingHom.comp_apply, hc, ← RingHom.comp_apply, uU_compat]
  · rw [uU_X]

end RamanujanPetersson.EtArithC2

end

end


