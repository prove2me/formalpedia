-- Prove2me | Definitions.hex_1c.hex_89.Def_RPLib_FX_Lisse2D_043
-- name    : RPLib_FX_Lisse2D_043
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:13:01.449036+00:00
-- url     : https://prove2.me/theorems/1c89440f-b494-5484-b548-697ee156f9a4
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 043
-- statement:
--   File 043 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--   * `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0f.hex_cb.Def_RPLib_FX_Lisse2D_031
import Definitions.hex_1d.hex_70.Def_RPLib_FX_Lisse2D_032
import Definitions.hex_a1.hex_00.Def_RPLib_FX_Lisse2D_033
import Definitions.hex_11.hex_98.Def_RPLib_FX_Lisse2D_036

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 043

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
* `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_E2 =====
section

/-!
# S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius

Wrappers over parts D and E1 whose only instance binders are `NeZero` and `Fact (n ∣ N)`, so that part E3 can use
them at `n = N` without instance diamonds (never apply a generic part-D lemma to a pair with `n = N`):
* `contractNN`, `conormNN`, `conNN` (conorm on `Pic`), `conNN_trans`, `conNN_self`, `conNN_injective`, `degPic_conNN`;
* `frobN N`: the arithmetic Frobenius of `L_N / Fq` acting on `Pic(F_N)`; `frobN_conNN` (compatibility);
* `actPic_rel`: the Frobenius of `L_N / L_n` acts on `Pic(F_N)` as `(frobN N)^[n]`;
  `exists_conNN_eq` (descent from level `N` to level `n`), `frobN_iterate_conNN`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Generic

end Generic

section Levels

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

/-! ### Inclusions `F_n → F_N` -/

theorem algebraMap_FF_F {N M : ℕ} [Fact (N ∣ M)] (a : F) :
    algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (algebraMap F (Fc Fq F Ω N) a) = algebraMap F (Fc Fq F Ω M) a :=
  (IsScalarTower.algebraMap_apply F (Fc Fq F Ω N) (Fc Fq F Ω M) a).symm

/-! ### Wrappers -/

section Pair

end Pair

/-! ### Transitivity and the identity -/

/-! ### Frobenius compatibility -/

/-! ### The Frobenius of `L_N / L_n` and descent -/

section Rel

end Rel

end Levels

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

variable {Fq F} {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- `π₁^geo` fixes the constant level `F_m`. -/
theorem fixed_of_mem_Fc (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (m : ℕ) [NeZero m] :
    ∀ g ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), ∀ x : maxUnram (Rfin Fq F) F,
      (x : AlgebraicClosure F) ∈ Fc Fq F (AlgebraicClosure F) m → g x = x := by
  intro g hg x hx
  rw [Fc_eq_constLevel hq (Nat.mul_pos he (NeZero.pos m))] at hx
  rw [hq] at hg
  exact fixed_of_mem_constLevel he (Nat.mul_pos he (NeZero.pos m)) hx g hg

end InfC

end

end Kummer
end RamanujanPetersson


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

theorem LD_eq_bot_of_degD_negK (hd : d.AxiomsK) {D : ι →₀ ℤ} (hD : d.degD D < 0) : d.LD D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  have h := d.degD_nonneg ((d.mem_LD_iff_div hf0).1 hf)
  rw [degD_add, hd.deg_div f hf0] at h
  linarith

theorem ell_eq_zero_of_degD_negK (hd : d.AxiomsK) {D : ι →₀ ℤ} (hD : d.degD D < 0) : d.ell D = 0 := by
  rw [ell, LD_eq_bot_of_degD_negK hd hD, finrank_bot]

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

theorem unrIn_map_iff (ι : Ω₁ ≃ₐ[K] Ω₂) (L : IntermediateField K Ω₁) :
    UnrIn A K Ω₂ (L.map (ι : Ω₁ →ₐ[K] Ω₂)) ↔ UnrIn A K Ω₁ L := by
  refine ⟨fun h => ?_, fun h => unrIn_of_algEquiv (L.equivMap (ι : Ω₁ →ₐ[K] Ω₂)) h⟩
  have h' := unrIn_of_algEquiv ((L.map (ι : Ω₁ →ₐ[K] Ω₂)).equivMap (ι.symm : Ω₂ →ₐ[K] Ω₁)) h
  rwa [map_map_symm] at h'

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_ParInj =====
section

/-!
# S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`

For an open immersion `j : U ⟶ X`:
* `resH j F n : H^n(X, F) → H^n(U, F|_U)` (`e ↦ mk₀ (Λ_U ≅ j^* Λ_X) ∘ j^*(e)`), `resH_extClass`;
* **`resH_push_injective`**: for `F = j_* G` the map `H¹(X, j_* G) → H¹(U, j^* j_* G)` is injective
  (an extension of `Λ_X` by `j_* G` that splits on `U` splits: retraction `η ≫ j_* r ≫ j_* ε`);
* `resPush j G : H¹(X, j_* G) →+ H¹(U, G)` (composed with the counit iso) and `resPush_injective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParInj

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **An extension of `Λ_X` by `j_* G` that splits on `U` splits.** -/
theorem resH_push_injective (G : EtSh Λ U) : Function.Injective (resH j ((push j Λ).obj G) 1) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  obtain ⟨s, rfl⟩ := exists_extClass_eq e
  have hS := pbSES_shortExact s
  rw [resH_eq_zero_iff, Ext.mapExactFunctor_extClass] at he
  obtain ⟨r, hr⟩ := (extClass_eq_zero_iff (hS.map_of_exact (res j Λ))).1 he
  refine (extClass_eq_zero_iff hS).2
    ⟨(resAdj j Λ).unit.app _ ≫ (push j Λ).map r ≫ (push j Λ).map ((resAdj j Λ).counit.app G), ?_⟩
  exact adj_retract (resAdj j Λ) (pbSES s).f r hr

end RamanujanPetersson.EtCompact.ParInj

end

end

-- ===== S4.Def_RP_EtCompact_ParPush =====
section

/-!
# S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`

* `adj_tri`, `map_zero_of` (generic), `unitPush j : Λ_X ⟶ j_* Λ_U`, `cu j F : j^* j_* F ⟶ F`, `push_shortExact`;
* **`resPush_unitPush`**: `resPush` of `[Λ_X → j_* Λ_U] ∘ [j_* S]` is `[S]`.

(Split from `ParExt` on 2026-11-20: the kernel check of the combined file was over the per-file budget.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **`resPush` of the pulled-back pushforward class** is the class we started from. -/
theorem resPush_unitPush {G E : EtSh Λ U} {f : G ⟶ E} {g : E ⟶ unitSh Λ U} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hg : Epi ((push j Λ).map g)) :
    ParInj.resPush j G ((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)) =
      hS.extClass := by
  have hQ : (ShortComplex.mk ((res j Λ).map ((push j Λ).map f)) ((res j Λ).map ((push j Λ).map g))
      (map_zero_of (res j Λ) (map_zero_of (push j Λ) w))).ShortExact :=
    (push_shortExact j hS hg).map_of_exact (res j Λ)
  have h0 : ParInj.resPush j G ((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)) =
      ((Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp
        (((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)).mapExactFunctor (res j Λ))
        (zero_add 1)).comp (Ext.mk₀ (cu j G)) (add_zero 1) := rfl
  have h1 : ((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)).mapExactFunctor
      (res j Λ) = (Ext.mk₀ ((res j Λ).map (unitPush j))).comp hQ.extClass (zero_add 1) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact congrArg (fun t => (Ext.mk₀ ((res j Λ).map (unitPush j))).comp t (zero_add 1))
      (Ext.mapExactFunctor_extClass (res j Λ) (push_shortExact j hS hg))
  have h2 : hQ.extClass.comp (Ext.mk₀ (cu j G)) (add_zero 1) =
      (Ext.mk₀ (cu j (unitSh Λ U))).comp hS.extClass (zero_add 1) :=
    hQ.extClass_naturality hS
      { τ₁ := cu j G, τ₂ := cu j E, τ₃ := cu j (unitSh Λ U), comm₁₂ := ((resAdj j Λ).counit.naturality f).symm,
        comm₂₃ := ((resAdj j Λ).counit.naturality g).symm }
  have htri : (resUnitIsoOf (Λ := Λ) j).inv ≫ (res j Λ).map (unitPush j) ≫ cu j (unitSh Λ U) = 𝟙 _ :=
    adj_tri (resAdj j Λ) (resUnitIsoOf (Λ := Λ) j)
  refine h0.trans ?_
  rw [h1, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, h2, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc, htri, Ext.mk₀_id_comp]

end Gen

end RamanujanPetersson.EtCompact.ParExt

end

end


