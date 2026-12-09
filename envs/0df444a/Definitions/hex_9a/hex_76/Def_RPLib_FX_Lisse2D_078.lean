-- Prove2me | Definitions.hex_9a.hex_76.Def_RPLib_FX_Lisse2D_078
-- name    : RPLib_FX_Lisse2D_078
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:45:20.515031+00:00
-- url     : https://prove2.me/theorems/9a761935-0202-52d2-999e-9b7fb9582c54
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 078
-- statement:
--   File 078 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.SB_ClosB`: S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_Lefschetz_ConstExt`: S4-Lefschetz L4a: a function field over its full constant field
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_BlockLef`: S4-Lefschetz, L3f1: the Euler characteristic of one fixed block
--   * `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
--   * `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
--   * `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
--   * `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
--   * `S4.Def_RP_GOS_C_GOSF2`: S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_22.hex_00.Def_RPLib_FX_Lisse2D_075
import Definitions.hex_3c.hex_65.Def_RPLib_FX_Lisse2D_076

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 078

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.SB_ClosB`: S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_Lefschetz_ConstExt`: S4-Lefschetz L4a: a function field over its full constant field
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_BlockLef`: S4-Lefschetz, L3f1: the Euler characteristic of one fixed block
* `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
* `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
* `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
* `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
* `S4.Def_RP_GOS_C_GOSF2`: S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`
-/

set_option autoImplicit false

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

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra Fq S] [FiniteQuot S]

variable [Infinite S] (L : Type*) [Field L] [Algebra Fq L] [Finite L]

theorem card_fiber (P : HeightOneSpectrum S) :
    Nat.card {φ : S →ₐ[Fq] L // kerPlace Fq L φ = P} =
      if deg Fq P ∣ finrank Fq L then deg Fq P else 0 := by
  rw [Nat.card_congr (fiberEquiv Fq L P)]
  have := P.isMaximal
  letI : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field _
  have : Module.Finite Fq L := Module.Finite.of_finite
  split_ifs with h
  · exact card_algHom_of_dvd Fq h
  · exact card_algHom_eq_zero Fq h

/-- **Point count**: `#Hom_Fq(S, L) = Σ_{deg P ∣ [L : Fq]} deg P`, for any finite set `T` of places
containing all places of degree dividing `[L : Fq]`. -/
theorem card_algHom_eq_sum {T : Finset (HeightOneSpectrum S)}
    (hT : ∀ P, deg Fq P ∣ finrank Fq L → P ∈ T) :
    Nat.card (S →ₐ[Fq] L) = ∑ P ∈ T with deg Fq P ∣ finrank Fq L, deg Fq P := by
  classical
  have : Module.Finite Fq L := Module.Finite.of_finite
  have hmem : ∀ φ : S →ₐ[Fq] L, kerPlace Fq L φ ∈ T := fun φ => hT _ (by
    have := (kerPlace Fq L φ).isMaximal
    letI : Field (S ⧸ (kerPlace Fq L φ).asIdeal) := Ideal.Quotient.field _
    exact finrank_dvd_of_algHom_field Fq (fiberEquiv Fq L _ ⟨φ, rfl⟩))
  have hfib : ∀ P : HeightOneSpectrum S, {φ : S →ₐ[Fq] L | kerPlace Fq L φ = P}.Finite := fun P => by
    have : Finite (S ⧸ P.asIdeal →ₐ[Fq] L) := finite_algHom Fq
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (fiberEquiv Fq L P).symm)
  have hfin : Finite (S →ₐ[Fq] L) :=
    Set.finite_univ_iff.mp ((T.finite_toSet.biUnion fun P _ => hfib P).subset fun φ _ =>
      Set.mem_biUnion (hmem φ) rfl)
  have := Fintype.ofFinite (S →ₐ[Fq] L)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := kerPlace Fq L) (t := T) (fun φ _ => hmem φ), Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← card_fiber Fq L P, Nat.card_eq_fintype_card, Fintype.card_subtype]

end PointCount

section FunctionFieldCount

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- Affine points: `#Hom_Fq(Rfin, L) = Σ_{finite P, deg P ∣ [L:Fq]} deg P`. -/
theorem card_algHom_Rfin :
    Nat.card (Rfin Fq F →ₐ[Fq] L) = ∑ P ∈ (finite_deg_dvd_of Fq (fun N hN => X_pow_ne_self Fq F hN)
      (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset, deg Fq P := by
  have : Module.Finite Fq L := Module.Finite.of_finite
  rw [card_algHom_eq_sum Fq L (T := (finite_deg_dvd_of Fq (fun N hN => X_pow_ne_self Fq F hN)
    (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset) (fun P hP => (Set.Finite.mem_toFinset _).mpr hP)]
  congr 1
  exact Finset.filter_true_of_mem fun P hP => by simpa using hP

theorem card_algHom_Rinf :
    Nat.card (Rinf Fq F →ₐ[Fq] L) = ∑ P ∈ (finite_deg_dvd_of Fq (fun N hN => piInf_pow_ne_self Fq F hN)
      (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset, deg Fq P := by
  have : Module.Finite Fq L := Module.Finite.of_finite
  rw [card_algHom_eq_sum Fq L (T := (finite_deg_dvd_of Fq (fun N hN => piInf_pow_ne_self Fq F hN)
    (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset) (fun P hP => (Set.Finite.mem_toFinset _).mpr hP)]
  congr 1
  exact Finset.filter_true_of_mem fun P hP => by simpa using hP

end FunctionFieldCount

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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

variable (Fq F)

variable {Fq F}

@[simp] theorem ffData_deg (P : Places.Place Fq F) : (ffData Fq F).deg P = P.deg := rfl

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

/-- If `v x ≤ e` with `1 ≤ e` then `v (p(x)) ≤ e ^ m` for `deg p ≤ m`. -/
theorem Data.v_aeval_le {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)
    (i : ι) {x : F} {e : ℤᵐ⁰} (he : 1 ≤ e) (hx : d.v i x ≤ e) {m : ℕ} {p : Fq[X]}
    (hp : p ∈ degreeLT Fq (m + 1)) : d.v i (aeval x p) ≤ e ^ m := by
  have hdeg : p.natDegree < m + 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · exact (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
  rw [aeval_eq_sum_range' hdeg]
  refine Valuation.map_sum_le _ fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  by_cases hc : p.coeff j = 0
  · rw [hc, zero_smul, map_zero]; exact zero_le
  · rw [d.v_smul i hc, map_pow]
    exact (pow_le_pow_left₀ zero_le hx j).trans (pow_le_pow_right₀ he hjm)

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem degS_zero' {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra Fq S] :
    Places.degS Fq (0 : HeightOneSpectrum S →₀ ℤ) = 0 := by
  simp [Places.degS]

variable (Fq F) in
/-- `p ↦ Σ_k p_k(x) b_k`, polynomials of degree `≤ m` against the integral basis. -/
noncomputable def Phi (m : ℕ) :
    (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F) → degreeLT Fq (m + 1)) →ₗ[Fq] F where
  toFun p := ∑ k, aeval (xF Fq F) (p k : Fq[X]) * algebraMap (Places.Rfin Fq F) F (bas Fq F k)
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.smul_sum]

theorem Phi_apply (m : ℕ) (p) : Phi Fq F m p =
    ∑ k, aeval (xF Fq F) (p k : Fq[X]) * algebraMap (Places.Rfin Fq F) F (bas Fq F k) := rfl

theorem Phi_injective (m : ℕ) : Function.Injective (Phi Fq F m) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hker : LinearMap.ker (IsScalarTower.toAlgHom Fq[X] (Places.Rfin Fq F) F).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext h
  have hli := Fintype.linearIndependent_iff.1 ((bas Fq F).linearIndependent.map' _ hker)
    (fun k => (p k : Fq[X])) (by
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
        Algebra.smul_def, ← aeval_xF]
      exact hp)
  funext k
  exact Subtype.ext (hli k)

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `ℓ(0) = [k : Fq]` for the full constant field `k`. -/
theorem ellF_zero : ellF Fq F 0 = Module.finrank Fq (Places.constField Fq F) := by
  rw [ellF, Data.ell, show (ffData Fq F).LD 0 = _ from LF_zero_eq]
  rfl

theorem ellF_zero_of_bot (h : Places.constField Fq F = ⊥) : ellF Fq F 0 = 1 := by
  rw [ellF_zero, h, IntermediateField.finrank_bot]

/-- A place of degree one forces `ℓ(0) = 1`. -/
theorem ellF_zero_of_deg_one {P : Places.Place Fq F} (hP : P.deg = 1) : ellF Fq F 0 = 1 :=
  ellF_zero_of_bot (Places.constField_eq_bot_of_deg_one Fq F hP)

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- Twisted points are at most the total degree of their kernels. -/
theorem card_twisted_le_sum [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    [DecidableEq (HeightOneSpectrum (Places.Rfin Fq E))] (g : E ≃ₐ[RatFunc Fq] E) (φ : L →ₐ[Fq] L) :
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card ≤
      ∑ P ∈ (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).image
        (Places.kerPlace Fq L), Places.deg Fq P := by
  classical
  rw [Finset.card_eq_sum_card_image (Places.kerPlace Fq L)]
  refine Finset.sum_le_sum fun P _ => ?_
  calc _ ≤ (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => Places.kerPlace Fq L y = P).card :=
        Finset.card_le_card fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
    _ = Nat.card {y : Places.Rfin Fq E →ₐ[Fq] L // Places.kerPlace Fq L y = P} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ Places.deg Fq P := by
        rw [Places.card_fiber]; split_ifs <;> simp

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_ClosB =====
section

/-!
# S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`

Pick a finite place `P` of `E0 = GalE0 Fq F`, of degree `n + 1`, and a place `Q` of `E = GalE Fq F n` over it. A
Frobenius element `σ ∈ Gal(E/E0)` at `Q` (Mathlib `IsArithFrobAt.exists_of_isInvariant`) fixes the roots of
`X ^ (q ^ (n+1)) - X` (two roots differ by a constant, a unit), hence all of `E`, so `x ^ (q ^ (n+1)) = x` on the residue
field: `deg Q ∣ n + 1`. The `q ^ (n+1)` roots are constants, so `n + 1 ≤ ℓ0`, and `ℓ0 ∣ deg Q`: `deg Q = ℓ0 = ℓ(0)`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section ClosB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **E1**: some `GalE Fq F n` has a place of degree `ℓ(0)`. -/
theorem exists_galE_place : ∃ n : ℕ, ∃ P0 : Places.Place Fq (GalE Fq F n),
    P0.deg = ellF Fq (GalE Fq F n) 0 := by
  classical
  obtain ⟨P⟩ := exists_finPlace Fq (GalE0 Fq F)
  obtain ⟨n, hn⟩ : ∃ n, Places.deg Fq P = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Places.deg_pos Fq P).ne'
  refine ⟨n, ?_⟩
  set N := Fintype.card Fq ^ (n + 1) with hN
  set ι0 := IsScalarTower.toAlgHom (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n) with hι0
  letI : Algebra (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n)) :=
    (finMap Fq ι0).toRingHom.toAlgebra
  haveI : IsScalarTower Fq[X] (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n)) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (by
      change algebraMap Fq[X] (GalE Fq F n) a = ι0 (algebraMap Fq[X] (GalE0 Fq F) a)
      exact ((ι0.restrictScalars Fq[X]).commutes a).symm)
  haveI : Algebra.IsIntegral (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n)) :=
    ⟨fun b => (Algebra.IsIntegral.isIntegral (R := Fq[X]) b).tower_top⟩
  have hinj : Function.Injective
      (algebraMap (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n))) :=
    fun a b h => Subtype.ext (ι0.injective (congrArg Subtype.val h))
  haveI := P.isPrime
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := Places.Rfin Fq (GalE Fq F n)) P.asIdeal ⊥
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  have hQne : Q ≠ ⊥ := fun h => P.ne_bot (by rw [← hQc, h, Ideal.comap_bot_of_injective _ hinj])
  set Qh : HeightOneSpectrum (Places.Rfin Fq (GalE Fq F n)) := ⟨Q, hQ, hQne⟩ with hQh
  -- the decomposition setting: `G = Gal(E/E0)` inside `Gal(E/K)`
  haveI : SMulCommClass ι0.fieldRange.fixingSubgroup (Places.Rfin Fq (GalE0 Fq F))
      (Places.Rfin Fq (GalE Fq F n)) := ⟨fun h a b => Subtype.ext (by
    change (h : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) (ι0 a * b) =
      ι0 a * (h : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) b
    rw [map_mul, (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.2 _ (ι0.mem_fieldRange.mpr ⟨a, rfl⟩)])⟩
  haveI : Algebra.IsInvariant (Places.Rfin Fq (GalE0 Fq F)) (Places.Rfin Fq (GalE Fq F n))
      ι0.fieldRange.fixingSubgroup := ⟨fun b hb => by
    have hfix : ∀ h ∈ ι0.fieldRange.fixingSubgroup, h (b : GalE Fq F n) = b :=
      fun h hh => congrArg Subtype.val (hb ⟨h, hh⟩)
    have hmem : (b : GalE Fq F n) ∈ ι0.fieldRange := by
      rw [← IsGalois.fixedField_fixingSubgroup ι0.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hfix
    obtain ⟨a, ha⟩ := ι0.mem_fieldRange.mp hmem
    have hint : IsIntegral Fq[X] a := by
      have hb2 : IsIntegral Fq[X] (b : GalE Fq F n) := b.2
      rw [← ha] at hb2
      exact (isIntegral_algHom_iff (ι0.restrictScalars Fq[X])
        (RingHom.injective (ι0.restrictScalars Fq[X]).toRingHom)).mp hb2
    exact ⟨⟨a, hint⟩, Subtype.ext ha⟩⟩
  haveI := Qh.isPrime
  haveI : Finite (Places.Rfin Fq (GalE Fq F n) ⧸ Qh.asIdeal) := Places.finite_residue Qh
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (Places.Rfin Fq (GalE0 Fq F))
    ι0.fieldRange.fixingSubgroup Qh.asIdeal
  have hcardP : Nat.card (Places.Rfin Fq (GalE0 Fq F) ⧸ Qh.asIdeal.under (Places.Rfin Fq (GalE0 Fq F))) = N := by
    rw [show Qh.asIdeal.under (Places.Rfin Fq (GalE0 Fq F)) = P.asIdeal from hQc, Places.card_residue_eq Fq P, hn]
  have hfr : ∀ b : Places.Rfin Fq (GalE Fq F n), σ • b - b ^ N ∈ Q := fun b => by
    have := hσ b
    rw [hcardP] at this
    exact this
  -- constants: roots of `X ^ N - X` are integral over `Fq`
  have hint : ∀ r : GalE Fq F n, r ^ N = r → IsIntegral Fq r := fun r hr =>
    ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one_lt_card_pow Fq n), by
      simp [eval₂_sub, eval₂_X_pow, eval₂_X, hr]⟩
  have hfixr : ∀ r : GalE Fq F n, r ^ N = r →
      (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) r = r := by
    intro r hr
    set s := (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) r with hs
    have hsN : s ^ N = s := by rw [hs, ← map_pow, hr]
    by_contra hne
    have hc0 : s - r ≠ 0 := sub_ne_zero.mpr hne
    have hcm : s - r ∈ Places.constField Fq (GalE Fq F n) :=
      sub_mem ((mem_algebraicClosure_iff' (F := Fq)).mpr (hint s hsN))
        ((mem_algebraicClosure_iff' (F := Fq)).mpr (hint r hr))
    have hci : IsIntegral Fq (s - r)⁻¹ := (mem_algebraicClosure_iff' (F := Fq)).mp (inv_mem hcm)
    set rb : Places.Rfin Fq (GalE Fq F n) := ⟨r, (hint r hr).tower_top⟩ with hrb
    set ci : Places.Rfin Fq (GalE Fq F n) := ⟨(s - r)⁻¹, hci.tower_top⟩ with hci'
    have h1 := Q.mul_mem_left ci (hfr rb)
    have h2 : ci * (σ • rb - rb ^ N) = 1 := Subtype.ext (by
      change (s - r)⁻¹ * (s - r ^ N) = 1
      rw [hr, inv_mul_cancel₀ hc0])
    rw [h2] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hfixE0 : ∀ a : GalE0 Fq F, (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n)
      (algebraMap (GalE0 Fq F) (GalE Fq F n) a) = algebraMap (GalE0 Fq F) (GalE Fq F n) a :=
    fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.2 _ (ι0.mem_fieldRange.mpr ⟨a, rfl⟩)
  set σ' : GalE Fq F n →ₐ[GalE0 Fq F] GalE Fq F n :=
    { (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n).toAlgHom.toRingHom with commutes' := hfixE0 } with hσ'
  have hσid : σ' = AlgHom.id (GalE0 Fq F) (GalE Fq F n) := by
    refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) fun r hr => ?_
    rw [mem_rootSet'] at hr
    have h2 := hr.2
    rw [aeval_map_algebraMap] at h2
    simp only [frobPoly, map_sub, map_pow, aeval_X] at h2
    exact hfixr r (sub_eq_zero.mp h2)
  have hall : ∀ x, (σ : GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) x = x := fun x =>
    congrArg (fun φ : GalE Fq F n →ₐ[GalE0 Fq F] GalE Fq F n => φ x) hσid
  -- residue field of `Q` is fixed by `x ↦ x ^ N`
  have hdeg : Places.deg Fq Qh ∣ n + 1 := by
    haveI := Qh.isMaximal
    letI : Field (Places.Rfin Fq (GalE Fq F n) ⧸ Qh.asIdeal) := Ideal.Quotient.field _
    refine finrank_dvd_of_fixed (AlgHom.id Fq _) (n + 1) fun x => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 := hfr b
    have h2 : σ • b = b := Subtype.ext (hall b)
    rw [h2] at h1
    rw [AlgHom.id_apply, ← hN, ← map_pow, Ideal.Quotient.eq, ← neg_sub]
    exact Q.neg_mem h1
  -- the `N` roots are constants
  have hNle : N ≤ Fintype.card Fq ^ ellF Fq (GalE Fq F n) 0 := by
    rw [ellF_zero, ← Nat.card_eq_fintype_card (α := Fq), ← Module.natCard_eq_pow_finrank]
    have hc := card_rootSet_eq_natDegree (K := GalE Fq F n) (frobPoly_separable Fq n (GalE0 Fq F))
      (SplittingField.splits _)
    rw [natDegree_map, FiniteField.X_pow_card_sub_X_natDegree_eq (K' := RatFunc Fq) (one_lt_card_pow Fq n)]
      at hc
    rw [hN, ← hc, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun r => ⟨(r : GalE Fq F n), ?_⟩) fun a b h => ?_
    · have h2 := ((mem_rootSet'.mp r.2).2)
      rw [aeval_map_algebraMap] at h2
      simp only [frobPoly, map_sub, map_pow, aeval_X] at h2
      exact (mem_algebraicClosure_iff' (F := Fq)).mpr (hint _ (sub_eq_zero.mp h2))
    · have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  have hle : n + 1 ≤ ellF Fq (GalE Fq F n) 0 := by
    by_contra h
    rw [not_le] at h
    exact absurd hNle (not_le.mpr (Nat.pow_lt_pow_right Fintype.one_lt_card h))
  refine ⟨Sum.inl Qh, ?_⟩
  have hdvd := Places.finrank_constField_dvd Fq (GalE Fq F n) (Sum.inl Qh)
  rw [Places.Place.deg_inl] at hdvd ⊢
  rw [← ellF_zero] at hdvd
  have h1 := Nat.le_of_dvd (Places.deg_pos Fq Qh) hdvd
  have h2 := Nat.le_of_dvd (Nat.succ_pos n) hdeg
  omega

end ClosB

end RamanujanPetersson.ZetaSB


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

/-- **The base map** `ι_s : k[X] → κ(η_A)` of the chart at `s` (`Φ(k[X]) ⊆ κ(η)`). -/
def iotaP1 : Polynomial k →+* GenBr.genField A :=
  (IntermediateField.botEquiv (GenBr.genField A) (SeparableClosure (GenBr.genField A))).toAlgHom.toRingHom.comp
    ((iotaF j s).codRestrict _ (phiP1_mem_bot j s))

theorem iotaP1_spec (a : Polynomial k) :
    algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A)) (iotaP1 j s a) =
      phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) := by
  have h := congrArg Subtype.val ((IntermediateField.botEquiv (GenBr.genField A)
    (SeparableClosure (GenBr.genField A))).symm_apply_apply ((iotaF j s).codRestrict _ (phiP1_mem_bot j s) a))
  rw [IntermediateField.botEquiv_symm] at h
  exact h

end P1

end RamanujanPetersson.EtCompact.GenFld

end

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

/-- `#Hom_{𝔽_q}(Rfin, L)` depends only on `[L : 𝔽_q]`. -/
theorem card_algHom_Rfin_congr (L L' : Type) [Field L] [Algebra Fq L] [Finite L] [Field L'] [Algebra Fq L']
    [Finite L'] (h : Module.finrank Fq L = Module.finrank Fq L') :
    Nat.card (Rfin Fq F →ₐ[Fq] L) = Nat.card (Rfin Fq F →ₐ[Fq] L') := by
  have key : ∀ (n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0), n = n' →
      ∑ P ∈ (finite_deg_dvd_of Fq (fun N hN => X_pow_ne_self Fq F hN) hn).toFinset, deg Fq P =
        ∑ P ∈ (finite_deg_dvd_of Fq (fun N hN => X_pow_ne_self Fq F hN) hn').toFinset, deg Fq P := by
    rintro n _ hn hn' rfl
    rfl
  have : Module.Finite Fq L := Module.Finite.of_finite
  have : Module.Finite Fq L' := Module.Finite.of_finite
  rw [card_algHom_Rfin Fq F L, card_algHom_Rfin Fq F L']
  exact key _ _ (Module.finrank_pos (R := Fq) (M := L)).ne' (Module.finrank_pos (R := Fq) (M := L')).ne' h

end BdryInf

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacRRFam_H =====
section

/-!
# Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (no finiteness, no perfectness),
`ffDataK K F` satisfies all axioms `AxiomsK` (`ffDataK_axioms`): the Riemann input uses the pole
divisor `B` of `x` and the pole divisor `C` of an integral basis (Fintype-free port of S3 `RR_C`).
Consequences: Riemann-Roch `riemannRochFK`, and for `constField K F = ⊥` (e.g. a geometrically
integral curve) `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` (`ellFK_eq_of_deg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section RiemannInputK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem Phi_injectiveK (m : ℕ) : Function.Injective (Phi K F m) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hker : LinearMap.ker (IsScalarTower.toAlgHom K[X] (Places.Rfin K F) F).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext h
  have hli := Fintype.linearIndependent_iff.1 ((bas K F).linearIndependent.map' _ hker)
    (fun k => (p k : K[X])) (by
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
        Algebra.smul_def, ← aeval_xFK]
      exact hp)
  funext k
  exact Subtype.ext (hli k)

end RiemannInputK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacFrob_Setup =====
section

/-!
# S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`

`kbar = algebraicClosure Fq Ω` (an algebraic closure of `Fq`), `Fbar = F(kbar)` inside `Ω`, with the algebra
structures over `kbar`, `kbar[X]` and `RatFunc kbar` (`X ↦ x`) needed by `JacComplete.Jac kbar Fbar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent

section Setup

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

section FF

variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem transcendental_xbar : Transcendental (kbar Fq Ω) (xbar Fq F Ω) := by
  have h1 : Transcendental Fq (xbar Fq F Ω) := by
    rw [xbar, transcendental_algebraMap_iff (algebraMap F (Fbar Fq F Ω)).injective]
    exact transcendental_xF Fq F
  exact h1.extendScalars (kbar Fq Ω)

theorem aeval_xbar_injective : Function.Injective (aeval (R := kbar Fq Ω) (xbar Fq F Ω)) :=
  transcendental_iff_injective.1 (transcendental_xbar Fq F Ω)

noncomputable instance algebra_ratK : Algebra (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω) :=
  (RatFunc.liftAlgHom (aeval (xbar Fq F Ω))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (aeval_xbar_injective Fq F Ω))).toRingHom.toAlgebra

theorem algebraMap_ratK (g : RatFunc (kbar Fq Ω)) :
    algebraMap (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω) g = RatFunc.liftAlgHom (aeval (xbar Fq F Ω))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_xbar_injective Fq F Ω)) g :=
  rfl

instance isScalarTower_ratK :
    IsScalarTower (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω) :=
  IsScalarTower.of_algebraMap_eq fun p => by
    rw [algebraMap_ratK, ← div_one (algebraMap (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) p),
      ← map_one (algebraMap (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω))), RatFunc.liftAlgHom_apply_div,
      map_one, div_one, algebraMap_polyK]

noncomputable instance decEq_ratK : DecidableEq (RatFunc (kbar Fq Ω)) := Classical.decEq _

theorem hx_Fbar : algebraMap F (Fbar Fq F Ω) (RR.xF Fq F) = RR.xF (kbar Fq Ω) (Fbar Fq F Ω) := by
  show xbar Fq F Ω = algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω) X
  rw [algebraMap_polyK, aeval_X]

end FF

end Setup

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_FF =====
section

/-!
# S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`

* `ratK : Fq(x) →+* kbar(x)` and `compatK`: the maps `Fq(x) → kbar(x) → F-bar` and `Fq(x) → F → F-bar` agree.
* `aeval_map_ratK`, `isIntegral_img`, `isSeparable_img`: images of elements of `F` are integral and separable
  over `kbar(x)`.
* `adjoin_bimg_eq_top`: the images of an `Fq(x)`-basis of `F` generate `F-bar` as a `kbar(x)`-algebra.
* instances `functionField_Fbar : FunctionField kbar Fbar` and `isSeparable_Fbar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem compatK_poly_hom :
    (algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω)).comp (mapRingHom (algebraMap Fq (kbar Fq Ω))) =
      (algebraMap F (Fbar Fq F Ω)).comp (algebraMap Fq[X] F) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · have e1 : algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω) (C (algebraMap Fq (kbar Fq Ω) a)) =
        algebraMap Fq (Fbar Fq F Ω) a := by
      rw [IsScalarTower.algebraMap_apply Fq (kbar Fq Ω) (Fbar Fq F Ω)]
      exact (IsScalarTower.algebraMap_apply (kbar Fq Ω) (kbar Fq Ω)[X] (Fbar Fq F Ω) _).symm
    have e2 : algebraMap Fq[X] F (C a) = algebraMap Fq F a :=
      (IsScalarTower.algebraMap_apply Fq Fq[X] F a).symm
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C]
    rw [e1, e2, ← IsScalarTower.algebraMap_apply Fq F (Fbar Fq F Ω)]
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X]
    exact (hx_Fbar Fq F Ω).symm

theorem compatK_hom :
    (algebraMap (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω)).comp (ratK Fq Ω) =
      (algebraMap F (Fbar Fq F Ω)).comp (algebraMap (RatFunc Fq) F) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors Fq[X]) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply]
  rw [ratK_algebraMap,
    ← IsScalarTower.algebraMap_apply (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω),
    ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) F]
  exact RingHom.congr_fun (compatK_poly_hom Fq F Ω) p

end FF

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_SigPl =====
section

/-!
# S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`

* `frK : k-bar ≃+* k-bar`, `c ↦ c ^ q`; `ratFr ρ` and `oinfMap ρ`: a ring endomorphism `ρ` of `K`
  acting coefficientwise on `K(x)` and on `O_∞(K)`;
* `sigRfin, sigRinf`: the arithmetic Frobenius `σ` preserves `Rfin` and `Rinf` (semilinearly);
* `sigPl : Place ≃ Place` with `ord_sigPl : (sigPl P).ord f = P.ord (σ⁻¹ f)` (so `sigPl = σ_*`);
* `sigD := Finsupp.domCongr sigPl` with `div_sig : div (σ f) = sigD (div f)` and `deg_sigD`;
* `sigPic : PicK ≃+ PicK` with `sigPic_mk`, `degPicK_sigPic`, `sigPic_mem_Pic0K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places RamanujanPetersson.JacComplete

section Generic

end Generic

section Frob

end Frob

section Transport

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F Ω}

theorem comp_rat_of (τ : Fbar Fq F Ω →+* Fbar Fq F Ω) (ρ : kbar Fq Ω →+* kbar Fq Ω)
    (hc : ∀ c, τ (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) = algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (ρ c))
    (hx : τ (xbar Fq F Ω) = xbar Fq F Ω) :
    (algebraMap (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω)).comp (ratFr ρ) =
      τ.comp (algebraMap (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω)) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (kbar Fq Ω)[X]) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply]
  rw [ratFr_algebraMap,
    ← IsScalarTower.algebraMap_apply (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω),
    ← IsScalarTower.algebraMap_apply (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω)]
  exact RingHom.congr_fun (comp_poly_of τ ρ hc hx) p

end Transport

section SigPl

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrR =====
section

/-!
# S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`

* generic: `ratHom ρ : K(x) →+* K'(x)`, `oinfHom ρ`, `gen_comp_poly/rat/oinf`, `gen_int_fin/inf`
  (a map of function fields compatible with `ρ` on constants and fixing `x` preserves integrality);
* `incL j : Lc (lev j) →+* k-bar`, `incF j : Fc (lev j) →+* F-bar`;
* `finR j : Rfin (Fc (lev j)) →+* Rfin (F-bar)`, `infR j` likewise (injective);
* **`exists_finR`, `exists_infR`**: every element of `Rfin (F-bar)` (`Rinf (F-bar)`) comes from a level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section Gen

end Gen

section Lev

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The finite ring of level `lev j` inside that of `F-bar`. -/
noncomputable def finR (j : ℕ) :
    Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) →+* Rfin (kbar Fq Ω) (Fbar Fq F Ω) :=
  (incF Fq F Ω j).restrict (FunctionField.ringOfIntegers (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)))
    (FunctionField.ringOfIntegers (kbar Fq Ω) (Fbar Fq F Ω))
    fun _ hz => gen_int_fin (incF Fq F Ω j) (incL Fq Ω j) (hc_lev Fq F Ω j) (hx_lev Fq F Ω j) hz

/-- The infinite ring of level `lev j` inside that of `F-bar`. -/
noncomputable def infR (j : ℕ) :
    Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) →+* Rinf (kbar Fq Ω) (Fbar Fq F Ω) :=
  (incF Fq F Ω j).restrict (integralClosure (Oinf (Lc Fq Ω (lev j))) (Fc Fq F Ω (lev j)))
    (integralClosure (Oinf (kbar Fq Ω)) (Fbar Fq F Ω))
    fun _ hz => gen_int_inf (incF Fq F Ω j) (incL Fq Ω j) (hc_lev Fq F Ω j) (hx_lev Fq F Ω j) hz

theorem coe_finR (j : ℕ) (y : Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    (finR Fq F Ω j y : Fbar Fq F Ω) = incF Fq F Ω j y := RingHom.coe_restrict_apply _ _ _ _ _

theorem finR_injective (j : ℕ) : Function.Injective (finR Fq F Ω j) := fun a b h =>
  Subtype.ext ((incF Fq F Ω j).injective (by rw [← coe_finR, ← coe_finR, h]))

/-- **Every finite regular function on `F-bar` comes from a level.** -/
theorem exists_finR (z : Rfin (kbar Fq Ω) (Fbar Fq F Ω)) :
    ∃ j, ∃ y : Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)), finR Fq F Ω j y = z := by
  obtain ⟨j0, hj0⟩ := exists_lev_of_mem_Fbar (z : Fbar Fq F Ω).2
  have hz : IsIntegral (kbar Fq Ω)[X] (z : Fbar Fq F Ω) := z.2
  obtain ⟨p, hpm, hpz⟩ := hz
  obtain ⟨j1, hj1⟩ := exists_coeff_mem (fun j => {r | r ∈ lifts (incL Fq Ω j)})
    (fun _ _ h => lifts_incL_mono Fq Ω h)
    (fun _ => show (0 : (kbar Fq Ω)[X]) ∈ lifts (incL Fq Ω _) from zero_mem _) (exists_lifts_incL Fq Ω) p
  set j := max j0 j1
  have hl : p ∈ lifts (mapRingHom (incL Fq Ω j)) := (lifts_iff_coeff_lifts p).mpr fun n =>
    (lifts_iff_set_range _).mp (lifts_incL_mono Fq Ω (le_max_right j0 j1) _ (hj1 n))
  obtain ⟨p', hp'map, -, hp'm⟩ := lifts_and_natDegree_eq_and_monic hl hpm
  let y0 : Fc Fq F Ω (lev j) := ⟨((z : Fbar Fq F Ω) : Ω), Fc_le (lev_dvd_lev (le_max_left j0 j1)) hj0⟩
  have hy0 : incF Fq F Ω j y0 = (z : Fbar Fq F Ω) := Subtype.ext rfl
  have key : incF Fq F Ω j (eval₂ (algebraMap _ (Fc Fq F Ω (lev j))) y0 p') = 0 := by
    rw [hom_eval₂, ← gen_comp_poly (incF Fq F Ω j) (incL Fq Ω j) (hc_lev Fq F Ω j) (hx_lev Fq F Ω j), hy0,
      ← eval₂_map, hp'map]
    exact hpz
  have h0 : eval₂ (algebraMap _ (Fc Fq F Ω (lev j))) y0 p' = 0 :=
    (incF Fq F Ω j).injective (key.trans (map_zero _).symm)
  exact ⟨j, ⟨y0, (show IsIntegral _ y0 from ⟨p', hp'm, h0⟩)⟩, Subtype.ext ((coe_finR Fq F Ω j _).trans hy0)⟩

end Lev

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

end Gen

section DegOne

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]

theorem finR_algebraMap_L (j : ℕ) (l : Lc Fq Ω (lev j)) (c : kbar Fq Ω) (hlc : (l : Ω) = (c : Ω)) :
    finR Fq F Ω j (algebraMap (Lc Fq Ω (lev j)) (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) l) =
      algebraMap (kbar Fq Ω) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) c := by
  apply Subtype.ext
  rw [coe_finR]
  apply Subtype.ext
  rw [coe_incF]
  exact hlc

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_Lefschetz_ConstExt =====
section

/-!
# S4-Lefschetz L4a: a function field over its full constant field

Let `E` be a function field over `𝔽_q` in the coordinates of S3-Places (`Algebra 𝔽_q[X] E`, `Algebra 𝔽_q(X) E`,
finite separable over `𝔽_q(X)`), but with an arbitrary constant field. Its full constant field
`k' = constField 𝔽_q E` is finite, `x = X_E` is transcendental over `k'`, and with `k'[X] → E`, `k'(X) → E` given by
`X ↦ X_E` the field `E` is a function field over `k'` (finite separable over `k'(X)`) whose full constant field is `k'`
itself (`constField_eq_bot`). So every covering curve of `U` satisfies the hypotheses of S4-CP4 over its own constant
field (`cp4_constExt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped nonZeroDivisors

namespace RamanujanPetersson
namespace Lefschetz

open Places CurveCoh GalCover CP4a

noncomputable section

section ConstExt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- The coordinate `x` of `E`. -/
def xE : E := algebraMap (RatFunc Fq) E RatFunc.X

theorem xE_eq : xE Fq E = algebraMap Fq[X] E X := by
  rw [xE, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_poly_eq_aeval (p : Fq[X]) : algebraMap Fq[X] E p = aeval (xE Fq E) p := by
  rw [xE_eq]
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Fq Fq[X] E) (X : Fq[X]) p
  rw [Polynomial.aeval_X_left_apply] at h
  exact h.symm

theorem xE_transcendental_Fq : Transcendental Fq (xE Fq E) := by
  rw [xE, transcendental_algebraMap_iff (algebraMap (RatFunc Fq) E).injective]
  exact RatFunc.transcendental_X

theorem xE_transcendental : Transcendental (Kc Fq E) (xE Fq E) :=
  (xE_transcendental_Fq Fq E).extendScalars (Kc Fq E)

theorem aeval_xE_injective : Function.Injective (aeval (R := Kc Fq E) (xE Fq E)) :=
  transcendental_iff_injective.mp (xE_transcendental Fq E)

theorem aeval_xE_nonZeroDivisors :
    (Kc Fq E)[X]⁰ ≤ E⁰.comap (aeval (R := Kc Fq E) (xE Fq E)) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_xE_injective Fq E)

/-- `k'[X] → E`, `X ↦ x`. -/
instance algPolyKc : Algebra (Kc Fq E)[X] E := (aeval (R := Kc Fq E) (xE Fq E)).toRingHom.toAlgebra

theorem algebraMap_polyKc (p : (Kc Fq E)[X]) : algebraMap (Kc Fq E)[X] E p = aeval (xE Fq E) p := rfl

instance isScalarTower_Kc_poly : IsScalarTower (Kc Fq E) (Kc Fq E)[X] E :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_polyKc, Polynomial.algebraMap_apply, aeval_C]
    rfl

/-- `k'(X) → E`, `X ↦ x`. -/
instance algRatKc : Algebra (RatFunc (Kc Fq E)) E :=
  (RatFunc.liftAlgHom (aeval (R := Kc Fq E) (xE Fq E)) (aeval_xE_nonZeroDivisors Fq E)).toRingHom.toAlgebra

theorem algebraMap_ratKc (f : RatFunc (Kc Fq E)) :
    algebraMap (RatFunc (Kc Fq E)) E f =
      RatFunc.liftAlgHom (aeval (R := Kc Fq E) (xE Fq E)) (aeval_xE_nonZeroDivisors Fq E) f := rfl

theorem liftAlgHom_algebraMap {K L : Type} [Field K] [Field L] [Algebra K L] (φ : K[X] →ₐ[K] L)
    (hφ : K[X]⁰ ≤ L⁰.comap φ) (p : K[X]) : RatFunc.liftAlgHom φ hφ (algebraMap K[X] (RatFunc K) p) = φ p := by
  have h := RatFunc.liftAlgHom_apply_div φ hφ p 1
  rwa [map_one, div_one, map_one, div_one] at h

instance isScalarTower_Kc_rat : IsScalarTower (Kc Fq E)[X] (RatFunc (Kc Fq E)) E :=
  IsScalarTower.of_algebraMap_eq fun p => by
    rw [algebraMap_ratKc, liftAlgHom_algebraMap, algebraMap_polyKc]

/-- `𝔽_q(X) → k'(X)` (coefficientwise). -/
def mapPoly : Fq[X] →+* (Kc Fq E)[X] := Polynomial.mapRingHom (algebraMap Fq (Kc Fq E))

theorem mapPoly_nonZeroDivisors : Fq[X]⁰ ≤ (Kc Fq E)[X]⁰.comap (mapPoly Fq E) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.map_injective _ (algebraMap Fq (Kc Fq E)).injective)

instance algRatRat : Algebra (RatFunc Fq) (RatFunc (Kc Fq E)) :=
  (RatFunc.mapRingHom (mapPoly Fq E) (mapPoly_nonZeroDivisors Fq E)).toAlgebra

theorem algebraMap_ratRat_poly (p : Fq[X]) :
    algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) (algebraMap Fq[X] (RatFunc Fq) p) =
      algebraMap (Kc Fq E)[X] (RatFunc (Kc Fq E)) (mapPoly Fq E p) := by
  show RatFunc.mapRingHom (mapPoly Fq E) (mapPoly_nonZeroDivisors Fq E) (algebraMap Fq[X] (RatFunc Fq) p) = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map, ← div_one (algebraMap Fq[X] (RatFunc Fq) p), ← map_one (algebraMap Fq[X] (RatFunc Fq)),
    RatFunc.map_apply_div, map_one, map_one, div_one]

instance isScalarTower_rat_rat : IsScalarTower (RatFunc Fq) (RatFunc (Kc Fq E)) E := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine IsLocalization.ringHom_ext (nonZeroDivisors Fq[X]) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply]
  rw [algebraMap_ratRat_poly, ← IsScalarTower.algebraMap_apply (Kc Fq E)[X] (RatFunc (Kc Fq E)) E,
    ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) E, algebraMap_polyKc, algebraMap_poly_eq_aeval, mapPoly,
    Polynomial.coe_mapRingHom, Polynomial.aeval_map_algebraMap]

instance functionField_Kc : FunctionField (Kc Fq E) E :=
  Module.Finite.of_restrictScalars_finite (RatFunc Fq) (RatFunc (Kc Fq E)) E

instance isSeparable_Kc : Algebra.IsSeparable (RatFunc (Kc Fq E)) E :=
  Algebra.isSeparable_tower_top_of_isSeparable (RatFunc Fq) (RatFunc (Kc Fq E)) E

/-- **`k'` is the full constant field of `E` over `k'`.** -/
theorem constField_eq_bot : constField (Kc Fq E) E = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : IsAlgebraic (Kc Fq E) x := mem_algebraicClosure_iff.mp hx
  have h2 : IsAlgebraic Fq x := (Algebra.IsAlgebraic.isAlgebraic_iff (R := Fq) (S := Kc Fq E)).2 h1
  exact IntermediateField.mem_bot.2 ⟨⟨x, mem_algebraicClosure_iff.2 h2⟩, rfl⟩

theorem charP_Kc (p : ℕ) [CharP E p] : CharP (Kc Fq E) p :=
  (algebraMap (Kc Fq E) E).charP (algebraMap (Kc Fq E) E).injective p

/-- `#k'` is a positive power of the characteristic. -/
theorem card_Kc (p : ℕ) [Fact p.Prime] [CharP E p] : ∃ e : ℕ, 0 < e ∧ Fintype.card (Kc Fq E) = p ^ e := by
  have := charP_Kc Fq E p
  obtain ⟨n, hp, hn⟩ := FiniteField.card (Kc Fq E) p
  exact ⟨n, n.pos, hn⟩

end ConstExt

end

end Lefschetz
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

variable [FiniteDimensional F M] [Algebra.IsSeparable F M]

variable [IsDedekindDomain (integralClosure (Places.Rfin Fq F) M)]
  [IsFractionRing (integralClosure (Places.Rfin Fq F) M) M]
  [IsDedekindDomain (integralClosure (Places.Rinf Fq F) M)]
  [IsFractionRing (integralClosure (Places.Rinf Fq F) M) M]

set_option maxHeartbeats 800000 in
/-- **Residue sum at a level**: `N ∣ Σ_w v_w(f)` over the boundary places of `M` when `N` divides `f`'s orders at all
finite places, every finite residue field has `(q^m)^k` elements and every boundary residue field `q^m`. -/
theorem dvd_sum_bdry {N m : ℕ} (hm : 0 < m) {f : M} (hf : f ≠ 0)
    (hfin : ∀ y : HeightOneSpectrum (integralClosure (Places.Rfin Fq F) M),
      (N : ℤ) ∣ WithZero.log (y.valuation M f))
    (hdf : ∀ y : HeightOneSpectrum (integralClosure (Places.Rfin Fq F) M),
      ∃ k : ℕ, Nat.card (integralClosure (Places.Rfin Fq F) M ⧸ y.asIdeal) = Fintype.card Fq ^ (m * k))
    (hdi : ∀ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) M),
      Nat.card (integralClosure (Places.Rinf Fq F) M ⧸ w.asIdeal) = Fintype.card Fq ^ m) :
    (N : ℤ) ∣ ∑ᶠ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) M),
      WithZero.log (w.valuation M f) := by
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hpf := Places.degS_fin_add_degS_inf Fq M hf
  have hv1 : ∀ P : HeightOneSpectrum (Places.Rfin Fq M),
      (HeightOneSpectrum.equivOfRingEquiv (finEquivM Fq M) P).valuation M f = P.valuation M f :=
    fun P => valuation_equiv' _ (fun _ => rfl) P f
  have hv2 : ∀ P : HeightOneSpectrum (Places.Rinf Fq M),
      (HeightOneSpectrum.equivOfRingEquiv (infEquivM Fq M) P).valuation M f = P.valuation M f :=
    fun P => valuation_equiv' _ (fun _ => rfl) P f
  have hd1 : ∀ P : HeightOneSpectrum (Places.Rfin Fq M), ∃ k : ℕ, Places.deg Fq P = m * k := fun P => by
    obtain ⟨k, hk⟩ := hdf (HeightOneSpectrum.equivOfRingEquiv (finEquivM Fq M) P)
    refine ⟨k, Nat.pow_right_injective hq ?_⟩
    show Fintype.card Fq ^ Places.deg Fq P = Fintype.card Fq ^ (m * k)
    rw [← Places.card_residue_eq Fq P,
      ← card_equiv' (S' := integralClosure (Places.Rfin Fq F) M) (finEquivM Fq M) P]
    exact hk
  have hd2 : ∀ P : HeightOneSpectrum (Places.Rinf Fq M), Places.deg Fq P = m := fun P => by
    refine Nat.pow_right_injective hq ?_
    show Fintype.card Fq ^ Places.deg Fq P = Fintype.card Fq ^ m
    rw [← Places.card_residue_eq Fq P,
      ← card_equiv' (S' := integralClosure (Places.Rinf Fq F) M) (infEquivM Fq M) P]
    exact hdi _
  -- the finite part is divisible by `N * m`
  have h1 : ((N : ℤ) * m) ∣ Places.degS Fq (Places.divS (Places.Rfin Fq M) f) := by
    rw [Places.degS, Finsupp.sum]
    refine Finset.dvd_sum fun P _ => ?_
    obtain ⟨k, hk⟩ := hd1 P
    rw [Places.divS_apply, hk, Places.ord, ← hv1 P, Nat.cast_mul]
    exact mul_dvd_mul (dvd_neg.2 (hfin _)) (dvd_mul_right _ _)
  -- the boundary part is `m * (-Σ_w v_w(f))`
  have hs : (∑ᶠ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) M),
      WithZero.log (w.valuation M f)) =
      ∑ᶠ P : HeightOneSpectrum (Places.Rinf Fq M), WithZero.log (P.valuation M f) := by
    rw [← finsum_comp_equiv (HeightOneSpectrum.equivOfRingEquiv (infEquivM Fq M))]
    exact finsum_congr fun P => by rw [hv2 P]
  have hsub : Function.support (fun P : HeightOneSpectrum (Places.Rinf Fq M) => WithZero.log (P.valuation M f)) ⊆
      ↑(Places.divS (Places.Rinf Fq M) f).support := fun P hP => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Places.divS_apply, Places.ord]
    exact neg_ne_zero.2 hP
  have h2 : Places.degS Fq (Places.divS (Places.Rinf Fq M) f) =
      (m : ℤ) * -∑ᶠ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) M),
        WithZero.log (w.valuation M f) := by
    rw [hs, finsum_eq_sum_of_support_subset _ hsub, Places.degS, Finsupp.sum, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Places.divS_apply, hd2 P, Places.ord]
    ring
  rw [h2] at hpf
  have h3 : ((m : ℤ) * N) ∣ (m : ℤ) * ∑ᶠ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) M),
      WithZero.log (w.valuation M f) := by
    have he : (m : ℤ) * ∑ᶠ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) M),
        WithZero.log (w.valuation M f) = Places.degS Fq (Places.divS (Places.Rfin Fq M) f) := by
      linear_combination -hpf
    rw [he, mul_comm]
    exact h1
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hm.ne')).1 h3

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_FF =====
section

/-!
# S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`

For function fields `K → L` over `Fq` (both with the `Fq[X] ⊆ RatFunc Fq` package, compatible towers):
the chart instances (`Rfin`, `Rinf`), the cotrace `ffCotrace`, the different divisor `diffDiv` and
**`riemannHurwitz`**: `2 g_L - 2 ℓ_L(0) = [L:K] (2 g_K - 2 ℓ_K(0)) + deg Diff(L/K)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.RR
open RamanujanPetersson.CupDuality

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]

/-- The cotrace data of `L / K` on the two charts `Rfin`, `Rinf`. -/
def ffCotrace : Cotrace (ffData Fq K) (ffData Fq L) :=
  haveI := finiteDimensional_ff Fq K L
  haveI := isSeparable_ff Fq K L
  Cotrace.ofCharts (A1 := Rfin Fq K) (B1 := Rfin Fq L) (A2 := Rinf Fq K) (B2 := Rinf Fq L)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem ffCotrace_pr_inl (Q : HeightOneSpectrum (Rfin Fq L)) :
    (ffCotrace Fq K L).pr (Sum.inl Q) = Sum.inl (Q.under (Rfin Fq K)) := rfl

theorem ffCotrace_pr_inr (Q : HeightOneSpectrum (Rinf Fq L)) :
    (ffCotrace Fq K L).pr (Sum.inr Q) = Sum.inr (Q.under (Rinf Fq K)) := rfl

theorem ffCotrace_e_inl (Q : HeightOneSpectrum (Rfin Fq L)) :
    (ffCotrace Fq K L).e (Sum.inl Q) = (Q.under (Rfin Fq K)).asIdeal.ramificationIdx' Q.asIdeal := rfl

theorem ffCotrace_e_inr (Q : HeightOneSpectrum (Rinf Fq L)) :
    (ffCotrace Fq K L).e (Sum.inr Q) = (Q.under (Rinf Fq K)).asIdeal.ramificationIdx' Q.asIdeal := rfl

end FF

end RamanujanPetersson.GOS

end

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

end Trace

section TotH2

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (H : ResHyp Λ π Γ I)

variable (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (c : Λ)
  (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
  (ht : Function.Bijective t)
  (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
    (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (H.sg s)) =
      c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (H.sg (t s)))

include hD ht hTW in
/-- **`H²` block trace, total cone**: `Tr(h2PB [a] ∘ h2Op γ ψ^m | H²K) = c^m` when `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`. -/
theorem trace_h2_tot_blk (a : Gf) (m : ℕ) (hfix : π (ψ ^ m) * a * γ * a⁻¹ ∈ Γ.map π) :
    LinearMap.trace Λ _
        (h2PB Λ π Γ I hπ (blk (Γ.map π) a) *
          h2Op Λ π Γ I hπ γ (ψ ^ m) t^[m] (hpow Γ ψ t h m) (bdryCompat_pow Γ I hI m)) = c ^ m :=
  (trace_h2_tot hπ H γ ψ t h hI c hD ht hTW (blk (Γ.map π) a) m).trans (trace_aΓ_blk π Γ ψ γ a c m hfix)

end TotH2

section KN

end KN

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockLef =====
section

/-!
# S4-Lefschetz, L3f1: the Euler characteristic of one fixed block

For a block `ω = [a]` of `Gf` fixed by `π(ψ^m) · γ` with `ψ^m = c0 g` (`c0 ∈ Γ`, `g ∈ H`, `π g = a γ⁻¹ a⁻¹`):
the alternating trace of `P_ω ∘ ρPC γ⁻¹ ∘ frobPC^m` on the total perfect complex equals `c^m - Tr(F | H¹_c)` of the
`G'`-cone with coefficients `coind_{H ∩ G'}^{G'} σH` (`block_euler`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section BlockEuler

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  (I : S → Subgroup G) [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  {H G' : Subgroup G} (σH : Representation Λ (H.subgroupOf G') Λ) (hπ : IsOpen (π.ker : Set G))
  (hσB : IsOpen ((σB σH).ker : Set G'))
  (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

include hπ hσB hHΓ hcov hσ in
/-- **Euler characteristic of a fixed block**: `Σ_i (-1)^i Tr(P_ω ρPC γ⁻¹ frobPC^m | PC^i) = c^m - Tr(F | H¹_c(G'))`. -/
theorem block_euler [IsLocalRing Λ] [Nonempty S] [∀ i, Module.Free Λ (PC Λ π Γ I i)]
    [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    [Module.Free Λ (H1c (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G'))]
    [Module.Finite Λ (H1c (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G'))]
    (Hr : ResHyp Λ π Γ I) (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (c : Λ)
    (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
    (ht : Function.Bijective t)
    (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
      (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (Hr.sg s)) =
        c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (Hr.sg (t s)))
    (m : ℕ) (hmem : ψ ^ m ∈ G')
    (hI' : BdryCompat (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') (⟨ψ ^ m, hmem⟩ : G') t^[m]
      (fun s => liftΓh hΓ (hpow Γ ψ t h m s)))
    {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H) (hψ : ψ ^ m = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹) :
    ∑ i ∈ Finset.range (2 + 1), (-1 : Λ) ^ i *
        LinearMap.trace Λ _ (PB Λ π Γ I (blk (Γ.map π) a) i *
          (ρPC Λ π Γ I i γ⁻¹ ∘ₗ frobPC Λ π Γ I ψ t h hI i ^ m)) =
      c ^ m - LinearMap.trace Λ _ (frobH1c (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G')
        (⟨ψ ^ m, hmem⟩ : G') t^[m] (fun s => liftΓh hΓ (hpow Γ ψ t h m s)) hI') := by
  have : Module.Free Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) := h2K_free hπ Hr
  have : Module.Finite Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) := h2K_finite hπ Hr
  have := h2KN_free π Γ I σH hπ hσB hΓ hHΓ hcov hσ a
  have := h2KN_finite π Γ I σH hπ hσB hΓ hHΓ hcov hσ a
  have : Module.Free Λ (NB σH) := KN_free π Γ I σH hΓ hHΓ hcov hσ a 0
  have : Module.Finite Λ (NB σH) := KN_finite π Γ I σH hΓ hHΓ hcov hσ a 0
  have : Module.Free Λ (Z1 (σB σH) (Γ.subgroupOf G') × (S → NB σH)) := KN_free π Γ I σH hΓ hHΓ hcov hσ a 1
  have : Module.Finite Λ (Z1 (σB σH) (Γ.subgroupOf G') × (S → NB σH)) :=
    KN_finite π Γ I σH hΓ hHΓ hcov hσ a 1
  have : Module.Free Λ ((s : S) → Z1 (σB σH) (Γ.subgroupOf G' ⊓ (I s).subgroupOf G')) :=
    KN_free π Γ I σH hΓ hHΓ hcov hσ a 2
  have : Module.Finite Λ ((s : S) → Z1 (σB σH) (Γ.subgroupOf G' ⊓ (I s).subgroupOf G')) :=
    KN_finite π Γ I σH hΓ hHΓ hcov hσ a 2
  have e2 : ∑ i ∈ Finset.range (2 + 1), (-1 : Λ) ^ i *
        LinearMap.trace Λ _ (PB Λ π Γ I (blk (Γ.map π) a) i *
          (ρPC Λ π Γ I i γ⁻¹ ∘ₗ frobPC Λ π Γ I ψ t h hI i ^ m)) =
      ∑ i ∈ Finset.range (2 + 1), (-1 : Λ) ^ i *
        LinearMap.trace Λ _ (frobKN Γ I σH (⟨ψ ^ m, hmem⟩ : G') t^[m]
          (fun s => liftΓh hΓ (hpow Γ ψ t h m s)) hI' i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [trace_block_pow π Γ I σH hΓ hHΓ hcov hσ a γ ψ t h hI m hmem hI' hc0 hg hψ hπg i]
  have e3 := cone_euler_tri (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB
    (⟨ψ ^ m, hmem⟩ : G') t^[m] (fun s => liftΓh hΓ (hpow Γ ψ t h m s)) hI'
  have e4 := trace_h2_block π Γ I σH hπ hσB hΓ hHΓ hcov hσ a (⟨ψ ^ m, hmem⟩ : G') t^[m] (hpow Γ ψ t h m)
    (bdryCompat_pow Γ I hI m) hI' hc0 hg hψ hπg
  have e5 := trace_h2_tot_blk hπ Hr γ ψ t h hI c hD ht hTW a m (hfix_of_block π Γ a hc0 hψ hπg)
  rw [e2]
  exact e3.trans (congrArg (fun x => x - LinearMap.trace Λ _ (frobH1c (σB σH) (Γ.subgroupOf G')
    (fun s => (I s).subgroupOf G') (⟨ψ ^ m, hmem⟩ : G') t^[m] (fun s => liftΓh hΓ (hpow Γ ψ t h m s)) hI'))
    (e4.symm.trans e5))

end BlockEuler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr2 =====
section

/-!
# S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`

* `trace_cover_eq`: `Tr(F^m | H¹_c(E))` (true Frobenius data of `E`) equals the trace on `H¹_c(Γ ∩ H; Λ)`
  (`H = range thetaE`) with the Frobenius data `rangeElt`/`geoLift` of the Shapiro setting;
* **`trace_cover_sub`**: inside any ambient `G' = H·Γ`, `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` with the true
  Frobenius data of `U` at `thetaE ψ` equals `Tr(F^m | H¹_c(E))` with the true data of `E` at `ψ`
  (stated with the trace definitions `trH1Sub` / `trH1E`).

Big intermediate statements are `private` and the headline is stated through `def`s: the olean export step
(`LibrarySuggestions` symbol frequencies) folds over the type of every public theorem, and on the unwrapped
statements of this file it ran for hours (session 16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section BdryTr

end BdryTr

section CurveTr2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]

set_option synthInstance.maxHeartbeats 400000 in
/-- `Tr(F^m | H¹_c(E))` with the true Frobenius data of `E` at `ψ` (`E` over its full constant field). -/
def trH1E (N : ℕ) (ψ : Pi1 (Rfin (Kc Fq E) E) E) (m : ℕ) : ZMod N :=
  LinearMap.trace (ZMod N) _ (frobH1c (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N))
      (pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) (bdryInf (Kc Fq E) E).inertia ψ
      (trueTau (bdryInf (Kc Fq E) E) ψ) (trueH (bdryInf (Kc Fq E) E) ψ)
      (trueCompat (bdryInf (Kc Fq E) E) ψ) ^ m)

end CurveTr2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Tow =====
section

/-!
# S4-GOS-B, part Tow: the global character `Φ` and the tower identity

For `IsGaloisGroup G K L` (function fields over `Fq`, all finite places of `L` unramified over `K`):
`χ_c(F) = 2 ℓ_F(0) - 2 g_F - Σ_{R | ∞} deg R` (`chiC`), the global character
`Φ(1) = χ_c(L)`, `Φ(σ) = Σ_{Q | ∞, σ ∈ I_Q} deg Q (i_Q(σ) - 1)` (`Phi`), and the identity
**`Σ_{σ ∈ G} Φ(σ) = |G| χ_c(K)`** (`sum_Phi_eq`), from Riemann-Hurwitz and Hilbert's different formula.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.RR

section Chi

end Chi

section Tow

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

/-- The global character: `Φ(1) = χ_c(L)`, `Φ(σ) = Σ_{Q | ∞, σ ∈ I_Q} deg Q (i_Q(σ) - 1)` for `σ ≠ 1`. -/
def Phi (σ : G) : ℤ :=
  letI := actRinf Fq K L G
  if σ = 1 then chiC Fq L else
    ∑ Q : HeightOneSpectrum (Rinf Fq L),
      if σ ∈ Q.asIdeal.inertia G then (Places.deg Fq Q : ℤ) * ((iQ L σ Q : ℤ) - 1) else 0

theorem Phi_one : Phi Fq K L G 1 = chiC Fq L := if_pos rfl

theorem Phi_of_ne_one {σ : G} (hσ : σ ≠ 1) :
    letI := actRinf Fq K L G
    Phi Fq K L G σ = ∑ Q : HeightOneSpectrum (Rinf Fq L),
      if σ ∈ Q.asIdeal.inertia G then (Places.deg Fq Q : ℤ) * ((iQ L σ Q : ℤ) - 1) else 0 :=
  if_neg hσ

end Tow

end RamanujanPetersson.GOS

end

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

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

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

/-- **`Φ(σ) = Σ_Q Σ_{j < J} [σ ∈ W_Q(j)] deg Q`** for `σ ≠ 1`. -/
theorem Phi_eq_sum_WQ {σ : G} (hσ : σ ≠ 1) :
    Phi Fq K L G σ = ∑ Q : HeightOneSpectrum (Rinf Fq L), ∑ j ∈ Finset.range (Jbd Fq L G),
      if σ ∈ WQ Fq K L G Q j then (Places.deg Fq Q : ℤ) else 0 := by
  letI := actRinf Fq K L G
  rw [Phi_of_ne_one Fq K L G hσ]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hJ := iQ_le_Jbd Fq L G σ Q
  by_cases hI : σ ∈ Q.asIdeal.inertia G
  · rw [if_pos hI]
    have h1 := one_le_iQ Fq K L G Q hσ hI
    have hf : (Finset.range (Jbd Fq L G)).filter (fun j => σ ∈ WQ Fq K L G Q j) =
        Finset.range (iQ L σ Q - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, WQ, Finset.mem_univ, true_and,
        mem_lowerQ_iff Fq K L G Q hσ]
      constructor
      · rintro ⟨-, -, h⟩; omega
      · intro h; exact ⟨by omega, hI, by omega⟩
    rw [hf, Finset.card_range, Nat.cast_sub h1, Nat.cast_one, mul_comm]
  · rw [if_neg hI]
    have hf : (Finset.range (Jbd Fq L G)).filter (fun j => σ ∈ WQ Fq K L G Q j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, WQ, Finset.mem_univ, true_and,
        mem_lowerQ_iff Fq K L G Q hσ, Finset.notMem_empty, iff_false, not_and]
      exact fun _ h => absurd h hI
    rw [hf, Finset.card_empty, Nat.cast_zero, zero_mul]

end PhiW

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_TowH =====
section

/-!
# S4-GOS-B, part TowH: the tower identity for a subgroup

For `IsGaloisGroup G Fq(X) L` and `H ≤ G`, with `L^H = fixF Fq L G H`:
**`Σ_{h ∈ H} Φ(h) = |H| χ_c(L^H)`** (`sum_Phi_subgroup`), where `Φ = Phi Fq (RatFunc Fq) L G` is the global
character of `G` (`Phi_subgroup`: the character of `H` on `L / L^H` is its restriction).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section TowH

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]

variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G (RatFunc Fq) L]
variable (H : Subgroup G)

/-- The global character of `H` on `L / L^H` is the restriction of that of `G`. -/
theorem Phi_subgroup (h : H) : Phi Fq (fixF Fq L G H) L H h = Phi Fq (RatFunc Fq) L G h := by
  unfold Phi
  by_cases h1 : h = 1
  · rw [if_pos h1, if_pos (by rw [h1]; rfl)]
  · have h1' : (h : G) ≠ 1 := fun e => h1 (Subtype.ext e)
    rw [if_neg h1, if_neg h1']
    exact Finset.sum_congr rfl fun Q _ => if_congr (inertia_subgroup_iff Fq L G H h Q) rfl rfl

end TowH

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_GOSF2 =====
section

/-!
# S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`

`K = 𝔽_q(x)`, `M_f/K` the trivialising cover with group `G ≅ Gf`, `τ` a representation of `Gf` on a finite
`ℤ/l`-module `M` (`l ∤ q`). From `gos_int`, `χ = h²_c - h¹_c` (`chi_eq_h2c_sub_h1c`), `|I_Q| Sw_Q = Σ_j ...`
(`card_mul_swanQ`), the places over `∞` being conjugate (one place of `K` over `∞`) and
`Σ_Q deg Q |I_Q| = |G|` (`χ_c(𝔸¹) = 1`, `chiC_rat`):
**`gos_A1`**: `h²_c(M) - h¹_c(M) = dim M - Sw_{Q₀}(M)` for any place `Q₀ | ∞` of `M_f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section GOSF2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]
variable [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))] [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))] {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf] [IsGalois (RatFunc Fq) Mf] {Gf : Type} [Group Gf] [Fintype Gf]

/-- All places of `M_f` over `∞` are conjugate. -/
theorem conj_rat (Q0 Q : HeightOneSpectrum (Rinf Fq Mf)) :
    letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
    ∃ σ : Mf ≃ₐ[RatFunc Fq] Mf, σ • Q0.asIdeal = Q.asIdeal := by
  letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
  haveI := isGaloisGroup_rinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
  have : Algebra.IsInvariant (Rinf Fq (RatFunc Fq)) (Rinf Fq Mf) (Mf ≃ₐ[RatFunc Fq] Mf) :=
    IsGaloisGroup.isInvariant
  have : Algebra.IsIntegral (Rinf Fq (RatFunc Fq)) (Rinf Fq Mf) :=
    Algebra.IsInvariant.isIntegral (Rinf Fq (RatFunc Fq)) (Rinf Fq Mf) (Mf ≃ₐ[RatFunc Fq] Mf)
  exact exists_smul_eq_rinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf) Q0 Q
    (congrArg HeightOneSpectrum.asIdeal
      (Subsingleton.elim (Q0.under (Rinf Fq (RatFunc Fq))) (Q.under (Rinf Fq (RatFunc Fq)))))

end GOSF2

end

end RamanujanPetersson.GOS


end


