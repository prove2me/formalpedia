-- Prove2me | Definitions.hex_3c.hex_65.Def_RPLib_FX_Lisse2D_076
-- name    : RPLib_FX_Lisse2D_076
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:40:51.534878+00:00
-- url     : https://prove2.me/theorems/3c65b52f-701f-550e-be7e-39ea4cef106e
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 076
-- statement:
--   File 076 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_Phi`: S4-JacFrob, part Phi: the relative (`k-bar`-linear) Frobenius `Φ = σ⁻¹ ∘ (·)^q` of `F-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_Lefschetz_ConstExt`: S4-Lefschetz L4a: a function field over its full constant field
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_BlockE2`: S4-Lefschetz, L3d3b part 2: the constant field and the Frobenius of the block cover `E`
--   * `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--   * `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_7f.hex_0f.Def_RPLib_FX_Lisse2D_071
import Definitions.hex_3c.hex_cb.Def_RPLib_FX_Lisse2D_072
import Definitions.hex_b4.hex_88.Def_RPLib_FX_Lisse2D_073
import Definitions.hex_8e.hex_63.Def_RPLib_FX_Lisse2D_074

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 076

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_Phi`: S4-JacFrob, part Phi: the relative (`k-bar`-linear) Frobenius `Φ = σ⁻¹ ∘ (·)^q` of `F-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_Lefschetz_ConstExt`: S4-Lefschetz L4a: a function field over its full constant field
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_BlockE2`: S4-Lefschetz, L3d3b part 2: the constant field and the Frobenius of the block cover `E`
* `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
* `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
-/

set_option autoImplicit false

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Nonzero constants have neither zeros nor poles. -/
theorem ord_eq_zero_of_mem_constField {f : F} (hf : f ∈ constField Fq F) (hf0 : f ≠ 0)
    (P : Place Fq F) : P.ord f = 0 := by
  have h1 := ord_nonneg_of_mem_constField Fq F hf P
  have h2 := ord_nonneg_of_mem_constField Fq F (inv_mem hf) P
  have h3 : P.ord (f * f⁻¹) = P.ord f + P.ord f⁻¹ := P.ord_mul hf0 (inv_ne_zero hf0)
  rw [mul_inv_cancel₀ hf0, Place.ord_one] at h3
  omega

/-- `div f = 0` exactly for the nonzero constants. -/
theorem div_eq_zero_iff {f : F} (hf : f ≠ 0) :
    (div f : Divisor Fq F) = 0 ↔ f ∈ constField Fq F := by
  constructor
  · intro h
    apply mem_constField_of_ord_nonneg
    intro P
    have h' := congrArg (fun D : Divisor Fq F => D P) h
    simp only [div_apply, Finsupp.coe_zero, Pi.zero_apply] at h'
    omega
  · intro h
    ext P
    rw [div_apply, Finsupp.coe_zero, Pi.zero_apply, ord_eq_zero_of_mem_constField Fq F h hf P]

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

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

/-- The abstract Riemann-Roch data of a function field. -/
noncomputable def ffData : Data Fq F (Places.Place Fq F) where
  v := ffv Fq F
  deg := Places.Place.deg
  v_algebraMap P c hc := by
    have h0 : algebraMap Fq F c ≠ 0 := (_root_.map_ne_zero _).2 hc
    exact ffv_eq_one h0 (Places.ord_eq_zero_of_mem_constField Fq F
      (IntermediateField.algebraMap_mem _ c) h0 P)
  finite_ne_one f hf := by
    refine (Places.div f : Places.Divisor Fq F).support.finite_toSet.subset fun P hP => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Places.div_apply]
    exact fun h => hP (ffv_eq_one hf h)

variable {Fq F}

@[simp] theorem ffData_v (P : Places.Place Fq F) : (ffData Fq F).v P = ffv Fq F P := rfl

theorem ffData_div (f : F) : (ffData Fq F).div f = Places.div f := by
  ext P
  rw [Data.div_apply, Places.div_apply, ord_eq_neg_log]; rfl

theorem ffData_finite_L0 : Finite ((ffData Fq F).LD 0) := by
  have hmem : ∀ f : (ffData Fq F).LD 0, (f : F) ∈ Places.constField Fq F := fun f =>
    Places.mem_constField_of_ord_nonneg Fq F fun P => by
      have h := (ffData Fq F).mem_LD.1 f.2 P
      rw [Finsupp.coe_zero, Pi.zero_apply, exp_zero] at h
      rcases P with P | P
      · exact Places.neg_log_nonneg_of_valuation_le_one P h
      · exact Places.neg_log_nonneg_of_valuation_le_one P h
  have : Finite (Places.constField Fq F) := Module.finite_of_finite Fq
  exact Finite.of_injective (fun f => (⟨f, hmem f⟩ : Places.constField Fq F))
    fun f g h => Subtype.ext (congrArg Subtype.val h :)

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The pole divisor of `x`. -/
noncomputable def poleB : Places.Divisor Fq F := (-(ffData Fq F).div (xF Fq F)) ⊔ 0

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (Fq F) in
/-- The Riemann-Roch space `L(D)` of a function field (over `Fq`). -/
noncomputable abbrev LF (D : Places.Divisor Fq F) : Submodule Fq F := (ffData Fq F).LD D

variable (Fq F) in
/-- `ℓ(D) = dim_Fq L(D)`. -/
noncomputable abbrev ellF (D : Places.Divisor Fq F) : ℕ := (ffData Fq F).ell D

variable (Fq F) in
/-- The genus of `F` (over `Fq`): `g = dim_Fq A / (A(0) + F)`. -/
noncomputable abbrev genusF : ℕ := (ffData Fq F).genus

variable (Fq F) in
/-- `W` is a canonical divisor of `F` (the divisor of a nonzero Weil differential). -/
abbrev IsCanonicalF (W : Places.Divisor Fq F) : Prop := (ffData Fq F).IsCanonical W

/-- `L(0)` is the full constant field. -/
theorem LF_zero_eq :
    LF Fq F 0 = Subalgebra.toSubmodule (Places.constField Fq F).toSubalgebra := by
  ext f
  rw [Data.mem_LD, Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra]
  constructor
  · intro h
    exact Places.mem_constField_of_ord_nonneg Fq F fun P => by
      have h1 := h P
      rw [Finsupp.coe_zero, Pi.zero_apply, exp_zero] at h1
      rcases P with P | P
      · exact Places.neg_log_nonneg_of_valuation_le_one P h1
      · exact Places.neg_log_nonneg_of_valuation_le_one P h1
  · intro hf P
    rw [Finsupp.coe_zero, Pi.zero_apply, exp_zero]
    rcases P with P | P
    · exact Places.valuation_le_one_of_neg_log_nonneg P
        (Places.ord_nonneg_of_mem_constField Fq F hf (Sum.inl P))
    · exact Places.valuation_le_one_of_neg_log_nonneg P
        (Places.ord_nonneg_of_mem_constField Fq F hf (Sum.inr P))

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_F =====
section

/-!
# Places over an arbitrary field, part F: divisors, the product formula, the constant field

Fintype-free copies of S3-Places for a function field `F / K(x)` over an arbitrary field `K`
(reusing the S3 definitions `Place`, `Divisor`, `Place.deg`, `Place.ord`, `Divisor.deg`, `constField`):
`div`, `deg_div` (product formula), `finrank_constField_dvd`, `finiteDimensional_constField`,
`mem_constField_of_ord_nonneg` (no poles ⇒ constant), `ord_eq_zero_of_mem_constField`, `div_eq_zero_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf Place Divisor constField valuation_le_one_of_neg_log_nonneg neg_log_nonneg_of_valuation_le_one neg_log_nonneg_algebraMap min_neg_log_le_neg_log_add)

section Divisors

end Divisors

section ConstantField

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- Constants are regular at the finite places. -/
def constToRfin : constField K F →ₐ[K] Rfin K F where
  toFun c := ⟨(c : F), (isIntegral_of_mem_constField K F c).tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Constants are regular at the infinite places. -/
def constToRinf : constField K F →ₐ[K] Rinf K F where
  toFun c := ⟨(c : F), (isIntegral_of_mem_constField K F c).tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem finrank_constField_dvd (P : Place K F) : finrank K (constField K F) ∣ P.deg := by
  rcases P with P | P
  · haveI := P.isMaximal
    haveI := moduleFinite_residue (K := K) P
    exact (moduleFinite_of_algHom K (constToRfin K F) P.asIdeal).2
  · haveI := P.isMaximal
    haveI := moduleFinite_residue (K := K) P
    exact (moduleFinite_of_algHom K (constToRinf K F) P.asIdeal).2

instance finiteDimensional_constField : FiniteDimensional K (constField K F) := by
  obtain ⟨P⟩ := nonempty_infPlace K F
  have := P.isMaximal
  have := moduleFinite_residue (K := K) P
  exact (moduleFinite_of_algHom K (constToRinf K F) P.asIdeal).1

/-- A place of degree one forces the full constant field to be `K`. -/
theorem constField_eq_bot_of_deg_one {P : Place K F} (h : P.deg = 1) : constField K F = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp (Nat.dvd_one.mp (h ▸ finrank_constField_dvd K F P))

end ConstantField

section NoPoles

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- Constants have no poles. -/
theorem ord_nonneg_of_mem_constField {f : F} (hf : f ∈ constField K F) (P : Place K F) :
    0 ≤ P.ord f := by
  rcases P with P | P
  · show 0 ≤ -WithZero.log (P.valuation F f)
    exact neg_log_nonneg_algebraMap (K := F) P (constToRfin K F ⟨f, hf⟩)
  · show 0 ≤ -WithZero.log (P.valuation F f)
    exact neg_log_nonneg_algebraMap (K := F) P (constToRinf K F ⟨f, hf⟩)

theorem Place.ord_one (P : Place K F) : P.ord (1 : F) = 0 := by
  have h := Place.ord_mul P (one_ne_zero (α := F)) (one_ne_zero (α := F))
  rw [mul_one] at h
  omega

theorem Place.ord_add (P : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (P.ord f) (P.ord g) ≤ P.ord (f + g) := by
  rcases P with P | P
  exacts [min_neg_log_le_neg_log_add P hf hg hfg, min_neg_log_le_neg_log_add P hf hg hfg]

end NoPoles

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

end RRk

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

variable [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem constField_eq_bot' : Places.constField K F = ⊥ := by
  obtain ⟨P⟩ := PlacesK.nonempty_infPlace K F
  exact PlacesK.constField_eq_bot_of_deg_one K F (P := Sum.inr P) (deg_eq_one P)

end AlgClosed

end RamanujanPetersson.JacLaw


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

noncomputable instance algebra_polyK : Algebra (kbar Fq Ω)[X] (Fbar Fq F Ω) :=
  (aeval (xbar Fq F Ω)).toRingHom.toAlgebra

theorem algebraMap_polyK (p : (kbar Fq Ω)[X]) :
    algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω) p = aeval (xbar Fq F Ω) p := rfl

instance isScalarTower_polyK : IsScalarTower (kbar Fq Ω) (kbar Fq Ω)[X] (Fbar Fq F Ω) :=
  IsScalarTower.of_algebraMap_eq fun a => (aeval_C (xbar Fq F Ω) a).symm

end FF

end Setup

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Phi =====
section

/-!
# S4-JacFrob, part Phi: the relative (`k-bar`-linear) Frobenius `Φ = σ⁻¹ ∘ (·)^q` of `F-bar`

* `Phi : F-bar →ₐ[k-bar] F-bar`, `Phi z = σ⁻¹ (z ^ q) = (σ⁻¹ z) ^ q`; `Phi a = a ^ q` on `F`; `Phi x = x ^ q`;
* `Phi_comp_poly`: on `k-bar[X]` it is `expand q`; hence `isIntegral_Phi` and
* `PhiR : Rfin →ₐ[k-bar] Rfin` (the Frobenius of the affine curve `X⁰ = Spec Rfin`) and
  `PhiS g := symMap PhiR` on `S_g = SymRing k-bar Rfin g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent Places RamanujanPetersson.JacSym

section Phi

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

theorem Phi_comp_poly :
    (Phi Fq F Ω hk : Fbar Fq F Ω →+* Fbar Fq F Ω).comp (algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω)) =
      (algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω)).comp
        (expand (kbar Fq Ω) (Fintype.card Fq) : (kbar Fq Ω)[X] →+* (kbar Fq Ω)[X]) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, algebraMap_polyK, expand_C, aeval_C,
      AlgHom.commutes]
  · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, algebraMap_polyK, expand_X, aeval_X,
      map_pow, Phi_xbar]

theorem isIntegral_Phi {z : Fbar Fq F Ω} (hz : IsIntegral (kbar Fq Ω)[X] z) :
    IsIntegral (kbar Fq Ω)[X] (Phi Fq F Ω hk z) :=
  IsIntegral.map_of_comp_eq
    (expand (kbar Fq Ω) (Fintype.card Fq) : (kbar Fq Ω)[X] →+* (kbar Fq Ω)[X])
    (Phi Fq F Ω hk : Fbar Fq F Ω →+* Fbar Fq F Ω) (Phi_comp_poly Fq F Ω hk).symm hz

/-- `Φ` on the finite coordinate ring `Rfin = k-bar[X]`-integral closure in `F-bar`. -/
noncomputable def PhiR : Rfin (kbar Fq Ω) (Fbar Fq F Ω) →ₐ[kbar Fq Ω] Rfin (kbar Fq Ω) (Fbar Fq F Ω) where
  toFun r := ⟨Phi Fq F Ω hk r, isIntegral_Phi Fq F Ω hk r.2⟩
  map_one' := Subtype.ext (map_one (Phi Fq F Ω hk))
  map_mul' a b := Subtype.ext (map_mul (Phi Fq F Ω hk) (a : Fbar Fq F Ω) b)
  map_zero' := Subtype.ext (map_zero (Phi Fq F Ω hk))
  map_add' a b := Subtype.ext (map_add (Phi Fq F Ω hk) (a : Fbar Fq F Ω) b)
  commutes' c := Subtype.ext ((Phi Fq F Ω hk).commutes c)

theorem coe_PhiR (r : Rfin (kbar Fq Ω) (Fbar Fq F Ω)) :
    ((PhiR Fq F Ω hk r : Rfin (kbar Fq Ω) (Fbar Fq F Ω)) : Fbar Fq F Ω) = Phi Fq F Ω hk r := rfl

theorem PhiR_injective : Function.Injective (PhiR Fq F Ω hk) := fun _ _ h =>
  Subtype.ext (Phi_injective Fq F Ω hk (congrArg Subtype.val h))

/-- `Φ` on `S_g = SymRing k-bar Rfin g` (coordinate ring of `Sym^g X⁰`). -/
noncomputable abbrev PhiS (g : ℕ) :
    SymRing (kbar Fq Ω) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) g →ₐ[kbar Fq Ω]
      SymRing (kbar Fq Ω) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) g :=
  symMap (PhiR Fq F Ω hk)

end Phi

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

theorem comp_poly_of (τ : Fbar Fq F Ω →+* Fbar Fq F Ω) (ρ : kbar Fq Ω →+* kbar Fq Ω)
    (hc : ∀ c, τ (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) = algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (ρ c))
    (hx : τ (xbar Fq F Ω) = xbar Fq F Ω) :
    (algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω)).comp (mapRingHom ρ) =
      τ.comp (algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω)) := by
  have e : ∀ c : kbar Fq Ω,
      algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω) (C c) = algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c :=
    fun c => (IsScalarTower.algebraMap_apply (kbar Fq Ω) (kbar Fq Ω)[X] (Fbar Fq F Ω) c).symm
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, e, hc]
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X]
    rw [algebraMap_polyK, aeval_X, hx]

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

theorem hx_lev (j : ℕ) :
    incF Fq F Ω j (algebraMap (Lc Fq Ω (lev j))[X] (Fc Fq F Ω (lev j)) X) =
      algebraMap (kbar Fq Ω)[X] (Fbar Fq F Ω) X := by
  rw [algebraMap_polyF, algebraMap_polyK, aeval_X, aeval_X]
  exact Subtype.ext rfl

end Lev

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

instance finite_Kc : Finite (Kc Fq E) := Module.finite_of_finite Fq

instance fintype_Kc : Fintype (Kc Fq E) := Fintype.ofFinite _

instance decEq_ratFunc_Kc : DecidableEq (RatFunc (Kc Fq E)) := Classical.decEq _

end ConstExt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResAsm =====
section

/-!
# S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), boundary primes `P s` (one per `π₁^geo`-orbit), a finite level
`M ≤ K_U` with `π : π₁ → Gf` (`Gf` finite, `ker π = Gal(K_U/M)`), and `N` prime to `p`.

* `conj_mem_inertia_smul`: `x I(Q) x⁻¹ ⊆ I(x • Q)`; `Inert Q := I(Q)`, `Jt π Q := I(Q) ∩ ker π`.
* `cosQA`, `cosB`, `cosQA_base`: the cover points `x_t • P (sh t)` and the base points (trivial cosets), with the
  cover / disjointness / inertia facts proved for a general chart `(A, K, R0)` (elaboration note: statements in the
  concrete S3 chart never mention `Ideal.inertia` or a generic `[MulAction]` term directly; they go through these
  chart-generic abbreviations, which instantiate cheaply).
* `exists_norm_tau_fin` (level data discharged) is in `Def_RP_Cone_ResAsmFin`.
* The assembly `exists_resDat` is in `Def_RP_Cone_ResAsm2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Conj

end Conj

section Gen

end Gen

section CosA

end CosA

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 400000 in
/-- **Disjointness** in the S3 chart. -/
theorem cosQA_disj_S3 {M : IntermediateField F (AlgebraicClosure F)} (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {S : Type} (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s))
    (hdis : ∀ s s', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), P s' = g • P s → s = s')
    (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s)) :
    ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hMU).fixingSubgroup →
        cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t' =
          g • cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t → t = t' :=
  cosQA_disj π _ I P hπM hdis fun s _ hu hus => (hI s).ge (stab_S3 hq he (hP s) hu hus)

end S3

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

/-- `π₁(E) → π₁(K)`, `σ ↦ jE σ jE⁻¹`. -/
def theta [FiniteDimensional K E] : Pi1 A E →* Pi1 A K :=
  (galExt hE).comp (jE A K E hE).autCongr.toMonoidHom

theorem theta_apply [FiniteDimensional K E] (σ : Pi1 A E) (x : maxUnram A K) :
    theta A K E hE σ x = (eExt hE).symm (jE A K E hE (σ ((jE A K E hE).symm (eExt hE x)))) := rfl

theorem theta_injective [FiniteDimensional K E] : Function.Injective (theta A K E hE) :=
  (galExt_injective hE).comp (jE A K E hE).autCongr.injective

theorem theta_fix [FiniteDimensional K E] (σ : Pi1 A E) {x : AlgebraicClosure K} (hx : x ∈ E) :
    theta A K E hE σ ⟨x, hE hx⟩ = ⟨x, hE hx⟩ := by
  have h1 : eExt hE ⟨x, hE hx⟩ = algebraMap E (IntermediateField.extendScalars hE) ⟨x, hx⟩ := Subtype.ext rfl
  rw [theta_apply, h1, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

theorem mem_range_theta [FiniteDimensional K E] (τ : Pi1 A K) :
    τ ∈ (theta A K E hE).range ↔ ∀ x (hx : x ∈ E), τ ⟨x, hE hx⟩ = ⟨x, hE hx⟩ := by
  constructor
  · rintro ⟨σ, rfl⟩ x hx
    exact theta_fix A K E hE σ hx
  · intro h
    let τE : IntermediateField.extendScalars hE ≃ₐ[E] IntermediateField.extendScalars hE :=
      { ((eExt hE).symm.trans (τ.trans (eExt hE))).toRingEquiv with
        commutes' := fun e => by
          show eExt hE (τ ⟨(e : AlgebraicClosure K), hE e.2⟩) = _
          rw [h _ e.2]
          rfl }
    refine ⟨(jE A K E hE).autCongr.symm τE, ?_⟩
    show galExt hE ((jE A K E hE).autCongr ((jE A K E hE).autCongr.symm τE)) = τ
    rw [MulEquiv.apply_symm_apply]
    ext x
    rfl

theorem theta_continuous [FiniteDimensional K E] : Continuous (theta A K E hE) := by
  refine continuous_of_continuousAt_one (theta A K E hE) ?_
  intro s hs
  rw [map_one] at hs
  rw [Filter.mem_map]
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K (maxUnram A K) s).1 hs
  have := hF
  let b := Module.finBasis K F
  let W : Set (Pi1 A E) :=
    ⋂ i, (fixElt A E ((jE A K E hE).symm (eExt hE (b i : maxUnram A K))) : Set (Pi1 A E))
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => fixElt_isOpen A E _
  have h1 : (1 : Pi1 A E) ∈ W := Set.mem_iInter.2 fun i => (fixElt A E _).one_mem
  refine Filter.mem_of_superset (hW.mem_nhds h1) ?_
  intro σ hσ
  have hσ' : ∀ i, theta A K E hE σ (b i : maxUnram A K) = (b i : maxUnram A K) := by
    intro i
    have h : σ ((jE A K E hE).symm (eExt hE (b i : maxUnram A K))) =
        (jE A K E hE).symm (eExt hE (b i : maxUnram A K)) := Set.mem_iInter.1 hσ i
    rw [theta_apply, h, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  apply hFs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : (theta A K E hE σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap :=
    b.ext fun i => hσ' i
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end Pi1Sub

end

end Lefschetz
end RamanujanPetersson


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

open Places GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

theorem card_Kc_eq_pow : Fintype.card (Kc Fq E) = Fintype.card Fq ^ Module.finrank Fq (Kc Fq E) :=
  Module.card_eq_pow_finrank

theorem finrank_Kc_pos : 0 < Module.finrank Fq (Kc Fq E) := Module.finrank_pos

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockE2 =====
section

/-!
# S4-Lefschetz, L3d3b part 2: the constant field and the Frobenius of the block cover `E`

For an open `H ≤ π₁(U)` with cover `E` (`exists_E_of_open`) containing `g` with `g⁻¹ x = x^(q^m)` on constants,
fixing every `y` with `y^(q^m) = y`, and a primitive `(q^m - 1)`-th root of unity in `K_U`:
`card_Kc_block`: the full constant field of `E` has `q^m` elements; `exists_frobE`: `g⁻¹ = thetaE σ` for a
Frobenius lift `σ` of `E` over its constant field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section BlockE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

include hE in
/-- Every constant of `E` satisfies `c^(q^m) = c` (it is fixed by `g⁻¹ ∈ H`, which acts as `x ↦ x^(q^m)`). -/
theorem kc_pow_fix (H : Subgroup (Pi1 (Rfin Fq K) K))
    (hfixH : ∀ τ ∈ H, ∀ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) ∈ E → τ y = y)
    {g : Pi1 (Rfin Fq K) K} (hgH : g ∈ H) {m : ℕ}
    (hg : ∀ x : maxUnram (Rfin Fq K) K, IsConst (Fintype.card Fq) x → g⁻¹ x = x ^ (Fintype.card Fq ^ m))
    (c : Kc Fq E) : c ^ (Fintype.card Fq ^ m) = c := by
  have hxU : (((c : E) : AlgebraicClosure K)) ∈ maxUnram (Rfin Fq K) K := by
    rw [maxUnram_rfin Fq K]
    exact hE (c : E).2
  obtain ⟨y, hy⟩ : ∃ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) = ((c : E) : AlgebraicClosure K) :=
    ⟨⟨_, hxU⟩, rfl⟩
  have hcf : c ^ (Fintype.card Fq ^ Module.finrank Fq (Kc Fq E)) = c := by
    rw [← card_Kc_eq_pow Fq E]
    exact FiniteField.pow_card c
  have hyc : IsConst (Fintype.card Fq) y := by
    refine ⟨Module.finrank Fq (Kc Fq E), finrank_Kc_pos Fq E, Subtype.ext ?_⟩
    rw [IntermediateField.coe_pow, hy, ← IntermediateField.coe_pow, ← IntermediateField.coe_pow, hcf]
  have hyE : (y : AlgebraicClosure K) ∈ E := by
    rw [hy]
    exact (c : E).2
  have hyfix : y ^ (Fintype.card Fq ^ m) = y := (hg y hyc).symm.trans (hfixH g⁻¹ (H.inv_mem hgH) y hyE)
  apply Subtype.ext
  apply Subtype.ext
  rw [IntermediateField.coe_pow, IntermediateField.coe_pow, ← hy, ← IntermediateField.coe_pow, hyfix]

/-- `#k'_E ≤ q^m`. -/
theorem card_Kc_le_block {m : ℕ} (hm : 0 < m) (hA : ∀ c : Kc Fq E, c ^ (Fintype.card Fq ^ m) = c) :
    Fintype.card (Kc Fq E) ≤ Fintype.card Fq ^ m := by
  have h1 : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hne := FiniteField.X_pow_card_sub_X_ne_zero (Kc Fq E) h1
  have hsub : (Finset.univ : Finset (Kc Fq E)).val ⊆ (X ^ (Fintype.card Fq ^ m) - X : (Kc Fq E)[X]).roots := by
    intro a _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hA a, sub_self]
  calc Fintype.card (Kc Fq E) = (Finset.univ : Finset (Kc Fq E)).card := Finset.card_univ.symm
    _ ≤ (X ^ (Fintype.card Fq ^ m) - X : (Kc Fq E)[X]).natDegree :=
        Polynomial.card_le_degree_of_subset_roots hsub
    _ = Fintype.card Fq ^ m := FiniteField.X_pow_card_sub_X_natDegree_eq (Kc Fq E) h1

/-- `m ∣ [k'_E : 𝔽_q]`: a primitive `(q^m - 1)`-th root of unity of `K_U` lies in `E` and is constant. -/
theorem dvd_finrank_Kc_block (H : Subgroup (Pi1 (Rfin Fq K) K))
    (hfixE : ∀ y : maxUnram (Rfin Fq K) K, (∀ τ ∈ H, τ y = y) → (y : AlgebraicClosure K) ∈ E)
    {m : ℕ} (hm : 0 < m)
    (hHfix : ∀ τ ∈ H, ∀ y : maxUnram (Rfin Fq K) K, y ^ (Fintype.card Fq ^ m) = y → τ y = y)
    (z : maxUnram (Rfin Fq K) K) (hz : IsPrimitiveRoot z (Fintype.card Fq ^ m - 1)) :
    m ∣ Module.finrank Fq (Kc Fq E) := by
  have h1 : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hz1 : z ^ (Fintype.card Fq ^ m) = z := prim_pow_fix h1.le hz
  have hzE : (z : AlgebraicClosure K) ∈ E := hfixE z (fun τ hτ => hHfix τ hτ z hz1)
  obtain ⟨z', hz'⟩ : ∃ z' : E, (z' : AlgebraicClosure K) = z := ⟨⟨_, hzE⟩, rfl⟩
  have hz'1 : z' ^ (Fintype.card Fq ^ m) = z' := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hz', ← IntermediateField.coe_pow, hz1]
  have hz'alg : z' ∈ constField Fq E := by
    rw [mem_algebraicClosure_iff]
    refine ⟨X ^ (Fintype.card Fq ^ m) - X, FiniteField.X_pow_card_sub_X_ne_zero Fq h1, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, hz'1, sub_self]
  obtain ⟨c, hc⟩ : ∃ c : Kc Fq E, (c : E) = z' := ⟨⟨_, hz'alg⟩, rfl⟩
  have hcf : c ^ (Fintype.card Fq ^ Module.finrank Fq (Kc Fq E)) = c := by
    rw [← card_Kc_eq_pow Fq E]
    exact FiniteField.pow_card c
  have hzf : z ^ (Fintype.card Fq ^ Module.finrank Fq (Kc Fq E)) = z := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, ← hz', ← hc, ← IntermediateField.coe_pow, ← IntermediateField.coe_pow, hcf]
  exact dvd_of_pow_fix Fintype.one_lt_card hm hz hzf

include hE in
/-- **The constant field of the block cover**: `#k'_E = q^m`. -/
theorem card_Kc_block (H : Subgroup (Pi1 (Rfin Fq K) K))
    (hfixH : ∀ τ ∈ H, ∀ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) ∈ E → τ y = y)
    (hfixE : ∀ y : maxUnram (Rfin Fq K) K, (∀ τ ∈ H, τ y = y) → (y : AlgebraicClosure K) ∈ E)
    {g : Pi1 (Rfin Fq K) K} (hgH : g ∈ H) {m : ℕ} (hm : 0 < m)
    (hg : ∀ x : maxUnram (Rfin Fq K) K, IsConst (Fintype.card Fq) x → g⁻¹ x = x ^ (Fintype.card Fq ^ m))
    (hHfix : ∀ τ ∈ H, ∀ y : maxUnram (Rfin Fq K) K, y ^ (Fintype.card Fq ^ m) = y → τ y = y)
    (z : maxUnram (Rfin Fq K) K) (hz : IsPrimitiveRoot z (Fintype.card Fq ^ m - 1)) :
    Fintype.card (Kc Fq E) = Fintype.card Fq ^ m := by
  have hB := card_Kc_le_block Fq K E hm (kc_pow_fix Fq K E hE H hfixH hgH hg)
  have hC := dvd_finrank_Kc_block Fq K E H hfixE hm hHfix z hz
  have hf0 := finrank_Kc_pos Fq E
  rw [card_Kc_eq_pow Fq E] at hB ⊢
  exact le_antisymm hB (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_dvd hf0 hC))

end BlockE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CoverLef =====
section

/-!
# S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`

For a finite separable `E/K` inside `K_U` with full constant field `k' = Kc Fq E`, an ambient `G' = H·Γ`
(`H = range thetaE`) and a Frobenius lift `φ` of `E` over `k'`:
`Tr(F^m | H²_c(Γ ∩ G'; Ind_H^{G'} Λ)) - Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ)) = #(Spec R_E)(𝔽_{q'^m})`,
with `F` the Frobenius at `thetaE φ⁻¹` (true boundary data of `U`) and `χ = #k'` on `H²_c`.

* `hlq_Kc`: `l ∤ q ⇒ l ∤ #k'`; `exists_cosetReps_E`; `trH2Sub` (the `H²_c` trace on the `G'` side);
* **`lefschetz_cover`** (CP4 on `E` + `trace_cover_sub` + `trace_frobH2c_ind`), stated with `trH2Sub` /
  `trH1Sub` (the olean export step folds over every public theorem type: keep them small).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section CoverLef

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem hlq_Kc (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) : ¬ l ∣ Fintype.card (Kc Fq E) := by
  rw [card_Kc_eq_pow Fq E]
  exact fun h => hlq ((Fact.out : l.Prime).dvd_of_dvd_pow h)

end CoverLef

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv3 =====
section

/-!
# S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`

`Ω = K̄ = AlgebraicClosure K`; `F_n(M) = Fc k' M Ω n`.
* `eBase`: `integralClosure (Rfin Fq K) M ≃+* Rfin k' M` (same elements).
* `restrictScalars_Fc_eq`: `F_n(M) = M ⊔ constLevel K p (e' n)` in `Ω` (`#k' = p ^ e'`); `levEquiv`.
* `eLev`: `Rfin (L_n) (F_n(M)) ≃+* integralClosure (Rfin Fq K) (M ⊔ constLevel K p (e' n))` (same elements).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer

section Gen

end Gen

section MSetup

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The constant levels of `M`** are `M ⊔ constLevel K p (e' n)` (`#k' = p ^ e'`). -/
theorem restrictScalars_Fc_eq {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') {n : ℕ} (hn : 0 < e' * n) :
    (Fc (Kc Fq M) M (AlgebraicClosure K) n).restrictScalars K = M ⊔ constLevel K p (e' * n) := by
  have hS : ((Lc (Kc Fq M) (AlgebraicClosure K) n : IntermediateField (Kc Fq M) (AlgebraicClosure K)) :
      Set (AlgebraicClosure K)) = ((X : K[X]) ^ (p ^ (e' * n)) - X).rootSet (AlgebraicClosure K) := by
    ext x
    rw [SetLike.mem_coe, mem_Lc, Polynomial.mem_rootSet, hqM, ← pow_mul]
    simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    constructor
    · intro h
      exact ⟨FiniteField.X_pow_card_sub_X_ne_zero K (one_lt_pow_p (p := p) hn), h⟩
    · intro h
      exact h.2
  rw [Fc, IntermediateField.restrictScalars_adjoin_eq_sup, hS]
  rfl

end MSetup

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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `χ_c` of the affine curve `Spec (Rfin Fq F)`: `2 ℓ(0) - 2 g - Σ_{R | ∞} deg R`. -/
def chiC : ℤ :=
  2 * (ellF Fq F 0 : ℤ) - 2 * (genusF Fq F : ℤ) - ∑ R : HeightOneSpectrum (Rinf Fq F), (Places.deg Fq R : ℤ)

end Chi

section Tow

end Tow

end RamanujanPetersson.GOS

end

end


