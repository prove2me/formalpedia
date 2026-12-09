-- Prove2me | Definitions.hex_3c.hex_cb.Def_RPLib_FX_Lisse2D_072
-- name    : RPLib_FX_Lisse2D_072
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:38:28.380505+00:00
-- url     : https://prove2.me/theorems/3ccb4743-ea40-5274-9fe0-47fc87c95d11
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 072
-- statement:
--   File 072 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
--   * `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
--   * `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
--   * `S4.Def_RP_JacFrob_Phi`: S4-JacFrob, part Phi: the relative (`k-bar`-linear) Frobenius `Φ = σ⁻¹ ∘ (·)^q` of `F-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
--   * `S4.Def_RP_JacSymB_Ker2`: S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`
--   * `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
--   * `S4.Def_RP_Lefschetz_ConstExt`: S4-Lefschetz L4a: a function field over its full constant field
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
--   * `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
--   * `S4.Def_RP_Cone_H2`: S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Lefschetz_PDiv2`: S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms
--   * `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
--   * `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
--   * `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
--   * `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fa.hex_1b.Def_RPLib_FX_Lisse2D_068
import Definitions.hex_ed.hex_e1.Def_RPLib_FX_Lisse2D_069
import Definitions.hex_2f.hex_f0.Def_RPLib_FX_Lisse2D_070

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 072

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
* `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
* `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
* `S4.Def_RP_JacFrob_Phi`: S4-JacFrob, part Phi: the relative (`k-bar`-linear) Frobenius `Φ = σ⁻¹ ∘ (·)^q` of `F-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
* `S4.Def_RP_JacSymB_Ker2`: S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`
* `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
* `S4.Def_RP_Lefschetz_ConstExt`: S4-Lefschetz L4a: a function field over its full constant field
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
* `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
* `S4.Def_RP_Cone_H2`: S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Lefschetz_PDiv2`: S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms
* `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
* `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
* `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
* `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-! ### Norm bridge -/

/-- Finite part: `deg (div a)|_fin = deg_x N(a)`. -/
theorem degS_fin {a : Rfin Fq F} (ha : a ≠ 0) :
    degS Fq (divS (Rfin Fq F) (algebraMap (Rfin Fq F) F a)) =
      (Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F a)).intDegree := by
  have hN : Algebra.norm Fq[X] a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 := card_quot_eq_pow Fq (S := Rfin Fq F) ha
  rw [card_quot_eq_card_quot_norm (A := Fq[X]) a ha, card_polyQuot hN] at h1
  have h2 := Nat.pow_right_injective (two_le_card Fq) h1
  rw [degS_divS_algebraMap Fq ha, ← h2, ← norm_bridge_fin, RatFunc.intDegree_polynomial]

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

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

end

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

theorem Place.ord_one (P : Place Fq F) : P.ord (1 : F) = 0 := by
  have h := P.ord_mul (one_ne_zero (α := F)) (one_ne_zero (α := F))
  rw [mul_one] at h
  omega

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

/-- The valuation at a place. -/
noncomputable def ffv : Places.Place Fq F → Valuation F ℤᵐ⁰ :=
  Sum.elim (fun P => P.valuation F) (fun P => P.valuation F)

variable {Fq F}

theorem ord_eq_neg_log (P : Places.Place Fq F) (f : F) : P.ord f = -log (ffv Fq F P f) := by
  rcases P with P | P <;> rfl

theorem ffv_eq_one {P : Places.Place Fq F} {f : F} (hf : f ≠ 0) (h : P.ord f = 0) :
    ffv Fq F P f = 1 := by
  have hv : ffv Fq F P f ≠ 0 := (Valuation.ne_zero_iff _).2 hf
  rw [ord_eq_neg_log] at h
  rw [← exp_log hv, show log (ffv Fq F P f) = 0 by omega, exp_zero]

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

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The permutation of the places induced by `σ`. -/
noncomputable def placeMap (σ : F ≃ₐ[RatFunc Fq] F) : Places.Place Fq F ≃ Places.Place Fq F :=
  Equiv.sumCongr (HeightOneSpectrum.equivOfRingEquiv (finEquiv σ))
    (HeightOneSpectrum.equivOfRingEquiv (infEquiv σ))

theorem deg_placeMap (σ : F ≃ₐ[RatFunc Fq] F) (P : Places.Place Fq F) :
    (placeMap σ P).deg = P.deg := by
  rcases P with P | P
  · exact deg_equiv Fq (finEquiv σ) P
  · exact deg_equiv (S := Places.Rinf Fq F) Fq (infEquiv σ) P

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_B2 =====
section

/-!
# S4-PicDescent, part B2: a generic constant field extension in coordinates

Setting of `RR.IsConstExt`: `F / Fq` a function field with full constant field (`constField Fq F = ⊥`),
`L / Fq` a finite extension with a power basis `pb`, and `F' / L` a function field with compatible maps
`F → F'`, `L → F'`, the same separating element (`hx`) and `[F' : F] = [L : Fq]` (`hdim`).
* `compat_poly`, `compat_rat`: the maps `Fq[x] → L[x] → F'` and `Fq(x) → L(x) → F'` factor through `F`.
* `natDegree_minpoly`: the image `α'` of `pb.gen` keeps its degree over `F` (coefficients of a factor of
  `μ` are algebraic over `Fq`, hence constants).
* `basisF`: the images of `pb.basis` form an `F`-basis of `F'`; `trace_algebraMap_L`:
  `Tr_{F'/F} (a) = Tr_{L/Fq} (a)` for `a ∈ L`.
* `coord_eq_trace`: coordinates are traces against the trace-dual basis `dualB pb`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Compat

end Compat

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable (pb : PowerBasis Fq L)

/-- The generator keeps its degree over `F` when `F` has full constant field. -/
theorem natDegree_minpoly (hk : constField Fq F = ⊥) :
    (minpoly F (algebraMap L F' pb.gen)).natDegree = pb.dim := by
  have hint : IsIntegral Fq pb.gen := pb.isIntegral_gen
  have hμ : (minpoly Fq pb.gen).Monic := minpoly.monic hint
  have hα : IsIntegral F (algebraMap L F' pb.gen) := (hint.algebraMap (B := F')).tower_top
  have hdvd : minpoly F (algebraMap L F' pb.gen) ∣ (minpoly Fq pb.gen).map (algebraMap Fq F) := by
    refine minpoly.dvd F _ ?_
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hcoeff : ∀ n, (minpoly F (algebraMap L F' pb.gen)).coeff n ∈ Set.range (algebraMap Fq F) := by
    intro n
    have hi := Polynomial.isIntegral_coeff_of_dvd _ _ hμ (minpoly.monic hα) hdvd n
    have hmem : (minpoly F (algebraMap L F' pb.gen)).coeff n ∈ constField Fq F :=
      mem_algebraicClosure_iff'.2 hi
    rw [hk] at hmem
    exact IntermediateField.mem_bot.1 hmem
  obtain ⟨q0, hq0, hdeg, hmon⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts _).2 hcoeff) (minpoly.monic hα)
  have h0 : aeval pb.gen q0 = 0 := by
    apply (algebraMap L F').injective
    rw [map_zero, ← aeval_algebraMap_apply, ← aeval_map_algebraMap F, hq0, minpoly.aeval]
  have hle1 : (minpoly Fq pb.gen).natDegree ≤ q0.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd Fq _ h0) hmon.ne_zero
  have hle2 : (minpoly F (algebraMap L F' pb.gen)).natDegree ≤ (minpoly Fq pb.gen).natDegree := by
    have := natDegree_le_of_dvd hdvd ((hμ.map (algebraMap Fq F)).ne_zero)
    rwa [natDegree_map] at this
  have hq : q0.natDegree = (minpoly F (algebraMap L F' pb.gen)).natDegree := natDegree_eq_of_degree_eq hdeg
  rw [← pb.natDegree_minpoly]
  omega

theorem linearIndependent_basis (hk : constField Fq F = ⊥) :
    LinearIndependent F fun j => algebraMap L F' (pb.basis j) := by
  have h := linearIndependent_pow (K := F) (algebraMap L F' pb.gen)
  have e := natDegree_minpoly (F := F) (F' := F') pb hk
  have h2 := h.comp (Fin.cast e.symm) (Fin.cast_injective _)
  convert h2 using 1
  funext j
  simp [PowerBasis.coe_basis, map_pow]

theorem span_basis (hk : constField Fq F = ⊥)
    (hdim : Module.finrank F F' = Module.finrank Fq L) :
    ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (pb.basis j)) := by
  have : Nonempty (Fin pb.dim) := ⟨⟨0, pb.dim_pos⟩⟩
  have hc : Fintype.card (Fin pb.dim) = Module.finrank F F' := by
    rw [Fintype.card_fin, hdim, pb.finrank]
  exact (LinearIndependent.span_eq_top_of_card_eq_finrank
    (linearIndependent_basis (F := F) (F' := F') pb hk) hc).ge

/-- The `F`-basis of `F'` given by the images of `pb.basis`. -/
noncomputable def basisF (hk : constField Fq F = ⊥)
    (hdim : Module.finrank F F' = Module.finrank Fq L) : Module.Basis (Fin pb.dim) F F' :=
  Module.Basis.mk (linearIndependent_basis pb hk) (span_basis pb hk hdim)

theorem basisF_apply (hk : constField Fq F = ⊥) (hdim : Module.finrank F F' = Module.finrank Fq L)
    (j : Fin pb.dim) : basisF pb hk hdim j = algebraMap L F' (pb.basis j) :=
  Module.Basis.mk_apply _ _ _

include pb in
theorem finiteDimensional (hk : constField Fq F = ⊥)
    (hdim : Module.finrank F F' = Module.finrank Fq L) : FiniteDimensional F F' :=
  Module.Finite.of_basis (basisF pb hk hdim)

theorem repr_algebraMap (hk : constField Fq F = ⊥) (hdim : Module.finrank F F' = Module.finrank Fq L)
    (x : L) (k : Fin pb.dim) :
    (basisF pb hk hdim).repr (algebraMap L F' x) k = algebraMap Fq F (pb.basis.repr x k) := by
  have h : algebraMap L F' (∑ i, pb.basis.repr x i • pb.basis i) =
      ∑ i, algebraMap Fq F (pb.basis.repr x i) • basisF pb hk hdim i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, basisF_apply,
      ← IsScalarTower.algebraMap_apply Fq L F', ← IsScalarTower.algebraMap_apply Fq F F']
  conv_lhs => rw [← pb.basis.sum_repr x]
  rw [h, Module.Basis.repr_sum_self]

include pb in
/-- `Tr_{F'/F} (a) = Tr_{L/Fq} (a)` for `a ∈ L`. -/
theorem trace_algebraMap_L (hk : constField Fq F = ⊥)
    (hdim : Module.finrank F F' = Module.finrank Fq L) (a : L) :
    Algebra.trace F F' (algebraMap L F' a) = algebraMap Fq F (Algebra.trace Fq L a) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (basisF pb hk hdim), Algebra.trace_eq_matrix_trace pb.basis,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, basisF_apply, ← map_mul, repr_algebraMap]

/-- Coordinates are traces against the dual basis. -/
theorem coord_eq_trace (hk : constField Fq F = ⊥)
    (hdim : Module.finrank F F' = Module.finrank Fq L) (f : Fin pb.dim → F) (k : Fin pb.dim) :
    f k = Algebra.trace F F'
      ((∑ j, f j • algebraMap L F' (pb.basis j)) * algebraMap L F' (dualB pb k)) := by
  have h : ∀ j, Algebra.trace F F' (f j • algebraMap L F' (pb.basis j) * algebraMap L F' (dualB pb k)) =
      if j = k then f k else 0 := by
    intro j
    rw [smul_mul_assoc, map_smul, ← map_mul, trace_algebraMap_L pb hk hdim, mul_comm, trace_dualB,
      smul_eq_mul]
    split_ifs with hjk
    · rw [hjk, map_one, mul_one]
    · rw [map_zero, mul_zero]
  rw [Finset.sum_mul, map_sum]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B3 =====
section

/-!
# S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`

In the setting of part B2 (`hk : constField Fq F = ⊥`, `hdim : [F' : F] = [L : Fq]`, same `x`):
* `isIntegral_Rfin_poly`, `isIntegral_Rinf_Oinf`: `L[x]` and `O_∞(L)` are integral over the rings `Rfin`,
  `Rinf` of `F` inside `F'`;
* `fin_iff`, `inf_iff`: an element `Σ f_j c_j` is integral over `L[x]` (resp. `O_∞(L)`) iff every `f_j` is
  integral over `Fq[x]` (resp. `O_∞(Fq)`) (trace-dual coordinates, `Algebra.isIntegral_trace`);
* `isConstExt`: hence `RR.IsConstExt Fq F L F' pb.basis`; `genusF_eq`, `constField_eq_bot`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable (pb : PowerBasis Fq L)

theorem fin_iff (hk : constField Fq F = ⊥) (hdim : Module.finrank F F' = Module.finrank Fq L)
    (hx : algebraMap F F' (xF Fq F) = xF L F') (f : Fin pb.dim → F) :
    (∑ j, f j • algebraMap L F' (pb.basis j)) ∈ (algebraMap (Rfin L F') F').range ↔
      ∀ j, f j ∈ (algebraMap (Rfin Fq F) F).range := by
  have := finiteDimensional pb hk hdim
  constructor
  · rintro ⟨z, hz⟩ k
    have hzi : IsIntegral L[X] (∑ j, f j • algebraMap L F' (pb.basis j)) := by rw [← hz]; exact z.2
    have h1 : IsIntegral (Rfin Fq F)
        ((∑ j, f j • algebraMap L F' (pb.basis j)) * algebraMap L F' (dualB pb k)) :=
      (isIntegral_of_forall_algebraMap (isIntegral_Rfin_poly hx) hzi).mul (isIntegral_Rfin_L _)
    have h2 := Algebra.isIntegral_trace (L := F) h1
    rw [← coord_eq_trace pb hk hdim f k] at h2
    exact ⟨⟨f k, isIntegral_trans (f k) h2⟩, rfl⟩
  · intro h
    have hi : IsIntegral L[X] (∑ j, f j • algebraMap L F' (pb.basis j)) := by
      refine IsIntegral.sum _ fun j _ => ?_
      obtain ⟨r, hr⟩ := h j
      rw [Algebra.smul_def, ← hr]
      refine IsIntegral.mul ?_ ?_
      · exact (r.2 : IsIntegral Fq[X] (r : F)).map_of_comp_eq (mapRingHom (algebraMap Fq L))
          (algebraMap F F') (compat_poly_hom hx)
      · rw [IsScalarTower.algebraMap_apply L L[X] F']; exact isIntegral_algebraMap
    exact ⟨⟨_, hi⟩, rfl⟩

theorem inf_iff (hk : constField Fq F = ⊥) (hdim : Module.finrank F F' = Module.finrank Fq L)
    (hx : algebraMap F F' (xF Fq F) = xF L F') (f : Fin pb.dim → F) :
    (∑ j, f j • algebraMap L F' (pb.basis j)) ∈ (algebraMap (Rinf L F') F').range ↔
      ∀ j, f j ∈ (algebraMap (Rinf Fq F) F).range := by
  have := finiteDimensional pb hk hdim
  constructor
  · rintro ⟨z, hz⟩ k
    have hzi : IsIntegral (Oinf L) (∑ j, f j • algebraMap L F' (pb.basis j)) := by rw [← hz]; exact z.2
    have h1 : IsIntegral (Rinf Fq F)
        ((∑ j, f j • algebraMap L F' (pb.basis j)) * algebraMap L F' (dualB pb k)) :=
      (isIntegral_of_forall_algebraMap (isIntegral_Rinf_Oinf pb hx) hzi).mul (isIntegral_Rinf_L _)
    have h2 := Algebra.isIntegral_trace (L := F) h1
    rw [← coord_eq_trace pb hk hdim f k] at h2
    exact ⟨⟨f k, isIntegral_trans (f k) h2⟩, rfl⟩
  · intro h
    let φ : Oinf Fq →+* Oinf L :=
      (ratMap Fq L).restrict (Oinf Fq) (Oinf L) fun _ hg => ratMap_mem_Oinf hg
    have hφ : (algebraMap (Oinf L) F').comp φ = (algebraMap F F').comp (algebraMap (Oinf Fq) F) := by
      refine RingHom.ext fun g => ?_
      simp only [RingHom.comp_apply]
      rw [IsScalarTower.algebraMap_apply (Oinf L) (RatFunc L) F',
        IsScalarTower.algebraMap_apply (Oinf Fq) (RatFunc Fq) F]
      exact compat_rat hx g
    have hi : IsIntegral (Oinf L) (∑ j, f j • algebraMap L F' (pb.basis j)) := by
      refine IsIntegral.sum _ fun j _ => ?_
      obtain ⟨r, hr⟩ := h j
      rw [Algebra.smul_def, ← hr]
      refine IsIntegral.mul ?_ ?_
      · exact (r.2 : IsIntegral (Oinf Fq) (r : F)).map_of_comp_eq φ (algebraMap F F') hφ
      · have e : algebraMap L F' (pb.basis j) =
            algebraMap (Oinf L) F' ⟨_, algebraMap_mem_Oinf L (pb.basis j)⟩ := by
          rw [IsScalarTower.algebraMap_apply (Oinf L) (RatFunc L) F']
          exact IsScalarTower.algebraMap_apply L (RatFunc L) F' _
        rw [e]; exact isIntegral_algebraMap
    exact ⟨⟨_, hi⟩, rfl⟩

/-- **The constant field extension in coordinates.** -/
theorem isConstExt (hk : constField Fq F = ⊥) (hdim : Module.finrank F F' = Module.finrank Fq L)
    (hx : algebraMap F F' (xF Fq F) = xF L F') : IsConstExt Fq F L F' pb.basis where
  linearIndependent := linearIndependent_basis pb hk
  span := span_basis pb hk hdim
  xF_eq := hx
  fin := fin_iff pb hk hdim hx
  inf := inf_iff pb hk hdim hx

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B4 =====
section

/-!
# S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field

`Ω` any field over the finite field `Fq` (`q = #Fq`).
* `frobPow Fq Ω n`: the `n`-th power of the arithmetic (`q`-power) Frobenius, `x ↦ x ^ q ^ n`.
* `Lc Fq Ω n`: its fixed field `{x | x ^ q ^ n = x}`; finite for `n ≠ 0`; when `Ω` is algebraically closed it has
  `q ^ n` elements and `[L_n : Fq] = n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section Frob

end Frob

section Ext

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

section FF

variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem finrank_Fc (hk : Places.constField Fq F = ⊥) (n : ℕ) [NeZero n] :
    Module.finrank F (Fc Fq F Ω n) = Module.finrank Fq (Lc Fq Ω n) := by
  have h1 := natDegree_minpoly (F' := Fc Fq F Ω n) (pbL Fq Ω n) hk
  have h2 : minpoly F ((pbL Fq Ω n).gen : Ω) =
      minpoly F (algebraMap (Lc Fq Ω n) (Fc Fq F Ω n) (pbL Fq Ω n).gen) := by
    rw [← minpoly.algHom_eq (Fc Fq F Ω n).val (fun a b h => Subtype.ext h)]
    rfl
  rw [(IntermediateField.equivOfEq (Fc_eq_adjoin Fq F Ω n)).toLinearEquiv.finrank_eq,
    IntermediateField.adjoin.finrank
      ((isSeparable_of_mem_Lc (pbL Fq Ω n).gen.2).tower_top F).isIntegral, h2, h1,
    (pbL Fq Ω n).finrank]

/-- **`F_n / F` is a constant field extension** (in the coordinates of `RR.IsConstExt`). -/
theorem isConstExt_Fc (hk : Places.constField Fq F = ⊥) (n : ℕ) [NeZero n] :
    RR.IsConstExt Fq F (Lc Fq Ω n) (Fc Fq F Ω n) (pbL Fq Ω n).basis :=
  isConstExt (pbL Fq Ω n) hk (finrank_Fc Fq F Ω hk n) (hx_Fc Fq F Ω n)

end FF

end Ext

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D1 =====
section

/-!
# S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension

Generic setting of C1 (`F'` with an `F`-basis `c'_j = algebraMap L F' (c j)`, `c` an `Fq`-basis of `L`).
* `fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F'`; `gal τ : F' ≃ₐ[F] F'` acts by `τ ⊗ id`; `galHom` is an injective group hom;
  `gal_algebraMap_L : gal τ l' = (τ l)'`.
* `mem_range_of_forall_gal`: the fixed field of all `gal τ` is `F` (Artin, `[F' : F] = [L : Fq] = #Gal(L/Fq)`).
* On a ring `A' ≃ L ⊗ A` (C1 `tensorEquiv`): `galA' τ` with `algebraMap_galA'`, `galA'Hom`, `toA' : A → A'`,
  `exists_toA'_eq` (fixed elements of `A'` come from `A`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.PicDescent

section Galois

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))

section Rings

variable {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)

/-- **Fixed elements of `A'` come from `A`.** -/
theorem exists_toA'_eq [Finite L] (y : A') (hy : ∀ τ, galA' hli hsp hA hA' hc τ y = y) :
    ∃ a : A, toA' hli hsp hA hA' hc a = y := by
  have hx : ∀ τ, gal hli hsp τ (algebraMap A' F' y) = algebraMap A' F' y := fun τ => by
    rw [← algebraMap_galA' hli hsp hA hA' hc, hy]
  obtain ⟨f, hf⟩ := mem_range_of_forall_gal hli hsp _ hx
  obtain ⟨t, rfl⟩ := (tensorEquiv hA hA' hli hsp hc).surjective y
  obtain ⟨a, rfl⟩ := exists_sum_tmul c t
  rw [algebraMap_tensorEquiv, tensorMap_sum, algebraMap_F_eq_sum (c := c)] at hf
  have hzero : ∑ j, (algebraMap Fq F (c.repr 1 j) * f - algebraMap A F (a j)) •
      algebraMap L F' (c j) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hf, sub_self]
  have hcoef := Fintype.linearIndependent_iff.1 hli _ hzero
  obtain ⟨j0, hj0⟩ : ∃ j, c.repr 1 j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 : L) = 0 := by rw [← c.sum_repr 1]; simp [hcon]
    exact one_ne_zero h1
  have hd : algebraMap Fq F (c.repr 1 j0) ≠ 0 := (map_ne_zero _).2 hj0
  have ha : algebraMap A F (a j0) = algebraMap Fq F (c.repr 1 j0) * f := (sub_eq_zero.1 (hcoef j0)).symm
  refine ⟨(c.repr 1 j0)⁻¹ • a j0, hA' ?_⟩
  rw [algebraMap_toA', algebraMap_tensorEquiv, tensorMap_sum, ← hf, ← algebraMap_F_eq_sum]
  congr 1
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Fq A F, ha, map_inv₀,
    inv_mul_cancel_left₀ hd]

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4a =====
section

/-!
# S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic

Setting of D3 (Dedekind `A`, `A'`, finite `L`).
* `cont w = w ∩ A` (contraction); `ord_cont`: `ord_{cont w} f = ord_w f'`; fibres finite (`finite_cont`)
  and nonempty (`exists_cont_eq`); `deg_cont_mul`: `deg (cont w) · f(w) = [L : Fq] · deg_L w`;
  `sum_deg_cont`: `Σ_{cont w = v} deg_L w = deg v`.
* Galois: `cont_pullH`, `ord_pullH` (`ord_{τ⁻¹ w} f = ord_w (gal τ f)`), `pullH_pullH`, `pullH_one`,
  `plEquiv`, `exists_pullH_of_cont_eq` (transitivity on fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section PairPlaces

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']
  [IsDedekindDomain A] [IsDedekindDomain A'] [Finite L]

include hli hsp hA hA' hc in
theorem isIntegral_AA' : Algebra.IsIntegral A A' := by
  haveI := moduleFinite hli hsp hA hA' hc
  exact Algebra.IsIntegral.of_finite A A'

end PairPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_Lev =====
section

/-!
# S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`

`A = Rfin(F)`, `K = F`, `F_m = Fc Fq F K̄ m ⊆ K̄ = AlgebraicClosure F`.

* `valuation_comap`: valuations are transported along a ring isomorphism of Dedekind domains that commutes with the maps to
  a common fraction field.
* `isIntegral_iff_mem_Rfin` (constant field extension `F'/F`): `x ∈ F'` is integral over `Rfin(F)` iff `x ∈ Rfin(F')`.
* `Fc_eq_constLevel`: `F_m = constLevel F p (e m)` when `#Fq = p ^ e`; `Fc_mem_unramSet`.
* `perfect_Rfin`: residue fields of `Rfin(F)` at maximal ideals are perfect (finite).
* `forall_dvd_ord_iff`: for `a ∈ F_m^×` and `N` invertible: `N ∣ ord_v a` at every finite place `v` of `F_m` iff every
  `N`-th root of `a` lies in `K_U = maxUnram (Rfin F) F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Kummer

noncomputable section

section Transport

end Transport

section Generic

open PicDescent Places

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

/-- In a constant field extension `F'/F`, the integral closure of `Rfin(F)` in `F'` is `Rfin(F')`. -/
theorem isIntegral_iff_mem_Rfin (h : RR.IsConstExt Fq F L F' c) (x : F') :
    IsIntegral (Rfin Fq F) x ↔ IsIntegral L[X] x := by
  constructor
  · intro hx
    letI := algFin h
    haveI := towerFin h
    refine isIntegral_of_forall_algebraMap (A := Rfin Fq F) (fun a => ?_) hx
    rw [IsScalarTower.algebraMap_apply (Rfin Fq F) (Rfin L F') F']
    exact (algebraMap (Rfin Fq F) (Rfin L F') a).2
  · intro hx
    letI := algFin h
    haveI := towerFin h
    haveI := isIntegral_AA' h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin
    exact (Algebra.IsIntegral.isIntegral (R := Rfin Fq F) (⟨x, hx⟩ : Rfin L F')).algebraMap

end Generic

section GenericLev

end GenericLev

section Lev

open PicDescent Places

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_PicDescent_E1 =====
section

/-!
# S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools

* `hos_ext_ord`, `place_ext_ord`: a place is determined by its order function (and its side);
* `ringHom_ext_of_constExt`: a ring map out of `F' = L ⊗ F` is determined on `F` and on `L`;
* for `n ∣ N` (instance `Fact (n ∣ N)`): `Lc_le`, `Fc_le`, the inclusion algebras `L_n → L_N`, `F_n → F_N`,
  `L_n → F_N` with their towers, `pbLL : PowerBasis L_n L_N`, and
  **`isConstExt_pair hk : RR.IsConstExt L_n F_n L_N F_N (pbLL ..).basis`** (`F_N / F_n` is again a constant
  field extension, so all of parts C and D apply to it);
* Frobenius bookkeeping: `frobL_LL_apply` (`x ↦ x ^ (q ^ n)`), `frobL_pow_apply`, `frobL_algebraMap_LL`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section ExtTools

end ExtTools

section Pair

end Pair

section PairFF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]

theorem finrank_pair (hk : constField Fq F = ⊥) :
    Module.finrank (Fc Fq F Ω n) (Fc Fq F Ω N) = Module.finrank (Lc Fq Ω n) (Lc Fq Ω N) := by
  have h1 := Module.finrank_mul_finrank F (Fc Fq F Ω n) (Fc Fq F Ω N)
  have h2 := Module.finrank_mul_finrank Fq (Lc Fq Ω n) (Lc Fq Ω N)
  rw [finrank_Fc Fq F Ω hk n, finrank_Fc Fq F Ω hk N, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1

end PairFF

end RamanujanPetersson.PicDescent


end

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
variable (hk : constField Fq F = ⊥)

/-! ### Inclusions `F_n → F_N` -/

variable (Ω) in
/-- Places of one level `F_N` are determined by side and orders (instance binders: `NeZero` only). -/
theorem placeN_ext (N : ℕ) [NeZero N] {P1 P2 : Place (Lc Fq Ω N) (Fc Fq F Ω N)}
    (hs : P1.isLeft = P2.isLeft) (ho : ∀ f, P1.ord f = P2.ord f) : P1 = P2 :=
  place_ext_ord hs ho

/-! ### Wrappers -/

section Pair

end Pair

/-! ### Transitivity and the identity -/

/-! ### Frobenius compatibility -/

theorem frobF_conNN {N M : ℕ} [NeZero N] [NeZero M] [Fact (N ∣ M)] (f : Fc Fq F Ω N) :
    frobF (isConstExt_Fc Fq F Ω hk M) (algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) f) =
      algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (frobF (isConstExt_Fc Fq F Ω hk N) f) := by
  have hF : ∀ a : F, frobF (isConstExt_Fc Fq F Ω hk M)
      (algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (algebraMap F (Fc Fq F Ω N) a)) =
      algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (frobF (isConstExt_Fc Fq F Ω hk N) (algebraMap F (Fc Fq F Ω N) a)) :=
    fun a => by rw [algebraMap_FF_F, AlgEquiv.commutes, AlgEquiv.commutes, algebraMap_FF_F]
  have hL : ∀ l : Lc Fq Ω N, frobF (isConstExt_Fc Fq F Ω hk M)
      (algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (algebraMap (Lc Fq Ω N) (Fc Fq F Ω N) l)) =
      algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M)
        (frobF (isConstExt_Fc Fq F Ω hk N) (algebraMap (Lc Fq Ω N) (Fc Fq F Ω N) l)) :=
    fun l => by
      rw [algebraMap_FF_L, frobF_algebraMap_L, frobF_algebraMap_L, frobL_algebraMap_LL, algebraMap_FF_L]
  have key := ringHom_ext_of_constExt (isConstExt_Fc Fq F Ω hk N)
    (φ := (frobF (isConstExt_Fc Fq F Ω hk M) : Fc Fq F Ω M →+* Fc Fq F Ω M).comp
      (algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M)))
    (ψ := (algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M)).comp
      (frobF (isConstExt_Fc Fq F Ω hk N) : Fc Fq F Ω N →+* Fc Fq F Ω N)) hF hL
  exact RingHom.congr_fun key f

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

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

/-- In a constant field extension `F'/F`, the integral closure of `Rinf(F)` in `F'` is `Rinf(F')`. -/
theorem isIntegral_iff_mem_Rinf (h : RR.IsConstExt Fq F L F' c) (x : F') :
    IsIntegral (Rinf Fq F) x ↔ IsIntegral (Oinf L) x := by
  constructor
  · intro hx
    letI := algInf h
    haveI := towerInf h
    refine isIntegral_of_forall_algebraMap (A := Rinf Fq F) (fun a => ?_) hx
    rw [IsScalarTower.algebraMap_apply (Rinf Fq F) (Rinf L F') F']
    exact (algebraMap (Rinf Fq F) (Rinf L F') a).2
  · intro hx
    letI := algInf h
    haveI := towerInf h
    haveI := isIntegral_AA' h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf
    exact (Algebra.IsIntegral.isIntegral (R := Rinf Fq F) (⟨x, hx⟩ : Rinf L F')).algebraMap

end GenericC

section InfC

open PicDescent Places

end InfC

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_PicA =====
section

/-!
# S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`

Generic function field `F / Fq` (PicDescent setting), any `Ω` with `F ⊆ Ω`.
* `divN Fq N f`: the divisor `div(f) / N` (integer division of every order); `zsmul_divN` (`N • div(f)/N = div f` when
  `N` divides every order), `divN_pow` (`div(f^N)/N = div f`), `divN_mul`, `div_pow_eq`.
* `conormNN_divN`, `toBar_conNN` (level independence), `psiAt Ω hk N m a = [div(a)/N] ∈ Pic(X̄)`, `psiAt_algebraMap`,
  `psiAt_congr` (only the element of `Ω` matters), `psiAt_mul`, `nsmul_psiAt` (`N`-torsion), `psiAt_mem_PicBar0`.
* `PicBar0N Ω hk N = Pic⁰(X̄)[N]`; `ofBar_eq_toBar`, `exists_lev_toBar`; `exists_psiAt_eq` (every `N`-torsion class of
  `Pic(F_m)` is `[div(a)/N]`), `exists_of_psiAt_eq_zero` (`[div(a)/N] = 0` ⇒ `a / b ^ N` is a constant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open PicDescent Places ZetaSB
open scoped Polynomial

noncomputable section

section DivN

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (Fq) in
/-- `div(f) / N`: integer division of every order by `N`. -/
def divN (N : ℕ) (f : F) : Divisor Fq F :=
  (Places.div f : Divisor Fq F).mapRange (fun z => z / (N : ℤ)) (by simp)

theorem divN_apply (N : ℕ) (f : F) (P : Place Fq F) : divN Fq N f P = P.ord f / N := by
  rw [divN, Finsupp.mapRange_apply, Places.div_apply]

/-- `N • (div(f) / N) = div f` when `N` divides every order of `f`. -/
theorem zsmul_divN {N : ℕ} {f : F} (h : ∀ P : Place Fq F, (N : ℤ) ∣ P.ord f) :
    (N : ℤ) • divN Fq N f = Places.div f := by
  ext P
  rw [Finsupp.smul_apply, smul_eq_mul, divN_apply, Places.div_apply, Int.mul_ediv_cancel' (h P)]

theorem ord_pow_place (P : Place Fq F) {f : F} (hf : f ≠ 0) (k : ℕ) : P.ord (f ^ k) = k * P.ord f := by
  induction k with
  | zero => rw [pow_zero, P.ord_one, Nat.cast_zero, zero_mul]
  | succ k ih => rw [pow_succ, P.ord_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem div_pow_eq {f : F} (hf : f ≠ 0) (k : ℕ) :
    (Places.div (f ^ k) : Divisor Fq F) = (k : ℤ) • Places.div f := by
  ext P
  rw [Finsupp.smul_apply, smul_eq_mul, Places.div_apply, Places.div_apply, ord_pow_place P hf]

theorem divN_mul {N : ℕ} {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (h : ∀ P : Place Fq F, (N : ℤ) ∣ P.ord f) :
    divN Fq N (f * g) = divN Fq N f + divN Fq N g := by
  ext P
  rw [Finsupp.add_apply, divN_apply, divN_apply, divN_apply, P.ord_mul hf hg, Int.add_ediv_of_dvd_left (h P)]

end DivN

section Lev

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Frob =====
section

/-!
# S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

* `geomFrobH1_mem_curveH1par`: the geometric Frobenius preserves `H¹_par`.
* `piBar_toBar`, `divN_frobF`, `psiAt_frobF`: the arithmetic Frobenius `π` on `Pic(X̄)` and `[div(a)/N]`.
* `frobLift_Fc`: an arithmetic Frobenius lift `φ ∈ π₁(U)` restricts to `frobF` on every constant level `F_m`.
* `Psi_frob`: `Ψ(φ α) = π Ψ(α)`.
* `exists_kummerPicEquiv_frob` (**K5e**): `Φ : H¹_par ≃+ Pic⁰(X̄)[N]` with `Φ[kchar α] = Ψ α` and
  `π (Φ (F x)) = q • Φ x` for the geometric Frobenius `F` (the `μ_N⁻¹` twist, review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section ParFrob

end ParFrob

section DivFrob

end DivFrob

section FrobPic

end FrobPic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- An arithmetic Frobenius lift restricts to `frobF = π ⊗ id` on `F_m`. -/
theorem frobLift_Fc {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ) (m : ℕ)
    [NeZero m] (a : Fc Fq F (AlgebraicClosure F) m) :
    ((φ ⟨(a : AlgebraicClosure F), Fc_le_maxUnram hq he m a.2⟩ : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) =
      ((frobF (isConstExt_Fc Fq F (AlgebraicClosure F) hk m) a : Fc Fq F (AlgebraicClosure F) m) :
        AlgebraicClosure F) := by
  have hle : Fc Fq F (AlgebraicClosure F) m ≤ maxUnram (Rfin Fq F) F := Fc_le_maxUnram hq he m
  let f : Fc Fq F (AlgebraicClosure F) m →ₐ[F] AlgebraicClosure F :=
    (maxUnram (Rfin Fq F) F).val.comp (φ.toAlgHom.comp (IntermediateField.inclusion hle))
  let g : Fc Fq F (AlgebraicClosure F) m →ₐ[F] AlgebraicClosure F :=
    (Fc Fq F (AlgebraicClosure F) m).val.comp (frobF (isConstExt_Fc Fq F (AlgebraicClosure F) hk m)).toAlgHom
  have hfg : f.toLinearMap = g.toLinearMap := by
    refine LinearMap.ext_on_range (eq_top_iff.2 (isConstExt_Fc Fq F (AlgebraicClosure F) hk m).span) fun j => ?_
    have hc : IsConst (Fintype.card Fq) (IntermediateField.inclusion hle (algebraMap (Lc Fq (AlgebraicClosure F) m)
        (Fc Fq F (AlgebraicClosure F) m) ((pbL Fq (AlgebraicClosure F) m).basis j))) :=
      ⟨m, NeZero.pos m, Subtype.ext (by
        rw [SubmonoidClass.coe_pow]; exact mem_Lc.1 ((pbL Fq (AlgebraicClosure F) m).basis j).2)⟩
    show ((φ (IntermediateField.inclusion hle (algebraMap (Lc Fq (AlgebraicClosure F) m)
        (Fc Fq F (AlgebraicClosure F) m) ((pbL Fq (AlgebraicClosure F) m).basis j))) : maxUnram (Rfin Fq F) F) :
          AlgebraicClosure F) =
      ((frobF (isConstExt_Fc Fq F (AlgebraicClosure F) hk m) (algebraMap (Lc Fq (AlgebraicClosure F) m)
        (Fc Fq F (AlgebraicClosure F) m) ((pbL Fq (AlgebraicClosure F) m).basis j)) :
          Fc Fq F (AlgebraicClosure F) m) : AlgebraicClosure F)
    rw [hφ _ hc, frobF_algebraMap_L, SubmonoidClass.coe_pow]
    show (((pbL Fq (AlgebraicClosure F) m).basis j : Lc Fq (AlgebraicClosure F) m) : AlgebraicClosure F) ^
        Fintype.card Fq =
      ((frobL Fq (Lc Fq (AlgebraicClosure F) m) ((pbL Fq (AlgebraicClosure F) m).basis j) :
        Lc Fq (AlgebraicClosure F) m) : AlgebraicClosure F)
    rw [frobL, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    exact (SubmonoidClass.coe_pow _ _).symm
  exact LinearMap.congr_fun hfg a

section PsiFrob

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_FrobLift =====
section

/-!
# S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist

For a function field `F/𝔽_q` (`q = p ^ e`) with `constField = 𝔽_q`:
* `cast_ne_zero_of_not_dvd`, `isUnit_cast_Rfin`, `isUnit_cast_Rinf`: `N = l ^ n` with `l ∤ q` is a unit;
* `exists_zeta_geo`: a primitive `N`-th root of unity `ζ ∈ K_U` fixed by `π₁^geo`;
* `exists_zeta_level`: primitive `(q ^ a - 1)`-th roots of unity in `K_U`;
* `exists_frobLift`: there is `φ ∈ π₁(U)` with `φ x = x ^ q` on all constants (a compactness argument over the
  closed sets `T_m = {σ | σ x = x ^ q whenever x ^ (q ^ m) = x}`, each nonempty by lifting `frobF` on `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places PicDescent CurveCoh Kummer GalCover

noncomputable section

section FrobSet

end FrobSet

section Exist

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hk hq he in
/-- `T_m ≠ ∅`: lift `frobF` on `F_m ⊆ K_U` to `K_U`. -/
theorem frobSet_nonempty (m : ℕ) [NeZero m] :
    (frobSet (A := Rfin Fq F) (K := F) (Fintype.card Fq) m).Nonempty := by
  have hle := Fc_le_maxUnram (F := F) hq he m
  have : IsGalois F (Fc Fq F (AlgebraicClosure F) m) := (Fc_mem_unramSet (F := F) hq he m).2.1
  obtain ⟨g, hg⟩ := exists_lift_level hle (frobF (isConstExt_Fc Fq F (AlgebraicClosure F) hk m))
  refine ⟨g, fun x hx => ?_⟩
  have hxL : (x : AlgebraicClosure F) ∈ Lc Fq (AlgebraicClosure F) m := by
    rw [mem_Lc]
    have h2 := congrArg Subtype.val hx
    rwa [SubmonoidClass.coe_pow] at h2
  have h1 := hg (algebraMap (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m) ⟨x, hxL⟩)
  rw [frobF_algebraMap_L] at h1
  have hy : IntermediateField.inclusion hle
      (algebraMap (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m) ⟨x, hxL⟩) = x :=
    Subtype.ext rfl
  rw [hy] at h1
  rw [h1]
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  show ((frobL Fq (Lc Fq (AlgebraicClosure F) m) ⟨x, hxL⟩ : Lc Fq (AlgebraicClosure F) m) : AlgebraicClosure F) =
    (x : AlgebraicClosure F) ^ Fintype.card Fq
  rw [frobL, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rfl

include hk hq he in
/-- **An arithmetic Frobenius lift exists** in `π₁(U)`. -/
theorem exists_frobLift : ∃ φ : Pi1 (Rfin Fq F) F, IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ := by
  let T : ℕ → Set (Pi1 (Rfin Fq F) F) := fun k => frobSet (Fintype.card Fq) (k + 1)
  have hdir : Directed (· ⊇ ·) T := by
    intro i j
    have hpos : 1 ≤ (i + 1) * (j + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    refine ⟨(i + 1) * (j + 1) - 1, ?_, ?_⟩
    · show T _ ⊆ T _
      simp only [T, Nat.sub_add_cancel hpos]
      exact frobSet_mono _ _ _
    · show T _ ⊆ T _
      simp only [T, Nat.sub_add_cancel hpos]
      rw [mul_comm]
      exact frobSet_mono _ _ _
  have hne : (⋂ k, T k).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
      (fun k => frobSet_nonempty hk hq he (k + 1)) (fun k => (isClosed_frobSet _ _).isCompact)
      (fun k => isClosed_frobSet _ _)
  obtain ⟨φ, hφ⟩ := hne
  refine ⟨φ, fun x hx => ?_⟩
  obtain ⟨n, hn, hxn⟩ := hx
  have h := Set.mem_iInter.1 hφ (n - 1)
  exact h x (by rw [Nat.sub_add_cancel hn]; exact hxn)

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_BdS =====
section

/-!
# S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty

* `bdrySetoid`, `BdryS`, `bdryData`: for any chart `R0`, the `π₁^geo`-orbits of nonzero primes of the pro-chart
  with chosen representatives form a `BdryData` whose `B` is exactly `IsBdryPrime` (`bdryData_B`).
* For `R0 = Rinf` of a function field `F/𝔽_q`: `piInf_mem` (`π_∞` lies under every boundary prime),
  `bres_pow_card` (all residues lie in `𝔽_{q^M}`, `M = (#Rinf/(π_∞))!`), `finite_bdry` (any boundary data over `∞`
  has finitely many points: `s ↦ sres s` factors through the finite ring `Rinf/(π_∞)` into `𝔽_{q^M}`) and
  `nonempty_bdry` (lying over a place at `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Orb

end Orb

section Setoid

end Setoid

section Fin

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Some boundary point over `∞` exists.** -/
theorem nonempty_bdry {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S)
    (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) : Nonempty S := by
  obtain ⟨P0⟩ := nonempty_infPlace Fq F
  have := P0.isPrime
  have hinj : Function.Injective (Algebra.ofId (Rinf Fq F) (proChart (Rfin Fq F) F (Rinf Fq F))) :=
    algebraMap_proChart_injective (A := Rfin Fq F) (K := F) (R0 := Rinf Fq F)
  obtain ⟨Q, hQ, hQP⟩ := exists_prime_comap_eq (R0 := Rinf Fq F) (R := Rinf Fq F)
    (S := proChart (Rfin Fq F) F (Rinf Fq F)) (Algebra.ofId (Rinf Fq F) (proChart (Rfin Fq F) F (Rinf Fq F))) hinj P0.asIdeal
  have hQB : IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q := by
    refine ⟨hQ, fun h => P0.ne_bot ?_⟩
    rw [← hQP, h]
    exact Ideal.comap_bot_of_injective _ hinj
  obtain ⟨s, -⟩ := D.cover Q ((hDB Q).2 hQB)
  exact ⟨s⟩

end Fin

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Main =====
section

/-!
# S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)

For a function field `F/𝔽_q` with full constant field (`hk`), its affine chart `U = Spec Rfin` (the complement of
the places over `∞` of `𝔽_q(x)`) and every prime `l ∤ q`, `n > 0`, ASSUMING the Core B statement `CoreBHyp hk l`:
* `lefschetz_point_count`: for EVERY lift `φ` of the arithmetic Frobenius to `π₁(U)` and every `m ≥ 1`,
  `Tr(F^m | H²_c(Ū, ℤ/l^n)) - Tr(F^m | H¹_c(Ū, ℤ/l^n)) = #U(𝔽_{q^m})` in `ℤ/l^n`, where
  `#U(𝔽_{q^m}) := #Hom_{𝔽_q}(Rfin, L)` for any finite `L/𝔽_q` of degree `m`, the cohomology is the S4-CurveCoh
  cohomology with the canonical boundary data over `∞` and `F` is geometric Frobenius (`φ⁻¹`).
* `cp4a_lefschetz`: the same with a Frobenius lift that exists (`exists_frobLift`), so the statement is not vacuous;
  `finite_bdryS` / `nonempty_bdryS`: the canonical boundary is a nonempty finite set.
No hypothesis other than Core B is left: the Frobenius lift, the roots of unity, the units `N` in the charts,
the boundary data and the inertia lifting are all constructed (parts f1-f4).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Main

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- The geometric boundary of `U` is finite. -/
theorem finite_bdryS : Finite (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F)) :=
  finite_bdry hq he (exists_zeta_level he) (bdryInf Fq F) (bdryData_B _ _ _ _)

end Main

end

end RamanujanPetersson.CP4a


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

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

theorem Divisor.deg_add (D E : Divisor K F) : Places.Divisor.deg (D + E) = D.deg + E.deg := by
  unfold Places.Divisor.deg
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

/-- The principal divisor of `f` (the zero divisor for `f = 0`). -/
noncomputable def div (f : F) : Divisor K F := (divS (Rfin K F) f).sumElim (divS (Rinf K F) f)

@[simp] theorem div_apply (f : F) (P : Place K F) : div f P = P.ord f := by
  rcases P with P | P <;> rfl

end Divisors

section ConstantField

theorem moduleFinite_of_algHom (K : Type*) [Field K] {k S : Type*} [Field k] [Algebra K k]
    [CommRing S] [Algebra K S] (φ : k →ₐ[K] S) (P : Ideal S) [P.IsMaximal] [Module.Finite K (S ⧸ P)] :
    Module.Finite K k ∧ finrank K k ∣ finrank K (S ⧸ P) := by
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  let ψ : k →ₐ[K] S ⧸ P := (Ideal.Quotient.mkₐ K P).comp φ
  let : Algebra k (S ⧸ P) := ψ.toRingHom.toAlgebra
  have : IsScalarTower K k (S ⧸ P) := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have : Module.Finite k (S ⧸ P) := Module.Finite.of_restrictScalars_finite K k (S ⧸ P)
  have : Module.Finite K k :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom K k (S ⧸ P)).toLinearMap
      (algebraMap k (S ⧸ P)).injective
  exact ⟨inferInstance, Dvd.intro _ (Module.finrank_mul_finrank K k (S ⧸ P))⟩

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem not_isField_Rinf : ¬ IsField (Rinf K F) := by
  rw [← Algebra.IsIntegral.isField_iff_isField (algebraMap_Oinf_Rinf_injective K F)]
  exact IsDiscreteValuationRing.not_isField _

/-- There is at least one place over `x = ∞`. -/
theorem nonempty_infPlace : Nonempty (HeightOneSpectrum (Rinf K F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Rinf K F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (not_isField_Rinf K F)⟩⟩

end ConstantField

section NoPoles

end NoPoles

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_G =====
section

/-!
# Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`

`ballK K P n = {f | v_P f ≤ exp n}` as a `K`-subspace, with codimension
`cd (ballK P n) (ballK P (n+1)) = deg P = dim_K S/P` (`cd_ballK`, the dimension version of
S3's `relIndex_ballG`). The data `ffDataK K F` of a function field `F / K(x)` over an arbitrary
field `K` satisfies the local axioms `AxiomsK0` (`ffDataK_axioms0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section LocalIndexK

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

theorem ord_eq_neg_logK (P : Places.Place K F) (f : F) : P.ord f = -log (ffv K F P f) := by
  rcases P with P | P <;> rfl

theorem ffv_eq_oneK {P : Places.Place K F} {f : F} (hf : f ≠ 0) (h : P.ord f = 0) :
    ffv K F P f = 1 := by
  have hv : ffv K F P f ≠ 0 := (Valuation.ne_zero_iff _).2 hf
  rw [ord_eq_neg_logK] at h
  rw [← exp_log hv, show log (ffv K F P f) = 0 by omega, exp_zero]

end FunctionFieldK

end RamanujanPetersson.RR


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

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- `H` vanishes at the finite places. -/
def IsInf (H : Places.Divisor K F) : Prop := ∀ P : HeightOneSpectrum (Places.Rfin K F), H (Sum.inl P) = 0

theorem IsInf.add {H H' : Places.Divisor K F} (h : IsInf H) (h' : IsInf H') : IsInf (H + H') := fun P => by
  simp [h P, h' P]

theorem IsInf.sub {H H' : Places.Divisor K F} (h : IsInf H) (h' : IsInf H') : IsInf (H - H') := fun P => by
  simp [h P, h' P]

theorem IsInf.nsmul {H : Places.Divisor K F} (h : IsInf H) (n : ℕ) : IsInf (n • H) := fun P => by
  simp [h P]

/-- The divisor `1 · P` of an infinite place. -/
noncomputable def ptInf (P : HeightOneSpectrum (Places.Rinf K F)) : Places.Divisor K F :=
  Finsupp.single (Sum.inr P) 1

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

end Map

section Section

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

/-- Surjections of algebras stay surjective on `S_g`-invariants (any characteristic). -/
theorem symMap_surjective (f : B →ₐ[k] B') (hf : Function.Surjective f) :
    Function.Surjective (symMap (g := g) f) := by
  obtain ⟨s, hs⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hs' : ∀ b, f (s b) = b := fun b => by simpa using LinearMap.congr_fun hs b
  intro y
  refine ⟨⟨secMap s (y : XPow k B' g), ?_⟩, ?_⟩
  · rw [mem_symRing]
    intro σ
    rw [← secMap_smul, smul_symRing]
  · apply Subtype.ext
    rw [symMap_coe]
    exact xMap_secMap f s hs' _

end Section

end RamanujanPetersson.JacSym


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

end AbsNu

section GenNu

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem divDeg_nsmul (D : Places.Divisor K F) (n : ℕ) :
    Places.Divisor.deg (n • D) = n * Places.Divisor.deg D := by
  induction n with
  | zero => simp [Places.Divisor.deg]
  | succ n ih => rw [succ_nsmul, PlacesK.Divisor.deg_add, ih]; push_cast; ring

namespace NuData

end NuData

end GenNu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_PicSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)

* `phi1 : Sym¹ B → B` (identity on points), `ptSet_phi1`, `liftTuple_phi1`;
* `rangeJ K F`: the image of `jacPic0` in `Pic`; `psiJ_mem_rangeJ`; `psiJ_of_pt` (points `y` of `S_g` with `y u0 ≠ 0`);
* **`jacPic0_surjective`**: for `g ≥ 1` the points `Q + c` (`c` = all but one point of a fixed point of `X0`) give
  `[Q] - [q0] ∈ rangeJ` for all `Q` off the zeros of `f = padMap phi1 c u0`, and `pic0_le_of_gen` finishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section One

end One

section Surj

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {K F} in
theorem div_incB_ne_zero_iff {f : Places.Rfin K F} (hf : f ≠ 0) (Q : Places.Rfin K F →ₐ[K] K) :
    PlacesK.div (incB K F f) (Sum.inl (ptP Q)) ≠ 0 ↔ Q f = 0 := by
  rw [PlacesK.div_apply]
  show Places.ord (ptP Q) (incB K F f) ≠ 0 ↔ _
  rw [incB_apply, PlacesK.ord_algebraMap _ hf, Nat.cast_ne_zero, cnt_ne_zero_iff _ hf, mem_ptP]

end Surj

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

end GlueAlg

section GlueScheme

universe u

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

variable (k) in
/-- The chart rings as a functor `A ↦ Sym^g B_A`. -/
noncomputable def chartRingFunctor (x : F) (g : ℕ) : ChartIdx k ⥤ CommRingCat.{u} where
  obj A := CommRingCat.of (SymRing k (chartRing x A.1) g)
  map {A A'} h := CommRingCat.ofHom (chartMap x g (show A.1 ⊆ A'.1 from leOfHom h)).toRingHom
  map_id A := by
    rw [chartMap_refl]
    rfl
  map_comp {A A' A''} h1 h2 := by
    rw [← chartMap_trans (show A.1 ⊆ A'.1 from leOfHom h1) (show A'.1 ⊆ A''.1 from leOfHom h2)]
    rfl

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Sep =====
section

/-!
# S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)

Template: Mathlib `ProjectiveSpectrum/Proper.lean` (`isSeparated`). For charts `A, A'` the overlap of `Spec S_A` and
`Spec S_A'` in `Sym^g X` is `Spec S_{A ∪ A'}` (`isPullback_ι_ι`, from `ι_eq_ι_iff`), and
`S_A ⊗_k S_A' → S_{A ∪ A'}` is surjective: `S_{A ∪ A'} = S_A[1/N w]` and `1/N w = N(1/w)` comes from `S_A'`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section SepAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

theorem lift_chartMap_surjective [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} (hA : A.Nonempty) :
    Function.Surjective (Algebra.TensorProduct.lift (chartMap x g (Finset.subset_union_left : A ⊆ A ∪ A'))
      (chartMap x g (Finset.subset_union_right : A' ⊆ A ∪ A')) (fun _ _ => Commute.all _ _)) := by
  obtain ⟨c0, hc0⟩ := hA
  let _ := (chartMap x g (Finset.subset_union_left : A ⊆ A ∪ A')).toRingHom.toAlgebra
  have _ := isLocalization_chartMap (g := g) hx (Finset.subset_union_left : A ⊆ A ∪ A') hc0
  intro z
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers (normS k (g := g)
    (⟨wt x c0 ((A ∪ A') \ A), wt_mem_chartRing hx hc0 _⟩ : chartRing x A))) z
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp s.2
  change z * chartMap x g (Finset.subset_union_left : A ⊆ A ∪ A') s =
    chartMap x g (Finset.subset_union_left : A ⊆ A ∪ A') a at h
  rw [← hn, map_pow] at h
  refine ⟨a ⊗ₜ ((normS k (⟨(wt x c0 ((A ∪ A') \ A))⁻¹, wt_inv_mem_chartRing hx (sdiff_subset_union_right A A') c0⟩ :
        chartRing x A')) ^ n), ?_⟩
  have h1 := chartMap_normS_inv_mul (g := g) (A' := A') hx hc0
  rw [mul_comm] at h1
  simp only [Algebra.TensorProduct.lift_tmul, map_pow]
  rw [← h, mul_assoc, ← mul_pow, h1, one_pow, mul_one]

end SepAlg

section SepScheme

universe u

end SepScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_PicDescent_E4 =====
section

/-!
# S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`

For a function field `F / Fq` with full constant field `K = constField Fq F` (`#K = q ^ d`, `d = [K : Fq]`,
`card_constField`), `F` is rebased as a function field over `K` with the same separating element `x`:
* instances `Algebra K[X] F` (`x ↦ xF Fq F`), `Algebra (RatFunc K) F`, the towers, `FunctionField K F`,
  `Algebra.IsSeparable (RatFunc K) F`; `xF_constField : xF K F = xF Fq F`;
* `constField_K : constField K F = ⊥` (`F / K` is geometrically connected),
  `exists_deg_one_K` (F. K. Schmidt over `K`), `finite_Pic0_K`;
so parts A–E apply over `K` with `q ^ d` in place of `q`; the `K`-Frobenius is `π ^ d` (`mem_Lc_K`).
Restated over `K`: `picBarEquivK`, `pic0BarEquivK`, `picBaseEquivK`, `pic0BaseEquivK`, `classNumber_barK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Rebase

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

noncomputable instance decEq_ratK : DecidableEq (RatFunc (constField Fq F)) := Classical.decEq _

/-- `K[X] → F`, `X ↦ x`. -/
noncomputable instance algebra_polyK : Algebra (constField Fq F)[X] F :=
  (aeval (RR.xF Fq F)).toRingHom.toAlgebra

theorem algebraMap_polyK (p : (constField Fq F)[X]) :
    algebraMap (constField Fq F)[X] F p = aeval (RR.xF Fq F) p := rfl

instance isScalarTower_polyK : IsScalarTower (constField Fq F) (constField Fq F)[X] F :=
  IsScalarTower.of_algebraMap_eq fun a => (aeval_C (RR.xF Fq F) a).symm

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacFrob_Sig =====
section

/-!
# S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`

* `Lc_le_kbar`, `Fc_le_Fbar`, `exists_lev_of_mem_kbar`, `exists_lev_of_mem_Fbar`: `k-bar = ⋃ L_{lev j}` and
  `F-bar = ⋃ F_{lev j}`; `Kc j` (the level `F_{lev j}` as an `F`-subalgebra of `Ω`) is directed, and
  `Kc i ≤ Kc j → i ≤ j` (degrees).
* `sig : F-bar ≃ₐ[F] F-bar`, glued from the level Frobenii `frobF` (`Subalgebra.iSupLift`):
  `coe_sig_of_mem` (on `F_{lev j}` it is `frobF` of that level) and `sig_algebraMap_kbar` (`c ↦ c ^ q` on `k-bar`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent Places

section Lev

end Lev

section Sig

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

include hk in
theorem le_of_Kc_le {i j : ℕ} (h : Kc Fq F Ω i ≤ Kc Fq F Ω j) : i ≤ j := by
  have hr : ∀ N [NeZero N], Module.finrank F (Fc Fq F Ω N) = N := fun N _ => by
    rw [finrank_Fc Fq F Ω hk N, finrank_Lc Fq Ω (NeZero.ne N)]
  have : FiniteDimensional F (Fc Fq F Ω (lev j)) :=
    Module.finite_of_finrank_pos (by rw [hr]; exact Nat.pos_of_ne_zero (NeZero.ne _))
  have h2 := IntermediateField.finrank_le_of_le_right
    (show Fc Fq F Ω (lev i) ≤ Fc Fq F Ω (lev j) from fun _ hx => h hx)
  rw [hr, hr] at h2
  by_contra hlt
  exact absurd h2 (not_le.2 ((Nat.factorial_lt (Nat.succ_pos j)).2 (Nat.succ_lt_succ (not_le.1 hlt))))

/-- The level-`lev j` Frobenius as an `F`-algebra map `F_{lev j} → Ω`. -/
noncomputable def frobLev (j : ℕ) : Kc Fq F Ω j →ₐ[F] Ω :=
  (Fc Fq F Ω (lev j)).val.comp (frobF (isConstExt_Fc Fq F Ω hk (lev j))).toAlgHom

theorem frobLev_apply (j : ℕ) (y : Fc Fq F Ω (lev j)) :
    frobLev Fq F Ω hk j y = (frobF (isConstExt_Fc Fq F Ω hk (lev j)) y : Ω) := rfl

theorem frobLev_coe (j : ℕ) {c : Ω} (hc : c ∈ Lc Fq Ω (lev j)) :
    frobLev Fq F Ω hk j ⟨c, mem_Fc_of_mem_Lc hc⟩ = c ^ Fintype.card Fq := by
  show ((frobF (isConstExt_Fc Fq F Ω hk (lev j))
    (algebraMap (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) ⟨c, hc⟩) : Fc Fq F Ω (lev j)) : Ω) = _
  rw [frobF_algebraMap_L, coe_algebraMap_LF, frobL, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    SubmonoidClass.coe_pow]

theorem frobLev_compat (i j : ℕ) (h : Kc Fq F Ω i ≤ Kc Fq F Ω j) :
    frobLev Fq F Ω hk i = (frobLev Fq F Ω hk j).comp (Subalgebra.inclusion h) := by
  have hij : lev i ∣ lev j := lev_dvd_lev (le_of_Kc_le Fq F Ω hk h)
  refine AlgHom.coe_ringHom_injective (ringHom_ext_of_constExt (isConstExt_Fc Fq F Ω hk (lev i))
    (fun a => ?_) (fun l => ?_))
  · exact ((frobLev Fq F Ω hk i).commutes a).trans
      (((frobLev Fq F Ω hk j).comp (Subalgebra.inclusion h)).commutes a).symm
  · have e1 : (frobLev Fq F Ω hk i : Kc Fq F Ω i →+* Ω)
        (algebraMap (Lc Fq Ω (lev i)) (Fc Fq F Ω (lev i)) l) = (l : Ω) ^ Fintype.card Fq :=
      frobLev_coe Fq F Ω hk i l.2
    have e2 : ((frobLev Fq F Ω hk j).comp (Subalgebra.inclusion h) : Kc Fq F Ω i →+* Ω)
        (algebraMap (Lc Fq Ω (lev i)) (Fc Fq F Ω (lev i)) l) = (l : Ω) ^ Fintype.card Fq :=
      frobLev_coe Fq F Ω hk j (Lc_le hij l.2)
    exact e1.trans e2.symm

/-- The glued Frobenius `F-bar → Ω`. -/
noncomputable def sig0 : (Fbar Fq F Ω).toSubalgebra →ₐ[F] Ω :=
  Subalgebra.iSupLift (Kc Fq F Ω) (dir_Kc Fq F Ω) (frobLev Fq F Ω hk) (frobLev_compat Fq F Ω hk) _
    (Fbar_le_iSup Fq F Ω)

theorem sig0_of_mem (y : (Fbar Fq F Ω).toSubalgebra) {j : ℕ} (hy : (y : Ω) ∈ Kc Fq F Ω j) :
    sig0 Fq F Ω hk y = frobLev Fq F Ω hk j ⟨y, hy⟩ :=
  Subalgebra.iSupLift_of_mem (Kc Fq F Ω) y hy

theorem sig0_mem (y : (Fbar Fq F Ω).toSubalgebra) : sig0 Fq F Ω hk y ∈ (Fbar Fq F Ω).toSubalgebra := by
  obtain ⟨j, hj⟩ := exists_lev_of_mem_Fbar y.2
  rw [sig0_of_mem Fq F Ω hk y hj]
  exact Fc_le_Fbar Fq F Ω (lev j) (frobF (isConstExt_Fc Fq F Ω hk (lev j)) ⟨y, hj⟩).2

/-- `σ` as an `F`-algebra endomorphism of `F-bar`. -/
noncomputable def sig1 : Fbar Fq F Ω →ₐ[F] Fbar Fq F Ω :=
  (sig0 Fq F Ω hk).codRestrict (Fbar Fq F Ω).toSubalgebra (sig0_mem Fq F Ω hk)

theorem sig1_surjective : Function.Surjective (sig1 Fq F Ω hk) := by
  intro z
  obtain ⟨j, hj⟩ := exists_lev_of_mem_Fbar z.2
  let w := (frobF (isConstExt_Fc Fq F Ω hk (lev j))).symm ⟨z, hj⟩
  refine ⟨⟨w, Fc_le_Fbar Fq F Ω (lev j) w.2⟩, Subtype.ext ?_⟩
  show sig0 Fq F Ω hk ⟨w, Fc_le_Fbar Fq F Ω (lev j) w.2⟩ = z
  rw [sig0_of_mem Fq F Ω hk _ (j := j) w.2]
  show ((frobF (isConstExt_Fc Fq F Ω hk (lev j)) w : Fc Fq F Ω (lev j)) : Ω) = z
  rw [AlgEquiv.apply_symm_apply]

/-- **The arithmetic Frobenius** `σ` of `F-bar / F`: `frobF` on every level, `c ↦ c ^ q` on `k-bar`. -/
noncomputable def sig : Fbar Fq F Ω ≃ₐ[F] Fbar Fq F Ω :=
  AlgEquiv.ofBijective (sig1 Fq F Ω hk)
    ⟨(sig1 Fq F Ω hk : Fbar Fq F Ω →+* Fbar Fq F Ω).injective, sig1_surjective Fq F Ω hk⟩

theorem coe_sig_of_mem (y : Fbar Fq F Ω) {j : ℕ} (hy : (y : Ω) ∈ Fc Fq F Ω (lev j)) :
    ((sig Fq F Ω hk y : Fbar Fq F Ω) : Ω) = (frobF (isConstExt_Fc Fq F Ω hk (lev j)) ⟨y, hy⟩ : Ω) :=
  sig0_of_mem Fq F Ω hk y hy

theorem sig_algebraMap_kbar (c : kbar Fq Ω) :
    sig Fq F Ω hk (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) =
      algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c ^ Fintype.card Fq := by
  obtain ⟨j, hj⟩ := exists_lev_of_mem_kbar c.2
  apply Subtype.ext
  rw [coe_sig_of_mem Fq F Ω hk _ (j := j) (mem_Fc_of_mem_Lc hj), SubmonoidClass.coe_pow]
  exact frobLev_coe Fq F Ω hk j hj

end Sig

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

/-- **The relative Frobenius** `Φ = σ⁻¹ ∘ (·)^q`, a `k-bar`-algebra endomorphism of `F-bar`. -/
noncomputable def Phi : Fbar Fq F Ω →ₐ[kbar Fq Ω] Fbar Fq F Ω where
  toRingHom := ((sig Fq F Ω hk).symm : Fbar Fq F Ω →+* Fbar Fq F Ω).comp
    (FiniteField.frobeniusAlgHom Fq (Fbar Fq F Ω) : Fbar Fq F Ω →+* Fbar Fq F Ω)
  commutes' c := by
    show (sig Fq F Ω hk).symm (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c ^ Fintype.card Fq) = _
    rw [← sig_algebraMap_kbar Fq F Ω hk, AlgEquiv.symm_apply_apply]

theorem Phi_apply (z : Fbar Fq F Ω) : Phi Fq F Ω hk z = (sig Fq F Ω hk).symm (z ^ Fintype.card Fq) := rfl

theorem Phi_apply' (z : Fbar Fq F Ω) : Phi Fq F Ω hk z = (sig Fq F Ω hk).symm z ^ Fintype.card Fq := by
  rw [Phi_apply, map_pow]

theorem Phi_algebraMap_F (a : F) :
    Phi Fq F Ω hk (algebraMap F (Fbar Fq F Ω) a) = algebraMap F (Fbar Fq F Ω) a ^ Fintype.card Fq := by
  rw [Phi_apply, ← map_pow, AlgEquiv.commutes]

theorem Phi_xbar : Phi Fq F Ω hk (xbar Fq F Ω) = xbar Fq F Ω ^ Fintype.card Fq :=
  Phi_algebraMap_F Fq F Ω hk (RR.xF Fq F)

theorem Phi_injective : Function.Injective (Phi Fq F Ω hk) :=
  (Phi Fq F Ω hk : Fbar Fq F Ω →+* Fbar Fq F Ω).injective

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

end Transport

section SigPl

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

theorem sig_kbar (c : kbar Fq Ω) :
    sig Fq F Ω hk (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) =
      algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (frK Fq Ω c) := by
  rw [sig_algebraMap_kbar, frK_apply, map_pow]

theorem sigsymm_kbar (c : kbar Fq Ω) :
    (sig Fq F Ω hk).symm (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) =
      algebraMap (kbar Fq Ω) (Fbar Fq F Ω) ((frK Fq Ω).symm c) := by
  rw [AlgEquiv.symm_apply_eq, sig_kbar, RingEquiv.apply_symm_apply]

theorem sig_xbar : sig Fq F Ω hk (xbar Fq F Ω) = xbar Fq F Ω := AlgEquiv.commutes _ _

theorem sigsymm_xbar : (sig Fq F Ω hk).symm (xbar Fq F Ω) = xbar Fq F Ω := AlgEquiv.commutes _ _

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

theorem isIntegral_algFin : letI := algFin h; Algebra.IsIntegral (Rfin Fq F) (Rfin L F') := by
  letI := algFin h; haveI := towerFin h
  exact isIntegral_AA' h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin

theorem isIntegral_algInf : letI := algInf h; Algebra.IsIntegral (Rinf Fq F) (Rinf L F') := by
  letI := algInf h; haveI := towerInf h
  exact isIntegral_AA' h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf

end PairInt

section Cont

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_ThetaSquare_ThetaX0 =====
section

/-!
# Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`

* `pullback_openImm`: the pull-back of a Weil divisor along an open immersion is its restriction;
* `tauX d`, an open immersion, dominant; `pullback_tauX_apply`: `τ_d^* Θ` is the indicator of `τ_d⁻¹ (zTheta)`;
* `exists_eta`: if `τ_d y ∈ W`, then `zTheta = τ_d η'` for some `η' ⤳ y`;
* `exists_sep`: finitely many `K`-points of `Rfin` off a finite set `S` are common zeros of an `s` that has no zero on `S`;
* `normS_mem_eta` (the upper-bound input of the plus-curve trick): if `φ(t) = 0` and some chart point `A` contains `φ`
  but no other zero of `t`, then `Nm(t)` vanishes at the point `η'` with `τ_{c_φ⁻¹} η' = zTheta`. Proof: a minimal prime
  `q ⊆ m_A` of `(Nm t)` has height `≤ 1` (Krull); every closed point of `V(Nm t)` contains a zero of `t`, so it lies on
  `τ⁻¹ W` (if that zero is `φ`, `mem_transl_W`) or on `V(Nm s)` (`s` vanishing at the other zeros, none on `A`); by
  Jacobson `q ∈ τ⁻¹ W`, and `coheight zTheta = 1` forces `τ q = zTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section General

open CategoryTheory AlgebraicGeometry

variable {U C : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U] [IsIntegral C] [IsLocallyNoetherian C]
  [∀ y : C, UniqueFactorizationMonoid (C.presheaf.stalk y)] (ι : U ⟶ C) [IsOpenImmersion ι] [IsDominant ι]

/-- **Pull-back along an open immersion is restriction**: `(ι^* D)(x) = D(ι x)`. -/
lemma pullback_openImm {D : AlgebraicCycle C ℤ} (hD : D ∈ weilDivisors C) (x : U) :
    JacDivisors.pullback ι D x = D (ι x) := by
  obtain ⟨-, V, -, hxV, hDV⟩ := isLocEq_locEq hD (ι x)
  rw [pullback_apply ι hD, ord_ffMap_openImm, hDV (ι x) hxV, div_apply]

end General

section ThetaX0

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end ThetaX0

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacSymB_Ker2 =====
section

/-!
# S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`

For a `k`-point `symPt a` of `Sym^g X` with maximal ideal `M`, and `K_n = ⋂_{ψ ∈ a} (ker ψ)^n`, the kernel of
`Sym^g B → Sym^g (B / K_n)` lies in `M^2` for `n` large (radical + Artin-Rees for the finite module `X^g`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Ker2

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

omit [IsDomain B] in
open scoped Classical in
/-- **Step (i).** Functions on `Sym^g X` vanishing on the `n`-th fibre neighbourhood lie in `M^2`, `n` large. -/
theorem exists_ker_symMap_le_sq (a : Fin g → (B →ₐ[k] k)) :
    ∃ n : ℕ, RingHom.ker (symMap (g := g)
      (Ideal.Quotient.mkₐ k (⨅ ψ ∈ Finset.univ.image a, RingHom.ker ψ ^ n))) ≤ RingHom.ker (symPt a) ^ 2 := by
  classical
  obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (span_inc_le_radical a)
    (IsNoetherian.noetherian _)
  obtain ⟨c, hc⟩ := exists_artinRees (RingHom.ker (symPt a))
  refine ⟨r * (c + 2), fun s hs => hc s ?_⟩
  set K : Ideal B := ⨅ ψ ∈ Finset.univ.image a, RingHom.ker ψ ^ (r * (c + 2))
  have h1 : (s : XPow k B g) ∈ RingHom.ker (xMap (g := g) (Ideal.Quotient.mkₐ k K)) := by
    rw [RingHom.mem_ker] at hs ⊢
    exact congrArg Subtype.val hs
  have h2 := ker_xMap_le _ (Ideal.Quotient.mkₐ_surjective k K) h1
  have hK : RingHom.ker (Ideal.Quotient.mkₐ k K) = K := by
    ext x
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rw [hK] at h2
  refine (?_ : Ideal.span (⋃ l : Fin g, inc l '' (K : Set B)) ≤ _) h2
  rw [Ideal.span_le]
  intro t ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨l, j, hj, rfl⟩ := ht
  have hjJ := iInf_pow_le_pow_iInf (k := k) (Finset.univ.image a) (r * (c + 2)) hj
  have hmap : Ideal.map (inc (k := k) l) ((⨅ ψ ∈ Finset.univ.image a, RingHom.ker ψ) ^ (r * (c + 2))) ≤
      Ideal.span (⋃ l : Fin g, inc l '' ((⨅ ψ ∈ Finset.univ.image a, RingHom.ker ψ : Ideal B) : Set B)) ^
        (r * (c + 2)) := by
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    rw [Ideal.map_le_iff_le_comap]
    intro j' hj'
    exact Ideal.subset_span (Set.mem_iUnion.2 ⟨l, j', hj', rfl⟩)
  have h3 := hmap (Ideal.mem_map_of_mem _ hjJ)
  rw [pow_mul] at h3
  rw [SetLike.mem_coe, Ideal.map_pow]
  exact Ideal.pow_right_mono hr _ h3

end Ker2

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_Sym =====
section

/-!
# S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`

* `algebraMap_generic`, **`cpull_eq_pullback`**: for a dominant map, `cpull` is `JacDivisors.pullback`;
* `negJ = (𝟙 J)⁻¹` (the inverse map), `comp_negJ : φ ≫ negJ = φ⁻¹`;
* `DTh P0 x0 := τ_{x0}^* Θ + (negJ ≫ τ_{x0})^* Θ`: Weil (`DTh_mem`), effective (`DTh_nonneg`);
* `avoid_DTh`: every homomorphism avoids `DTh P0 x0` when `x0 ∉ W`;
* **`cpull_DTh`**: `φ^* D' = (φ ≫ τ_{x0})^* Θ + (φ⁻¹ ≫ τ_{x0})^* Θ`;
* **`cpull_inv_DTh`**: `(φ⁻¹)^* D' = φ^* D'` (exact symmetry).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (φ : C ⟶ Y) [IsDominant φ]

/-- For a dominant map, the Cartier pull-back is the pull-back of `JacDivisors`. -/
lemma cpull_eq_pullback {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid φ D) :
    cpull φ D = JacDivisors.pullback φ D := by
  ext x
  obtain ⟨hg, V, hV, hxV, hDV⟩ := isLocEq_locEq hD (φ x)
  have hloc : IsLocEq D (φ x) (locEq D (φ x)) := ⟨hg, V, hV, hxV, hDV⟩
  obtain ⟨ug, -, hg'⟩ := exists_unit_of_isLocEq φ hA hloc
  rw [cpull_eq_of φ hD hA hloc, pullback_eq_div_of φ hD hg hV hDV hxV, div_apply, ← hg', fpull_algebraMap,
    ffMap_algebraMap φ (genericPoint C) ug, algebraMap_generic]

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Good =====
section

/-!
# S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `IsSat n i B`: `B` contains the `i`-th line through each of its `K`-points; `isSat_iUnion`, `isSat_empty`;
* `ConstAlong n i φ`: `φ` is constant along the `i`-th lines; `isSat_preimage`, closure under `≫`, `*`, `⁻¹`,
  constants, `psiE`, `epsS := psiE · x0`;
* `ne_univ_of_compl`: finitely many closed sets with nonempty complements do not cover an irreducible space;
* `exists_ne_place`: every place has a different one;
* **`bad P0 n β i x0 cK c2 A`** `= ⋃ badC`: `e_S(p) ∉ Ogood` (all `S`), `p_k = A l` (`k ≠ i`), `p_k = p_k'`
  (`k ≠ k'`, both `≠ i`), in Abel-Jacobi coordinates; **`isClosed_bad`**, **`isSat_bad`**, **`bad_ne_univ`** (when
  `x0 ∈ Ogood`), **`of_not_mem_bad`** (the three conditions at a good `K`-point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Every place has a different one. -/
theorem exists_ne_place (Q : Place K F) : ∃ Q' : Place K F, Q' ≠ Q := by
  rcases Q with Q | Q
  · obtain ⟨v⟩ := PlacesK.nonempty_infPlace K F
    exact ⟨Sum.inr v, Sum.inr_ne_inl⟩
  · obtain ⟨v⟩ := nonempty_finPlaceK (K := K) (F := F)
    exact ⟨Sum.inl v, Sum.inl_ne_inr⟩

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_BrSig =====
section

/-!
# S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions

* `sig_incF`: on a level, `σ` is the level Frobenius `frobF`;
* `plE_contB`: `frob⁻¹ (contB j P) = contB j (σ⁻¹ P)`;
* `psiD_actD`, **`Psi_piBar`**: `Ψ ∘ π = σ_* ∘ Ψ` on `Pic(X-bar)`; `Psi_symm_sigPic`, `Psi0Equiv_piBar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places ZetaSB RamanujanPetersson.JacComplete

section BrSig

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- On a level, `σ` is the level Frobenius. -/
theorem sig_incF (j : ℕ) (f : Fc Fq F Ω (lev j)) :
    sig Fq F Ω hk (incF Fq F Ω j f) = incF Fq F Ω j (frobF (isConstExt_Fc Fq F Ω hk (lev j)) f) := by
  have hy : ((incF Fq F Ω j f : Fbar Fq F Ω) : Ω) ∈ Fc Fq F Ω (lev j) := by
    rw [coe_incF]; exact f.2
  have he : (⟨((incF Fq F Ω j f : Fbar Fq F Ω) : Ω), hy⟩ : Fc Fq F Ω (lev j)) = f :=
    Subtype.ext (coe_incF Fq F Ω j f)
  apply Subtype.ext
  rw [coe_sig_of_mem Fq F Ω hk _ hy, he, coe_incF]

end BrSig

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

/-- The full constant field `k'` of `E`, as a type. -/
abbrev Kc : Type := constField Fq E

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
/-- An element of `π₁^geo` stabilising a boundary prime lies in its inertia. -/
theorem stab_S3 {Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))}
    (hQ : IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q) {u : Pi1 (Places.Rfin Fq F) F}
    (hu : u ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) (huQ : u • Q = Q) : u ∈ Inert Q := by
  haveI : Q.IsPrime := hQ.1
  obtain ⟨hfin, hcard⟩ := CP4a.good_inf hq Q hQ
  haveI := hfin
  exact stab_mem_inertia he (CP4a.exists_zeta_level he) hcard (by rw [← hq]; exact hu) huQ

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

/-- `K_U(E) ≃ₐ[E] K_U`. -/
def jE [FiniteDimensional K E] : maxUnram A E ≃ₐ[E] IntermediateField.extendScalars hE :=
  (IntermediateField.equivMap (maxUnram A E) (ιE K E : AlgebraicClosure E →ₐ[E] AlgebraicClosure K)).trans
    (IntermediateField.equivOfEq (map_maxUnram A K E hE))

end Pi1Sub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtAsm =====
section

/-!
# S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`

* `pow_pow_fix`, `coe_algebraMap_kc`, `toStar_algebraMap_ptA`, `algebraMap_rfixE_fq`: compatibilities;
* `rfixHomEquiv`, `card_fixed_rfin_eq`: `k_E`-points of `R_E` = normalized `Fr`-fixed points of `rfixE`;
* `card_rfin_eq_sum`: `#R_E(k_E) = Σ_{u ∈ S} #{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}` for the `F_{q^m}`-points `S` of `U`
  (normalized by `ιS` on `𝔽_q`) and normalized Frobenius elements `F_u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtAsm

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {K : Type} [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

theorem coe_algebraMap_kc (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] (c : Fq) :
    (((algebraMap Fq (Kc Fq E) c : Kc Fq E) : E) : AlgebraicClosure K) =
      algebraMap K (AlgebraicClosure K) (algebraMap Fq K c) := by
  have h1 : ((algebraMap Fq (Kc Fq E) c : Kc Fq E) : E) = algebraMap K E (algebraMap Fq K c) := by
    rw [← IsScalarTower.algebraMap_apply Fq K E]
    rfl
  rw [h1]
  rfl

end PtAsm

section Main

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_H2 =====
section

/-!
# S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius

From a `ResHyp` (E4S): `h2Equiv : H²(K(M)) ≃ M_Γ` (`topEquiv`, then `coinvRes` = `(cokResEquiv ⊗ 1)_{Gf}`, then
`coinvG`), and `h2Equiv_frob`: it carries the cone Frobenius `frobH2K` to `frobH2c ψ c` (`c • ρ(ψ)` on `M_Γ`) under
the twist hypothesis `hTW` of `cokResEquiv_frob`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation TensorProduct

section H2

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

/-- `cokResEquiv` as an intertwining map. -/
def resI : IntertwiningMap (cokRep (d1I Λ π Γ I hπ)) (rRepΓ π Γ) :=
  ⟨(H.cokResEquiv hπ).toLinearMap, fun g => LinearMap.ext fun y => H.cokResEquiv_equiv hπ g y⟩

/-- Its inverse as an intertwining map. -/
def resIinv : IntertwiningMap (rRepΓ π Γ) (cokRep (d1I Λ π Γ I hπ)) :=
  ⟨(H.cokResEquiv hπ).symm.toLinearMap, fun g => LinearMap.ext fun y => by
    apply (H.cokResEquiv hπ).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [H.cokResEquiv_equiv hπ g, LinearEquiv.apply_symm_apply]⟩

/-- `(C ⊗ M)_{Gf} ≃ (A_Γ ⊗ M)_{Gf}`. -/
def coinvRes : Coinvariants ((cokRep (d1I Λ π Γ I hπ)).tprod τ) ≃ₗ[Λ] Coinvariants ((rRepΓ π Γ).tprod τ) :=
  LinearEquiv.ofLinearMap (Coinvariants.map _ _ ((H.resI hπ).rTensor τ))
    (Coinvariants.map _ _ ((H.resIinv hπ).rTensor τ))
    (Coinvariants.hom_ext (TensorProduct.ext' fun y m => by
      show Coinvariants.mk _ ((H.cokResEquiv hπ) ((H.cokResEquiv hπ).symm y) ⊗ₜ m) = Coinvariants.mk _ (y ⊗ₜ m)
      rw [LinearEquiv.apply_symm_apply]))
    (Coinvariants.hom_ext (TensorProduct.ext' fun y m => by
      show Coinvariants.mk _ ((H.cokResEquiv hπ).symm ((H.cokResEquiv hπ) y) ⊗ₜ m) = Coinvariants.mk _ (y ⊗ₜ m)
      rw [LinearEquiv.symm_apply_apply]))

theorem coinvRes_mk (y : ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ⧸ LinearMap.range (d1I Λ π Γ I hπ).toLinearMap)
    (m : M) : H.coinvRes hπ τ (Coinvariants.mk _ (y ⊗ₜ m)) = Coinvariants.mk _ (H.cokResEquiv hπ y ⊗ₜ m) := rfl

end ResHyp

end H2

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Tot =====
section

/-!
# S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius

Given a `ResHyp` `H` (E4S), `H.cokResEquiv : H²K(PC) = coker d¹ ≃ A_Γ = Λ[Gf]_Γ` carries
* the block projection `h2PB ω` to `eBΓ ω` (`eB ω` on `A_Γ`): `cok_h2PB` (via `h2PB_Psi`, checked on `resQ`);
* the twisted Frobenius `h2Op γ ψ^m` to `rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m`: `cokE_h2R`, `h2Op_eq`, `frobH2K_pow`,
  `cokE_frob_pow` (under the hypotheses of `cokResEquiv_frob`; `cokE` = `cokResEquiv` on `H2K`);
* headline `trace_h2_tot`: `Tr(h2PB ω ∘ h2Op γ ψ^m | H²K(PC)) = Tr(eBΓ ω ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Tot

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (H : ResHyp Λ π Γ I)

section Op

variable (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (c : Λ)
  (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
  (ht : Function.Bijective t)
  (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
    (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (H.sg s)) =
      c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (H.sg (t s)))

/-- `cokResEquiv` with domain `H2K` of the total cone. -/
def cokE : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ) ≃ₗ[Λ] AΓ (Λ := Λ) π Γ := H.cokResEquiv hπ

theorem cokE_h2PB (ω : Blk (Γ.map π)) (y : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :
    cokE hπ H (h2PB Λ π Γ I hπ ω y) = eBΓ Λ π Γ ω (cokE hπ H y) :=
  cok_h2PB hπ H ω y

theorem cokE_h2R (y : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :
    cokE hπ H (h2R Λ π Γ I hπ γ y) = rRepΓ π Γ γ⁻¹ (cokE hπ H y) := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact H.cokResEquiv_equiv hπ γ⁻¹ (Submodule.Quotient.mk e)

include hD ht hTW in
theorem cokE_frob (y : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :
    cokE hπ H (frobH2K (regRep Λ π) Γ I ψ t h (isOpen_regRep_ker π hπ) hI y) = (c • lftΓ π Γ ψ) (cokE hπ H y) := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact H.cokResEquiv_frob hπ ψ t h hI c hD ht hTW e

end Op

end Tot

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv2 =====
section

/-!
# S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms

* `subalgEquiv`: a field isomorphism `φ : L1 ≃+* L2` restricts to subalgebras `S1 ⊆ L1`, `S2 ⊆ L2` with
  `x ∈ S1 ↔ φ x ∈ S2`.
* `valuation_comap_equiv`: valuations of Dedekind domains are transported along a ring isomorphism compatible with a
  field isomorphism of the fraction fields.
* `isIntegral_iff_mem_Rinf`: in a constant field extension `F'/F`, `x ∈ F'` is integral over `Rinf(F)` iff it is
  integral over `O_∞(L)` (the analogue of `Kummer.isIntegral_iff_mem_Rfin`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section SubalgEquiv

end SubalgEquiv

section ValTransport

end ValTransport

section RinfConst

open PicDescent Places

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

/-- In a constant field extension `F'/F`, the integral closure of `Rinf(F)` in `F'` is `Rinf(F')`. -/
theorem isIntegral_iff_mem_Rinf (h : RR.IsConstExt Fq F L F' c) (x : F') :
    IsIntegral (Rinf Fq F) x ↔ IsIntegral (Oinf L) x := by
  constructor
  · intro hx
    letI := algInf h
    haveI := towerInf h
    refine isIntegral_of_forall_algebraMap (A := Rinf Fq F) (fun a => ?_) hx
    rw [IsScalarTower.algebraMap_apply (Rinf Fq F) (Rinf L F') F']
    exact (algebraMap (Rinf Fq F) (Rinf L F') a).2
  · intro hx
    letI := algInf h
    haveI := towerInf h
    haveI := isIntegral_AA' h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf
    exact (Algebra.IsIntegral.isIntegral (R := Rinf Fq F) (⟨x, hx⟩ : Rinf L F')).algebraMap

end RinfConst

end

end Lefschetz
end RamanujanPetersson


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

/-- The lower ramification group `G_{Q,u}` as a subgroup of `G`. -/
def lowerQ (Q : HeightOneSpectrum (Rinf Fq L)) (u : ℕ) : Subgroup G :=
  letI := actRinf Fq K L G
  ((locQ Fq K L G Q).ramFn.lower u).map (Q.asIdeal.inertia G).subtype

/-- `W_Q(j) = G_{Q,j+1}` as a finset. -/
def WQ (Q : HeightOneSpectrum (Rinf Fq L)) (j : ℕ) : Finset G :=
  Finset.univ.filter (· ∈ lowerQ Fq K L G Q (j + 1))

theorem toNat_ramFn_i (Q : HeightOneSpectrum (Rinf Fq L)) :
    letI := actRinf Fq K L G
    ∀ τ : Q.asIdeal.inertia G, ((locQ Fq K L G Q).ramFn.i τ).toNat = iQ L (τ : G) Q :=
  fun _ => rfl

theorem one_le_iQ (Q : HeightOneSpectrum (Rinf Fq L)) {σ : G} (hσ1 : σ ≠ 1) :
    letI := actRinf Fq K L G
    σ ∈ Q.asIdeal.inertia G → 1 ≤ iQ L σ Q := by
  letI := actRinf Fq K L G
  intro hI
  have hx1 : (⟨σ, hI⟩ : Q.asIdeal.inertia G) ≠ 1 := fun h => hσ1 (congrArg Subtype.val h)
  obtain ⟨n, hn1, hn⟩ := (locQ Fq K L G Q).ramFn.exists_i_eq hx1
  rw [← toNat_ramFn_i Fq K L G Q ⟨σ, hI⟩, hn, ENat.toNat_natCast]
  exact hn1

/-- In characteristic `p` the groups `G_{Q,u}`, `u ≥ 1`, have order prime to every prime `l ≠ p`. -/
theorem not_dvd_card_lowerQ {p : ℕ} [Fact p.Prime] [CharP L p] (Q : HeightOneSpectrum (Rinf Fq L)) {u : ℕ}
    (hu : 1 ≤ u) {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) : ¬ l ∣ Nat.card (lowerQ Fq K L G Q u) := by
  letI := actRinf Fq K L G
  rw [lowerQ, Subgroup.card_map_of_injective (Q.asIdeal.inertia G).subtype_injective]
  exact not_dvd_card_lower (locQ Fq K L G Q) hu hl hlp

end PhiW

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_SWB =====
section

/-!
# S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor

For `ι : G →* Gf` injective and a representation `τ` of `Gf` on a finite-dimensional `M` over a field in which the
orders of the wild groups `ι(G_{Q,j+1})` are invertible: **`card_mul_swanQ`**:
`|I_Q| Sw_Q(τ ∘ ι) = Σ_{j < J} |W_Q(j)| (dim M - dim M_{ι W_Q(j)})`, with `Sw_Q` S4-Swan's `RamFn.swan` of `locQ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical Module

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section SWB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {Gf : Type*} [Group Gf] [Fintype Gf]
  (ι : G →* Gf) (τ : Representation k Gf M)

theorem finrank_fixd_lowerQ (Q : HeightOneSpectrum (Rinf Fq L)) (j : ℕ) :
    letI := actRinf Fq K L G
    finrank k (Swan.fixd ((τ.comp ι).comp (Q.asIdeal.inertia G).subtype)
      ((locQ Fq K L G Q).ramFn.lower (j + 1))) =
      finrank k (Representation.invariants (τ.comp ((lowerQ Fq K L G Q (j + 1)).map ι).subtype)) := by
  letI := actRinf Fq K L G
  have h := invariants_comp_map τ (ι.comp (Q.asIdeal.inertia G).subtype)
    ((locQ Fq K L G Q).ramFn.lower (j + 1))
  rw [← Subgroup.map_map] at h
  exact congrArg (fun S : Submodule k M => finrank k S) h

end SWB

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Cov =====
section

/-!
# S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)

`M` finite Galois over `K = RatFunc 𝔽_q`, `G = Gal(M/K)`:
* `rfinEquiv`: `R_fin(M) ≃ O_M` (the integral closure of `R_fin(K)` in `M` used by S4-Lefschetz), `G`-equivariant
  (`rfinEquiv_smul`);
* `hun_rfin`: every prime of `R_fin(M)` has trivial inertia if `M` is unramified over `R_fin(K)`;
  **`hfin_of_unram`** (O4u): the `hfin` hypothesis of `chiPC_eq_Phi_of`;
* `iotaG`: `Gal(M/K) →* Gf` with `iotaG (resPt σ) = π σ` (O8b), injective; surjective if `π` is.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz

section Cov

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))) [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

variable {M} (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

variable {Gf : Type} [Group Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)

/-- **O8b**: `Gal(M/K) → Gf` induced by `π`. -/
def iotaG : (M ≃ₐ[RatFunc Fq] M) →* Gf where
  toFun g := π (Function.surjInv (resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU) g)
  map_one' := by
    rw [← map_one π]
    exact pi_eq_of_resPt_eq Fq hMU π hπM (by
      rw [Function.surjInv_eq (resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU), map_one])
  map_mul' g h := by
    rw [← map_mul π]
    exact pi_eq_of_resPt_eq Fq hMU π hπM (by
      rw [map_mul, Function.surjInv_eq (resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU),
        Function.surjInv_eq (resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU),
        Function.surjInv_eq (resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU)])

theorem iotaG_resPt (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    iotaG Fq hMU π hπM (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU σ) = π σ :=
  pi_eq_of_resPt_eq Fq hMU π hπM
    (Function.surjInv_eq (resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU) _)

end Cov

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_GosSw =====
section

/-!
# S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count

For the Artin-Schreier field `M_f` of `f ∈ 𝔽_q[T]` (`π = asPi`): **`val_asPi`** (the AS value of the cover is `asVal`),
**`iotaG_asPi`** (`iotaG = id`), **`swanQ_as`** (Swan conductor at `∞` of any representation: `N · cod`),
`invCardAs` (`|Gal(M_f/K)|` invertible in `𝔽_l`) and the arithmetic step `count_alg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

set_option warn.classDefReducibility false in
/-- `|Gal(M_f/K)|` is invertible in `𝔽_l`. -/
def invCardAs {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (l : ℕ) [Fact (l ^ 1).Prime] (hlq : ¬ l ∣ Fintype.card Fq) :
    Invertible ((Fintype.card (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) : ℕ) : ZMod (l ^ 1)) := by
  have hcard : Fintype.card (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) = Fintype.card Fq :=
    Fintype.card_of_bijective (h.val_bijective (Classical.choice (nonempty_infPlace Fq (asMf Fq f))))
  have hne : ((Fintype.card (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) : ℕ) : ZMod (l ^ 1)) ≠ 0 := by
    rw [hcard, Ne, ZMod.natCast_eq_zero_iff, pow_one]
    exact hlq
  exact invertibleOfNonzero hne

end AS

end RamanujanPetersson.EtOrth

end

end


