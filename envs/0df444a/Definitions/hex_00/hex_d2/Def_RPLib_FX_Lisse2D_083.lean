-- Prove2me | Definitions.hex_00.hex_d2.Def_RPLib_FX_Lisse2D_083
-- name    : RPLib_FX_Lisse2D_083
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:58:13.318355+00:00
-- url     : https://prove2.me/theorems/00d24322-ffa4-5be5-b8fd-c8c2c1c0b606
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 083
-- statement:
--   File 083 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_PicDescent_D4c`: S4-PicDescent, part D4c: conorm of divisors and the Galois action
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
--   * `S4.Def_RP_Cone_Exist`: S4-PD (4), E4X part 2: existence of global characters with prescribed residues
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
--   * `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_bc.hex_91.Def_RPLib_FX_Lisse2D_080
import Definitions.hex_65.hex_08.Def_RPLib_FX_Lisse2D_081

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 083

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
* `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_PicDescent_D4c`: S4-PicDescent, part D4c: conorm of divisors and the Galois action
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `S4.Def_RP_Cone_Exist`: S4-PD (4), E4X part 2: existence of global characters with prescribed residues
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
* `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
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

end PointCount

section FunctionFieldCount

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `N_m = Σ_{deg P ∣ m} deg P` (`0` for `m = 0`). -/
def numPoints (m : ℕ) : ℕ :=
  if hm : m = 0 then 0 else ∑ P ∈ (finite_place_deg_dvd Fq F hm).toFinset, P.deg

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- `N_m = #Hom_Fq(Rfin, L) + #Hom_Fq(Rinf, L)` for `L` of degree `m` over `Fq`. -/
theorem numPoints_eq_card_algHom :
    numPoints Fq F (finrank Fq L) = Nat.card (Rfin Fq F →ₐ[Fq] L) + Nat.card (Rinf Fq F →ₐ[Fq] L) := by
  classical
  have : Module.Finite Fq L := Module.Finite.of_finite
  have hm : finrank Fq L ≠ 0 := (Module.finrank_pos (R := Fq) (M := L)).ne'
  rw [card_algHom_Rfin, card_algHom_Rinf, numPoints, dif_neg hm]
  have hsplit : (finite_place_deg_dvd Fq F hm).toFinset =
      ((finite_deg_dvd_of Fq (fun N hN => X_pow_ne_self Fq F hN) hm).toFinset.map Function.Embedding.inl).disjUnion
      ((finite_deg_dvd_of Fq (fun N hN => piInf_pow_ne_self Fq F hN) hm).toFinset.map Function.Embedding.inr)
      (by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨b, -, hb⟩ := Finset.mem_map.mp h2
        exact Sum.inr_ne_inl hb) := by
    ext P
    rcases P with P | P <;> simp
  rw [hsplit, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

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

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem ell_ge (m : ℕ) :
    Fintype.card (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) * (m + 1) ≤
      (ffData Fq F).ell (m • poleB Fq F + poleC Fq F) := by
  have := Data.finite_LD (ffData_axioms0 (Fq := Fq) (F := F)) (m • poleB Fq F + poleC Fq F)
  have : Module.Finite Fq ((ffData Fq F).LD (m • poleB Fq F + poleC Fq F)) := Module.Finite.of_finite
  rw [← finrank_dom, Data.ell]
  exact LinearMap.finrank_le_finrank_of_injective (f := (Phi Fq F m).codRestrict _ (Phi_mem m))
    fun p q h => Phi_injective m (congrArg Subtype.val h)

theorem ffData_riemannInput : ∃ B : Places.Divisor Fq F, 0 ≤ B ∧ 0 < (ffData Fq F).degD B ∧
    ∃ C : Places.Divisor Fq F, 0 ≤ C ∧
      ∃ c : ℤ, ∀ n : ℕ, (n : ℤ) * (ffData Fq F).degD B - c ≤ (ffData Fq F).ell (n • B + C) := by
  have := (bas Fq F).index_nonempty
  have hpos : 0 < Fintype.card (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) :=
    Fintype.card_pos
  refine ⟨poleB Fq F, poleB_nonneg, ?_, poleC Fq F, poleC_nonneg, 0, fun n => ?_⟩
  · rw [degD_poleB]; exact_mod_cast hpos
  · rw [degD_poleB]
    have h := ell_ge (Fq := Fq) (F := F) n
    have h' : ((Fintype.card (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) * (n + 1) : ℕ) : ℤ)
        ≤ (ffData Fq F).ell (n • poleB Fq F + poleC Fq F) := by exact_mod_cast h
    push_cast at h'
    nlinarith

/-- **The axioms of the abstract theory hold for function fields.** -/
theorem ffData_axioms : (ffData Fq F).Axioms := ⟨ffData_axioms0, ffData_riemannInput⟩

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem finiteDimensional_LF (D : Places.Divisor Fq F) : FiniteDimensional Fq (LF Fq F D) := by
  have := Data.finite_LD (ffData_axioms0 (Fq := Fq) (F := F)) D
  exact Module.Finite.of_finite

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.SB_GalC =====
section

/-!
# S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`, group `G`, `Hs = Gal(E/F)` as the fixing subgroup of `ι F`):
* `constRes : G →* Aut(k'/Fq)` (restriction to the constant field `k'` of `E`) has range of size `ℓ0 = [k' : Fq]`
  (`card_gal_eq : |G| = ℓ0 |ker|`), and `|Hs| ≤ ℓ0 |Hs ⊓ ker|`;
* the `F`-side count `Σ_{h ∈ Hs} N(h) ≤ |Hs| · N_m(F)` and the `K`-side count `|G| q ^ m ≤ Σ_{g ∈ G} N(g)`;
* `lower_bound_core`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)` when `q ^ m = Q0 ^ 2` is large and `E` has a
  place of degree `ℓ0`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- Frobenius-fixed points of `Rfin F` number at most `N_m(F)`. -/
theorem card_fixed_le_numPoints [Fintype (Places.Rfin Fq F →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq F →ₐ[Fq] L)]
    {m : ℕ} (hm : m ≠ 0) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    (Finset.univ.filter fun w : Places.Rfin Fq F →ₐ[Fq] L => φ.comp w = w).card ≤ Places.numPoints Fq F m := by
  classical
  set s := Finset.univ.filter fun w : Places.Rfin Fq F →ₐ[Fq] L => φ.comp w = w with hs
  have hdeg : ∀ w ∈ s, Places.deg Fq (Places.kerPlace Fq L w) ∣ m := fun w hw => by
    rw [hs, Finset.mem_filter] at hw
    refine deg_kerPlace_dvd L m w fun a => ?_
    rw [← hφ]
    exact congrArg (fun u : Places.Rfin Fq F →ₐ[Fq] L => u a) hw.2
  rw [Finset.card_eq_sum_card_image (Places.kerPlace Fq L)]
  calc ∑ P ∈ s.image (Places.kerPlace Fq L), (s.filter fun w => Places.kerPlace Fq L w = P).card
      ≤ ∑ P ∈ s.image (Places.kerPlace Fq L), Places.deg Fq P := Finset.sum_le_sum fun P _ => by
        calc _ ≤ (Finset.univ.filter fun y : Places.Rfin Fq F →ₐ[Fq] L => Places.kerPlace Fq L y = P).card :=
              Finset.card_le_card fun y hy => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
          _ = Nat.card {y : Places.Rfin Fq F →ₐ[Fq] L // Places.kerPlace Fq L y = P} := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          _ ≤ Places.deg Fq P := by rw [Places.card_fiber]; split_ifs <;> simp
    _ = ∑ P ∈ ((s.image (Places.kerPlace Fq L)).map Function.Embedding.inl : Finset (Places.Place Fq F)),
          Places.Place.deg P := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ P ∈ (Places.finite_place_deg_dvd Fq F hm).toFinset, Places.Place.deg P := by
        refine Finset.sum_le_sum_of_subset fun P hP => ?_
        rw [Finset.mem_map] at hP
        obtain ⟨P', hP', rfl⟩ := hP
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP'
        rw [Set.Finite.mem_toFinset]
        exact hdeg w hw
    _ = Places.numPoints Fq F m := by rw [Places.numPoints, dif_neg hm]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_D4b =====
section

/-!
# S4-PicDescent, part D4b: contraction of places for a constant field extension

For `h : RR.IsConstExt Fq F L F' c`: the ring pairs `Rfin(F) → Rfin(F')`, `Rinf(F) → Rinf(F')` (`algFin`, `algInf`,
towers), `contract : Place L F' → Place Fq F`, `ord_contract` (orders agree), the finite fibres `fibre h P`
(`mem_fibre`), `sum_deg_fibre` (`Σ_{P' | P} deg_L P' = deg P`), `exists_contract_eq`,
the Galois action on places `plE h τ` with `contract_plE`, `ord_plE`, `exists_plE_of_contract_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places

section ConstPlaces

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

/-- **Orders agree**: `ord_{P' ∩ F} f = ord_{P'} f`. -/
theorem ord_contract (P' : Place L F') (f : F) : (contract h P').ord f = P'.ord (algebraMap F F' f) := by
  rcases P' with w | w
  · letI := algFin h; haveI := towerFin h
    exact ord_cont h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin w f
  · letI := algInf h; haveI := towerInf h
    exact ord_cont h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf w f

theorem mem_fibre (P : Place Fq F) (P' : Place L F') : P' ∈ fibre h P ↔ contract h P' = P := by
  rcases P with v | v <;> rcases P' with w | w <;>
    simp [fibre, contract, Set.Finite.mem_toFinset]

theorem contract_plE (τ : L ≃ₐ[Fq] L) (P' : Place L F') : contract h (plE h τ P') = contract h P' := by
  rcases P' with w | w
  · letI := algFin h; haveI := towerFin h
    exact congrArg Sum.inl (cont_pullH h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin τ w)
  · letI := algInf h; haveI := towerInf h
    exact congrArg Sum.inr (cont_pullH h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf τ w)

/-- **Transport of orders**: `ord_{τ⁻¹ P'} f = ord_{P'} (gal τ f)`. -/
theorem ord_plE (τ : L ≃ₐ[Fq] L) (P' : Place L F') (f : F') :
    (plE h τ P').ord f = P'.ord (gal h.linearIndependent h.span τ f) := by
  rcases P' with w | w
  · letI := algFin h; haveI := towerFin h
    exact ord_pullH h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin τ w f
  · letI := algInf h; haveI := towerInf h
    exact ord_pullH h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf τ w f

/-- **Transitivity on fibres.** -/
theorem exists_plE_of_contract_eq (P1 P2 : Place L F') (h12 : contract h P1 = contract h P2) :
    ∃ τ : L ≃ₐ[Fq] L, P2 = plE h τ P1 := by
  rcases P1 with w1 | w1 <;> rcases P2 with w2 | w2
  · letI := algFin h; haveI := towerFin h
    obtain ⟨τ, hτ⟩ := exists_pullH_of_cont_eq h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin
      w1 w2 (Sum.inl_injective h12)
    exact ⟨τ, congrArg Sum.inl hτ⟩
  · exact absurd h12 Sum.inl_ne_inr
  · exact absurd h12 Sum.inr_ne_inl
  · letI := algInf h; haveI := towerInf h
    obtain ⟨τ, hτ⟩ := exists_pullH_of_cont_eq h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf
      w1 w2 (Sum.inr_injective h12)
    exact ⟨τ, congrArg Sum.inr hτ⟩

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4c =====
section

/-!
# S4-PicDescent, part D4c: conorm of divisors and the Galois action

For `h : RR.IsConstExt Fq F L F' c`:
* `conorm h : Divisor Fq F →+ Divisor L F'`, `conorm h D P' = D (P' ∩ F)`; `conorm_div` (`ι (div f) = div f'`),
  `deg_conorm` (`deg ι D = deg D`), `conorm_injective`.
* `actD h τ : Divisor L F' ≃+ Divisor L F'`, `(actD τ D) P' = D (τ⁻¹ P')`; `div_gal` (`div (gal τ f) = actD τ (div f)`),
  `actD_conorm` (conorms are invariant), `exists_conorm_eq` (invariant divisors are conorms).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Conorm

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

/-- **Conorm** `ι D (P') = D (P' ∩ F)`. -/
noncomputable def conorm : Divisor Fq F →+ Divisor L F' where
  toFun D := by
    classical
    exact Finsupp.onFinset (D.support.biUnion (fibre h)) (fun P' => D (contract h P')) (fun P' hP' =>
      Finset.mem_biUnion.2 ⟨contract h P', Finsupp.mem_support_iff.2 hP', (mem_fibre h _ _).2 rfl⟩)
  map_zero' := by ext; simp
  map_add' D E := by ext; simp

theorem conorm_apply (D : Divisor Fq F) (P' : Place L F') : conorm h D P' = D (contract h P') := by
  simp [conorm]

theorem conorm_single (P : Place Fq F) (n : ℤ) :
    conorm h (Finsupp.single P n) = ∑ P' ∈ fibre h P, Finsupp.single P' n := by
  classical
  ext P'
  rw [conorm_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases hc : contract h P' = P
  · rw [if_pos ((mem_fibre h P P').2 hc), if_pos hc.symm]
  · rw [if_neg (fun hm => hc ((mem_fibre h P P').1 hm)), if_neg (Ne.symm hc)]

/-- **`deg ι D = deg D`**. -/
theorem deg_conorm (D : Divisor Fq F) : Divisor.deg (conorm h D) = Divisor.deg D := by
  induction D using Finsupp.induction with
  | zero => simp [Divisor.deg]
  | single_add P n D _ _ ih =>
    rw [map_add, Divisor.deg_add, Divisor.deg_add, ih, conorm_single, Divisor.deg_single,
      ← sum_deg_fibre h P]
    have e := map_sum (degHom L F') (fun P' => Finsupp.single P' n) (fibre h P)
    simp only [degHom, AddMonoidHom.mk'_apply, Divisor.deg_single] at e
    rw [e, Nat.cast_sum, Finset.mul_sum]

/-- `Gal(L/Fq)` acting on divisors of `F'`. -/
noncomputable def actD (τ : L ≃ₐ[Fq] L) : Divisor L F' ≃+ Divisor L F' := Finsupp.domCongr (plE h τ).symm

theorem actD_apply (τ : L ≃ₐ[Fq] L) (D : Divisor L F') (P' : Place L F') : actD h τ D P' = D (plE h τ P') := by
  simp [actD]

theorem conorm_injective : Function.Injective (conorm h) := by
  rw [injective_iff_map_eq_zero]
  intro D hD
  ext P
  obtain ⟨P', hP'⟩ := exists_contract_eq h P
  have := DFunLike.congr_fun hD P'
  rw [conorm_apply, hP'] at this
  exact this

end Conorm

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D5 =====
section

/-!
# S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension

For `h : RR.IsConstExt Fq F L F' c` with `constField Fq F = ⊥`, `π = frobL Fq L` the ARITHMETIC Frobenius `x ↦ x ^ q`
of `L / Fq` (review R4), acting on `F' = L ⊗ F` by `frobF h = π ⊗ id`, on divisors by `actD h π` and on classes by
`actPic h π`:
* `conormPic h : Pic Fq F →+ Pic L F'`, `degPic_conormPic` (degree preserved), `actPic_conormPic` (image is fixed);
* `conormPic_injective` (Hilbert 90 for `L / Fq`, `hilbert90_cyclic`);
* `exists_conormPic_eq`: every `π`-fixed class comes from `F` (Hilbert 90 for `F' / F` plus surjectivity of the norm
  `L^× → Fq^×`, i.e. `Br(Fq) = 0`, `exists_pnorm_frob_eq`);
* **`picEquiv h hk : Pic Fq F ≃+ fixedPic h`** (`Pic(F) = Pic(F')^π`) and
  **`pic0Equiv h hk : Pic0 Fq F ≃+ (fixedPic h ⊓ Pic0 L F')`** (`Pic⁰(F) = Pic⁰(F')^π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Toolkit

end Toolkit

section Frob

end Frob

section Descent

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

/-! ### Places and divisors -/

theorem actD_mul (τ1 τ2 : L ≃ₐ[Fq] L) (D : Divisor L F') :
    actD h (τ1 * τ2) D = actD h τ1 (actD h τ2 D) := by
  ext P'
  simp only [actD_apply, plE_plE]

theorem actD_one (D : Divisor L F') : actD h 1 D = D := by
  ext P'
  simp only [actD_apply, plE_one]

/-! ### The Frobenius on `F'` -/

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place)

section RatHom

end RatHom

section Bridge

end Bridge

section Gen

/-- The function field `F` with the coordinate `h` (a type synonym of `F`). -/
def GenF (K : Type*) (F : Type*) (_h : F) : Type _ := F

variable (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] (h : F)

noncomputable instance : Field (GenF K F h) := inferInstanceAs (Field F)

noncomputable instance : Algebra K (GenF K F h) := inferInstanceAs (Algebra K F)

/-- The identification `F ≃ GenF K F h` (the identity map). -/
def genEquiv : F ≃ₐ[K] GenF K F h where
  toFun y := y
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable [hh : Fact (Transcendental K h)]

/-- The new structure map `K(X) → F`, `X ↦ h`. -/
noncomputable def genMap : RatFunc K →+* GenF K F h := (ratHom K hh.out).toRingHom

noncomputable instance : Algebra (RatFunc K) (GenF K F h) := (genMap K F h).toAlgebra

noncomputable instance : Algebra K[X] (GenF K F h) :=
  ((algebraMap (RatFunc K) (GenF K F h)).comp (algebraMap K[X] (RatFunc K))).toAlgebra

instance : IsScalarTower K[X] (RatFunc K) (GenF K F h) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower K K[X] (GenF K F h) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap K F a = ratHom K hh.out (algebraMap K[X] (RatFunc K) (algebraMap K K[X] a))
    rw [ratHom_algebraMap, AlgHom.commutes])

/-- The new structure map on polynomials: `p ↦ p(h)`. -/
theorem genAlg_apply (p : K[X]) : algebraMap K[X] (GenF K F h) p = genEquiv K F h (aeval h p) :=
  ratHom_algebraMap K hh.out p

instance [FiniteDimensional K⟮h⟯ F] : FunctionField K (GenF K F h) :=
  RingHom.finite_algebraMap.1 (finite_ratHom K hh.out)

instance [Algebra.IsSeparable K⟮h⟯ F] : Algebra.IsSeparable (RatFunc K) (GenF K F h) :=
  Algebra.IsSeparable.of_equiv_equiv (ratEquiv K hh.out).symm (genEquiv K F h).toRingEquiv
    (RingHom.ext fun z => ratHom_ratEquiv_symm K hh.out z)

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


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

variable (K F) in
/-- The pole divisor of `x` (over `K`). -/
noncomputable def poleBK : Places.Divisor K F := (-(ffDataK K F).div (xF K F)) ⊔ 0

variable (K F) in
/-- The sum of the pole divisors of the integral basis (over `K`). -/
noncomputable def poleCK : Places.Divisor K F :=
  ∑ k, ((-(ffDataK K F).div (algebraMap (Places.Rfin K F) F (bas K F k))) ⊔ 0)

theorem poleBK_nonneg : 0 ≤ poleBK K F := le_sup_right

theorem poleCK_nonneg : 0 ≤ poleCK K F := Finset.sum_nonneg fun _ _ => le_sup_right

theorem ffv_bas_leK (k : Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) (P : Places.Place K F) :
    (ffDataK K F).v P (algebraMap (Places.Rfin K F) F (bas K F k)) ≤ exp (poleCK K F P) := by
  have hbk : algebraMap (Places.Rfin K F) F (bas K F k) ≠ 0 := fun h =>
    (bas K F).ne_zero k (Subtype.ext h)
  rw [(ffDataK K F).v_eq_exp hbk P, exp_le_exp, poleCK, Finsupp.finsetSum_apply]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ((-(ffDataK K F).div
    (algebraMap (Places.Rfin K F) F (bas K F k))) ⊔ 0) P)
    (fun k _ => by rw [Finsupp.sup_apply]; exact le_sup_right) (Finset.mem_univ k))
  rw [Finsupp.sup_apply, Finsupp.neg_apply]
  exact le_sup_left

theorem Phi_memK (m : ℕ) (p) :
    Phi K F m p ∈ (ffDataK K F).LD (m • poleBK K F + poleCK K F) := by
  rw [Data.mem_LD]
  intro P
  rw [Finsupp.add_apply, Finsupp.smul_apply, exp_add, exp_nsmul]
  show (ffDataK K F).v P (∑ k, aeval (xF K F) (p k : K[X]) *
    algebraMap (Places.Rfin K F) F (bas K F k)) ≤ _
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  have hB : 0 ≤ poleBK K F P := poleBK_nonneg (K := K) (F := F) P
  have he : 1 ≤ exp (poleBK K F P) := by
    rw [show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]; exact hB
  have hx : (ffDataK K F).v P (xF K F) ≤ exp (poleBK K F P) := by
    rw [(ffDataK K F).v_eq_exp xF_ne_zeroK P, exp_le_exp, poleBK, Finsupp.sup_apply,
      Finsupp.neg_apply]
    exact le_sup_left
  exact mul_le_mul' ((ffDataK K F).v_aeval_le P he hx (p k).2) (ffv_bas_leK k P)

end RiemannInputK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
/-- The Riemann-Roch space `L(D)` of a function field over `K`. -/
noncomputable abbrev LFK (D : Places.Divisor K F) : Submodule K F := (ffDataK K F).LD D

variable (K F) in
/-- `ℓ(D) = dim_K L(D)`. -/
noncomputable abbrev ellFK (D : Places.Divisor K F) : ℕ := (ffDataK K F).ell D

variable (K F) in
/-- The genus of `F` over `K`: `g = dim_K A / (A(0) + F)`. -/
noncomputable abbrev genusFK : ℕ := (ffDataK K F).genus

variable (K F) in
/-- `W` is a canonical divisor of `F / K` (the divisor of a nonzero Weil differential). -/
abbrev IsCanonicalFK (W : Places.Divisor K F) : Prop := (ffDataK K F).IsCanonical W

/-- `L(0)` is the full constant field. -/
theorem LFK_zero_eq :
    LFK K F 0 = Subalgebra.toSubmodule (Places.constField K F).toSubalgebra := by
  ext f
  rw [Data.mem_LD, Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra]
  constructor
  · intro h
    exact PlacesK.mem_constField_of_ord_nonneg K F fun P => by
      have h1 := h P
      rw [Finsupp.coe_zero, Pi.zero_apply, exp_zero] at h1
      rcases P with P | P
      · exact Places.neg_log_nonneg_of_valuation_le_one P h1
      · exact Places.neg_log_nonneg_of_valuation_le_one P h1
  · intro hf P
    rw [Finsupp.coe_zero, Pi.zero_apply, exp_zero]
    rcases P with P | P
    · exact Places.valuation_le_one_of_neg_log_nonneg P
        (PlacesK.ord_nonneg_of_mem_constField K F hf (Sum.inl P))
    · exact Places.valuation_le_one_of_neg_log_nonneg P
        (PlacesK.ord_nonneg_of_mem_constField K F hf (Sum.inr P))

/-- `ℓ(0) = [k : K]` for the full constant field `k`. -/
theorem ellFK_zero : ellFK K F 0 = Module.finrank K (Places.constField K F) := by
  rw [ellFK, Data.ell, show (ffDataK K F).LD 0 = _ from LFK_zero_eq]
  rfl

theorem genusFK_eq_iota : genusFK K F = (ffDataK K F).iota 0 := rfl

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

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

theorem exists_incB_eq {H : Places.Divisor K F} (hH : IsInf H) {f : F} (hf : f ∈ LFK K F H) :
    ∃ b, incB K F b = f := by
  have : f ∈ (algebraMap (Places.Rfin K F) F).range := by
    rw [mem_range_iff_valuation_le_oneK]
    intro P
    have h := (Data.mem_LD (ffDataK K F)).mp hf (Sum.inl P)
    rw [hH P, exp_zero] at h
    exact h
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb⟩

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_RRkH =====
section

/-!
# S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)

* `ExactPoleH s Hn`: `ord_P s = -Hn(P)` at every infinite place `P`.
* `mem_Linf_of_exactPoleH`, `mem_Linf_sub_of_mulH` (`L(H) ∩ s B = s L(H - Hn)`),
  `finrank_quot_of_exactPoleH` (`dim_K B/(s) = deg Hn`, no degree hypothesis on the places),
  `exactPoleH_of_not_mem` (exact poles from hyperplane conditions).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRkH

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {s : Places.Rfin K F} {Hn : Places.Divisor K F}

/-- `dim_K B/(s) = deg Hn` (product formula). -/
theorem finrank_quot_of_exactPoleH (hs0 : s ≠ 0) (hHn : IsInf Hn) (hs : ExactPoleH s Hn) :
    (finrank K (Places.Rfin K F ⧸ Ideal.span {s}) : ℤ) = Hn.deg := by
  have h1 := PlacesK.finrank_quot_span (K := K) hs0
  have h2 := PlacesK.degS_divS_algebraMap (K := K) (L := F) hs0
  have hs' : algebraMap (Places.Rfin K F) F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  have e : Hn + PlacesK.div (algebraMap (Places.Rfin K F) F s) =
      (PlacesK.divS (Places.Rfin K F) (algebraMap (Places.Rfin K F) F s)).sumElim 0 := by
    ext (P | P)
    · simp [PlacesK.div, hHn P]
    · have this : Places.ord P (s : F) = -Hn (Sum.inr P) := hs P
      simp [PlacesK.div]
      omega
  have h3 := congrArg Places.Divisor.deg e
  rw [PlacesK.Divisor.deg_add, PlacesK.deg_div hs', PlacesK.Divisor.deg_sumElim] at h3
  have h4 : Places.degS K (0 : HeightOneSpectrum (Places.Rinf K F) →₀ ℤ) = 0 := by
    unfold Places.degS; simp
  rw [h4, h2, ← h1] at h3
  omega

end RRkH

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenNS =====
section

/-!
# S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points

Pure Riemann-Roch on `L(D) = LFK K F D` (no chart algebra):
* `LFK_inf`: `L(D1 ⊓ D2) = L(D1) ⊓ L(D2)`; `ellFK_mono`; `ellFK_step`:
  `ℓ(D + P) + ℓ(D') ≤ ℓ(D' + P) + ℓ(D)` for `D ≤ D'`, `D'(P) = D(P)`.
* `Zdiv_empty`, `Zdiv_insert`, `deg_Zdiv` (`deg (Zdiv S) = #S`); `one_mem_LFK`; `const_of_ellFK_eq_one`.
* the greedy step `exists_add_nonspecial`, `exists_nonspecial_card`;
* `IsNS C` (every `f ∈ L(Zdiv C)` is a constant, the `hC` input of `hrank_of_const`);
  **`exists_nonspecial_avoid`**: a pool `T` with `2g + #X ≤ #T + 1` contains a nonspecial `g`-set disjoint from `X`;
  **`exists_four_nonspecial`**: a pool with `5g ≤ #T + 1` contains four pairwise disjoint nonspecial `g`-sets.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section GenNS

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem LFK_inf (D1 D2 : Places.Divisor K F) : LFK K F (D1 ⊓ D2) = LFK K F D1 ⊓ LFK K F D2 := by
  ext f
  show f ∈ (ffDataK K F).LD (D1 ⊓ D2) ↔ f ∈ (ffDataK K F).LD D1 ⊓ (ffDataK K F).LD D2
  rw [Submodule.mem_inf, Data.mem_LD, Data.mem_LD, Data.mem_LD]
  constructor
  · intro h
    refine ⟨fun i => (h i).trans ?_, fun i => (h i).trans ?_⟩
    · rw [Finsupp.inf_apply, WithZero.exp_le_exp]; exact inf_le_left
    · rw [Finsupp.inf_apply, WithZero.exp_le_exp]; exact inf_le_right
  · rintro ⟨h1, h2⟩ i
    rw [Finsupp.inf_apply]
    rcases le_total (D1 i) (D2 i) with h | h
    · rw [inf_of_le_left h]; exact h1 i
    · rw [inf_of_le_right h]; exact h2 i

variable [IsAlgClosed K]

theorem one_mem_LFK {D : Places.Divisor K F} (hD : 0 ≤ D) : (1 : F) ∈ LFK K F D := by
  have h : (1 : F) ∈ LFK K F 0 := by
    rw [LFK_zero_eq]
    exact (Subalgebra.mem_toSubmodule _).2 (Subalgebra.one_mem _)
  exact (ffDataK K F).LD_mono hD h

end GenNS

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_Proper =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**

Route AJ (NOTES, session 6 decision): the Abel-Jacobi map `ajX1 P0 : X1 = Sym¹ X ⟶ J` (AJCo) gives
`Φ_n : X1^n ⟶ J`, `(Q_1, …, Q_n) ↦ Σ ([Q_i] - [P0])` (products in `Over (Spec K)`, hom-group law of `J`).
* `exists_inl`, `exists_plc`, `exists_chartPt`: every place of `F` is the center of a `K`-point of a chart of `X1`;
* `X1O`, `ιO`, `ajO P0 : X1O ⟶ J`, `exists_kX1`: every `ajK P0 Q` is the image of a `K`-point of `X1`;
* `PP n = X1^n` (`isProper_PP`), `PhiN P0 n : PP n ⟶ J`, `exists_pt`: the value `Σ ajCls P0 (t i)` is attained;
* `surjective_PhiN`: `Φ_g` is surjective (closed image, contains every closed point by `exists_eff_rep`, `J` Jacobson);
* **`isProper_Jac : IsProper (Jac K F).hom`** (`UniversallyClosed.of_comp_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Proper

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- `X1^n` over `Spec K`. -/
noncomputable def PP : ℕ → Over (Spec (.of K))
  | 0 => 𝟙_ (Over (Spec (.of K)))
  | n + 1 => PP n ⊗ X1O K F

end Proper

end RamanujanPetersson.JacComplete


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

instance functionField_Fbar : FunctionField (kbar Fq Ω) (Fbar Fq F Ω) := by
  have hint : ∀ x ∈ bimg Fq F Ω, IsIntegral (RatFunc (kbar Fq Ω)) x := by
    rintro _ ⟨j, rfl⟩
    exact isIntegral_img Fq F Ω _
  have h := fg_adjoin_of_finite (s := bimg Fq F Ω) (Set.finite_range _) hint
  rw [adjoin_bimg_eq_top, Algebra.top_toSubmodule] at h
  exact ⟨h⟩

instance isSeparable_Fbar : Algebra.IsSeparable (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω) := by
  refine (separableClosure.eq_top_iff _ _).1 (IntermediateField.toSubalgebra_injective ?_)
  rw [IntermediateField.top_toSubalgebra, eq_top_iff, ← adjoin_bimg_eq_top Fq F Ω]
  exact Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact mem_separableClosure_iff.2 (isSeparable_img Fq F Ω _))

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

end Transport

section SigPl

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

/-- **`σ_*` on places**: `ord_{σ_* P} f = ord_P (σ⁻¹ f)`. -/
noncomputable def sigPl : Places.Place (kbar Fq Ω) (Fbar Fq F Ω) ≃ Places.Place (kbar Fq Ω) (Fbar Fq F Ω) :=
  Equiv.sumCongr (hosEquiv (sigRfin Fq F Ω hk).symm) (hosEquiv (sigRinf Fq F Ω hk).symm)

theorem ord_sigPl (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) (f : Fbar Fq F Ω) :
    (sigPl Fq F Ω hk P).ord f = P.ord ((sig Fq F Ω hk).symm f) := by
  rcases P with w | w
  · exact ord_hosEquiv (sigRfin Fq F Ω hk).symm (sig Fq F Ω hk).symm.toRingEquiv (fun _ => rfl) w f
  · exact ord_hosEquiv (sigRinf Fq F Ω hk).symm (sig Fq F Ω hk).symm.toRingEquiv (fun _ => rfl) w f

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

/-- **Every function on `F-bar` regular at the places over `∞` comes from a level.** -/
theorem exists_infR (z : Rinf (kbar Fq Ω) (Fbar Fq F Ω)) :
    ∃ j, ∃ y : Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)), infR Fq F Ω j y = z := by
  obtain ⟨j0, hj0⟩ := exists_lev_of_mem_Fbar (z : Fbar Fq F Ω).2
  have hz : IsIntegral (Oinf (kbar Fq Ω)) (z : Fbar Fq F Ω) := z.2
  obtain ⟨p, hpm, hpz⟩ := hz
  obtain ⟨j1, hj1⟩ := exists_coeff_mem
    (fun j => {a : Oinf (kbar Fq Ω) | (a : RatFunc (kbar Fq Ω)).num ∈ lifts (incL Fq Ω j) ∧
      (a : RatFunc (kbar Fq Ω)).denom ∈ lifts (incL Fq Ω j)})
    (fun _ _ h _ ha => ⟨lifts_incL_mono Fq Ω h _ ha.1, lifts_incL_mono Fq Ω h _ ha.2⟩)
    (fun _ => by
      show (0 : RatFunc (kbar Fq Ω)).num ∈ _ ∧ (0 : RatFunc (kbar Fq Ω)).denom ∈ _
      rw [RatFunc.num_zero, RatFunc.denom_zero]
      exact ⟨zero_mem _, one_mem _⟩)
    (fun a => by
      obtain ⟨i1, h1⟩ := exists_lifts_incL Fq Ω (a : RatFunc (kbar Fq Ω)).num
      obtain ⟨i2, h2⟩ := exists_lifts_incL Fq Ω (a : RatFunc (kbar Fq Ω)).denom
      exact ⟨max i1 i2, lifts_incL_mono Fq Ω (le_max_left _ _) _ h1,
        lifts_incL_mono Fq Ω (le_max_right _ _) _ h2⟩) p
  set j := max j0 j1
  have hl : p ∈ lifts (oinfHom (incL Fq Ω j)) := (lifts_iff_coeff_lifts p).mpr fun n =>
    exists_oinfHom Fq Ω _ j (lifts_incL_mono Fq Ω (le_max_right j0 j1) _ (hj1 n).1)
      (lifts_incL_mono Fq Ω (le_max_right j0 j1) _ (hj1 n).2)
  obtain ⟨p', hp'map, -, hp'm⟩ := lifts_and_natDegree_eq_and_monic hl hpm
  let y0 : Fc Fq F Ω (lev j) := ⟨((z : Fbar Fq F Ω) : Ω), Fc_le (lev_dvd_lev (le_max_left j0 j1)) hj0⟩
  have hy0 : incF Fq F Ω j y0 = (z : Fbar Fq F Ω) := Subtype.ext rfl
  have key : incF Fq F Ω j (eval₂ (algebraMap _ (Fc Fq F Ω (lev j))) y0 p') = 0 := by
    rw [hom_eval₂, ← gen_comp_oinf (incF Fq F Ω j) (incL Fq Ω j) (hc_lev Fq F Ω j) (hx_lev Fq F Ω j), hy0,
      ← eval₂_map, hp'map]
    exact hpz
  have h0 : eval₂ (algebraMap _ (Fc Fq F Ω (lev j))) y0 p' = 0 :=
    (incF Fq F Ω j).injective (key.trans (map_zero _).symm)
  exact ⟨j, ⟨y0, (show IsIntegral _ y0 from ⟨p', hp'm, h0⟩)⟩, Subtype.ext ((coe_infR Fq F Ω j _).trans hy0)⟩

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_ThetaCube_Lines =====
section

/-!
# S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection

For objects `W`, `C` over `Spec K` (`K` a field):
* `isOpenMap_fst`: the projection `W ⊗ C ⟶ W` is open (Mathlib: every morphism to `Spec K` is universally open);
* `cline W C w : C ⟶ W ⊗ C`, `c ↦ (w, c)` for a `K`-point `w` of `W`; `isPullback_cline`: it is the fibre of the
  projection over `w`; **`mem_range_cline`**: every point of `W ⊗ C` over `w` lies on it.
For `PP n = X1^n` (unit JacComplete):
* `line n i p : X1 ⟶ X1^n`, the `i`-th coordinate line through the `K`-point `p`; `line_val`: it passes through `p`;
  `line_castSucc_fst`: projecting a line of `X1^(n+1)` in a direction `< n` gives a line of `X1^n`;
  `mem_range_line_last`: the fibre of `X1^(n+1) ⟶ X1^n` through `p` is the last line through `p`;
* `exists_kpt_of_closed`: every closed point of `X1^n` is the value of a `K`-point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section CLine

end CLine

section Lines

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The `i`-th coordinate line `X1 ⟶ X1^n` through the `K`-point `p`. -/
noncomputable def line : (n : ℕ) → Fin n → (𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) → (X1O K F ⟶ PP K F n)
  | 0, i, _ => i.elim0
  | n + 1, i, p => Fin.lastCases (cline (PP K F n) (X1O K F) (p ≫ fst (PP K F n) (X1O K F)))
      (fun j => lift (line n j (p ≫ fst (PP K F n) (X1O K F))) (toUnit _ ≫ p ≫ snd (PP K F n) (X1O K F))) i

lemma line_last (n : ℕ) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (n + 1)) :
    line K F (n + 1) (Fin.last n) p = cline (PP K F n) (X1O K F) (p ≫ fst (PP K F n) (X1O K F)) := by
  rw [line]; exact Fin.lastCases_last

lemma line_castSucc (n : ℕ) (j : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (n + 1)) :
    line K F (n + 1) j.castSucc p =
      lift (line K F n j (p ≫ fst (PP K F n) (X1O K F))) (toUnit _ ≫ p ≫ snd (PP K F n) (X1O K F)) := by
  rw [line]; exact Fin.lastCases_castSucc j

/-- Projecting a line of `X1^(n+1)` in a direction `j < n` to `X1^n` gives the `j`-th line there. -/
lemma line_castSucc_fst (n : ℕ) (j : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (n + 1)) :
    line K F (n + 1) j.castSucc p ≫ fst (PP K F n) (X1O K F) = line K F n j (p ≫ fst (PP K F n) (X1O K F)) := by
  rw [line_castSucc]; exact lift_fst _ _

lemma line_val_last (n : ℕ) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n ⊗ X1O K F) :
    (p ≫ snd _ _) ≫ cline (PP K F n) (X1O K F) (p ≫ fst _ _) = p := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, cline_fst, ← Category.assoc, toUnit_unique ((p ≫ snd _ _) ≫ toUnit _) (𝟙 _),
      Category.id_comp]
  · rw [Category.assoc, cline_snd, Category.comp_id]

/-- **(P3)** The fibre of `X1^(n+1) ⟶ X1^n` through the `K`-point `p` is the last line through `p`. -/
theorem mem_range_line_last (n : ℕ) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (n + 1)) {z : (PP K F (n + 1)).left}
    (s : Spec (.of K)) (hz : (fst (PP K F n) (X1O K F)).left z = (fst (PP K F n) (X1O K F)).left (p.left s)) :
    z ∈ Set.range (line K F (n + 1) (Fin.last n) p).left := by
  rw [line_last]
  exact mem_range_cline (PP K F n) (X1O K F) _ (z := z) s hz

end Lines

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Reach =====
section

/-!
# S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`

**`reach`**: let `Z ⊆ X1^n` be closed and irreducible and `U` open with `Z ∩ U ≠ ∅`. If for every `K`-point `p`
with `p ∈ Z ∩ U` every coordinate line through `p` lies in `Z`, then `Z = X1^n`.
Proof by induction, `X1^(n+1) = X1^n ⊗ X1` with the open projection `π`: the fibre of `π` through a closed point
of `Z ∩ U` is the last line through it (`mem_range_line_last`), so `Z = π⁻¹(closure (π (Z ∩ U ∩ closed)))` (open
map + Jacobson); the image satisfies the hypothesis on `X1^n` (the other lines project to lines).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section Reach

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The hypothesis of `reach` on `X1^n`. -/
def LinesIn (n : ℕ) (Z U : Set (PP K F n).left) : Prop :=
  ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p.left (IsLocalRing.closedPoint K) ∈ Z ∩ U →
    ∀ i, Set.range (line K F n i p).left ⊆ Z

end Reach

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

/-- `B` contains the `i`-th line through each of its `K`-points. -/
def IsSat (n : ℕ) (i : Fin n) (B : Set (PP K F n).left) : Prop :=
  ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p.left (IsLocalRing.closedPoint K) ∈ B →
    Set.range (line K F n i p).left ⊆ B

theorem isSat_iUnion {n : ℕ} {i : Fin n} {I : Type*} (B : I → Set (PP K F n).left) (h : ∀ c, IsSat n i (B c)) :
    IsSat n i (⋃ c, B c) := by
  intro p hp
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hp
  exact (h c p hc).trans (Set.subset_iUnion B c)

theorem isSat_empty (n : ℕ) (i : Fin n) : IsSat n i (∅ : Set (PP K F n).left) := fun _ h => by simp at h

/-- `φ` is constant along the `i`-th lines. -/
def ConstAlong (n : ℕ) (i : Fin n) {Y : Over (Spec (.of K))} (φ : PP K F n ⟶ Y) : Prop :=
  ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, line K F n i p ≫ φ = toUnit (X1O K F) ≫ p ≫ φ

theorem isSat_preimage {n : ℕ} {i : Fin n} {Y : Over (Spec (.of K))} {φ : PP K F n ⟶ Y}
    (hφ : ConstAlong n i φ) (C : Set Y.left) : IsSat n i (φ.left ⁻¹' C) := by
  rintro p hp _ ⟨x, rfl⟩
  have e : φ.left ((line K F n i p).left x) = (p ≫ φ).left (IsLocalRing.closedPoint K) := by
    have h1 : φ.left ((line K F n i p).left x) = (line K F n i p ≫ φ).left x := rfl
    rw [h1, hφ p]
    exact congrArg (fun y => (p ≫ φ).left y) (Subsingleton.elim (α := Spec (.of K)) _ _)
  show φ.left ((line K F n i p).left x) ∈ C
  rw [e]
  exact hp

theorem constAlong_comp {n : ℕ} {i : Fin n} {Y Z : Over (Spec (.of K))} {φ : PP K F n ⟶ Y}
    (hφ : ConstAlong n i φ) (ψ : Y ⟶ Z) : ConstAlong n i (φ ≫ ψ) := fun p => by
  rw [← Category.assoc, hφ p]
  simp only [Category.assoc]

theorem constAlong_const (n : ℕ) (i : Fin n) {Y : Over (Spec (.of K))} (c : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
    ConstAlong n i (toUnit (PP K F n) ≫ c) := fun p => by
  have e : line K F n i p ≫ toUnit (PP K F n) = toUnit (X1O K F) ≫ p ≫ toUnit (PP K F n) := toUnit_unique _ _
  rw [← Category.assoc, e]
  simp only [Category.assoc]

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Bas =====
section

/-!
# S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `b3 g : Fin (3g) → Fin 3`, three blocks of size `g` (`card_blk3`);
* `HS_apply_ne`, `deg_HS`: `H_S` lives at `P0`;
* `exists_fR`: a `K`-basis of `L(H)` inside `Rfin` when `H` has no finite part;
* **`exists_fR_HS`**: for an infinite `P0` and `r ≥ g`, a basis `h^S` of `L(H_S)` indexed by `Fin |S-block| ⊕ Fin r`.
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

section Bas

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **A basis of `L(H)` inside `Rfin`** when `H` has no finite part. -/
theorem exists_fR {H : Places.Divisor K F} (hH : ∀ P, H (Sum.inl P) = 0) {I : Type*} [Fintype I]
    (hι : (ellFK K F H : ℤ) = Fintype.card I) (h0 : 0 < Fintype.card I) :
    ∃ fR : I → Places.Rfin K F, (∀ l, incB K F (fR l) ∈ LFK K F H) ∧
      LinearIndependent K (fun l => incB K F (fR l)) := by
  have hfr : Module.finrank K (LFK K F H) = Fintype.card I := by
    have h := hι
    norm_cast at h
  have : Module.Finite K (LFK K F H) := Module.finite_of_finrank_pos (by rw [hfr]; exact h0)
  let b := (Module.finBasisOfFinrankEq K (LFK K F H) hfr).reindex (Fintype.equivFin I).symm
  have hR : ∀ l, ∃ y : Places.Rfin K F, algebraMap (Places.Rfin K F) F y = ((b l : LFK K F H) : F) :=
    fun l => RingHom.mem_range.mp ((mem_range_iff_valuation_le_oneK _).mpr fun P => by
      have h := ((Data.mem_LD _).mp (b l).2) (Sum.inl P)
      rw [hH P, WithZero.exp_zero] at h
      exact h)
  choose fR hfR using hR
  refine ⟨fR, fun l => ?_, ?_⟩
  · show algebraMap (Places.Rfin K F) F (fR l) ∈ LFK K F H
    rw [hfR l]
    exact (b l).2
  · have e : (fun l => incB K F (fR l)) = (LFK K F H).subtype ∘ b := funext fun l => hfR l
    rw [e]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)

end Bas

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_Cone_Exist =====
section

/-!
# S4-PD (4), E4X part 2: existence of global characters with prescribed residues

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), a finite level `M ≤ K_U`, representatives `Q t` of the
`Γ_H := π₁^geo ∩ Gal(K_U/M)`-orbits of boundary primes and generators `τ t` of their inertia groups `J t`,
normalised at the constant levels `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k` (output of `exists_norm_tau_sum`).

* `bij_reps`: at a level with exact boundary residue degrees, the places under the representatives are all the
  boundary places, each once.
* `exists_kchar_of_sum_zero` (**existence**, converse of the global residue theorem): under `PicDivX`, for every
  `c : T → ℤ/N` with `Σ_t c t = 0` there is a locally constant hom `χ : Γ_H → ℤ/N` with `χ(τ t) = c t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a CdOne TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Existence** (converse of the global residue theorem): under `PicDivX`, every `c : T → ℤ/N` with `Σ_t c t = 0`
is `t ↦ χ(τ t)` for a locally constant hom `χ : Γ_H → ℤ/N`. -/
theorem exists_kchar_of_sum_zero {N : ℕ} [NeZero N] (hNA : IsUnit (N : Places.Rfin Fq F))
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p N)
    {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {T : Type} [Fintype T] (Qt : T → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hQt : ∀ t, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (Qt t))
    (hcover : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hMU).fixingSubgroup ∧ Q = g • Qt t)
    (hdisj : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hMU).fixingSubgroup → Qt t' = g • Qt t → t = t')
    (Γ : Subgroup (Pi1 (Places.Rfin Fq F) F))
    (hΓ : ∀ σ, σ ∈ Γ ↔ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ∧
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (J : T → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hJΓ : ∀ t, J t ≤ Γ)
    (τ : ∀ t, J t) {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hnorm : ∀ k, 0 < k → k₀ ∣ k → ∀ (hLU : M ⊔ constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F)
      [IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))]
      [IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))
        ↥(M ⊔ constLevel F p (e * k))]
      (t : T) (v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))),
      v.asIdeal = (Qt t).comap (inclU (Places.Rinf Fq F) hLU) →
      ∀ (α : (maxUnram (Places.Rfin Fq F) F)ˣ) (b : ↥(M ⊔ constLevel F p (e * k))),
        (α : maxUnram (Places.Rfin Fq F) F) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J t) α (τ t) =
          ((WithZero.log (v.valuation ↥(M ⊔ constLevel F p (e * k)) b) : ℤ) : ZMod N))
    (c : T → ZMod N) (hc : ∑ t, c t = 0) :
    ∃ χ : Γ → ZMod N, IsLocallyConstant χ ∧ (∀ σ σ', χ (σ * σ') = χ σ + χ σ') ∧
      ∀ t, χ ⟨τ t, hJΓ t (τ t).2⟩ = c t := by
  classical
  have := hasFiniteQuotients_of_finiteQuot (S := Places.Rinf Fq F)
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨fun _ => 0, IsLocallyConstant.const 0, fun _ _ => (add_zero 0).symm, fun t => isEmptyElim t⟩
  -- the level `L = M ⊔ K(𝔽_{p^(e m)})`, `k₀ ∣ m`, with exact boundary residue degrees
  have hFDM : FiniteDimensional F M := hM.1
  have : IsGalois F M := hM.2.1
  obtain ⟨m0, hm0, hpow⟩ := exists_bdry_pow Fq M
  obtain ⟨m, hm_def⟩ : ∃ m, m = m0 * k₀ := ⟨_, rfl⟩
  have hm : 0 < m := hm_def ▸ Nat.mul_pos hm0 hk₀
  have hdvd0 : k₀ ∣ m := ⟨m0, by rw [hm_def]; ring⟩
  have hLM : M ⊔ constLevel F p (e * m) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hm))
  have hLU : M ⊔ constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hLM
  have hCU : constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F := le_sup_right.trans hLU
  have hFDL : FiniteDimensional F ↥(M ⊔ constLevel F p (e * m)) := hLM.1
  have : IsGalois F ↥(M ⊔ constLevel F p (e * m)) := hLM.2.1
  have hDedI : IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    integralClosure.isDedekindDomain (A := Places.Rinf Fq F) (K := F) (L := ↥(M ⊔ constLevel F p (e * m)))
  have hFracI : IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)))
      ↥(M ⊔ constLevel F p (e * m)) :=
    integralClosure.isFractionRing_of_finite_extension (A := Places.Rinf Fq F) F _
  have hres : ∀ w : Ideal (integralClosure (Places.Rinf Fq F) M), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure (Places.Rinf Fq F) M, y ^ (Fintype.card Fq ^ m) - y ∈ w := by
    intro w hw hw0 y
    rw [hm_def]
    exact hpow w hw hw0 _ y
  have hdi : ∀ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))),
      Nat.card (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)) ⧸ w.asIdeal) =
        Fintype.card Fq ^ m :=
    fun w => card_bdry_sup hq he hζc hMU hm hres hCU w
  -- geometric elements fix the constant levels
  have hgC : ∀ {k : ℕ} (hk : 0 < k) (hkU : constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F),
      ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hkU).fixingSubgroup := by
    intro k hk hkU g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact fixed_of_mem_constLevel he (Nat.mul_pos he hk) ((IntermediateField.mem_restrict hkU _).1 hy) g
      (by rw [← hq]; exact hg)
  have hcoverL : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q = g • Qt t := by
    intro Q hQ
    obtain ⟨t, g, hg, hgM, hQg⟩ := hcover Q hQ
    exact ⟨t, g, hg, mem_fix_sup hMU hCU hgM (hgC hm hCU g hg), hQg⟩
  have hdisjL : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t' :=
    fun t t' g hg hgL h => hdisj t t' g hg (mem_fix_of_le hMU (le_sup_left.trans (le_fixF hLU hgL))) h
  -- the boundary places of `L` are the `v t`, each once
  let v : T → HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) := fun t =>
    ⟨(Qt t).comap (inclU (Places.Rinf Fq F) hLU), Ideal.IsPrime.comap _ (hK := (hQt t).1),
      comap_inclU_ne_bot hLU (hQt t)⟩
  have hbij : Function.Bijective v :=
    bij_reps hq he hζc hLU hm le_sup_right hdi Qt hQt hcoverL hdisjL v (fun t => rfl)
  let eqv := Equiv.ofBijective v hbij
  -- an integer lift `D'` of `c` with total `0`
  let c' : T → ℤ := fun t => ((c t).val : ℤ)
  have hcast : ∀ t, ((c' t : ℤ) : ZMod N) = c t := fun t => by
    simp only [c', Int.cast_natCast, ZMod.natCast_zmod_val]
  let s : ℤ := ∑ t, c' t
  have hs : (s : ZMod N) = 0 := by
    show ((∑ t, c' t : ℤ) : ZMod N) = 0
    rw [Int.cast_sum]
    simp only [hcast]
    exact hc
  let D' : T → ℤ := fun t => c' t - if t = t₀ then s else 0
  have hD'sum : ∑ t, D' t = 0 := by
    simp only [D', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sub_self _
  have hD'c : ∀ t, ((D' t : ℤ) : ZMod N) = c t := by
    intro t
    simp only [D']
    rw [Int.cast_sub, hcast]
    split_ifs
    · rw [hs, sub_zero]
    · rw [Int.cast_zero, sub_zero]
  -- the boundary divisor `D = -D'` on `L`
  let D : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) → ℤ :=
    fun w => -D' (eqv.symm w)
  have hDv : ∀ t, D (v t) = -D' t := fun t => by
    show -D' (eqv.symm (eqv t)) = -D' t
    rw [Equiv.symm_apply_apply]
  have : Finite (HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)))) :=
    Finite.of_equiv T eqv
  have hDfin : (Function.support D).Finite := Set.toFinite _
  have hDsum : ∑ᶠ w, D w = 0 := by
    rw [← finsum_comp_equiv eqv, finsum_eq_sum_of_fintype]
    have h : ∀ t, D (eqv t) = -D' t := hDv
    simp only [h, Finset.sum_neg_distrib, hD'sum, neg_zero]
  -- the Kummer root from `PicDivX`
  obtain ⟨m', hm', α, hα⟩ := exists_root_picDivX (hDL := hDedI) (hFL := hFracI) hPic hNA he hM hMU hLM hLU
    le_sup_left hdi D hDfin hDsum
  -- the level `L₂ = M ⊔ K(𝔽_{p^(e m m')})` contains `L·𝔽_{p^m'}` and `k₀ ∣ m m'`
  have hk : 0 < m * m' := Nat.mul_pos hm hm'
  have hdvd : k₀ ∣ m * m' := hdvd0.mul_right m'
  have hL12 : M ⊔ constLevel F p (e * m) ⊔ constLevel F p m' ≤ M ⊔ constLevel F p (e * (m * m')) := by
    refine sup_le (sup_le le_sup_left ((constLevel_le_of_dvd (Nat.mul_pos he hk) ?_).trans le_sup_right))
      ((constLevel_le_of_dvd (Nat.mul_pos he hk) ?_).trans le_sup_right)
    · exact Nat.mul_dvd_mul_left e (Dvd.intro m' rfl)
    · exact ⟨e * m, by ring⟩
  have hL2M : M ⊔ constLevel F p (e * (m * m')) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hk))
  have hL2U : M ⊔ constLevel F p (e * (m * m')) ≤ maxUnram (Places.Rfin Fq F) F := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL2M
  have hC2U : constLevel F p (e * (m * m')) ≤ maxUnram (Places.Rfin Fq F) F := le_sup_right.trans hL2U
  have : FiniteDimensional F ↥(M ⊔ constLevel F p (e * (m * m'))) := hL2M.1
  have : IsGalois F ↥(M ⊔ constLevel F p (e * (m * m'))) := hL2M.2.1
  have hDedI2 : IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * (m * m')))) :=
    integralClosure.isDedekindDomain (A := Places.Rinf Fq F) (K := F)
      (L := ↥(M ⊔ constLevel F p (e * (m * m'))))
  have hFracI2 : IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * (m * m'))))
      ↥(M ⊔ constLevel F p (e * (m * m'))) :=
    integralClosure.isFractionRing_of_finite_extension (A := Places.Rinf Fq F) F _
  obtain ⟨b, hαb, hval⟩ := hα (m * m') hk hL12 hL2U
  -- `α` is a Kummer radical for `Γ_H`
  have hζΓ : ∀ σ ∈ Γ, σ ζN = ζN := fun σ hσ => hζNg σ ((hΓ σ).1 hσ).1
  have hαr : α ∈ rad Γ N := by
    refine (mem_rad Γ N α).2 fun σ hσ => ?_
    obtain ⟨hσg, hσM⟩ := (hΓ σ).1 hσ
    have hσL := mem_fix_sup hMU hC2U hσM (hgC hk hC2U σ hσg)
    rw [hαb]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσL _
      ((IntermediateField.mem_restrict _ _).2 b.2)
  refine ⟨kchar hζN (Γ := Γ) α, isLocallyConstant_kchar hζN α, kchar_mul hζN hζΓ hαr, fun t => ?_⟩
  have h1 : kchar hζN (Γ := Γ) α ⟨τ t, hJΓ t (τ t).2⟩ = kchar hζN (Γ := J t) α (τ t) := rfl
  let v2 : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * (m * m')))) :=
    ⟨(Qt t).comap (inclU (Places.Rinf Fq F) hL2U), Ideal.IsPrime.comap _ (hK := (hQt t).1),
      comap_inclU_ne_bot hL2U (hQt t)⟩
  rw [h1, @hnorm (m * m') hk hdvd hL2U hDedI2 hFracI2 t v2 rfl α b hαb]
  have h2 := @hval hDedI2 hFracI2 (Qt t) (hQt t) v2 rfl (v t) rfl
  rw [hDv t] at h2
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 h2
  push_cast at h3
  rw [← hD'c t]
  exact (neg_add_eq_zero.1 h3).symm

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-! ### The chart of `E` over `∞` -/

/-- `ι_E` as an `O_∞(𝔽_q)`-algebra map. -/
def iotaOinf : AlgebraicClosure E →ₐ[Oinf Fq] AlgebraicClosure K :=
  { (ιE K E).toRingEquiv.toRingHom with
    commutes' := fun r => by
      show ιE K E (algebraMap (Oinf Fq) (AlgebraicClosure E) r) = algebraMap (Oinf Fq) (AlgebraicClosure K) r
      rw [IsScalarTower.algebraMap_apply (Oinf Fq) E (AlgebraicClosure E), AlgEquiv.commutes]
      rfl }

theorem isIntegral_iotaE_iff (z : AlgebraicClosure E) :
    IsIntegral (Oinf Fq) (ιE K E z) ↔ IsIntegral (Oinf Fq) z :=
  isIntegral_algHom_iff (iotaOinf Fq K E) (ιE K E).injective

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockE =====
section

/-!
# S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart

For an open `H ≤ π₁(U)` (`U = Spec Rfin`): `exists_E_of_open` gives a finite separable `E ⊆ K_U` with
`range thetaE = H`, every `τ ∈ H` fixing `E` and every point of `K_U` fixed by `H` lying in `E` (Galois
correspondence through `pi1Congr`). `thetaE_isFrobLift_iff` transports Frobenius lifts along `thetaE` at any level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section Val

variable {K : Type} [Field K]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]

/-- `pi1Congr` acts on underlying points of `K̄` as the original automorphism. -/
theorem pi1Congr_val (h : maxUnram A K = maxUnram B K) (σ : Pi1 A K) (x : maxUnram A K) (y : maxUnram B K)
    (hxy : (x : AlgebraicClosure K) = y) :
    ((pi1Congr h σ y : maxUnram B K) : AlgebraicClosure K) = (σ x : AlgebraicClosure K) :=
  autCongr_val h σ x y hxy

end Val

section BlockE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- A `τ'` fixing `E ⊆ K_U` (`Fq[X]` chart) fixes the points of `E` in the `Rfin` chart. -/
theorem pi1Congr_fix (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram Fq[X] K) (τ' : Pi1 Fq[X] K)
    (hτ : ∀ x (hx : x ∈ E), τ' ⟨x, hE hx⟩ = ⟨x, hE hx⟩) (y : maxUnram (Rfin Fq K) K)
    (hy : (y : AlgebraicClosure K) ∈ E) : pi1Congr (maxUnram_rfin Fq K).symm τ' y = y := by
  apply Subtype.ext
  exact (pi1Congr_val (maxUnram_rfin Fq K).symm τ' ⟨(y : AlgebraicClosure K), hE hy⟩ y (Subtype.coe_mk _ _)).trans
    ((congrArg Subtype.val (hτ _ hy)).trans (Subtype.coe_mk _ _))

/-- A point of `K_U` (`Rfin` chart) fixed by the `pi1Congr`-image of `Δ` lies in `fixedField Δ`. -/
theorem mem_fixedField_of_pi1Congr (Δ : Subgroup (Pi1 Fq[X] K)) (y : maxUnram (Rfin Fq K) K)
    (hy2 : (y : AlgebraicClosure K) ∈ maxUnram Fq[X] K) (hy : ∀ τ' ∈ Δ, pi1Congr (maxUnram_rfin Fq K).symm τ' y = y) :
    (⟨(y : AlgebraicClosure K), hy2⟩ : maxUnram Fq[X] K) ∈ IntermediateField.fixedField Δ := by
  rw [IntermediateField.mem_fixedField_iff]
  intro τ' hτ'
  apply Subtype.ext
  have hv := pi1Congr_val (maxUnram_rfin Fq K).symm τ' ⟨(y : AlgebraicClosure K), hy2⟩ y (Subtype.coe_mk _ _)
  rw [hy τ' hτ'] at hv
  exact hv.symm.trans (Subtype.coe_mk _ _).symm

end BlockE

section FixGen

end FixGen

section CongrGen

end CongrGen

section EOpen

end EOpen

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_FmP =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`

`Fm` with the chart algebra at `∞` of `Inert.inertP1` (the base map `iotaP1 j ∞`, as `chartM`) in place of
instance variables: **`isBdryPrime_primeP1`** and **`mem_inertP1_inf_iff`**:
`σ ∈ inertP1 K j ∞ ↔ r σ ∈ I(primeP1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]

variable (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (chartM K j a)))
  (hev : ∀ s : Fq[X], ι (chartM K j (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

set_option synthInstance.maxHeartbeats 400000 in
/-- **`I_∞` matches**: `σ ∈ inertP1 K j ∞ ↔ r σ ∈ I(primeP1)`. -/
theorem mem_inertP1_inf_iff {r : Pi1 A K → Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)}
    (hr : ∀ (σ : Pi1 A K) (y : maxUnram A K), ι (σ y) = r σ (ι y)) (σ : Pi1 A K) :
    σ ∈ inertP1 K j (P1.infPt k) ↔
      r σ ∈ inertiaP (primeP1 K j Fq ι hgen hev) := by
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j (P1.infPt k)).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k))).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j (P1.infPt k))).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j (P1.infPt k) a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (mem_inertia_primeInf_iff K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev hr σ).symm

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- **The matching of Galois groups**: `rA1 σ = pi1Congr (cmpA1 σ)`. -/
def rA1 (σ : Pi1 k[X] FK) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  pi1Congr (hU Fq) (cmpA1 p Fq k FK σ)

theorem hrA1 (σ : Pi1 k[X] FK) (y : maxUnram k[X] FK) :
    iotaR p Fq k FK (σ y) = rA1 p Fq k FK σ (iotaR p Fq k FK y) := by
  rw [iotaR_eq, iotaR_eq, rA1, pi1Congr_apply, pi1CongrEquiv_conj, cmpA1_apply, RingEquiv.symm_apply_apply]

theorem hevA_hom : (((algebraMap (maxUnram Fq[X] (RatFunc Fq)) (AlgebraicClosure (RatFunc Fq))).comp
      (iotaA1 p Fq k FK).toRingHom).comp (chartM FK (chartA1 k))).comp (mapRingHom (algebraMap Fq k)) =
    (algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))).comp (evI Fq) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
      IntermediateField.algebraMap_apply, chartM_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fracIso_symm_iotaP1_C, iotaA1_algebraMap, ← Polynomial.map_C, phiA1_map, RingHom.comp_apply, evI_apply,
      eval₂_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X,
      IntermediateField.algebraMap_apply, chartM_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fracIso_symm_iotaP1_X, iotaA1_algebraMap, map_inv₀, ← Polynomial.map_X (algebraMap Fq k), phiA1_map,
      RatFunc.algebraMap_X, RingHom.comp_apply, evI_apply, eval₂_X, map_inv₀]

/-- **`hev` for `A¹`**: the chart algebra at `∞` is `s ↦ s(1/T)` on `𝔽_q[u]`. -/
theorem hevA (s : Fq[X]) : iotaR p Fq k FK (chartM FK (chartA1 k) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s) := by
  apply Subtype.ext
  rw [coe_iotaR, coe_algebraMap_phiR]
  have h := RingHom.congr_fun (hevA_hom p Fq k FK) s
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, RingHom.comp_apply,
    IntermediateField.algebraMap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
  exact h

/-- **`hgen` for `A¹`**: the chart algebra at `∞` lands in the `R_∞`-integral elements. -/
theorem hgenA (a : k[X]) : _root_.IsIntegral (Rinf Fq (RatFunc Fq)) (iotaR p Fq k FK (chartM FK (chartA1 k) a)) := by
  induction a using Polynomial.induction_on with
  | C c =>
    obtain ⟨n, hn, hc⟩ := kA1_isConst p Fq k FK c
    refine isIntegral_of_isConst p Fq hn (Subtype.ext ?_)
    rw [IntermediateField.coe_pow, coe_iotaR, chartM_apply, fracIso_symm_iotaP1_C, iotaA1_C, hc]
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    refine h.mul ?_
    have hX := hevA p Fq k FK X
    rw [Polynomial.map_X] at hX
    rw [hX]
    exact isIntegral_algebraMap

/-- **The boundary prime of `𝔽_q(T)` at `∞` for `A¹`.** -/
def primeA1 : Ideal (BInf Fq) :=
  primeP1 FK (chartA1 k) Fq (iotaR p Fq k FK) (hgenA p Fq k FK) (hevA p Fq k FK)

theorem isBdryPrime_primeA1 : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
    (primeA1 p Fq k FK) :=
  isBdryPrime_primeP1 FK (chartA1 k) Fq _ _ _

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `π₁^geo(𝔽_q[X], 𝔽_q(T)) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))` (`pi1Congr` restricted). -/
def geoCongr : pi1geo Fq[X] (RatFunc Fq) (Fintype.card Fq) ≃ₜ*
    pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) where
  toFun g := ⟨pi1Congr (hU Fq) (g : Pi1 Fq[X] (RatFunc Fq)),
    (pi1Congr_mem_pi1geo_iff (hU Fq) _ (g : Pi1 Fq[X] (RatFunc Fq))).2 g.2⟩
  invFun g := ⟨(pi1Congr (hU Fq)).symm (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)),
    (pi1Congr_mem_pi1geo_iff (hU Fq) _ _).1 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact g.2)⟩
  left_inv g := Subtype.ext ((pi1Congr (hU Fq)).symm_apply_apply (g : Pi1 Fq[X] (RatFunc Fq)))
  right_inv g := Subtype.ext ((pi1Congr (hU Fq)).apply_symm_apply (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)))
  map_mul' a b := Subtype.ext (map_mul (pi1Congr (hU Fq)) (a : Pi1 Fq[X] (RatFunc Fq)) b)
  continuous_toFun := ((pi1Congr (hU Fq)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((pi1Congr (hU Fq)).symm.continuous.comp continuous_subtype_val).subtype_mk _

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

/-- `ℓ(k P_∞) ≥ k + 1`. -/
theorem le_ellF_DkR (k : ℕ) : k + 1 ≤ ellF Fq (RatFunc Fq) (DkR Fq k) := by
  have hle : LinearMap.range (polyLin Fq k) ≤ LF Fq (RatFunc Fq) (DkR Fq k) := by
    rintro _ ⟨a, rfl⟩
    refine poly_mem_LF Fq k ?_
    show (a : Fq[X]).natDegree ≤ k
    by_cases ha : (a : Fq[X]) = 0
    · rw [ha, natDegree_zero]; exact Nat.zero_le _
    have h := mem_degreeLT.mp a.2
    rw [degree_eq_natDegree ha] at h
    have : (a : Fq[X]).natDegree < k + 1 := by exact_mod_cast h
    omega
  have := finiteDimensional_LF (Fq := Fq) (F := RatFunc Fq) (DkR Fq k)
  have h := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (polyLin_injective Fq k), (degreeLTEquiv Fq (k + 1)).finrank_eq,
    Module.finrank_fin_fun] at h
  exact h

end RAT

end

end RamanujanPetersson.GOS


end


