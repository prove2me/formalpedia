-- Prove2me | Definitions.hex_a1.hex_00.Def_RPLib_FX_Lisse2D_033
-- name    : RPLib_FX_Lisse2D_033
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:09:02.755104+00:00
-- url     : https://prove2.me/theorems/a100cc14-071d-52b3-b7f5-bee63736b1d7
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 033
-- statement:
--   File 033 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
--   * `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_65.hex_6a.Def_RPLib_FX_Lisse2D_006
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 033

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
* `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

theorem algebraMap_mem_span_piInf_iff (c : Fq) :
    algebraMap Fq (Oinf Fq) c ∈ Ideal.span {piInf Fq} ↔ c = 0 := by
  rw [mem_span_piInf_iff]
  constructor
  · rintro (h | h)
    · simpa using h
    · rw [coe_algebraMap_Oinf, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h
      exact absurd h (lt_irrefl 0)
  · rintro rfl; left; simp

variable [Fintype Fq]

theorem span_piInf_ne_bot : Ideal.span {piInf Fq} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact piInf_ne_zero Fq

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

/-- The axioms: the local axioms plus the input for Riemann's inequality (for function fields:
`B` the pole divisor of a separating element `x`, `C` a pole bound for an integral basis). -/
structure Axioms extends Axioms0 d : Prop where
  riemannInput : ∃ B : ι →₀ ℤ, 0 ≤ B ∧ 0 < d.degD B ∧ ∃ C : ι →₀ ℤ, 0 ≤ C ∧
    ∃ c : ℤ, ∀ n : ℕ, (n : ℤ) * d.degD B - c ≤ d.ell (n • B + C)

end Data

end RamanujanPetersson.RR


end

-- ===== S3.RR_B =====
section

/-!
# Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem

Abstract setting of part A (`RamanujanPetersson.RR.Data` with `Data.Axioms`).  Following
Stichtenoth ch. 1.4-1.5 (with `Fq`-dimensions and `Fq`-degrees; `ℓ 0 = [k : Fq]` for the full
constant field `k`, so the classical statements are the case `ℓ 0 = 1`):

* `ell_eq_zero_of_degD_neg`, `defect_le` (Riemann's bound), `gamma = max_D (deg D - ℓ D)`;
* `rI_adeles`: `[A : A(D) + F] = q ^ iota D` with `iota D = ℓ D - deg D + γ`; `genus = iota 0`;
* Weil differentials `Omega D` (linear forms on the adeles vanishing on `A(D) + F`), the `F`-action
  `wsmul`, `finrank_Omega : dim Ω(D) = iota D`, one-dimensionality over `F`
  (`exists_eq_wsmul`, `exists_weilDiff_ne_zero`), the divisor of a differential (`exists_divisor`);
* `riemannRoch`: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` for a canonical divisor `W`, and the
  corollaries `ell_canonical`, `degD_canonical`, `ell_eq_of_large_degD`, `ell_le_degD_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

section General

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! ### Definitions -/

/-! ### Weil differentials -/

/-- `x • ω ∈ Ω(D) ↔ ω ∈ Ω(D - (x))` for `x ≠ 0`. -/
theorem wsmul_mem_Omega_iff {x : F} (hx : x ≠ 0) {D : ι →₀ ℤ} {ω : Module.Dual Fq d.adeles} :
    d.wsmul x ω ∈ d.Omega D ↔ ω ∈ d.Omega (D - d.div x) := by
  simp only [mem_Omega, wsmul_apply]
  constructor
  · intro h β hβ
    have hβ' := d.mul_mem_AD_sup_Fs (inv_ne_zero hx) hβ
    rw [d.div_inv hx, sub_neg_eq_add, sub_add_cancel] at hβ'
    have := h (d.mulA x⁻¹ β) hβ'
    rwa [show d.mulA x (d.mulA x⁻¹ β) = β from
      Subtype.ext (funext fun i => by simp [hx])] at this
  · intro h α hα
    exact h (d.mulA x α) (d.mul_mem_AD_sup_Fs hx hα)

end General

/-! ### Results under the axioms -/

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] [Fintype Fq] {d : Data Fq F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-- `(x ω) = (x) + (ω)`. -/
theorem isCanonical_add_div {W : ι →₀ ℤ} (hW : d.IsCanonical W) {x : F} (hx : x ≠ 0) :
    d.IsCanonical (W + d.div x) := by
  obtain ⟨ω, hω, hWω⟩ := hW
  refine ⟨d.wsmul x ω, fun h => hω ?_, fun D => ?_⟩
  · rw [← d.inv_wsmul_wsmul hx ω, h, wsmul_zero]
  · rw [d.wsmul_mem_Omega_iff hx, hWω, Finsupp.le_def, Finsupp.le_def]
    refine forall_congr' fun i => ?_
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    omega

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- `galTr` is a group homomorphism. -/
def galTrHom : Gal (g y) →* Gal y where
  toFun := galTr g y
  map_one' := AlgEquiv.ext fun x => (sepO g y).apply_symm_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun z => sepO g y (σ z)) ((sepO g y).symm_apply_apply (ρ ((sepO g y).symm x))).symm

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] (d : Data K F ι)

/-- The axioms over an arbitrary field: the local axioms plus the input for Riemann's inequality
(as in `Data.Axioms`). -/
structure AxiomsK : Prop extends AxiomsK0 d where
  riemannInput : ∃ B : ι →₀ ℤ, 0 ≤ B ∧ 0 < d.degD B ∧ ∃ C : ι →₀ ℤ, 0 ≤ C ∧
    ∃ c : ℤ, ∀ n : ℕ, (n : ℤ) * d.degD B - c ≤ d.ell (n • B + C)

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' piInf_ne_zero)

section Generic

end Generic

section OinfDim

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

theorem span_piInf_ne_bot : Ideal.span {piInf K} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact piInf_ne_zero K

end OinfDim

end RamanujanPetersson.PlacesK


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

section RatHom

variable (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] {h : F}

theorem ratRestr_surjective (hh : Transcendental K h) : Function.Surjective (ratRestr K hh) := by
  intro z
  have hle : K⟮h⟯ ≤ (ratHom K hh).fieldRange :=
    IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨_, ratHom_X K hh⟩)
  obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle z.2)
  exact ⟨r, Subtype.ext hr⟩

/-- `K(X) ≅ K⟮h⟯` for transcendental `h`. -/
noncomputable def ratEquiv (hh : Transcendental K h) : RatFunc K ≃+* K⟮h⟯ :=
  RingEquiv.ofBijective (ratRestr K hh) ⟨(ratRestr K hh).injective, ratRestr_surjective K hh⟩

theorem ratEquiv_coe (hh : Transcendental K h) (r : RatFunc K) : (ratEquiv K hh r : F) = ratHom K hh r :=
  rfl

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_Exact =====
section

/-!
# S4-JacLaw, file O6a: exact poles from hyperplane conditions

* The places at infinity are finitely many (each contains `1/x`): `Finite` instance.
* `Linf_mono`.
* `exactPole_of_not_mem`: a nonzero `s ∈ L(N P∞) ∩ B` outside every hyperplane `L(N P∞ - P')`
  (`P'` at infinity) has an exact pole of order `N` at `P∞` and no other zero or pole at infinity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Exact

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
/-- The image of `1/x` in `Rinf`. -/
noncomputable abbrev piR : Places.Rinf K F :=
  algebraMap (Places.Oinf K) (Places.Rinf K F) (Places.piInf K)

theorem piR_ne_zero : piR K F ≠ 0 := by
  intro h
  have h2 : algebraMap (Places.Oinf K) F (Places.piInf K) = 0 := congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply (Places.Oinf K) (RatFunc K) F] at h2
  have h3 : ((Places.piInf K : Places.Oinf K) : RatFunc K) = 0 :=
    (FaithfulSMul.algebraMap_injective (RatFunc K) F) (h2.trans (map_zero _).symm)
  exact Places.piInf_ne_zero K (Subtype.ext h3)

end Exact

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenFib =====
section

/-!
# S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets

`xB = x ∈ B` (the chart coordinate), `n = rank_{K[X]} B = [F : K(x)]`.
* `finrank_quot_poly`: `dim_K B/(q(x)) = deg q · n`.
* `exactPoleH_poly`: `q(x)` has exact pole divisor `poleDiv q(x)` at infinity (no zeros there).
* `exists_fib_card`: for all but finitely many `c` the fibre `x = c` has exactly `n` points (IsogDegA).
* `exists_fib_data`: for a finset `Λ` of good values, `s = ∏_{c∈Λ} (x - c)` has exact pole divisor of degree
  `|Λ| n` and exactly `|Λ| n` zeros, namely the points with `x ∈ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Fib

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
/-- The chart coordinate `x ∈ B`. -/
noncomputable abbrev xB : Places.Rfin K F := algebraMap K[X] (Places.Rfin K F) X

theorem algebraMap_poly_injective : Function.Injective (algebraMap K[X] (Places.Rfin K F)) := by
  intro p q h
  apply FaithfulSMul.algebraMap_injective K[X] F
  rw [IsScalarTower.algebraMap_apply K[X] (Places.Rfin K F) F, h, ← IsScalarTower.algebraMap_apply]

theorem apply_poly (φ : Places.Rfin K F →ₐ[K] K) (q : K[X]) :
    φ (algebraMap K[X] (Places.Rfin K F) q) = q.eval (φ (xB K F)) := by
  have e : φ.comp (IsScalarTower.toAlgHom K K[X] (Places.Rfin K F)) = Polynomial.aeval (φ (xB K F)) :=
    Polynomial.algHom_ext (by simp)
  have := congrArg (fun ψ : K[X] →ₐ[K] K => ψ q) e
  simpa [coe_aeval_eq_eval] using this

section AlgClosed

variable [IsAlgClosed K]

theorem fib_iff (c : K) (φ : Places.Rfin K F →ₐ[K] K) :
    φ.comp (IsScalarTower.toAlgHom K K[X] (Places.Rfin K F)) = Polynomial.aeval c ↔ φ (xB K F) = c := by
  constructor
  · intro h
    have := congrArg (fun ψ : K[X] →ₐ[K] K => ψ X) h
    simpa using this
  · intro h
    exact Polynomial.algHom_ext (by simpa using h)

end AlgClosed

end Fib

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem secOf_ne_zero {g : Rfin K F} (hg0 : g ≠ 0) (Λ : Finset K) : secOf g Λ ≠ 0 :=
  mul_ne_zero hg0 ((map_ne_zero_iff _ algebraMap_poly_injective).2
    (Finset.prod_ne_zero_iff.2 fun c _ => X_sub_C_ne_zero c))

theorem apply_secOf (φ : Rfin K F →ₐ[K] K) (g : Rfin K F) (Λ : Finset K) :
    φ (secOf g Λ) = 0 ↔ φ g = 0 ∨ φ (xB K F) ∈ Λ := by
  rw [secOf, map_mul, mul_eq_zero, apply_poly, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

variable {K : Type u} [Field K] [IsAlgClosed K] {T : Type u} [CommRing T] [Algebra K T] [Algebra.FiniteType K T]
  {w : T} (v : Localization.Away w)

/-- `T[1/w] → T[1/(w·num v)]`. -/
noncomputable def nest1 : Localization.Away w →ₐ[K] Localization.Away (numA v) :=
  liftPt (awayι (numA v)) w fun y => numA_base v (baseAway (numA v) y) (baseAway_ne (numA v) y)

end Nest

section NestC

end NestC

section TT

end TT

section Inst

namespace LawData

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_G =====
section

/-!
# Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`

For a subgroup `H` of `Bir k X`: charts `X` indexed by `H`, overlaps `V σ τ := W (τ⁻¹ σ)` and transitions
`x ↦ (τ⁻¹ σ) x` form pointwise gluing data `gD H`. `G H` is the glued scheme, `ι H σ : X ⟶ G H` the charts
(open immersions), `sG H` the structure morphism to `Spec k` (lft), `G H` is reduced and irreducible, and
`L H h` (chart `σ ↦ h σ`) is the left action of `H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable (H : Subgroup (Bir k X))

/-- The pointwise gluing data of the charts indexed by `H`. -/
noncomputable def gD : PtGlue k X where
  J := H
  V := VH H
  V_self := VH_self H
  t := tHH H
  t_over := tHH_over H
  t_self := tHH_self H
  t_mem := tHH_mem H
  t_cocycle := tHH_cocycle H

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_PerfectCx_Top =====
section

/-!
# S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact

* `cokRep f`, `cokMk f`: the representation on `coker f` for an intertwining map `f`, and `W → coker f`.
* `coinvCokEquiv`: `((W ⊗ M)_G) / im (V ⊗ M)_G ≃ (coker f ⊗ M)_G` (right exactness of `(· ⊗ M)_G`).
* `topEquiv`: for the perfect complex, `H²(K(M)) = coker d¹_K ≃ (C ⊗ M)_{Gf}` with `C := coker d¹` on `P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section RExact

variable {k G : Type} [CommRing k] [Group G] {V W M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup M] [Module k M] {σ : Representation k G V} {ρ : Representation k G W}
  (f : IntertwiningMap σ ρ) (τ : Representation k G M)

/-- `(W ⊗ M)_G / im (V ⊗ M)_G → (coker f ⊗ M)_G`. -/
def cokFwd : (Coinvariants (ρ.tprod τ) ⧸ LinearMap.range (Coinvariants.map _ _ (f.rTensor τ))) →ₗ[k]
    Coinvariants ((cokRep f).tprod τ) :=
  Submodule.liftQ _ (Coinvariants.map _ _ ((cokMk f).rTensor τ)) (by
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hx
    exact LinearMap.mem_ker.2 (cokMk_map f τ u))

end RExact

section Top

end Top

end

end PerfectCx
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

theorem resH_apply (F : EtSh Λ X) (n : ℕ) (e : H Λ F n) :
    resH j F n e =
      (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp (e.mapExactFunctor (res j Λ)) (zero_add n) :=
  rfl

/-- `resH x = 0 ↔ j^* x = 0`. -/
theorem resH_eq_zero_iff (F : EtSh Λ X) (n : ℕ) (e : H Λ F n) :
    resH j F n e = 0 ↔ e.mapExactFunctor (res j Λ) = 0 := by
  rw [resH_apply]
  constructor
  · intro h
    have h' := congrArg (fun x => (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).hom).comp x (zero_add n)) h
    simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] at h'
    exact h'
  · intro h
    rw [h, Ext.comp_zero]

/-- `H¹(X, j_* G) → H¹(U, G)`: restriction followed by the counit iso `j^* j_* G ≅ G`. -/
def resPush (G : EtSh Λ U) : H Λ ((push j Λ).obj G) 1 →+ H Λ G 1 :=
  (Hiso Λ ((asIso (resAdj j Λ).counit).app G) 1).toAddMonoidHom.comp (resH j ((push j Λ).obj G) 1)

theorem resPush_apply (G : EtSh Λ U) (e : H Λ ((push j Λ).obj G) 1) :
    resPush j G e = Hiso Λ ((asIso (resAdj j Λ).counit).app G) 1 (resH j ((push j Λ).obj G) 1 e) :=
  rfl

end RamanujanPetersson.EtCompact.ParInj

end

end


