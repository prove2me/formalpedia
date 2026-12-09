-- Prove2me | Definitions.hex_42.hex_73.Def_RPLib_FX_Lisse2D_039
-- name    : RPLib_FX_Lisse2D_039
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:11:21.29517+00:00
-- url     : https://prove2.me/theorems/4273deda-020b-5021-8c67-3fc8939d80c7
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 039
-- statement:
--   File 039 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0f.hex_cb.Def_RPLib_FX_Lisse2D_031
import Definitions.hex_1d.hex_70.Def_RPLib_FX_Lisse2D_032
import Definitions.hex_a1.hex_00.Def_RPLib_FX_Lisse2D_033
import Definitions.hex_35.hex_88.Def_RPLib_FX_Lisse2D_034
import Definitions.hex_04.hex_12.Def_RPLib_FX_Lisse2D_035
import Definitions.hex_95.hex_e5.Def_RPLib_FX_Lisse2D_037
import Definitions.hex_ac.hex_34.Def_RPLib_FX_Lisse2D_038

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 039

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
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

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (Λ : Type) [CommRing Λ]

/-- **`H⁰` of a lisse sheaf on `Spec A`** (`A` noetherian integrally closed domain): global sections are the
Galois invariants of the generic stalk. -/
def h0Equiv (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    H Λ G 0 ≃+ (galRep Λ G (genPt A)).invariants :=
  AddEquiv.ofBijective (h0EvalInv Λ G (genPt A))
    ⟨fun α β h => h0Eval_injective A Λ G hG (congrArg Subtype.val h),
     fun v => by
      obtain ⟨α, hα⟩ := h0Eval_surjective A Λ G hG v.1 v.2
      exact ⟨α, Subtype.ext hα⟩⟩

end Spec

end RamanujanPetersson.EtCompact

end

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

/-- The genus (over `Fq`): `g = iota 0 = dim_Fq A / (A(0) + F)`. -/
noncomputable def genus : ℕ := d.iota 0

/-! ### Weil differentials -/

/-- `x ∈ L(D' - D)` and `ω ∈ Ω(D')` give `x • ω ∈ Ω(D)`. -/
theorem wsmul_mem_Omega {x : F} {D D' : ι →₀ ℤ} (hx : x ∈ d.LD (D' - D))
    {ω : Module.Dual Fq d.adeles} (hω : ω ∈ d.Omega D') : d.wsmul x ω ∈ d.Omega D := by
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_wsmul]; exact zero_mem _
  rw [d.wsmul_mem_Omega_iff hx0]
  refine d.Omega_anti ?_ hω
  have := (d.mem_LD_iff_div hx0).1 hx
  rw [Finsupp.le_def] at this ⊢
  intro i
  have := this i
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this ⊢
  omega

end General

/-! ### Results under the axioms -/

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

theorem h0Pt_apply (Q : EtSh Λ Y) (S : Finset Y) (α : H Λ Q 0) (s : S) : h0Pt Q S α s = h0Eval Λ Q s α :=
  rfl

/-- `H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` is injective when `Q` vanishes off `S`. -/
theorem h0Pt_injective (Q : EtSh Λ Y) (S : Finset Y) (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) :
    Function.Injective (h0Pt Q S) := by
  refine (injective_iff_map_eq_zero _).2 fun α hα => ?_
  have h : Abelian.Ext.addEquiv₀ α = 0 := by
    refine eq_zero_of_stalk _ fun x => ?_
    by_cases hx : x ∈ S
    · refine stalk_unitSh_hom_ext Λ x ?_
      have h1 : h0Eval Λ Q x α = 0 := congrFun hα ⟨x, hx⟩
      rw [ModuleCat.hom_zero, LinearMap.zero_apply]
      exact h1
    · exact (hQ x hx).eq_of_tgt _ _
  exact Abelian.Ext.addEquiv₀.injective (h.trans (map_zero _).symm)

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTrInv_apply (τ : Gal y) (x : SeparableClosure (X.residueField (g y))) :
    galTrInv g y τ x = (sepO g y).symm (τ (sepO g y x)) := rfl

/-- **`galTr` is an isomorphism of groups.** -/
def galTrEquiv : Gal (g y) ≃* Gal y where
  toFun := galTr g y
  invFun := galTrInv g y
  left_inv σ := AlgEquiv.ext fun x => by
    rw [galTrInv_apply, galTr_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv τ := AlgEquiv.ext fun x => by
    rw [galTr_apply, galTrInv_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' a b := (galTrHom g y).map_mul a b

theorem galTrEquiv_apply (σ : Gal (g y)) : galTrEquiv g y σ = galTr g y σ := rfl

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_JacRRFam_E =====
section

/-!
# Places over an arbitrary field, part E: function fields over `K` and the product formula

For a function field `F / K(x)` over an arbitrary field `K`: the rings `Rfin`, `Rinf` of S3-Places have
finite-dimensional quotients (`FDQ`), `dim_K Rfin/(a) = deg_x N(a)`, `dim_K Rinf/(c) = -deg_x N(c)`
(Smith normal form over the PIDs `K[X]` and `Oinf K`), hence the product formula
`degS_fin_add_degS_inf` with no finiteness assumption on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf)

section Smith

end Smith

section FunctionFieldSetup

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

instance fdq_Rfin : FDQ K (Rfin K F) where
  finite _ ha := (dq_span_eq_dq_norm K (R := K[X]) (fun _ hd => moduleFinite_polyQuot hd) ha).1

end FunctionFieldSetup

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

theorem ratHom_ratEquiv_symm (hh : Transcendental K h) (z : K⟮h⟯) :
    ratHom K hh ((ratEquiv K hh).symm z) = z :=
  congrArg Subtype.val ((ratEquiv K hh).apply_symm_apply z)

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacChunkA_RC =====
section

/-!
# Group chunk A6, part 1 (unit S4-JacChunkA): re-charting

`Takes σ x y` says that the maximal representative of `σ : Bir k X` is defined at `x` with value `y`.
For a strict chunk `C`, `σ ∈ C.H` and closed points `x y`:
* `RC_fwd`: `Takes σ x y → σ * λ_x = λ_y`;
* `RC_bwd`: `σ * λ_x = λ_y → Takes σ x y`;
* `RC_W`: `Takes σ x y → x ∈ W σ`, and `lamB_inj`: `λ_x = λ_y → x = y`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- A point sent to a closed point by `σ ∈ H` lies in `W σ`. -/
theorem RC_W (σ : Bir k X) (hσ : σ ∈ C.H) (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y})
    (h : Takes σ x y) : x ∈ W σ := by
  have e := C.RC_fwd σ hσ x hx y hy h
  have e' : σ⁻¹ * C.lamB y hy = C.lamB x hx := by rw [← e, inv_mul_cancel_left]
  obtain ⟨hy', -⟩ := C.RC_bwd σ⁻¹ (inv_mem hσ) y hy x hx e'
  obtain ⟨hd, hv⟩ := h
  exact mem_W.2 ⟨hd, by rw [hv]; exact hy'⟩

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacDivisors_D =====
section

/-!
# S4-JacDivisors D (O3a and O4: Serre's hard direction)
* `hasPDLT_quotSMulTop` (O3a): `pd_{R/x} (M / x M) ≤ pd_R M` for `x` regular on `R` and `M`.
* `hasPDLT_residue_of_quotSMulTop`: for `x ∈ m \ m²`, the residue field of `R ⧸ (x)` is a retract
  of `m / x m`, so it inherits finite projective dimension.
* `isRegularLocalRing_of_hasPDLT` (O4): a Noetherian local ring whose residue field has finite
  projective dimension is regular.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

/-- O4 (Serre): a Noetherian local ring whose residue field has finite projective dimension
is regular. -/
theorem isRegularLocalRing_of_hasPDLT [IsLocalRing R] [IsNoetherianRing R] (n : ℕ)
    (hn : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ maximalIdeal R)) n) :
    IsRegularLocalRing R :=
  isRegularLocalRing_of_hasPDLT_aux _ R le_rfl n hn

end RamanujanPetersson.JacDivisors


end


