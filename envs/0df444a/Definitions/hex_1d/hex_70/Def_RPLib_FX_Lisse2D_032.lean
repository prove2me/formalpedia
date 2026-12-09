-- Prove2me | Definitions.hex_1d.hex_70.Def_RPLib_FX_Lisse2D_032
-- name    : RPLib_FX_Lisse2D_032
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:08:32.226567+00:00
-- url     : https://prove2.me/theorems/1d70e342-07df-5fa8-8b84-7e87257ed8d0
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 032
-- statement:
--   File 032 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
--   * `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 032

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.Places_C`: 8. Functions without poles are constants
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
* `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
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

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
theorem h0Eval_injective (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    Function.Injective (h0Eval Λ G (genPt A)) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  apply (Abelian.Ext.addEquiv₀ (X := unitSh Λ (Spec (CommRingCat.of A))) (Y := G)).injective
  rw [map_zero]
  refine stalk_faithful (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of A))) hG.isLocConst (geomPtAt (genPt A)) ?_
  rw [Functor.map_zero]
  refine stalk_unitSh_hom_ext Λ (genPt A) ?_
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hα

end Spec

end RamanujanPetersson.EtCompact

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

theorem mem_LD_iff_div {D : ι →₀ ℤ} {f : F} (hf : f ≠ 0) : f ∈ d.LD D ↔ 0 ≤ d.div f + D := by
  rw [mem_LD, Finsupp.le_def]
  refine forall_congr' fun i => ?_
  rw [d.v_eq_exp hf, exp_le_exp, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- Multiplication by `z ≠ 0` maps `L(D + div z)` onto `L(D)`. -/
theorem map_mul_LD {z : F} (hz : z ≠ 0) (D : ι →₀ ℤ) :
    (d.LD (D + d.div z)).map (LinearMap.mulLeft Fq z) = d.LD D := by
  have key : ∀ (E : ι →₀ ℤ) (g : F), g ∈ d.LD (E + d.div z) ↔ z * g ∈ d.LD E := by
    intro E g
    simp only [mem_LD, map_mul, d.v_eq_exp hz, exp_mul_le_exp_iff, Finsupp.coe_add, Pi.add_apply]
    refine forall_congr' fun i => ?_
    rw [sub_neg_eq_add]
  ext f
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (key D g).1 hg
  · intro hf
    refine ⟨z⁻¹ * f, (key D _).2 ?_, ?_⟩
    · rwa [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]

theorem ell_add_div {z : F} (hz : z ≠ 0) (D : ι →₀ ℤ) : d.ell (D + d.div z) = d.ell D := by
  have hinj : Function.Injective (LinearMap.mulLeft Fq z) := fun a b h => by
    simpa [LinearMap.mulLeft_apply, hz] using h
  unfold ell
  rw [← d.map_mul_LD hz D]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (LinearMap.mulLeft Fq z) hinj (d.LD (D + d.div z))))

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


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

theorem isIntegral_poly_of_ord_nonneg {f : F}
    (h : ∀ P : HeightOneSpectrum (Rfin Fq F), 0 ≤ ord P f) : IsIntegral Fq[X] f := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := F) f
    (fun P => valuation_le_one_of_neg_log_nonneg P (h P))
  exact a.2

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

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

/-- The stalk values `H^0(Y, Q) → ∏_{s ∈ S} Q_s̄`. -/
def h0Pt (Q : EtSh Λ Y) (S : Finset Y) : H Λ Q 0 →+ ((s : S) → stalk Λ Q s) where
  toFun α s := h0Eval Λ Q s α
  map_zero' := by
    funext s
    exact map_zero _
  map_add' α β := by
    funext s
    exact map_add _ α β

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

variable (x0 G)

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

theorem orbFun_equi (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    Equi x0 G (orbFun x0 G b m) := by
  intro σ a
  by_cases ha : ∃ τ : Gal x0, (galAct x0 τ).app V b = a
  · obtain ⟨τ, rfl⟩ := ha
    rw [← galAct_mul, orbFun_val hst (σ * τ), orbFun_val hst τ, galRep_mul_apply]
  · have ha' : ¬ ∃ τ : Gal x0, (galAct x0 τ).app V b = (galAct x0 σ).app V a := by
      rintro ⟨τ, hτ⟩
      refine ha ⟨σ⁻¹ * τ, ?_⟩
      rw [galAct_mul, hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
    unfold orbFun
    rw [dif_neg ha, dif_neg ha', map_zero]

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_StkEq =====
section

/-!
# S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`

`k = k̄`, `A` a normal noetherian domain of finite type over `k`, `t` a closed point of `Spec A`, `j : U ⟶ Spec A` a
nonempty open, `G` lisse on `U`, `M = (j_* G)_η̄` the generic stalk with its `Gal(η)`-action, `II A t` the inertia
group at `t` (SpInv).

* `invII A t F`: the `II A t`-invariants of the generic stalk of `F`.
* `spInv`: the specialization map `F_t̄ → F_η̄` into the invariants (C2: `galRep_spEta`).
* **`stalkEquiv`** (b2): for `F = j_* G` it is a linear equivalence (C3 `spEta_injective`, C4 `fixed_mem_range`).
* `stalkEquiv_germ` (C5): on germs of sections it is the generic germ (`spEta_germ`); for a section over `Spec A`
  (i.e. `y ∈ H⁰(U, G)`) this is the inclusion `M^{π₁} ⊆ M^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- The specialization map `F_t̄ → F_η̄^{II}`. -/
def spInv (F : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ F t →ₗ[Λ] invII A t F :=
  LinearMap.codRestrict (invII A t F)
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom
    (fun x => (mem_invII A t F _).2 fun σ hσ => galRep_spEta k A t ht Λ F σ hσ x)

theorem spInv_apply (F : EtSh Λ (Spec (CommRingCat.of A))) (x : stalk Λ F t) :
    (spInv k A t ht F x : stalk Λ F (GenBr.genPt A)) =
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom x :=
  rfl

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_JacComplete_Sep2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)

* `fp K F p`: the field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`;
* `adjoin_fp_eq_top`, `finrank_fp_le`: `F = F^p⟮x⟯` and `[F : F^p] ≤ p` when `F / K⟮x⟯` is separable;
* `exists_sum_pow`: every `y` is `Σ_{r<p} h^r c_r^p` when a valuation has `v h = exp (-1)`;
* `mem_range_of_sum_pow`, `isSeparable_of_sum_pow`: then `F` is separable over `K⟮h⟯`;
* **`isSeparable_adjoin_of_val`**: `F / K⟮h⟯` is separable for every `h` of valuation `exp (-1)` (any
  characteristic, `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental).
-/

set_option autoImplicit false

open IntermediateField Polynomial Module
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fp

variable (K : Type*) (F : Type u) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  [CharP K p] [PerfectRing K p] [CharP F p]

/-- `[F : F^p] ≤ p`. -/
theorem finrank_fp_le (x : F) [Algebra.IsSeparable K⟮x⟯ F] : finrank (fp K F p) F ≤ p := by
  have hp : p.Prime := Fact.out
  rw [finrank_fp_eq K F p x]
  have h0 := X_pow_sub_C_ne_zero hp.pos (⟨x ^ p, (mem_fp K F p (x ^ p)).2 ⟨x, rfl⟩⟩ : fp K F p)
  have h1 := minpoly.degree_le_of_ne_zero (fp K F p) x h0 (aeval_fp K F p x)
  rw [degree_X_pow_sub_C hp.pos] at h1
  exact natDegree_le_of_degree_le h1

theorem finiteDimensional_fp (x : F) [Algebra.IsSeparable K⟮x⟯ F] : FiniteDimensional (fp K F p) F :=
  Module.finite_of_finrank_pos (by
    rw [finrank_fp_eq K F p x]; exact minpoly.natDegree_pos (isIntegral_fp K F p x))

end Fp

section Pinsep

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_C =====
section

/-!
# Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains

For a Dedekind domain `S` that is an algebra over a field `K`, `dq K I = dim_K (S ⧸ I)` (in `ℕ∞`)
is additive on products of nonzero ideals (`dq_mul`), so `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). This replaces the cardinality counting of S3-Places (which needs a finite
field). Also: `dim_K Oinf/(y) = -intDegree y` for the valuation ring at infinity of `K(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.RR (cd cd_add cd_sup_left cd_comap cd_eq_zero_iff cd_eq_map)
open RamanujanPetersson.Places (Oinf piInf ord cnt ord_algebraMap mem_Oinf_iff' coe_piInf X_ne_zero' piInf_ne_zero)

section DimQuot

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [Algebra K S]

variable {K}

variable [IsDedekindDomain S]

theorem dq_pow {P : Ideal S} (hP : P ≠ ⊥) (n : ℕ) : dq K (P ^ n) = n * dq K P := by
  induction n with
  | zero => simp [dq_top]
  | succ n ih =>
    have hP0 : P ≠ 0 := by rwa [Ideal.zero_eq_bot]
    have hn : P ^ n ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact pow_ne_zero n hP0
    rw [pow_succ, dq_mul hn hP, ih]
    push_cast; ring

end DimQuot

end RamanujanPetersson.PlacesK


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

theorem xF_ne_zeroK : xF K F ≠ 0 := by
  rw [xF, Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)]; exact X_ne_zero

theorem xF_inv_eqK : (xF K F)⁻¹ = algebraMap (Places.Rinf K F) F
    (algebraMap (Places.Oinf K) (Places.Rinf K F) (Places.piInf K)) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Places.Oinf K) (RatFunc K) F]
  show _ = algebraMap (RatFunc K) F (1 / RatFunc.X)
  rw [xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F, RatFunc.algebraMap_X, one_div,
    map_inv₀]

end RiemannInputK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacSymA_D =====
section

/-!
# S4-JacSymA, file D: `X^g` is integral

For `k` algebraically closed and `B` a finitely generated `k`-algebra that is a domain (an affine chart of an
integral curve), the coordinate ring `XPow k B g = ⨂[k] B` of `X^g` is a domain. Proof: `B ⊗[k] A` is a domain for
every `k`-algebra domain `A` (coordinates in a `k`-basis of `A`, evaluation at `k`-points of `B` and the
Nullstellensatz), and `X^(n+1) → B ⊗ X^n` is injective (it has the left inverse `B ⊗ X^n → X^(n+1)`).
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section liftFam

end liftFam

section cons

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

/-- `B ⊗ X^n → X^(n+1)`: the first factor goes to slot `0`, the others to slots `1, ..., n`. -/
noncomputable def consHom : B ⊗[k] XPow k B n →ₐ[k] XPow k B (n + 1) :=
  Algebra.TensorProduct.lift (inc 0) (liftFam (fun j : Fin n => inc j.succ)) (fun _ _ => Commute.all _ _)

/-- `X^(n+1) → B ⊗ X^n`, `b_0 ⊗ b_1 ⊗ ... ⊗ b_n ↦ b_0 ⊗ (b_1 ⊗ ... ⊗ b_n)`. -/
noncomputable def unconsHom : XPow k B (n + 1) →ₐ[k] B ⊗[k] XPow k B n :=
  liftFam (fun i : Fin (n + 1) => Fin.cases (motive := fun _ => B →ₐ[k] B ⊗[k] XPow k B n)
    (Algebra.TensorProduct.includeLeft (S := k)) (fun j => Algebra.TensorProduct.includeRight.comp (inc j)) i)

end cons

section domain

end domain

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_MonPts =====
section

/-!
# S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division

* `monPoly w ∈ Sym^d(B)[X]`: the monic polynomial `∏_l (X - w_l)` with symmetric coefficients
  (`map_symPt_monPoly`: its value at the point `a_1 + ... + a_d` is `∏_l (X - a_l(w))`).
* `exists_zeroSet`: for `s ∈ B` with `B/(s)` finite-dimensional over the algebraically closed `k` and
  one `w0` whose multiplication has separable characteristic polynomial, the `k`-points of `B` vanishing
  at `s` form a finset `Z` with `#Z = dim B/(s)` and `charpoly (w mod s) = ∏_{φ ∈ Z} (X - φ(w))`.
* `prod_divByMonic_sdiff`, `enumF` / `prod_enumF`, `prod_eq_sign_coeff_zero`: the exact division
  `∏_Z /ₘ ∏_A = ∏_{Z \ A}`, an enumeration of a finset, and `∏ u = (-1)^# · coeff 0 (∏ (X - u))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Polynomial Module

section MonPoly

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

/-- `∏_l (X - w_l)` over `X^g(B)`. -/
noncomputable def monE (w : B) : (XPow k B g)[X] := ∏ l, (X - C (inc l w))

theorem monic_monE (w : B) : (monE (k := k) (g := g) w).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

end MonPoly

section Zero

end Zero

section Div

end Div

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Div =====
section

/-!
# S4-JacLaw, file O8d: divisors of good sections

* `not_isField_Rfin`; `ptP φ`: the prime divisor `ker φ` of a point `φ` of the chart `B = Rfin K F`
  (`ptP_injective`, `exists_ptP`, `mem_ptP`).
* `Zdiv S = Σ_{φ ∈ S} [ptP φ]`: `Zdiv_inl_ptP`, `Zdiv_inr`, `Zdiv_union`, `Zdiv_nonneg`, `Zdiv_injective`.
* `cnt_ne_zero_iff`: `cnt P b ≠ 0 ↔ b ∈ P`; `apply_eq_zero_of_ord`.
* **`div_sec`**: at a good point the `N` zeros of `s = sec y` are simple, `div s = Zdiv Z(s) - Hn`;
  `div_sec'`: `div s = Zdiv (ptSet y) + Zdiv (nuF y) - Hn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Div

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
theorem not_isField_Rfin : ¬ IsField (Places.Rfin K F) := fun h => by
  have : Algebra.IsIntegral K[X] (Places.Rfin K F) :=
    IsIntegralClosure.isIntegral_algebra (R := K[X]) (A := Places.Rfin K F) (B := F)
  exact Polynomial.not_isField K
    ((Algebra.IsIntegral.isField_iff_isField (FunctionField.ringOfIntegers.algebraMap_injective K F)).2 h)

theorem cnt_ne_zero_iff (P : HeightOneSpectrum (Places.Rfin K F)) {b : Places.Rfin K F} (hb : b ≠ 0) :
    Places.cnt P b ≠ 0 ↔ b ∈ P.asIdeal := by
  rw [Places.cnt, Associates.count_ne_zero_iff_dvd
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]) P.irreducible, Ideal.dvd_span_singleton]

end Div

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Law =====
section

/-!
# S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities

* `eq_of_ptSet_eq`: reduced points of `Sym^n` with the same support are equal.
* `back_mr`, `back_rm` (supports, two swap steps each): `r(a, m(a,b)) = b` and `m(a, r(a,c)) = c`.
* Generic source `T` (reduced, f.g.): `mOut D3 D2 c0 c1 φa φb : Sym^g → T[1/u3][1/u2]` with points
  `ν2(ν3(a + b + c0) + c1)`, and `rOut D3 D2 c0 c1 φa φc` with points `ν3(a + ν2(c + c1) + c0)` (the inverse
  `l(c,b)` of the other translation is `rOut` with `φa := φb` and its own data); point lemmas `pts_mOut`, `pts_rOut`.
* Composite identities at points: `r_mOut`, `l_mOut`, `m_rOut`, `m_lOut`.
* `LawData K F`: padding tuples and six choice data (roles m, r, l at levels 3 and 2, same `Hn` per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

end NuData

section Maps

end Maps

section Comp

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T] {T' : Type*} [CommRing T'] [Algebra K T'] [IsReduced T'] [Algebra.FiniteType K T']

theorem card_image_tuple {r : ℕ} (c : Fin r → (Places.Rfin K F →ₐ[K] K)) [DecidableEq (Places.Rfin K F →ₐ[K] K)] :
    (Finset.univ.image c).card ≤ r :=
  Finset.card_image_le.trans_eq (by simp)

end Comp

end RamanujanPetersson.JacLaw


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

/-- Re-charting, backward: if `σ ∈ H` and `σ λ_x = λ_y`, then `σ` sends `x` to `y`. -/
theorem RC_bwd (σ : Bir k X) (hσ : σ ∈ C.H) (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y})
    (h : σ * C.lamB x hx = C.lamB y hy) : Takes σ x y := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨u, hux, huy, hu⟩ := exists_closed_inter (C.lam x hx).toPartialMap.domain
    (C.lam y hy).toPartialMap.domain (C.lam_ne x hx) (C.lam_ne y hy)
  have tp : Takes σ ((C.lam x hx).toPartialMap.hom ⟨u, hux⟩) ((C.lam y hy).toPartialMap.hom ⟨u, huy⟩) :=
    Takes.comp (C.lamB_inv_takes x hx u hux) (C.lamB_takes y hy u huy) (eq_mul_inv_of_mul_eq h)
  have t1 : Takes (σ * C.rhoB u hu) x ((C.lam y hy).toPartialMap.hom ⟨u, huy⟩) :=
    Takes.comp ((C.rhoB_takes u hu x (C.lam_mem_rho x hx u hu hux)).val_eq (C.lam_eq_rho x hx u hu hux))
      tp rfl
  have t2 : Takes (C.rhoB u hu)⁻¹ ((C.lam y hy).toPartialMap.hom ⟨u, huy⟩) y :=
    (C.rhoB_inv_takes u hu y (C.lam_mem_rho y hy u hu huy)).src_eq (C.lam_eq_rho y hy u hu huy)
  refine Takes.comp t1 t2 ?_
  rw [C.H_comm_rhoB σ hσ u hu, inv_mul_cancel_left]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_CommH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)

* `ChunkComm C`: the law of a strict group chunk is commutative at closed points, `m(a,b) = m(b,a)`.
* `lamB_eq_rhoB`, `H_comm_of_chunkComm`: then `λ_a = ρ_a` for every closed `a`, so the generators of `H` are central
  (every element of `H` commutes with every right translation, `H_comm_rhoB`) and `H` is commutative.
* `AffComm`, `chunkComm_toStrict`: commutativity of algebraic chunk data (`AffChunk`) at `K`-points passes to the
  strict chunk `toStrict`; `PreComm`, `affComm_toAff`: and from a `PreChunk` to its shrunken `toAff`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X]

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- **The chunk group of a commutative law is commutative.** -/
theorem H_comm_of_chunkComm (hc : ChunkComm C) (σ τ : C.H) : σ * τ = τ * σ := by
  have hle : C.H ≤ Subgroup.centralizer (C.H : Set (Bir k X)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨a, rfl⟩
    refine Subgroup.mem_centralizer_iff.2 fun σ hσ => ?_
    show σ * C.lamB a.1 a.2 = C.lamB a.1 a.2 * σ
    rw [lamB_eq_rhoB C hc a.1 a.2]
    exact C.H_comm_rhoB σ hσ a.1 a.2
  exact Subtype.ext ((Subgroup.mem_centralizer_iff.1 (hle τ.2)) σ σ.2)

end Strict

section Aff

end Aff

section Pre

end Pre

end RamanujanPetersson.JacComplete


end


