-- Prove2me | Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
-- name    : RPLib_FX_Lisse2D_052
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:18:42.701819+00:00
-- url     : https://prove2.me/theorems/985c8d73-d6b6-55de-9a19-7fc69e7a0615
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 052
-- statement:
--   File 052 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_IntersectC_Pit2`: S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
--   * `S4.Def_RP_Lefschetz_PtBlk`: S4-Lefschetz, L5c2: the block point count (generic)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_42.hex_73.Def_RPLib_FX_Lisse2D_039
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 052

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_IntersectC_Pit2`: S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
* `S4.Def_RP_Lefschetz_PtBlk`: S4-Lefschetz, L5c2: the block point count (generic)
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

variable [Fintype Fq]

theorem card_residue : Nat.card (Oinf Fq ⧸ Ideal.span {piInf Fq}) = Fintype.card Fq := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective _ (residue_bijective Fq))).symm

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

end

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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]

/-- **`H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}`** for lisse `G`. -/
def h0EquivPi1 (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    H Λ G 0 ≃+ (EssSurj.fibRep A K G hG).invariants :=
  (h0Equiv A Λ G hG).trans (LinearEquiv.ofEq _ _ (fibRep_invariants A Λ K G hG).symm).toAddEquiv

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

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

variable {d}

/-- `|L(D)| = q ^ ℓ(D)`. -/
theorem card_LD (hd : d.Axioms0) (D : ι →₀ ℤ) : Nat.card (d.LD D) = Fintype.card Fq ^ d.ell D := by
  have := finite_LD hd D
  have : Module.Finite Fq (d.LD D) := Module.Finite.of_finite
  rw [ell, Module.natCard_eq_pow_finrank (K := Fq), Nat.card_eq_fintype_card]

end Data

end RamanujanPetersson.RR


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

/-- `L ⊗[Fq] F ≃ F'`. -/
noncomputable def fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F' :=
  tensorEquiv (A := F) (A' := F') (F := F) (F' := F') (algebraMap F F).injective
    (algebraMap F' F').injective hli hsp hcF

section Rings

end Rings

end Galois

end RamanujanPetersson.PicDescent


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

theorem genus_eqK (hd : d.AxiomsK) : (d.genus : ℤ) = d.ell 0 + d.gamma := by
  rw [genus, iota_eqK hd, degD_zero, sub_zero]

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- Riemann's inequality `ℓ D ≥ deg D + ℓ 0 - g`. -/
theorem riemann_inequalityK (hd : d.AxiomsK) (D : ι →₀ ℤ) :
    d.degD D + d.ell 0 - d.genus ≤ d.ell D := by
  have := defect_le_gammaK hd D
  have := genus_eqK hd
  linarith

end Data

end RamanujanPetersson.RR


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

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem xMap_smul (f : B →ₐ[k] B') (σ : Equiv.Perm (Fin g)) (x : XPow k B g) :
    xMap f (σ • x) = σ • xMap f x := by
  rw [perm_smul_def, perm_smul_def, ← AlgHom.comp_apply, xMap_comp_permHom, AlgHom.comp_apply]

end Map

section Section

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacComplete_SecA =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)

* `ord_add_eq_of_lt'`: strict ultrametric equality for `Place.ord`.
* `cnt_eq_ord`: `cnt` at `ptP φ` is the order of `incB`.
* `exists_cnt_eq_one`: a uniformizer at a closed point; `finite_zero`: finitely many zeros.
* `exists_avoid`: prime avoidance: an element vanishing at `φ0` but at no point of a finite `S ∌ φ0`.
* **`exists_simple`**: for every closed point `φ0` of `Rfin` there is `g ≠ 0` with `φ0 g = 0` and only simple
  zeros (`g = t + μ (t·t + w·w·w)`, `t` a uniformizer at `φ0`, `w` vanishing at `φ0` but not at the other zeros of `t`,
  `μ` generic for the fibres of `(t·t + w·w·w)/t`, which has a simple zero at `φ0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecA

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem exists_cnt_eq_one (φ : Rfin K F →ₐ[K] K) : ∃ t : Rfin K F, t ≠ 0 ∧ Places.cnt (ptP φ) t = 1 := by
  obtain ⟨π, hπ⟩ := (ptP φ).intValuation_exists_uniformizer
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine ⟨π, hπ0, ?_⟩
  have h2 : Places.ord (ptP φ) (algebraMap (Rfin K F) F π) = 1 := by
    rw [Places.ord, HeightOneSpectrum.valuation_of_algebraMap, hπ, WithZero.log_exp, neg_neg]
  rw [PlacesK.ord_algebraMap _ hπ0] at h2
  exact_mod_cast h2

end SecA

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacChunkA_Pt =====
section

/-!
# Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`

For a strict chunk `C` with `H := C.H` and `G := G C.H`:
* `ι_eq_iff_mul`: for closed `x y`, `ι σ x = ι τ y ↔ σ λ_x = τ λ_y`;
* `Pt C : {g : G // IsClosed {g}} → C.H`, `ι σ x ↦ σ λ_x` (`Pt_ι`), equivariant for the left action (`Pt_L`);
* `PtEquiv C : {g : G // IsClosed {g}} ≃ C.H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Charts

variable (H : Subgroup (Bir k X))

lemma ι_eq_of_rel (σ τ : H) (x : X) (hW : x ∈ VH H σ τ) : ι H τ (tHH H σ τ ⟨x, hW⟩).1 = ι H σ x :=
  congrArg (fun φ => φ ⟨x, hW⟩) (ι_glue H σ τ)

end Charts

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- Two closed chart points agree in `G` iff the corresponding elements `σ λ_x` agree. -/
theorem ι_eq_iff_mul (σ τ : C.H) (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y}) :
    ι C.H σ x = ι C.H τ y ↔ (σ : Bir k X) * C.lamB x hx = (τ : Bir k X) * C.lamB y hy := by
  have hm : (τ : Bir k X)⁻¹ * (σ : Bir k X) ∈ C.H := mul_mem (inv_mem τ.2) σ.2
  constructor
  · intro h
    obtain ⟨hW, e⟩ := ι_eq_rel C.H σ τ x y h
    have t : Takes ((τ : Bir k X)⁻¹ * (σ : Bir k X)) x y := ⟨W_le _ hW, (tH_apply (σ : Bir k X) τ ⟨x, hW⟩).symm.trans e⟩
    have h' := C.RC_fwd _ hm x hx y hy t
    rw [mul_assoc] at h'
    exact inv_mul_eq_iff_eq_mul.1 h'
  · intro h
    have h' : ((τ : Bir k X)⁻¹ * (σ : Bir k X)) * C.lamB x hx = C.lamB y hy := by rw [mul_assoc, h, inv_mul_cancel_left]
    have t := C.RC_bwd _ hm x hx y hy h'
    have hW : x ∈ VH C.H σ τ := C.RC_W _ hm x hx y hy t
    have e : (tHH C.H σ τ ⟨x, hW⟩).1 = y :=
      (tH_apply (σ : Bir k X) τ ⟨x, hW⟩).trans (Takes.unique (takes_self _ x _) t)
    rw [← ι_eq_of_rel C.H σ τ x hW, e]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)

For a strict group chunk `C` with commutative group `H` and a function `ψ : X → A` to an additive group that is
additive for the chunk law at closed points (`ChunkAdd C ψ`):
* `lam_add`: `ψ (λ_a z) = ψ a + ψ z`; `add_eq_of_lamB`: `λ_a λ_b = λ_c λ_d → ψ a + ψ b = ψ c + ψ d`;
* `Phi ψ σ = ψ y - ψ x` for any closed `x`, `y` with `σ x = y` (`Phi_spec`); `Phi_mul`, `Phi_lamB`;
* `PhiHom : C.H →* Multiplicative A`; `PhiHom_injective` when `ψ` is rigid at the outputs of the law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicH

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable {C : StrictChunk (X ↘ Spec (.of k))} {A : Type*} [AddCommGroup A] {ψ : X → A}

lemma Phi_mul (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (σ τ : Bir k X) (hσ : σ ∈ C.H)
    (hτ : τ ∈ C.H) : Phi ψ (σ * τ) = Phi ψ σ + Phi ψ τ := by
  obtain ⟨x, hx, hxc⟩ := exists_closed_in k ((rep τ).comp (rep σ)).domain
    ((rep τ).comp (rep σ)).dense_domain.nonempty
  obtain ⟨h1, h2⟩ := (mem_comp_domain _ _).1 hx
  have hv := isClosed_hom_apply (k := k) (rep τ) x h1 hxc
  have hw := isClosed_hom_apply (k := k) (rep σ) _ h2 hv
  have t1 := takes_self τ x h1
  have t2 := takes_self σ _ h2
  rw [Phi_spec hψ hcomm (σ * τ) (mul_mem hσ hτ) hxc hw (Takes.comp t1 t2 rfl),
    Phi_spec hψ hcomm σ hσ hv hw t2, Phi_spec hψ hcomm τ hτ hxc hv t1]
  abel

end PicH

end RamanujanPetersson.JacComplete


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

theorem exists_lifts_incL (r : (kbar Fq Ω)[X]) : ∃ j, r ∈ lifts (incL Fq Ω j) := by
  obtain ⟨j, hj⟩ := exists_coeff_mem (fun j => Set.range (incL Fq Ω j)) (fun _ _ h => range_incL_mono Fq Ω h)
    (fun j => ⟨0, map_zero _⟩) (fun c => by
      obtain ⟨j, hj⟩ := exists_lev_of_mem_kbar c.2
      exact ⟨j, ⟨⟨c, hj⟩, rfl⟩⟩) r
  exact ⟨j, (lifts_iff_coeff_lifts r).mpr hj⟩

end Lev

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

end PairInt

section Cont

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem coe_incF (j : ℕ) (y : Fc Fq F Ω (lev j)) : ((incF Fq F Ω j y : Fbar Fq F Ω) : Ω) = (y : Ω) :=
  IntermediateField.coe_inclusion _ y

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_IntersectC_Pit2 =====
section

/-!
# S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)

* `infinite_pts`: a closed set containing a proper specialization `z ⤳ y` has infinitely many
  `k`-points (Jacobson).
* `locPrin_effI`: the ideal sheaf of an effective Weil divisor is locally principal.
* `pit_transl`: a point of codimension `> i` in the intersection of `i` translates of `effI D` has a
  proper generalization in that intersection.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

/-- The ideal sheaf of an effective Weil divisor is locally principal. -/
theorem locPrin_effI {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {D : AlgebraicCycle X ℤ} (hD : D ∈ weilDivisors X) (hfin : (Function.support D).Finite)
    (x : X) : ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧ ∃ u, (effI D).ideal W = Ideal.span {u} := by
  obtain ⟨W, hxW, u, -, hu, -⟩ := effGen hufd hD hfin x
  exact ⟨W, hxW, u, hu⟩

section Pts

end Pts

section Transl

end Transl

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_Cone_E4SEq =====
section

/-!
# S4-PD E4S, part 3: the top term of the cone is `A_Γ`

From `ResHyp` (E4SRes): `R̄ : C = coker d¹ → A` is injective, `Ψ : A_Γ → C`, `[w] ↦ [ε_{s0} · w]` at `s0`, satisfies
`R̄ (Ψ [w]) = N_P · w`, and is a `Gf`-equivariant bijection.
* `cokResEquiv H hπ : C ≃ₗ[Λ] A_Γ`, `cokResEquiv_equiv`: it intertwines `cokRep (d1I ..)` and `rRepΓ π Γ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G))

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

theorem resQ_injective : Function.Injective (H.resQ hπ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 (H.mem_range_of_resL_eq_zero hπ e hx)

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Fix =====
section

/-!
# Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)

* `abhy p N f = X^(N(p+1)) - f X^N + 1 ∈ A[X]`; in characteristic `p`, `z · G'(z) = -N` at every root
  (`abhy_ud`), so every root lies in `K_U` when `N` is a unit of `A` (`mem_maxUnram_abhy`).
* `valuation_smul_lt_one`: an inertia element preserves `v_P(w) < 1`.
* `fix_small_root`: an inertia element fixes the unique root `w` with `v_P(w) < 1` of a split trinomial
  `X^(p+1) - F X + 1` with `1 < v_P(F)` and `F` fixed (Newton uniqueness, `trin_existsUnique_small`).
* `one_lt_valuation_level`: a pole of `a ∈ K` at `x = Q ∩ R0` is a pole at the prime `Q ∩ B_L` of every level.
* `fix_of_inertia_small`: pro-chart inertia elements fix the small root at a finite Galois level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Abhy

variable {A : Type} [CommRing A]

variable {K : Type} [Field K] [Algebra A K]

/-- **T5 applied.** Every root of the Abhyankar polynomial lies in `K_U`. -/
theorem mem_maxUnram_abhy {p : ℕ} [CharP K p] (hp : 0 < p) {N : ℕ} (hN : IsUnit (N : A)) (f : A)
    {y : AlgebraicClosure K} (hy : aeval y (abhy p N f) = 0) : y ∈ maxUnram A K := by
  have : Nontrivial A := (algebraMap A (AlgebraicClosure K)).domain_nontrivial
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [Nat.cast_zero] at hN
    exact not_isUnit_zero hN)
  exact mem_maxUnram_of_ud (abhy_monic hp hN0 f) _ (abhy_ud hN f) hy

end Abhy

section Gen

end Gen

section Level

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelA0a =====
section

/-!
# S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`

* `sq3`, `alpha0`, `alpha0_surjective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

/-- **`α₀ y := v⁻¹ • (h0Push y)_η̄ ∈ M^{π₁}`.** -/
def alpha0 (y : H Λ ((push j Λ).obj G) 0) : CurveCoh.H0 (EssSurj.fibRep A K G hG) ⊤ :=
  ⟨Ring.inverse (vS Λ j) • (h0EquivPi1 A Λ K G hG (h0Push j G y) : stalk Λ G (genPt A)),
    (CurveCoh.mem_H0 _ _ _).2 fun g => by
      rw [map_smul, (h0EquivPi1 A Λ K G hG (h0Push j G y)).2 g.1]⟩

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PtBlk =====
section

/-!
# S4-Lefschetz, L5c2: the block point count (generic)

`card_fixed_blk`: let `Γ ≤ G` be a subgroup whose translates of `w0` satisfy the normalization `Rp`, and such that
every normalized translate comes from `Γ H`. If `π : G →* Gf` has `Γ ∩ H = Γ ∩ ker π` and, on `Γ`, the condition
`y⁻¹ F y ∈ H` reads `(π y a)⁻¹ π(F) (π y a) = γ`, then the normalized `Fr`-fixed points of `C` over `u` are counted
by `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtBlk

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]
variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- **L5c2: the block point count.** -/
theorem card_fixed_blk (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) [IsAlgClosed Ω]
    [FaithfulSMul C B] (Fr : Ω →+* Ω) (u : A →+* Ω)
    (hfin : ∀ w : B →+* Ω, w.comp (algebraMap A B) = u → Finite (B ⧸ RingHom.ker w))
    (w0 : B →+* Ω) (hw0 : w0.comp (algebraMap A B) = u) (F : G) (hF : ∀ b, Fr (w0 b) = w0 (F • b))
    (Rp : (C →+* Ω) → Prop) (Γ : Subgroup G) (hRpΓ : ∀ y ∈ Γ, Rp (ptRes C w0 y))
    (hRpD : ∀ x : G, Rp (ptRes C w0 x) → ∃ y ∈ Γ, ∃ h ∈ H, x = y * h)
    {Gf : Type} [Group Gf] (π : G →* Gf) (hΓH : ∀ y ∈ Γ, y ∈ H ↔ π y = 1) (a γ : Gf)
    (hcond : ∀ y ∈ Γ, y⁻¹ * F * y ∈ H ↔ (π y * a)⁻¹ * π F * (π y * a) = γ) :
    Nat.card {v : C →+* Ω // (v.comp (algebraMap A C) = u ∧ Fr.comp v = v) ∧ Rp v} =
      Nat.card {p : Gf // p ∈ Γ.map π ∧ (p * a)⁻¹ * π F * (p * a) = γ} := by
  have hpos : 0 < Nat.card (H.subgroupOf Γ) := Nat.card_pos
  have h1 := card_blk_pts H hun Fr u hfin w0 hw0 F hF Rp Γ hRpΓ hRpD
  have h2 := card_blk_grp H Γ π hΓH F a γ
  have e12 : Nat.card {y : Γ // (y : G)⁻¹ * F * y ∈ H} =
      Nat.card {y : Γ // (π y * a)⁻¹ * π F * (π y * a) = γ} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y => hcond y y.2)
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans (e12.trans h2))

end PtBlk

end

end Lefschetz
end RamanujanPetersson


end


