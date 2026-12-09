-- Prove2me | Definitions.hex_b0.hex_bf.Def_RPLib_FX_Lisse2D_061
-- name    : RPLib_FX_Lisse2D_061
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:22:37.584302+00:00
-- url     : https://prove2.me/theorems/b0bff250-e381-58b4-960a-3969962620e5
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 061
-- statement:
--   File 061 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
--   * `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
import Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
import Definitions.hex_00.hex_5e.Def_RPLib_FX_Lisse2D_053

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 061

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
* `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
-/

set_option autoImplicit false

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

theorem ell_le_of_le (hd : d.Axioms0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    d.ell D ≤ d.ell D' ∧ rI (d.LD D) (d.LD D') = Fintype.card Fq ^ (d.ell D' - d.ell D) := by
  have := card_LD_mul (d := d) h
  rw [card_LD hd, card_LD hd] at this
  exact pow_eq_pow_mul (one_lt_q (Fq := Fq)) this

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

theorem fieldEquiv_apply (t : L ⊗[Fq] F) : fieldEquiv hli hsp t = tensorMap Fq L F F' F t :=
  algebraMap_tensorToA' (A := F) (F := F) (c := c) (algebraMap F' F').injective hcF t

section Rings

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

variable {j u0 G}

/-- The same at any point `x = j u0`. -/
theorem exists_push_sec' (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart u0 G) (x : X) (hx : j u0 = x)
    (hone : ∀ (W : X.Etale) (d : (geomPtAt x).point.fiber.obj W), ∃ (W2 : X.Etale) (g : W2 ⟶ W)
      (d' : (geomPtAt x).point.fiber.obj W2), (geomPtAt x).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = x → W2.hom w₂ = x → w₁ = w₂)
    (W : X.Etale) (b : (geomPtAt x).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) x)
    (hst : ∀ σ : Gal x, (galAct x σ).app W b = b → galRep Λ ((push j Λ).obj G) x σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt x).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  subst hx
  exact exists_push_sec hgen hG hch hone W b m hst

end Push

section Spec

end Spec

end RamanujanPetersson.EtCompact.RelFull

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

end Equiv

section Chain

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- `chainGal` moved to arbitrary points. -/
def trGal (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1) :
    Gal x0 ≃* Gal x1 := by
  subst h0 h1
  exact chainGal j' i η

omit [IsDomain A0] [IsDomain A] in
theorem trIso_galRep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) x0) :
    (trIso A0 A j' i Λ G η h0 h1).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) x0 σ m) =
      galRep Λ G x1 (trGal A0 A j' i η h0 h1 σ) ((trIso A0 A j' i Λ G η h0 h1).hom.hom m) := by
  subst h0 h1
  exact chainIso_galRep j' i Λ G η σ _ (galTr_chainGal j' i η σ).symm m

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_CP4a_Res =====
section

/-!
# S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants

For a nonzero prime `Q` of the pro-chart `B = proChart A K R0` with finite residue ring `R0 ⧸ (Q ∩ R0)` of order a
power of `q = p^e`, and assuming `K_U` contains primitive `(q^a - 1)`-th roots of unity for every `a ≥ 1`:

* `constSub`: the constants of `K_U` that lie in `B` form a subring;
* `const_eq_of_sub_mem`: two constants congruent mod a proper ideal are equal;
* `exists_const_sub_mem`: every element of `B` is congruent mod `Q` to a constant;
* `resEquiv`: so `constSub ≃+* B ⧸ Q`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Field

end Field

section Res

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  (p e : ℕ) [hp : Fact p.Prime] [CharP K p]

variable {A K R0 p e}

theorem mkConst_mem (he : 0 < e) (y : maxUnram A K) (hy : IsConst (p ^ e) y) :
    mkConst (R0 := R0) he y hy ∈ constSub A K R0 p e := hy

end Res

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacChunkB_R =====
section

/-!
# Group chunk B2 (unit S4-JacChunkB): right translations of `G`

* `Rb b`: `g ↦ act (g, b)`, value `PtT g * λ_b`;
* `Rinv b`: glued from `ι σ ∘ ρ_b⁻¹` on the target of `ρ_b`, value `PtT g * λ_b⁻¹`;
* `exists_R`: for every `τ ∈ H` a `k`-endomorphism `R` of `G` with `PtT (R g) = PtT g * τ` at closed points.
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

section Rinv

variable (b : X) (hb : IsClosed {b})

lemma rinv_cov (g : G C.H) (hg : IsClosed {g}) :
    ∃ σ : C.H, ∃ p : (C.rho b hb).symm.toPartialMap.domain.toScheme,
      ((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ) p = g := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨σ, x, hx⟩ := exists_chart C.H g
  have hxc : IsClosed {x} := isClosed_of_ι C.H σ x (by rw [hx]; exact hg)
  have hne : (((C.rho b hb).symm.toPartialMap.domain : X.Opens) : Set X).Nonempty :=
    (C.rho b hb).dense_target.nonempty
  obtain ⟨y, hy, -, hyc⟩ := exists_closed_inter _ _ hne hne
  let σ' : C.H := ⟨(σ : Bir k X) * C.lamB x hxc * (C.lamB y hyc)⁻¹,
    mul_mem (mul_mem σ.2 (C.lamB_mem_H x hxc)) (inv_mem (C.lamB_mem_H y hyc))⟩
  exact ⟨σ', ⟨y, hy⟩, ((C.ι_eq_iff_mul σ' σ y hyc x hxc).2 (inv_mul_cancel_right _ _)).trans hx⟩

end Rinv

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

/-- **The class homomorphism** `H → A`, `σ ↦ ψ (σ x) - ψ x`. -/
noncomputable def PhiHom (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) : C.H →* Multiplicative A :=
  MonoidHom.mk' (fun σ => Multiplicative.ofAdd (Phi ψ σ.1)) fun σ τ => by
    show Multiplicative.ofAdd (Phi ψ (σ.1 * τ.1)) = Multiplicative.ofAdd (Phi ψ σ.1) * Multiplicative.ofAdd (Phi ψ τ.1)
    rw [Phi_mul hψ hcomm _ _ σ.2 τ.2, ofAdd_add]

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_IsogDegB_Frob =====
section

/-!
# S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)

* If `π♯ : 𝒪_{A,e} → 𝒪_{A,e}` lands in the subring generated by `k` and the `p`-th powers
  (`CharP k p`), then `dπ = 1` (`dφ_eq_one_of_frob`): tangent vectors are pointed derivations, and
  these kill constants and `p`-th powers.
* For a commutative `A`, `polyEnd π F = F(π) = ∏ (π^∘n)^{F_n}` in the Hom-group; it is a
  homomorphism, `F ↦ F(π)` is additive, and `t ≫ π = 1` gives `t ≫ F(π) = t ^ F(0)`.
* Hence `dπ = 1` gives `d F(π) = F(0)`, and for `p ∤ F(0)` the map `F(π)` is a dominant separable
  isogeny with `deg F(π) = #Ker F(π)(k)` (`polyEnd_separable`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA Polynomial

universe u

section Kill

end Kill

section Poly

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

theorem coeff_dφ_polyEnd (π : A ⟶ A) [IsMonHom π] (hπ : dφ π = 1) (F : ℤ[X]) (t : Tan A)
    (r : A.left.presheaf.stalk (pt A 1)) :
    coeff (dφ (polyEnd π F) t) r = (F.coeff 0 : k) * coeff t r := by
  rw [dφ_polyEnd π hπ, coeff_zpow]

end Poly

end RamanujanPetersson.IsogDegB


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

theorem psiL_regRep (γ : Γ) (w : MonoidAlgebra Λ Gf) :
    H.psiL hπ (((regRep Λ π).comp Γ.subtype) γ w) = H.psiL hπ w := by
  rw [← sub_eq_zero, ← map_sub]
  apply H.resQ_injective hπ
  rw [resQ_psiL, map_zero, regRepΓ_apply, mul_sub, ← mul_assoc,
    nrmS_mul_single (Γ.map π) _ (Subgroup.mem_map_of_mem π γ.2), sub_self]

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelA0b =====
section

/-!
# S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)

* `alpha0_mk₀`, **`sq1`**: `α₁ ∘ toQ = h0ToBdry ∘ α₀`.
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

omit [IsAlgClosed k] in
theorem alpha0_mk₀ (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G) :
    (alpha0 j K hG (Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ)) : stalk Λ G (genPt A)) =
      (((geomPtAt (genPt A)).stalkF Λ).map ψ).hom
        ((resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A)))) := by
  show Ring.inverse (vS Λ j) • h0Eval Λ G (genPt A) (h0Push j G (Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ))) = _
  rw [h0Push_mk₀, h0Eval_mk₀, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, vS_spec, map_smul,
    smul_smul, Ring.inverse_mul_cancel _ (vS_isUnit j), one_smul]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtPD2_A_H0c =====
section

/-!
# S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`

For `j : Spec A ⟶ P¹_k` an open immersion with nonempty boundary and `G` lisse on `Spec A`:
`H^0_c(U, G) ↪ H^0(P¹, j_* G)` (`cmp_injective_zero`), its image is `ker toQ` (`cmp_exact`), and
`α₁ ∘ toQ = h0ToBdry ∘ α₀` (`sq1`) with `α₀` injective and `h0ToBdry` injective (nonempty boundary).

* `alpha0_injective`, `P1.hc_zero_eq_zero_lisse`, `P1.subsingleton_hc_zero_lisse`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtCompact.CurveHn

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

section
variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (hG : IsLisse Λ G)

omit [IsAlgClosed k] in
/-- `α₀ : H^0(P¹, j_* G) → (M)^{π₁}` is injective. -/
theorem alpha0_injective : Function.Injective (alpha0 j K hG) := by
  intro y y' h
  have h1 := congrArg (fun m : CurveCoh.H0 (EssSurj.fibRep A K G hG) ⊤ =>
    vS Λ j • (m : stalk Λ G (genPt A))) h
  simp only [alpha0, smul_smul] at h1
  rw [Ring.mul_inverse_cancel _ (vS_isUnit (Λ := Λ) j), one_smul, one_smul] at h1
  exact (h0Push j G).injective ((h0EquivPi1 A Λ K G hG).injective (Subtype.ext h1))

end

end RamanujanPetersson.EtPD2A

end

end


