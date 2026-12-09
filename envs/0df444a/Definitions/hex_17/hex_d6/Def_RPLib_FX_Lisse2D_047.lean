-- Prove2me | Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
-- name    : RPLib_FX_Lisse2D_047
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:17:58.439464+00:00
-- url     : https://prove2.me/theorems/17d6eacb-3417-5ba8-a0d5-facdc6c8187c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 047
-- statement:
--   File 047 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_42.hex_73.Def_RPLib_FX_Lisse2D_039
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 047

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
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

theorem h0Equiv_apply (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (α : H Λ G 0) :
    (h0Equiv A Λ G hG α : stalk Λ G (genPt A)) = h0Eval Λ G (genPt A) α := rfl

end Spec

end RamanujanPetersson.EtCompact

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

variable [IsLocallyNoetherian Y] [CompactSpace Y]

/-- **`H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` is surjective** (`S` closed points with trivial `Gal`, `Q = 0` off `S`). -/
theorem h0Pt_surjective (Q : EtSh Λ Y) (S : Finset Y) (hS : ∀ s ∈ S, IsClosed ({s} : Set Y))
    (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) :
    Function.Surjective (h0Pt Q S) := by
  intro m
  have hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx Q y) := fun y hy => hQ y fun h => hy (hS y h)
  have : CompactSpace (etId Y).left := inferInstanceAs (CompactSpace Y)
  have key : ∀ s : S, ∃ q : Q.obj.obj (op (etId Y)),
      ((geomPtAt (s : Y)).point.toPresheafFiber (etId Y) (geomPtAt (s : Y)).top Q.obj).hom q = m s ∧
      ∀ y : Y, y ≠ s → ((ux Q y).hom.app (op (etId Y))).hom q = 0 := by
    intro s
    obtain ⟨q, hq1, hq2⟩ := exists_ux_eq Q hF hG (s : Y) (hS s s.2) (T := etId Y)
      (constFam ((geomPtAt (s : Y)).point.fiber.obj (etId Y)) (m s))
    refine ⟨q, ?_, hq2⟩
    rw [← ux_π_apply Q (s : Y) (geomPtAt (s : Y)).top q, hq1]
    exact π_constFam _ _ _
  choose q hq1 hq2 using key
  refine ⟨Abelian.Ext.addEquiv₀.symm (ofSec (∑ s, q s)), funext fun s => ?_⟩
  rw [h0Pt_apply, h0Eval_ofSec, map_sum]
  refine (Finset.sum_eq_single s (fun s' _ hs' => ?_) fun h => absurd (Finset.mem_univ s) h).trans (hq1 s)
  have h0 := (ux_eq_zero_iff Q (s : Y) (q s')).1 (hq2 s' (s : Y) fun h => hs' (Subtype.ext h).symm)
  exact h0 _

/-- **`H^0(Y, Q) ≃ ∏_{s ∈ S} Q_s̄`** for `Q` supported on a finite set `S` of closed points with trivial `Gal`. -/
def h0PtEquiv (Q : EtSh Λ Y) (S : Finset Y) (hS : ∀ s ∈ S, IsClosed ({s} : Set Y))
    (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) :
    H Λ Q 0 ≃+ ((s : S) → stalk Λ Q s) :=
  AddEquiv.ofBijective (h0Pt Q S) ⟨h0Pt_injective Q S hQ, h0Pt_surjective Q S hS hQ hG⟩

theorem h0PtEquiv_apply (Q : EtSh Λ Y) (S : Finset Y) (hS : ∀ s ∈ S, IsClosed ({s} : Set Y))
    (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (α : H Λ Q 0) (s : S) : h0PtEquiv Q S hS hQ hG α s = h0Eval Λ Q s α :=
  rfl

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

end RamanujanPetersson.EtCompact.CurveHn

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

/-- A constant as an element of the pro-chart. -/
def mkConst (he : 0 < e) (y : maxUnram A K) (hy : IsConst (p ^ e) y) : proChart A K R0 :=
  ⟨y, isIntegral_of_isConst he hy⟩

end Res

end

end RamanujanPetersson.CP4a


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

end cons

section domain

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]

instance (g : ℕ) : IsDomain (XPow k B g) := isDomain_xPow k B g

end domain

end RamanujanPetersson.JacSym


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

end Charts

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- The chart index of a point of `G`. -/
noncomputable def chS (g : G C.H) : C.H := (exists_chart C.H g).choose

/-- The chart coordinate of a point of `G`. -/
noncomputable def chX (g : G C.H) : X := (exists_chart C.H g).choose_spec.choose

lemma ch_spec (g : G C.H) : ι C.H (C.chS g) (C.chX g) = g := (exists_chart C.H g).choose_spec.choose_spec

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Act =====
section

/-!
# Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`

* `lamT_mul`: for a closed point `q` of `Ω`, `λ_{pr₁ q} λ_{pr₂ q} = λ_{m q}`;
* `act`: glued from the pieces `Ω ⟶ G ×_k X`, `(x, y) ↦ (ι σ x, y)` with value `ι σ (m(x, y))`;
  `PtT (act z) = PtT (pr₁ z) * lamT (pr₂ z)` at closed points.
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

/-- The chart map `X ×_k X ⟶ G ×_k X`, `(x, y) ↦ (ι σ x, y)`. -/
noncomputable def jA (σ : C.H) : pullback (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ⟶
    pullback (sG C.H) (X ↘ Spec (.of k)) :=
  pullback.map _ _ _ _ (ι C.H σ) (𝟙 X) (𝟙 _) (by rw [Category.comp_id, ι_sG]) (by simp)

end StrictChunk

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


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

lemma rinv_over (σ : C.H) : ((C.rho b hb).symm.toPartialMap.hom ≫ ι C.H σ) ≫ sG C.H =
    ((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ) ≫ sG C.H := by
  haveI := pi_isOver _ (C.rho_isOver b hb).symm
  simp only [Category.assoc, ι_sG]
  exact HomIsOver.comp_over (f := (C.rho b hb).symm.toPartialMap.hom) (S := Spec (.of k))

end Rinv

variable [GeometricallyReduced (X ↘ Spec (.of k))]

/-- `g ↦ (g, b)`. -/
noncomputable def liftb (b : X) (hb : IsClosed {b}) : G C.H ⟶ pullback (sG C.H) (X ↘ Spec (.of k)) :=
  pullback.lift (𝟙 _) (sG C.H ≫ pointOfClosedPoint (X ↘ Spec (.of k)) b hb) (by simp)

lemma liftb_fst (b : X) (hb : IsClosed {b}) :
    C.liftb b hb ≫ pullback.fst (sG C.H) (X ↘ Spec (.of k)) = 𝟙 _ := pullback.lift_fst _ _ _

lemma liftb_snd (b : X) (hb : IsClosed {b}) : C.liftb b hb ≫ pullback.snd (sG C.H) (X ↘ Spec (.of k)) =
    sG C.H ≫ pointOfClosedPoint (X ↘ Spec (.of k)) b hb := pullback.lift_snd _ _ _

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Inv =====
section

/-!
# Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point

* `Uv v`: the open `{x | (v, x) ∈ range Ψ}` of `X`; on it `sv v := trS (secL v) Ψ` picks `z ∈ Ω` with
  `m z = v`, `pr₂ z = x`, so `λ_{pr₁ z} = λ_v λ_x⁻¹`;
* `ginv`: glued over the charts `ι σ` restricted to `Uv v`, from `x ↦ R_{σ⁻¹} (ι λ_v⁻¹ (pr₁ z))`;
  `PtT (ginv g) = (PtT g)⁻¹` at closed points;
* `ptH h`: the closed point of `G` named by `h ∈ H`; `eta`: the `k`-point at `ptH 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `x ↦ ι σ x` on `Uv v`. -/
noncomputable def invj (i : C.H × {v : X // IsClosed ({v} : Set X)}) : C.invP i ⟶ G C.H :=
  (C.Uv i.2.1 i.2.2).ι ≫ ι C.H i.1

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Grp =====
section

/-!
# Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`

* `GO := Over.mk (sG H)`; `kval a := PtT (a (closed point))` for a `k`-point `a : 𝟙_ ⟶ GO`;
* `hom_ext_kpt`: maps `B ⟶ GO` out of a reduced `B` locally of finite type agree once they agree on `k`-points;
* `kval_mul`, `kval_inv`, `kval_one'`: the values of `μ`, `ginv`, `η` on `k`-points;
* `grpObj`: `GrpObj GO` with `one := η`, `mul := μ`, `inv := ginv`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `G` as an object over `Spec k`. -/
noncomputable abbrev GO : Over (Spec (.of k)) := Over.mk (sG C.H)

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

lemma Phi_lamB (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (a : X) (ha : IsClosed {a}) :
    Phi ψ (C.lamB a ha) = ψ a := by
  haveI := pi_isOver _ (C.lam_isOver a ha)
  obtain ⟨z, hz, hzc⟩ := exists_closed_in k (C.lam a ha).toPartialMap.domain (C.lam_ne a ha)
  have hw := isClosed_hom_apply (k := k) (C.lam a ha).toPartialMap z hz hzc
  rw [Phi_spec hψ hcomm _ (C.lamB_mem_H a ha) hzc hw (C.lamB_takes a ha z hz), lam_add hψ a ha z hz hzc,
    add_sub_cancel_right]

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

theorem hc_lev (j : ℕ) (c : Lc Fq Ω (lev j)) :
    incF Fq F Ω j (algebraMap (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) c) =
      algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (incL Fq Ω j c) := Subtype.ext rfl

theorem lifts_incL_mono {i j : ℕ} (h : i ≤ j) (r : (kbar Fq Ω)[X]) (hr : r ∈ lifts (incL Fq Ω i)) :
    r ∈ lifts (incL Fq Ω j) :=
  (lifts_iff_coeff_lifts r).mpr fun n => range_incL_mono Fq Ω h ((lifts_iff_coeff_lifts r).mp hr n)

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_IsogDegB_TanC =====
section

/-!
# S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)

With `D2 = Spec k[ε₁, ε₂]` (`k[ε₁, ε₂] = TrivSqZeroExt k (k × k)`), `u := (p₁ ≫ t) * (p₂ ≫ s)` restricts to
`t * s`, `t`, `s` along `δ, ι₁, ι₂ : Spec k[ε] → D2`; on stalks this reads `coeff (t * s) = coeff t + coeff s`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Maps

end Maps

section GroupLaw

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

theorem coeff_zpow (t : Tan A) (n : ℤ) (r : A.left.presheaf.stalk (pt A 1)) :
    coeff (t ^ n) r = n * coeff t r := by
  have := congrArg (fun f : Multiplicative (A.left.presheaf.stalk (pt A 1) → k) ↦ Multiplicative.toAdd f r) (map_zpow (coeffHom (A := A)) t n)
  simpa [coeffHom, toAdd_zpow, zsmul_eq_mul] using this

end GroupLaw

end RamanujanPetersson.IsogDegB


end


