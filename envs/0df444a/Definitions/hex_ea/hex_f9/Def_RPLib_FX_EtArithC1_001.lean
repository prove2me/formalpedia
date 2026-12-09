-- Prove2me | Definitions.hex_ea.hex_f9.Def_RPLib_FX_EtArithC1_001
-- name    : RPLib_FX_EtArithC1_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:08:01.797694+00:00
-- url     : https://prove2.me/theorems/eaf93884-fa7d-5411-8633-1a97da656bbf
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 001
-- statement:
--   File 001 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_2b.hex_5e.Def_RPLib_FX_EtArithB1_007
import Definitions.hex_4b.hex_d6.Def_RPLib_FX_EtArithP_005

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 001

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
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

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- `α_x̄(1)` is Galois invariant. -/
theorem h0Eval_mem (G : EtSh Λ X) (x : X) (α : H Λ G 0) : h0Eval Λ G x α ∈ (galRep Λ G x).invariants := by
  intro σ
  have h := LinearMap.congr_fun (galRep_natural Λ (Abelian.Ext.addEquiv₀ α) x σ) (oneStalk Λ x)
  simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at h
  exact h.symm

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (Λ : Type) [CommRing Λ]

theorem h0Eval_surjective (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (v : stalk Λ G (genPt A)) (hv : v ∈ (galRep Λ G (genPt A)).invariants) :
    ∃ α : H Λ G 0, h0Eval Λ G (genPt A) α = v := by
  let e := constStalkIso Λ (geomPtAt (genPt A)) (ModuleCat.of Λ Λ)
  let f0 : stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (genPt A) →ₗ[Λ] stalk Λ G (genPt A) :=
    (LinearMap.toSpanSingleton Λ _ v) ∘ₗ e.hom.hom
  have hf0 : ∀ (σ : Gal (genPt A)) (w : stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (genPt A)),
      f0 (galRep Λ (unitSh Λ _) (genPt A) σ w) = galRep Λ G (genPt A) σ (f0 w) := by
    intro σ w
    rw [galRep_unitSh, LinearMap.id_apply]
    show e.hom.hom w • v = galRep Λ G (genPt A) σ (e.hom.hom w • v)
    rw [map_smul, hv σ]
  obtain ⟨φ, hφ⟩ := EssSurj.full A hG f0 hf0
  refine ⟨(Abelian.Ext.addEquiv₀ (X := unitSh Λ (Spec (CommRingCat.of A))) (Y := G)).symm φ, ?_⟩
  rw [h0Eval_apply, AddEquiv.apply_symm_apply, hφ]
  show e.hom.hom (e.inv.hom (1 : Λ)) • v = v
  rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply, one_smul]

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_CurveCoh_Pair =====
section

/-!
# S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)

Setting (S4_DESIGN section 3, reviews R2/R5/R19):
* a topological group `G` (later `π₁(U)`), a normal subgroup `Γ` (later `π₁(U ⊗ F̄)`, the geometric fundamental
  group), a representation `ρ` of `G` on `M` over ANY commutative ring `k` (review END-2, decision R19), and a family
  `I : S → Subgroup G` (later the inertia groups at the geometric boundary points `s ∈ X̄ \ Ū`, review R5).

Definitions:
* `H0 = M^Γ`;
* `H1` = LOCALLY CONSTANT (continuous, `M` discrete) 1-cocycles on `Γ` modulo coboundaries; part 2 shows it is the
  colimit of the finite-level `H¹` over open normal subgroups (covers);
* `H1c` = `H¹` of the mapping cone of `C^*(Γ, M) → ⊕_s C^*(I_s ∩ Γ, M)`: pairs `(c, b)` of a cocycle `c` and boundary
  trivialisations `b_s` with `c g = g • b_s - b_s` on `I_s ∩ Γ`, modulo `(d m, (m)_s)`;
* `H2c` = the coinvariants `M_Γ` (definition kept by review R2; the Tate twist `(-1)` enters the Frobenius as a scalar);
* the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0`, `H¹_par = ker (H¹ → ⊕_s H¹(I_s ∩ Γ))`;
* the operators `T_ψ` (`ψ ∈ G`): `(T_ψ c)(g) = ρ(ψ) c(ψ⁻¹ g ψ)`. The GEOMETRIC Frobenius is `F = T_{φ⁻¹}` for an
  arithmetic Frobenius lift `φ`; on `H2c` it is `q • ρ(φ⁻¹)` (geometric Frobenius acts on `ℤ/lⁿ(-1)` by `q`).
  All operators commute with the maps of the exact sequence.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G)

/-! ## Degree 0 and degree 1 -/

/-- `H⁰ := M^Γ`, the invariants of the geometric group. -/
def H0 : Submodule k M := Representation.invariants (ρ.comp Γ.subtype)

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

/-- `⊕_s M^{I_s}` (only `I_s ∩ Γ` matters). -/
def bdryInv : Submodule k (S → M) where
  carrier := {b | ∀ (s : S) (g : Γ), (g : G) ∈ I s → ρ g (b s) = b s}
  add_mem' := by
    intro b b' hb hb' s g hg
    simp [hb s g hg, hb' s g hg]
  zero_mem' := fun s g _ => by simp
  smul_mem' := by
    intro a b hb s g hg
    simp [hb s g hg]

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-! ## Frobenius operators -/

section Frob

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

end Constant

end

end CurveCoh
end RamanujanPetersson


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

variable (Λ : Type u) [CommRing Λ]

/-- **`(g^* F)_y ≅ F_(g y)`** from germs (`resFibIso`) and `mapPtIso`. -/
def resTrIso (F : EtSh Λ X) : stalk Λ ((res g Λ).obj F) y ≅ stalk Λ F (g y) :=
  resFibIso g (geomPtAt y) Λ F ≪≫ ((ptIsoSheafFiber Λ (StkTr.mapPtIso g y)).app F).symm

end Open

end RamanujanPetersson.EtCompact.GalTr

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

/-- Galois equivariance of a function on the lifts of `geomPtAt x0` to `V`. -/
def Equi (μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0) : Prop :=
  ∀ (σ : Gal x0) (a : (geomPtAt x0).point.fiber.obj V), μ ((galAct x0 σ).app V a) = galRep Λ G x0 σ (μ a)

/-- `y ∈ G(T)` is good over `g : T ⟶ V`: its germ at every lift `a` is `μ (g a)`. -/
def Good (μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0) {T : X.Etale} (g : T ⟶ V)
    (y : G.obj.obj (op T)) : Prop :=
  ∀ a : (geomPtAt x0).point.fiber.obj T,
    ((geomPtAt x0).point.toPresheafFiber T a G.obj).hom y = μ ((geomPtAt x0).point.fiber.map g a)

variable {x0 G}

variable (x0 G)

theorem galRep_mul_apply (σ τ : Gal x0) (v : stalk Λ G x0) :
    galRep Λ G x0 (σ * τ) v = galRep Λ G x0 σ (galRep Λ G x0 τ v) := by
  rw [map_mul]
  rfl

open Classical in
/-- The equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero off the orbit). -/
def orbFun (b : (geomPtAt x0).point.fiber.obj V) (m : stalk Λ G x0) :
    (geomPtAt x0).point.fiber.obj V → stalk Λ G x0 := fun a =>
  if h : ∃ σ : Gal x0, (galAct x0 σ).app V b = a then galRep Λ G x0 (Classical.choose h) m else 0

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] (P : StandardEtalePair A)

/-- HEADLINE (C1, Galois): an automorphism acting trivially modulo `𝔓` fixes the lift. -/
theorem specLift_fixed [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓)
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, galB σ b - b ∈ 𝔓) :
    (σ : Ω →ₐ[A] Ω).comp (specLift 𝔓 P w) = specLift 𝔓 P w := by
  refine specLift_unique 𝔓 P w _ (galB σ (specLiftX 𝔓 P w)) ?_ ?_
  · rw [galB_coe, AlgHom.comp_apply, specLift_X]; rfl
  · rw [← (specLiftX_spec 𝔓 P w).2]
    exact Ideal.Quotient.eq.mpr (hσ _)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

omit [𝔓.IsPrime] in
/-- Every element of `B` is congruent modulo `𝔓` to an element of `A`. -/
theorem exists_sub_mem (hs : Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)))
    (b : integralClosure A Ω) : ∃ a : A, b - algebraMap A (integralClosure A Ω) a ∈ 𝔓 := by
  obtain ⟨a, ha⟩ := hs (Ideal.Quotient.mk 𝔓 b)
  have h2 : Ideal.Quotient.mk 𝔓 b = Ideal.Quotient.mk 𝔓 (algebraMap A (integralClosure A Ω) a) :=
    ha.symm
  exact ⟨a, Ideal.Quotient.eq.mp h2⟩

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R s.Ω)))
  (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))

include hs in
/-- `Spec σ` lies over `Spec R`. -/
theorem tau_w (σ : s.Ω ≃ₐ[R] s.Ω) : Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω)) ≫ s.pt = s.pt := by
  refine (congrArg (Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω)) ≫ ·) hs).trans ?_
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ hs.symm)
  refine congrArg Spec.map ?_
  ext r
  exact σ.commutes r

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- `σ ↦ conj σ` is a group homomorphism. -/
def conjHom : Gal (GenBr.genPt A) →* ((genS A).Ω ≃ₐ[A] (genS A).Ω) where
  toFun := conj A
  map_one' := AlgEquiv.ext fun x => (sepE A).apply_symm_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun y => sepE A (σ y)) ((sepE A).symm_apply_apply (ρ ((sepE A).symm x))).symm

/-- `σ` as an endomorphism of `Over.mk η̄.pt`. -/
abbrev galH (σ : Gal (GenBr.genPt A)) :
    CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt ⟶ CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt :=
  Over.homMk (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ)

/-- `conj σ` as an endomorphism of `Over.mk genS.pt`. -/
abbrev conjH (σ : Gal (GenBr.genPt A)) :
    CategoryTheory.Over.mk (genS A).pt ⟶ CategoryTheory.Over.mk (genS A).pt :=
  Over.homMk (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)))
    (tau_w (genS A) (genS_pt A) (conj A σ))

end Conj

section Stab

variable (A : Type) [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A))

/-- The stabilizer of `PP A t` (decomposition group = inertia group: the residue field at `t` is `k`). -/
def stabPP : Subgroup ((genS A).Ω ≃ₐ[A] (genS A).Ω) where
  carrier := {σ | ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t}
  mul_mem' {σ τ} hσ hτ := by
    have hσ' : ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := hσ
    have hτ' : ∀ b, galB τ b ∈ PP A t ↔ b ∈ PP A t := hτ
    intro b
    have e : galB (σ * τ) b = galB σ (galB τ b) := Subtype.ext rfl
    rw [e]
    exact (hσ' _).trans (hτ' b)
  one_mem' := by
    intro b
    have e : galB (1 : (genS A).Ω ≃ₐ[A] (genS A).Ω) b = b := Subtype.ext rfl
    rw [e]
  inv_mem' {σ} hσ := by
    have hσ' : ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := hσ
    intro b
    have e : galB σ (galB σ⁻¹ b) = b := Subtype.ext (σ.apply_symm_apply (b : (genS A).Ω))
    have h := hσ' (galB σ⁻¹ b)
    rw [e] at h
    exact h.symm

theorem mem_stabPP (σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
    σ ∈ stabPP A t ↔ ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := Iff.rfl

/-- **The inertia subgroup** of `Gal(Ω_η/κ(η))` at the closed point `t` (through `conjHom`). -/
def II : Subgroup (Gal (GenBr.genPt A)) := (stabPP A t).comap (conjHom A)

theorem mem_II (σ : Gal (GenBr.genPt A)) :
    σ ∈ II A t ↔ ∀ b, galB (conj A σ) b ∈ PP A t ↔ b ∈ PP A t := Iff.rfl

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

end Push

section Orbit

variable (A : Type) [CommRing A] [IsDomain A]

/-- On a chart with one generic prime, one vanishing generic germ forces all generic germs to vanish
(the lifts of `η̄` form one `Gal(η)`-orbit). -/
theorem germs_zero_of_uniq {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) {B : Type} [CommRing B]
    [Algebra A B] [Algebra.Etale A B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂)
    (b₀ : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B)) (z : F.obj.obj (op (LT.specEt A B)))
    (hz : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber _ b₀ F.obj).hom z = 0)
    (b : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B)) :
    ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber _ b F.obj).hom z = 0 := by
  have e2 := Cech.fib_over (GenBr.genPt A) b
  have e3 := Cech.fib_over (GenBr.genPt A) b₀
  have hpt : Cech.fpt (GenBr.genPt A) b₀ = Cech.fpt (GenBr.genPt A) b :=
    huniq _ _ (congrArg PrimeSpectrum.asIdeal e3) (congrArg PrimeSpectrum.asIdeal e2)
  obtain ⟨τ, hτ⟩ := Cech.exists_galAct_eq_of_pt (GenBr.genPt A) _ _ hpt
  subst hτ
  exact (Trans.galRep_germ (GenBr.genPt A) Λ F τ _ _ _).symm.trans
    ((congrArg (galRep Λ F (GenBr.genPt A) τ) hz).trans (galRep Λ F (GenBr.genPt A) τ).map_zero)

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- Shrink an etale neighbourhood of `t̄` to a chart with one generic prime, lifting the fibre point. -/
theorem exists_chart_lift (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (Fm : LT.specEt A B ⟶ W)
      (a' : (geomPtAt t).point.fiber.obj (LT.specEt A B)), (geomPtAt t).point.fiber.map Fm a' = a ∧
      ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
        P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂ := by
  obtain ⟨B, _, _, _, Fm, P₀, hP₀, huniq⟩ := Chart.exists_chart A W (Cech.fpt t a)
  obtain ⟨a', ha', -⟩ := Cech.exists_lift_fib Fm t a P₀ hP₀
  exact ⟨B, inferInstance, inferInstance, inferInstance, Fm, a', ha', huniq⟩

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

variable {A K Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- The standard etale pair `(f, f')`, `f` the minimal polynomial of `x` over `A`. -/
def sepPair (x : integralClosure A Ω) : StandardEtalePair A where
  f := minpoly A (x : Ω)
  monic_f := minpoly.monic (ic_isIntegral x)
  g := derivative (minpoly A (x : Ω))
  cond := ⟨1, 0, 1, by ring⟩

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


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

/-- One point over `x` upstairs gives one point over `u0` on the pullback to `U`. -/
theorem uniq_pull (W2 : X.Etale) (huniq : ∀ w₁ w₂ : W2.left, W2.hom w₁ = j u0 → W2.hom w₂ = j u0 → w₁ = w₂)
    (w₁ w₂ : ((etPull j).obj W2).left) (h₁ : ((etPull j).obj W2).hom w₁ = u0)
    (h₂ : ((etPull j).obj W2).hom w₂ = u0) : w₁ = w₂ := by
  have key : ∀ w : ((etPull j).obj W2).left, ((etPull j).obj W2).hom w = u0 →
      W2.hom (pullback.fst W2.hom j w) = j u0 := by
    intro w hw
    let w' : (pullback W2.hom j : Scheme.{u}) := w
    have e : W2.hom (pullback.fst W2.hom j w') = j (pullback.snd W2.hom j w') :=
      (Scheme.Hom.comp_apply (pullback.fst W2.hom j) W2.hom w').symm.trans
        ((congrArg (fun φ : pullback W2.hom j ⟶ X => φ w') pullback.condition).trans
          (Scheme.Hom.comp_apply (pullback.snd W2.hom j) j w'))
    exact e.trans (congrArg j hw)
  exact (pullback.fst W2.hom j).isOpenEmbedding.injective (huniq _ _ (key w₁ h₁) (key w₂ h₂))

end Push

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on an open of `Spec A` have charts at the generic point.** -/
theorem hChart_open {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] (u0 : U)
    (hu0 : j u0 = GenBr.genPt A) (G : EtSh Λ U) (hG : IsLisse Λ G) : FullAbs.HChart u0 G := by
  intro V v
  have : Etale V.hom := V.prop
  obtain ⟨U₁, v₁, hv₁, M, -, ⟨e⟩⟩ := hG (V.hom v)
  have : Etale U₁.hom := U₁.prop
  obtain ⟨p, hp₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := U₁.hom) v v₁ hv₁.symm
  let 𝒱 := (pullback V.hom U₁.hom).affineOpenCover
  obtain ⟨q, hq⟩ := 𝒱.covers p
  let b1 := 𝒱.f (𝒱.idx p)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (b1 ≫ pullback.snd V.hom U₁.hom ≫ U₁.hom ≫ j)
  let _ : Algebra A (𝒱.X (𝒱.idx p)) := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale A (𝒱.X (𝒱.idx p)) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hqP : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨f₀, f₁, P₀, hP₀, huniq⟩ := ChartAlg.exists_chartAlg (A := A) (R := 𝒱.X (𝒱.idx p)) q.asIdeal
  have hin : Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀) = q :=
    PrimeSpectrum.ext hP₀
  have key : ∀ w : Spec (CommRingCat.of (Localization.Away f₁)),
      j (U₁.hom (pullback.snd V.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w))))) =
      Spec.map ψ (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w)) := by
    intro w
    rw [hψ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  refine ChartSch.chart_of u0 v
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀))) ≫ b1) M e P₀ ?_ ?_
  · have h1 : pullback.fst V.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀))) = v :=
      ((congrArg (pullback.fst V.hom U₁.hom) (congrArg b1 hin)).trans
        (congrArg (pullback.fst V.hom U₁.hom) hq)).trans hp₁
    exact h1
  · intro w₁ w₂ h₁ h₂
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₁ h₂
    have e₁ := congrArg PrimeSpectrum.asIdeal ((key w₁).symm.trans ((congrArg j h₁).trans hu0))
    have e₂ := congrArg PrimeSpectrum.asIdeal ((key w₂).symm.trans ((congrArg j h₂).trans hu0))
    exact huniq w₁ w₂ e₁ e₂

/-- Every lift of `η̄` shrinks to a chart with one point over the generic point. -/
theorem hone_spec (W : (Spec (CommRingCat.of A)).Etale) (d : (geomPtAt (GenBr.genPt A)).point.fiber.obj W) :
    ∃ (W2 : (Spec (CommRingCat.of A)).Etale) (g : W2 ⟶ W) (d' : (geomPtAt (GenBr.genPt A)).point.fiber.obj W2),
      (geomPtAt (GenBr.genPt A)).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = GenBr.genPt A → W2.hom w₂ = GenBr.genPt A → w₁ = w₂ := by
  obtain ⟨B, _, _, _, Fm, P₀, hP₀, huniq⟩ := Chart.exists_chart A W (Cech.fpt (GenBr.genPt A) d)
  obtain ⟨d', hd', -⟩ := Cech.exists_lift_fib Fm (GenBr.genPt A) d P₀ hP₀
  exact ⟨_, Fm, d', hd', fun w₁ w₂ h₁ h₂ =>
    huniq w₁ w₂ (congrArg PrimeSpectrum.asIdeal h₁) (congrArg PrimeSpectrum.asIdeal h₂)⟩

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

/-- The generic point lies in every nonempty open subset of `Spec B` (any domain `B`). -/
theorem genPt_mem (O : Set (Spec (CommRingCat.of B))) (hO : IsOpen O) (hne : O.Nonempty) : GenBr.genPt B ∈ O := by
  rw [GenBr.genPt_eq]
  exact ((genericPoint_spec (Spec (CommRingCat.of B))).mem_open_set_iff hO).2 (by simpa using hne)

instance irr_spec : IrreducibleSpace (Spec (CommRingCat.of B)) := by
  have : IsDomain (CommRingCat.of B) := ‹IsDomain B›
  infer_instance

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

/-- The invariants of a subgroup `H`. -/
def invH (ρ : Representation Λ Γ V) (H : Subgroup Γ) : Submodule Λ V where
  carrier := {v | ∀ σ ∈ H, ρ σ v = v}
  add_mem' {a b} ha hb σ hσ := by
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c a ha σ hσ := by
    rw [map_smul, ha σ hσ]

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

/-- `emb` is `R0`-linear. -/
theorem emb_algebraMap (r : R0) : emb A K Ω (algebraMap R0 (maxUnram A K) r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 K (maxUnram A K), AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

theorem fix_R0 (σ : Ω ≃ₐ[κ] Ω) (r : R0) : σ (algebraMap R0 Ω r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 κ Ω, AlgEquiv.commutes]

section Lift

variable (h : Function.Surjective (algebraMap K κ))

variable [IsGalois κ Ω]

/-- `B` with the discrete topology. -/
abbrev topB : TopologicalSpace (integralClosure R0 Ω) := ⊥

attribute [local instance] topB

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_EtCompact_GGerm =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 1: germs of global sections

For a geometric point `t` of `Y` and a global section `z` of `F` (a section over `etId Y`),
**`gg t F z`** is its germ at `t` (over `etId Y` at the unique fibre element `t.top`).
* `toEtId_ext` (maps to `etId Y` are unique), `germ_restrict` (the germ of a restriction of `z` is `gg z`);
* `map_gg` (sheaf maps), `sheafFiber_gg` (morphisms of points), `resFib_gg` (stalks of a restriction),
  `resTrIso_gg`, `resTrIso_inv_gg`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GGerm

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ]

section Gen

variable {Y : Scheme.{u}}

/-- Maps to the identity `etId Y` are unique. -/
theorem toEtId_ext {W : Y.Etale} (f g : W ⟶ etId Y) : f = g :=
  MorphismProperty.Over.Hom.ext (((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)).trans
    ((Category.comp_id g.left).symm.trans (MorphismProperty.Over.w g)).symm)

/-- Stalk maps of sheaf maps on global germs. -/
theorem map_gg (t : GeomPt Y) {F F' : EtSh Λ Y} (ψ : F ⟶ F') (z : F.obj.obj (op (etId Y))) :
    ((t.stalkF Λ).map ψ).hom (gg t F z) = gg t F' ((ψ.hom.app (op (etId Y))).hom z) := by
  have h := GrothendieckTopology.Point.toPresheafFiber_naturality (A := ModuleCat.{u} Λ) t.point ψ.hom
    (etId Y) t.top
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) h

end Gen

section Res

end Res

section Tr

end Tr

end RamanujanPetersson.EtCompact.GGerm

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm

section Restr

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}} (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z)))

/-- The map from an etale `Z`-scheme to `etId Z`. -/
def toId (W : Z.Etale) : W ⟶ etId Z := MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial

theorem restr_eq {W : Z.Etale} (m m' : W ⟶ etId Z) : (F.obj.map m.op).hom z = (F.obj.map m'.op).hom z := by
  rw [toEtId_ext m m']

theorem restr1 {W W' : Z.Etale} (f : W' ⟶ W) (m : W ⟶ etId Z) (m' : W' ⟶ etId Z) :
    (F.obj.map f.op).hom ((F.obj.map m.op).hom z) = (F.obj.map m'.op).hom z := by
  rw [← restr_eq F z (f ≫ m) m', op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem restr2 {W W' W'' : Z.Etale} (g : W'' ⟶ W') (f : W' ⟶ W) (m : W ⟶ etId Z) (m' : W'' ⟶ etId Z) :
    (F.obj.map g.op).hom ((F.obj.map f.op).hom ((F.obj.map m.op).hom z)) = (F.obj.map m'.op).hom z := by
  rw [restr1 F z f m (f ≫ m), restr1 F z g (f ≫ m) m']

theorem restr3 {W W' W'' W''' : Z.Etale} (h : W''' ⟶ W'') (g : W'' ⟶ W') (f : W' ⟶ W) (m : W ⟶ etId Z)
    (m' : W''' ⟶ etId Z) :
    (F.obj.map h.op).hom ((F.obj.map g.op).hom ((F.obj.map f.op).hom ((F.obj.map m.op).hom z))) =
      (F.obj.map m'.op).hom z := by
  rw [restr1 F z f m (f ≫ m), restr2 F z h g (f ≫ m) m']

end Restr

section Sec

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- `1 ∈ (Λ_X)_x̄` is the germ of the global section `1`. -/
theorem oneStalk_gg {X : Scheme.{0}} (x : X) :
    oneStalk Λ x = gg (geomPtAt x) (unitSh Λ X) ((constUnit (ModuleCat.of Λ Λ) (etId X)).hom 1) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ (1 : Λ))
    (constUnit_germ (geomPtAt x) (ModuleCat.of Λ Λ) (etId X) (geomPtAt x).top)).symm

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- The boundary points `b ∉ U`. -/
abbrev Bd : Type := {b : P1 k // b ∉ Set.range j}

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end


