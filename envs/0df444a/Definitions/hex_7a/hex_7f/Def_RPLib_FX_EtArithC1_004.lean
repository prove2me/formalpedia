-- Prove2me | Definitions.hex_7a.hex_7f.Def_RPLib_FX_EtArithC1_004
-- name    : RPLib_FX_EtArithC1_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:14:40.031187+00:00
-- url     : https://prove2.me/theorems/7a7fd9e5-490f-50fa-9e73-57fdd3b4bbcc
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 004
-- statement:
--   File 004 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtArith_C1_AsmSU`: S4-EtArith-C1, U4 (AsmSU): assembly helpers for any chart and for `U = A¹ ∖ Z(g)`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_ea.hex_f9.Def_RPLib_FX_EtArithC1_001
import Definitions.hex_6b.hex_41.Def_RPLib_FX_EtArithC1_002
import Definitions.hex_a7.hex_80.Def_RPLib_FX_EtArithC1_003

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 004

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtArith_C1_AsmSU`: S4-EtArith-C1, U4 (AsmSU): assembly helpers for any chart and for `U = A¹ ∖ Z(g)`
-/

set_option autoImplicit false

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

theorem mem_H0 (m : M) : m ∈ H0 ρ Γ ↔ ∀ g : Γ, ρ g m = m := Iff.rfl

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

theorem mem_bdryInv (b : S → M) :
    b ∈ bdryInv ρ Γ I ↔ ∀ (s : S) (g : Γ), (g : G) ∈ I s → ρ g (b s) = b s := Iff.rfl

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-- `H⁰ → ⊕_s M^{I_s}`, the diagonal. -/
def h0ToBdry : H0 ρ Γ →ₗ[k] bdryInv ρ Γ I where
  toFun m := ⟨fun _ => m, fun _ g _ => (mem_H0 ρ Γ _).1 m.2 g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem h0ToBdry_injective [Nonempty S] : Function.Injective (h0ToBdry ρ Γ I) := by
  intro m m' h
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  exact Subtype.ext (congrFun (congrArg Subtype.val h) s)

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

/-- `Ω_(g y) ≃ Ω_y`: the `IsSepClosure.equiv` of `eO`. -/
def sepO : SeparableClosure (X.residueField (g y)) ≃+* SeparableClosure (U.residueField y) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, StkTr.sep_map g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).toRingEquiv

theorem eO_hom_left : (eO g y).hom.left = Spec.map (CommRingCat.ofHom ((sepO g y : SeparableClosure
    (X.residueField (g y)) →+* SeparableClosure (U.residueField y)))) := rfl

theorem eO_inv_left : (eO g y).inv.left = Spec.map (CommRingCat.ofHom (((sepO g y).symm : SeparableClosure
    (U.residueField y) →+* SeparableClosure (X.residueField (g y))))) := rfl

theorem sepO_algebraMap (r : X.residueField (g y)) :
    sepO g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) ((g.residueFieldMap y).hom r) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, StkTr.sep_map g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).commutes r

/-- `σ ∈ Gal(Ω_(g y)/κ(g y))` transported to `Ω_y` along `sepO`. -/
def galTrR (σ : Gal (g y)) : SeparableClosure (U.residueField y) ≃+* SeparableClosure (U.residueField y) :=
  (sepO g y).symm.trans (σ.toRingEquiv.trans (sepO g y))

theorem galTrR_apply (σ : Gal (g y)) (x : SeparableClosure (U.residueField y)) :
    galTrR g y σ x = sepO g y (σ ((sepO g y).symm x)) := rfl

theorem galTrR_fix (σ : Gal (g y)) (r : U.residueField y) :
    galTrR g y σ (algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) r := by
  obtain ⟨r', rfl⟩ : ∃ r', (g.residueFieldMap y).hom r' = r :=
    ⟨(inv (g.residueFieldMap y)).hom r, congrArg (fun f => f.hom r) (IsIso.inv_hom_id (g.residueFieldMap y))⟩
  rw [galTrR_apply, ← sepO_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

variable (Λ : Type u) [CommRing Λ]

theorem resTrIso_hom (F : EtSh Λ X) : (resTrIso g y Λ F).hom =
    resFib g (geomPtAt y) Λ F ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F := rfl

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

variable {x0 G}

variable (x0 G)

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

theorem orbFun_val (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) (σ : Gal x0) :
    orbFun x0 G b m ((galAct x0 σ).app V b) = galRep Λ G x0 σ m := by
  have h : ∃ τ : Gal x0, (galAct x0 τ).app V b = (galAct x0 σ).app V b := ⟨σ, rfl⟩
  unfold orbFun
  rw [dif_pos h]
  have hτ := Classical.choose_spec h
  have hfix : (galAct x0 (σ⁻¹ * Classical.choose h)).app V b = b := by
    rw [galAct_mul, hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
  rw [← mul_inv_cancel_left σ (Classical.choose h), galRep_mul_apply, hst _ hfix]

end RamanujanPetersson.EtCompact.RelFull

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

/-- HEADLINE (C2a, decomposition = inertia): when `A → B ⧸ 𝔓` is onto, an automorphism preserving `𝔓` acts
trivially modulo `𝔓`. -/
theorem galB_sub_mem (hs : Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)))
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (b : integralClosure A Ω) :
    galB σ b - b ∈ 𝔓 := by
  obtain ⟨a, ha⟩ := exists_sub_mem 𝔓 hs b
  have h1 : galB σ b - b = galB σ (b - algebraMap A (integralClosure A Ω) a) -
      (b - algebraMap A (integralClosure A Ω) a) := by
    rw [map_sub, AlgHom.commutes]; ring
  rw [h1]
  exact 𝔓.sub_mem (hσ _ ha) ha

variable (P : StandardEtalePair A)

/-- HEADLINE (C2a, Galois): the decomposition group of `𝔓` fixes the generic lift. -/
theorem genLift_fixed [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) :
    (σ : Ω →ₐ[A] Ω).comp (genLift 𝔓 P hκ hker w) = genLift 𝔓 P hκ hker w :=
  specLift_fixed 𝔓 P _ σ (galB_sub_mem 𝔓 (algebraMap_quot_surjective 𝔓 hκ hker.le) σ hσ)

end RamanujanPetersson.EtCompact.SpecLift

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

theorem galH_eS (σ : Gal (GenBr.genPt A)) : galH A σ ≫ (eS A).inv = (eS A).inv ≫ conjH A σ := by
  apply CategoryTheory.Over.OverMorphism.ext
  have h := conj_left A σ
  rw [← eS_inv_left A] at h
  exact h

/-- **Conjugation across `etaS`**: `σ` on `η̄` corresponds to `conj σ` on `genS`. -/
theorem autHom_etaS (σ : Gal (GenBr.genPt A)) :
    (geomPtAt (GenBr.genPt A)).autHom (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) ≫ etaS A =
      etaS A ≫ (genS A).autHom (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
        (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) (conj A σ)) := by
  apply GrothendieckTopology.Point.hom_ext
  ext U a
  have h : ∀ a' : CategoryTheory.Over.mk (genS A).pt ⟶ (Scheme.Etale.forget (Spec (CommRingCat.of A))).obj U,
      galH A σ ≫ (eS A).inv ≫ a' = (eS A).inv ≫ conjH A σ ≫ a' := fun a' => by
    rw [← Category.assoc, galH_eS, Category.assoc]
  exact h a

end Conj

section Stab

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

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U)

/-- **The two geometric points at `j u0`**: `geomPtAt (j u0) ≅ comapPt j (geomPtAt u0)`. -/
def openPtIso : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0) :=
  (ptIso (overIsoGeomPtAt (j u0) ((geomPtAt u0).map j) _ (pt_map_open j u0) (sep_open j u0))).symm ≪≫
    comapPtIso j (geomPtAt u0)

variable {Λ : Type u} [CommRing Λ]

/-- **Generic germs detect zero in `j_* G`** for `G` locally constant and `u0` generic in `U`. -/
theorem push_eq_zero (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) {G : EtSh Λ U} (hG : IsLocConst Λ G)
    (W : X.Etale) (y : ((push j Λ).obj G).obj.obj (op W))
    (h : ∀ b : (geomPtAt (j u0)).point.fiber.obj W,
      ((geomPtAt (j u0)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = 0) : y = 0 := by
  refine GenUniq.eq_zero_of_germ u0 hgen hG ((etPull j).obj W) y fun a => ?_
  let a' : (comapPt j (geomPtAt u0)).fiber.obj W := a
  let e := openPtIso j u0
  have hb : e.inv.hom.app W (e.hom.hom.app W a') = a' := by
    have h0 : (e.inv ≫ e.hom).hom.app W a' = a' := by
      rw [e.inv_hom_id]
      try rfl
    exact h0
  have h2 : (geomPtAt (j u0)).point.toPresheafFiber W (e.hom.hom.app W a') ((push j Λ).obj G).obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) e.inv).app ((push j Λ).obj G).obj =
      (comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, hb]
  have h3 : ((comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj).hom y = 0 :=
    (congrArg (fun φ => φ.hom y) h2).symm.trans
      ((congrArg ((GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) e.inv).app
        ((push j Λ).obj G).obj).hom (h (e.hom.hom.app W a'))).trans (map_zero _))
  have h1 := congrArg (fun φ => φ.hom y) (germ_pushFib Λ j (geomPtAt u0) G W a')
  exact h1.symm.trans ((congrArg (pushFib Λ j (geomPtAt u0) G).hom h3).trans (map_zero _))

end Push

section Orbit

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- Restricting a section with vanishing specialized germ. -/
theorem germ_spEta_restr {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    {V T : (Spec (CommRingCat.of A)).Etale} (g : V ⟶ T) (b : (geomPtAt t).point.fiber.obj V) (y : F.obj.obj (op T))
    (h0 : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber T
      ((spEta k A t ht).hom.app T ((geomPtAt t).point.fiber.map g b)) F.obj).hom y = 0) :
    ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber V ((spEta k A t ht).hom.app V b) F.obj).hom
      ((F.obj.map g.op).hom y) = 0 :=
  (Cech.germ_map F g (GenBr.genPt A) _ y).trans
    ((congrArg (fun z => ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber T z F.obj).hom y)
      (spEta_nat k A t ht g b)).trans h0)

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_DecSep =====
section

/-!
# S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group

`G` profinite acting continuously on a discrete `A`-algebra `B`, `P` a maximal ideal of `B`, `H ≤ G` open and
containing the stabilizer of `P`. Then some `x ∈ P` is fixed by `H` with `g • x ∉ P` for every `g ∉ H`
(prime avoidance in `B^H` against the finitely many primes `(g⁻¹ • P) ∩ B^H`, `g ∉ H`; they differ from
`P ∩ B^H` by transitivity of `H` on the primes over `P ∩ B^H`).
-/

set_option autoImplicit false

open Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.DecSep

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {G : Type*} [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]

omit [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B] in
theorem under_smul_mul (P : Ideal B) (H : Subgroup G) [SMulCommClass H A B] (g : G) (h : H) :
    ((g * h)⁻¹ • P).under (FixedPoints.subalgebra A B H) = (g⁻¹ • P).under (FixedPoints.subalgebra A B H) := by
  ext x
  change (x : B) ∈ (g * h)⁻¹ • P ↔ (x : B) ∈ g⁻¹ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, inv_inv,
    mul_smul, fix_mem H x h]

include A in
/-- **The separating element.** -/
theorem exists_sep (P : Ideal B) [P.IsMaximal] (H : Subgroup G) (hH : IsOpen (H : Set G))
    (hD : ∀ g : G, g • P = P → g ∈ H) :
    ∃ x : B, x ∈ P ∧ (∀ h : H, (h : G) • x = x) ∧ ∀ g : G, g ∉ H → g • x ∉ P := by
  classical
  have : SMulCommClass H A B := ⟨fun h a b => smul_comm (h : G) a b⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  have : ContinuousSMul H B := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    have e : (MulAction.stabilizer H x : Set H) = Subtype.val ⁻¹' (MulAction.stabilizer G x : Set G) := rfl
    rw [e]
    exact (stabilizer_isOpen G x).preimage continuous_subtype_val
  let C := FixedPoints.subalgebra A B H
  have : Algebra.IsInvariant C B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral_of_profinite (G := H)
  have hPC : (P.under C).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  let Q : G ⧸ H → Ideal C := fun q => (q.out⁻¹ • P).under C
  have hQ : ∀ g : G, Q (g : G ⧸ H) = (g⁻¹ • P).under C := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    change ((g : G ⧸ H).out⁻¹ • P).under C = _
    rw [hh]
    exact under_smul_mul P H g h
  let s : Set (Ideal C) := Q '' {q | q ≠ ((1 : G) : G ⧸ H)}
  have hs : s.Finite := Set.toFinite _
  have hprime : ∀ I ∈ s, I ≠ ⊤ → I ≠ ⊤ → I.IsPrime := by
    rintro _ ⟨q, -, rfl⟩ - -
    exact Ideal.comap_isPrime _ _
  have hnot : ¬ ((P.under C : Set C) ⊆ ⋃ I ∈ s, I) := by
    rw [Ideal.subset_union_prime_finite hs ⊤ ⊤ hprime]
    rintro ⟨_, ⟨q, hq, rfl⟩, hle⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hQ g] at hle
    have heq : P.under C = (g⁻¹ • P).under C :=
      hPC.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) hle
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := C) (G := H) P
      (g⁻¹ • P) heq
    have hh' : g⁻¹ • P = (h : G) • P := hh
    have h1 : ((h : G)⁻¹ * g⁻¹) • P = P := by
      rw [mul_smul, hh', ← mul_smul, inv_mul_cancel, one_smul]
    have h3 := H.mul_mem h.2 (hD _ h1)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h3
    apply hq
    refine QuotientGroup.eq.2 ?_
    rw [mul_one]
    exact h3
  obtain ⟨x, hxP, hxs⟩ := Set.not_subset.1 hnot
  refine ⟨(x : B), hxP, fun h => fix_mem H x h, fun g hg hgx => hxs ?_⟩
  refine Set.mem_iUnion₂.2 ⟨Q (g : G ⧸ H), ⟨(g : G ⧸ H), ?_, rfl⟩, ?_⟩
  · intro h1
    have h2 := QuotientGroup.eq.1 h1
    rw [mul_one, inv_mem_iff] at h2
    exact hg h2
  · rw [hQ g]
    change (x : B) ∈ g⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact hgx

end RamanujanPetersson.EtCompact.DecSep

end


end

-- ===== S4.Def_RP_EtCompact_DecInst =====
section

/-!
# S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ

`Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom` (`actB`); the action is continuous for the discrete
topology. For `m` in the generic stalk fixed by `II A t`, its stabilizer `H` is open and contains `II A t`, so
`DecSep.exists_sep` gives `x ∈ PP A t`, fixed by `H`, with `galB (conj σ) x ∉ PP A t` for `σ ∉ H`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Act

variable (A : Type) [CommRing A] [IsDomain A]

/-- `Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom`. -/
abbrev actB : MulSemiringAction (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) :=
  MulSemiringAction.compHom (integralClosure A (genS A).Ω) (conjHom A)

end Act

section Main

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

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- The `chi`-algebra map `(sepPair x).Ring → Ω_t`, `X ↦ x mod 𝔓`. -/
def sepWa (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    @AlgHom R (sepPair x).Ring (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  letI := (chi t).hom.toAlgebra
  (sepPair x).lift (((quotEquiv 𝔓 hκ hker).symm : _ →ₐ[R] Om t).comp (Ideal.Quotient.mkₐ R 𝔓) x) (by
    let φ : integralClosure R Ω →ₐ[R] Om t := ((quotEquiv 𝔓 hκ hker).symm : _ →ₐ[R] Om t).comp
      (Ideal.Quotient.mkₐ R 𝔓)
    have hφ : ∀ y, φ y = 0 → y ∈ 𝔓 := fun y hy => by
      have h1 : (quotEquiv 𝔓 hκ hker).symm (Ideal.Quotient.mk 𝔓 y) = 0 := hy
      rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    have hf0 : aeval x (minpoly R (x : Ω)) = 0 := Subtype.ext ((coe_aeval _ x _).trans (minpoly.aeval R _))
    refine ⟨?_, ?_⟩
    · change aeval (φ x) (minpoly R (x : Ω)) = 0
      rw [aeval_algHom_apply, hf0, map_zero]
    · change IsUnit (aeval (φ x) (derivative (minpoly R (x : Ω))))
      rw [aeval_algHom_apply]
      exact isUnit_iff_ne_zero.2 fun h => hd (hφ _ h))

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

/-- The transport `(j_* G)_{x̄} → G_{ū₀}` at `x = j u0`. -/
def pushTr (v : stalk Λ ((push j Λ).obj G) (j u0)) : stalk Λ G u0 :=
  (pushFib Λ j (geomPtAt u0) G).hom
    (((GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) (openPtIso j u0).inv).app
      ((push j Λ).obj G).obj).hom v)

theorem eInv_hom (W : X.Etale) (a : (comapPt j (geomPtAt u0)).fiber.obj W) :
    (openPtIso j u0).inv.hom.app W ((openPtIso j u0).hom.hom.app W a) = a := by
  have h0 : ((openPtIso j u0).inv ≫ (openPtIso j u0).hom).hom.app W a = a := by
    rw [Iso.inv_hom_id]
    try rfl
  exact h0

theorem eHom_inv (W : X.Etale) (b : (geomPtAt (j u0)).point.fiber.obj W) :
    (openPtIso j u0).hom.hom.app W ((openPtIso j u0).inv.hom.app W b) = b := by
  have h0 : ((openPtIso j u0).hom ≫ (openPtIso j u0).inv).hom.app W b = b := by
    rw [Iso.hom_inv_id]
    try rfl
  exact h0

theorem eHom_nat {W W' : X.Etale} (g : W' ⟶ W) (a : (comapPt j (geomPtAt u0)).fiber.obj W') :
    (geomPtAt (j u0)).point.fiber.map g ((openPtIso j u0).hom.hom.app W' a) =
      (openPtIso j u0).hom.hom.app W ((comapPt j (geomPtAt u0)).fiber.map g a) := by
  have h := ConcreteCategory.congr_hom ((openPtIso j u0).hom.hom.naturality g) a
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

theorem eInv_nat {W W' : X.Etale} (g : W' ⟶ W) (b : (geomPtAt (j u0)).point.fiber.obj W') :
    (comapPt j (geomPtAt u0)).fiber.map g ((openPtIso j u0).inv.hom.app W' b) =
      (openPtIso j u0).inv.hom.app W ((geomPtAt (j u0)).point.fiber.map g b) := by
  have h := ConcreteCategory.congr_hom ((openPtIso j u0).inv.hom.naturality g) b
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

end Push

section Spec

end Spec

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

/-- The `II A t`-invariants of the generic stalk. -/
def invII (F : EtSh Λ (Spec (CommRingCat.of A))) : Submodule Λ (stalk Λ F (GenBr.genPt A)) where
  carrier := {m | ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m}
  add_mem' {a b} ha hb σ hσ := by
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c a ha σ hσ := by
    rw [map_smul, ha σ hσ]

theorem mem_invII (F : EtSh Λ (Spec (CommRingCat.of A))) (m : stalk Λ F (GenBr.genPt A)) :
    m ∈ invII A t F ↔ ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m :=
  Iff.rfl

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

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTrInv_fix (τ : Gal y) (r : X.residueField (g y)) :
    (sepO g y).symm (τ (sepO g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r))) =
      algebraMap _ (SeparableClosure (X.residueField (g y))) r := by
  rw [sepO_algebraMap, AlgEquiv.commutes, ← sepO_algebraMap, RingEquiv.symm_apply_apply]

/-- The inverse transport `Gal y → Gal (g y)`. -/
def galTrInv (τ : Gal y) : Gal (g y) :=
  AlgEquiv.ofRingEquiv (f := (sepO g y).trans (τ.toRingEquiv.trans (sepO g y).symm))
    (fun r => galTrInv_fix g y τ r)

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- **`(j'_* i^* G)_{j' η} ≅ G_{i η}`**: `resTrIso` for `j'`, the counit of `res j' ⊣ j'_*`, `resTrIso` for `i`. -/
def chainIso : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η) ≅ stalk Λ G (i η) :=
  (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).symm ≪≫
    ((geomPtAt η).stalkF Λ).mapIso ((asIso (resAdj j' Λ).counit).app ((res i Λ).obj G)) ≪≫
    resTrIso i η Λ G

theorem chainIso_hom : (chainIso j' i Λ G η).hom =
    (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
      ((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj G)) ≫ (resTrIso i η Λ G).hom := rfl

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

theorem mem_open_of_gen (η : U') (hη : j' η = GenBr.genPt A0) (O : Set (Spec (CommRingCat.of A))) (hO : IsOpen O)
    (hne : O.Nonempty) : i η ∈ O := by
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := nonempty_preirreducible_inter hO i.isOpenEmbedding.isOpen_range hne ⟨i η, η, rfl⟩
  have hV : IsOpen (j' '' (i ⁻¹' O)) := j'.isOpenEmbedding.isOpenMap _ (hO.preimage i.continuous)
  obtain ⟨w, hw, hwe⟩ := genPt_mem A0 _ hV ⟨j' z, z, hz, rfl⟩
  have e : w = η := j'.isOpenEmbedding.injective (hwe.trans hη.symm)
  exact e ▸ hw

/-- **Both generic points come from one point of `U'`.** -/
theorem exists_gen [Nonempty U'] : ∃ η : U', j' η = GenBr.genPt A0 ∧ i η = GenBr.genPt A := by
  obtain ⟨η, hη⟩ := genPt_mem A0 _ j'.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ⟨η, hη, ?_⟩
  have h1 : i η ⤳ GenBr.genPt A :=
    specializes_iff_forall_open.2 fun O hO hy => mem_open_of_gen A0 A j' i η hη O hO ⟨_, hy⟩
  have h2 : GenBr.genPt A ⤳ i η := by
    rw [GenBr.genPt_eq]
    exact (genericPoint_spec _).specializes trivial
  exact (h1.antisymm h2).eq

/-- The chosen common generic point. -/
def genEta [Nonempty U'] : U' := (exists_gen A0 A j' i).choose

theorem genEta_fst [Nonempty U'] : j' (genEta A0 A j' i) = GenBr.genPt A0 := (exists_gen A0 A j' i).choose_spec.1

theorem genEta_snd [Nonempty U'] : i (genEta A0 A j' i) = GenBr.genPt A := (exists_gen A0 A j' i).choose_spec.2

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- `chainIso` moved to arbitrary points `x0 = j' η`, `x1 = i η`. -/
def trIso (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1) :
    stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) x0 ≅ stalk Λ G x1 := by
  subst h0 h1
  exact chainIso j' i Λ G η

/-- **The generic stalks are isomorphic**: `(j'_* i^* G)_{η̄_{A0}} ≅ G_{η̄_A}`. -/
def genIso [Nonempty U'] :
    stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0) ≅ stalk Λ G (GenBr.genPt A) :=
  trIso A0 A j' i Λ G (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

theorem mem_invH (ρ : Representation Λ Γ V) (H : Subgroup Γ) (v : V) : v ∈ invH ρ H ↔ ∀ σ ∈ H, ρ σ v = v :=
  Iff.rfl

theorem map_invH (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ' W) (θ : Γ ≃* Γ') (e : V ≃ₗ[Λ] W)
    (he : ∀ σ v, e (ρ σ v) = ρ' (θ σ) (e v)) (H : Subgroup Γ) :
    (invH ρ H).map (e : V →ₗ[Λ] W) = invH ρ' (H.map (θ : Γ →* Γ')) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩ τ ⟨σ, hσ, rfl⟩
    change ρ' (θ σ) (e v) = e v
    rw [← he, hv σ hσ]
  · intro hw
    refine ⟨e.symm w, fun σ hσ => e.injective ?_, e.apply_symm_apply w⟩
    rw [he, e.apply_symm_apply]
    exact hw (θ σ) ⟨σ, hσ, rfl⟩

/-- **Invariants transported along an equivariant isomorphism.** -/
def invEquiv (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ' W) (θ : Γ ≃* Γ') (e : V ≃ₗ[Λ] W)
    (he : ∀ σ v, e (ρ σ v) = ρ' (θ σ) (e v)) (H : Subgroup Γ) :
    invH ρ H ≃ₗ[Λ] invH ρ' (H.map (θ : Γ →* Γ')) :=
  e.ofSubmodules _ _ (map_invH ρ ρ' θ e he H)

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
theorem invII_eq (s : P1 k) (F : EtSh Λ (A1 k)) :
    invII (Polynomial k) (p1Pt k s) F = invH (galRep Λ F (GenBr.genPt (Polynomial k))) (II (Polynomial k) (p1Pt k s)) :=
  rfl

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i] (η : U')

/-- The field isomorphism `Ω_{j' η} ≃ Ω_{i η}` behind `chainGal`. -/
def chainSep : SeparableClosure (X.residueField (j' η)) ≃+* SeparableClosure (Y.residueField (i η)) :=
  (sepO j' η).trans (sepO i η).symm

end Chain

section Tr

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

/-- `chainSep` moved to arbitrary points: the field isomorphism behind `trGal`. -/
def trSep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) : SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0) ≃+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField x1) := by
  subst h0 h1
  exact chainSep j' i η

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

end P1

end RamanujanPetersson.EtCompact.GenFld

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

/-- `emb` as an `R0`-algebra map. -/
def embR0 : maxUnram A K →ₐ[R0] Ω := { (emb A K Ω).toRingHom with commutes' := emb_algebraMap A K Ω R0 }

theorem embR0_apply (x : maxUnram A K) : embR0 A K Ω R0 x = emb A K Ω x := rfl

/-- `emb` restricted to the pro-chart, into `B = integralClosure R0 Ω`. -/
def embC : proChart A K R0 →+* integralClosure R0 Ω where
  toFun c := ⟨emb A K Ω (c : maxUnram A K), (isIntegral_algHom_iff (embR0 A K Ω R0) (emb A K Ω).toRingHom.injective).2 c.2⟩
  map_one' := Subtype.ext (map_one (emb A K Ω))
  map_mul' x y := Subtype.ext (map_mul (emb A K Ω) (x : maxUnram A K) (y : maxUnram A K))
  map_zero' := Subtype.ext (map_zero (emb A K Ω))
  map_add' x y := Subtype.ext (map_add (emb A K Ω) (x : maxUnram A K) (y : maxUnram A K))

instance smulComm_gal : SMulCommClass (Ω ≃ₐ[κ] Ω) R0 Ω where
  smul_comm σ r x := by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul, fix_R0 Ω κ R0 σ r]

section Lift

variable (h : Function.Surjective (algebraMap K κ))

/-- `emb(K_U)` as an intermediate field of `Ω/κ`. -/
def Eκ : IntermediateField κ Ω :=
  { (emb A K Ω).fieldRange.toSubfield with
    algebraMap_mem' := fun c => by
      obtain ⟨r, rfl⟩ := h c
      refine ⟨algebraMap K (maxUnram A K) r, ?_⟩
      show emb A K Ω (algebraMap K (maxUnram A K) r) = algebraMap κ Ω (algebraMap K κ r)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }

variable [IsGalois κ Ω]

attribute [local instance] topB

instance discB : DiscreteTopology (integralClosure R0 Ω) := ⟨rfl⟩

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

end Gen

section Rep

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- Invariants under `H ≤ Gal(η̄)` are invariants of the fibre representation under its image in `π₁`. -/
theorem invH_genToPi1 (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (H : Subgroup (Gal (GenBr.genPt A))) :
    invH (galRep Λ G (GenBr.genPt A)) H = invH (EssSurj.fibRep A K G hG) (H.map (GenBr.genToPi1 A K)) := by
  ext v
  rw [mem_invH, mem_invH]
  constructor
  · rintro hv _ ⟨σ, hσ, rfl⟩
    rw [EssSurj.fibRep_genToPi1]
    exact hv σ hσ
  · intro hv σ hσ
    rw [← EssSurj.fibRep_genToPi1 A K G hG σ]
    exact hv _ ⟨σ, hσ, rfl⟩

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

variable (Λ : Type u) [CommRing Λ] {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- `resTrIso` is natural in the sheaf. -/
theorem resTrIso_natural {F F' : EtSh Λ X} (φ : F ⟶ F') :
    ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) ≫ (resTrIso g y Λ F').hom =
      (resTrIso g y Λ F).hom ≫ ((geomPtAt (g y)).stalkF Λ).map φ := by
  have r := resFib_natural g (geomPtAt y) Λ φ
  have e := (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.naturality φ
  rw [resTrIso_hom, resTrIso_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F') r).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => resFib g (geomPtAt y) Λ F ≫ f) e).trans (Category.assoc _ _ _).symm)))

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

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

end Gen

section Res

end Res

section Tr

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- **`resTrIso` on global germs.** -/
theorem resTrIso_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resTrIso g y Λ F).hom.hom (gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z)) =
      gg (geomPtAt (g y)) F z := by
  rw [resTrIso_hom]
  exact (congrArg ((ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F).hom
    (resFib_gg g (geomPtAt y) F r z)).trans (sheafFiber_gg _ F z)

theorem resTrIso_inv_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resTrIso g y Λ F).inv.hom (gg (geomPtAt (g y)) F z) =
      gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z) := by
  rw [← resTrIso_gg g y F r z]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ (gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z)))
    (resTrIso g y Λ F).hom_inv_id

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

end Restr

section Sec

end Sec

section Chain

variable {Λ : Type u} [CommRing Λ] {X Y Z U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y)
  [IsOpenImmersion i] (j : Y ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z))) (η : U')

/-- **`chainIso` on global germs** (of restrictions of a global section `z` on `Z`). -/
theorem chainIso_gg (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId X))) ⟶ etId Z)
    (m' : (etComp j).obj (etId Y) ⟶ etId Z) :
    (chainIso j' i Λ ((res j Λ).obj F) η).hom.hom
        (gg (geomPtAt (j' η)) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt (i η)) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) := by
  have e1 := resTrIso_inv_gg j' η ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F)))
    (toId ((etComp j').obj (etId U'))) ((F.obj.map m.op).hom z)
  have e2 := map_gg (geomPtAt η) ((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F)))
    ((((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))).obj.map (toId ((etComp j').obj (etId U'))).op).hom
      ((F.obj.map m.op).hom z))
  have e3 : ((((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F))).hom.app (op (etId U'))).hom
      ((((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))).obj.map (toId ((etComp j').obj (etId U'))).op).hom
        ((F.obj.map m.op).hom z))) =
      (((res j Λ).obj F).obj.map (toId ((etComp i).obj (etId U'))).op).hom ((F.obj.map m'.op).hom z) :=
    (restr2 F z ((etComp j).map ((etComp i).map ((etCompAdj j').unit.app (etId U'))))
      ((etComp j).map ((etComp i).map ((etPull j').map (toId ((etComp j').obj (etId U')))))) m (toId _)).trans
      (restr1 F z ((etComp j).map (toId ((etComp i).obj (etId U')))) m' (toId _)).symm
  have e4 := resTrIso_gg i η ((res j Λ).obj F) (toId ((etComp i).obj (etId U'))) ((F.obj.map m'.op).hom z)
  rw [chainIso_hom]
  exact (congrArg (resTrIso i η Λ ((res j Λ).obj F)).hom.hom
    ((congrArg (((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F)))).hom
      e1).trans (e2.trans (congrArg (gg (geomPtAt η) ((res i Λ).obj ((res j Λ).obj F))) e3)))).trans e4

end Chain

section Gen

variable {Λ : Type} [CommRing Λ] (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]
  {Z : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z)))

omit [IsDomain A0] [IsDomain A] in
theorem trIso_gg (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId (Spec (CommRingCat.of A0))))) ⟶ etId Z)
    (m' : (etComp j).obj (etId (Spec (CommRingCat.of A))) ⟶ etId Z) :
    (trIso A0 A j' i Λ ((res j Λ).obj F) η h0 h1).hom.hom
        (gg (geomPtAt x0) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt x1) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) := by
  subst h0 h1
  exact chainIso_gg j' i j F z η m m'

/-- **`genIso` on global germs.** -/
theorem genIso_gg [Nonempty U']
    (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId (Spec (CommRingCat.of A0))))) ⟶ etId Z)
    (m' : (etComp j).obj (etId (Spec (CommRingCat.of A))) ⟶ etId Z) :
    (genIso A0 A j' i Λ ((res j Λ).obj F)).hom.hom
        (gg (geomPtAt (GenBr.genPt A0)) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt (GenBr.genPt A)) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) :=
  trIso_gg A0 A j' i j F z _ _ _ m m'

end Gen

section P1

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
theorem bd_closed (b : Bd j) : IsClosed ({b.1} : Set (P1 k)) := PushStk.isClosed_of_not_mem_range j b.1 b.2

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtArith_C1_AsmS =====
section

/-!
# S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`

* `asm_gen`: the pure-algebra assembly step (`E₁ x₁ = [T p₀]`, `E₁ x₀ = [p₀]`, `E₂ [T p] = F (E₂ [p])`);
* `BdSigE`: the boundary hypothesis of `relE_sig` as a predicate;
* `hSA1`, `hηA1`, `bInf`: the boundary `{∞}` of `A¹ ⊆ P¹`;
* `f1A1`, `g1A1`, `zero1A1`, **`hS1A1`**: the `σ`-transported sequence `S₁` of `S₀` on `A¹` (typed as in `relE_sig`),
  `arithHc_clsA1`: `arithHc [S₀] = [S₁]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB1 Polynomial

section Gen

end Gen

section GenB

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]

/-- The boundary point `∞` of `A¹`. -/
def bInf : Bd (chartA1 k) := ⟨P1.infPt k, EtPi1Geo.infPt_notMem (k := k)⟩

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1_AsmSU =====
section

/-!
# S4-EtArith-C1, U4 (AsmSU): assembly helpers for any chart and for `U = A¹ ∖ Z(g)`

* `f1G`, `g1G`, `zero1G`, **`hS1G`**, `arithHc_cls1G`: the `σ`-transported sequence `S₁` of `S₀` for any open
  immersion `j : Spec A → P¹` with `j ≫ σ_{P¹} = Spec τ_A ≫ j` (typed as in `relE_sig`), `arithHc [S₀] = [S₁]`;
* `finite_bdU`, `SU`, `hSU`, `hηU`, `b0U`: the boundary `{∞} ∪ Z(g)` of `jA K G` (finite), the generic point,
  the boundary point `∞`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct Polynomial

section GenS

end GenS

section U

variable {k : Type} [Field k] [Fintype k] {g : k[X]} (hg : g ≠ 0) (hsp : g.Splits) (K : Type) [Field K]
  [IsAlgClosed K] [Algebra k K]

omit [Fintype k] in
/-- The boundary point `∞` of `U`. -/
def b0U [IsDomain (AK K g)] : Bd (jA K (g.map (algebraMap k K))) :=
  ⟨sK K (none : Option k), sK_none_notMem K _⟩

end U

end RamanujanPetersson.EtArithC1

end


end


