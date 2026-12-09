-- Prove2me | Definitions.hex_6b.hex_41.Def_RPLib_FX_EtArithC1_002
-- name    : RPLib_FX_EtArithC1_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:31:21.825912+00:00
-- url     : https://prove2.me/theorems/6b415079-4633-53d5-b3e4-4b7c4c80571b
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 002
-- statement:
--   File 002 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_2e.hex_3f.Def_RPLib_FX_EtArithB1_009

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 002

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
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsNoetherianRing A] in
/-- The Galois invariants of the generic stalk are the `π₁`-invariants of the fibre representation. -/
theorem fibRep_invariants (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    (EssSurj.fibRep A K G hG).invariants = (galRep Λ G (genPt A)).invariants := by
  ext v
  simp only [Representation.mem_invariants]
  constructor
  · intro h σ
    rw [← EssSurj.fibRep_genToPi1 A K G hG σ]
    exact h _
  · intro h τ
    obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
    rw [EssSurj.fibRep_genToPi1 A K G hG σ]
    exact h σ

end Spec

end RamanujanPetersson.EtCompact

end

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

/-- The isomorphism of geometric points behind `StkTr.mapPtIso g y`. -/
abbrev eO : CategoryTheory.Over.mk ((geomPtAt y).map g).pt ≅ CategoryTheory.Over.mk (geomPtAt (g y)).pt :=
  GPtIso.overIsoGeomPtAt (g y) ((geomPtAt y).map g) _ (StkTr.pt_map g y) (StkTr.sep_map g y)

theorem mapPtIso_eq : StkTr.mapPtIso g y = GPtIso.ptIso (eO g y) := rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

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

omit [IsOpenImmersion j] in

theorem pt_map_open : ((geomPtAt u0).map j).pt =
    Spec.map (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))) ≫
      X.fromSpecResidueField (j u0) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))) ≫
    U.fromSpecResidueField u0) ≫ j = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u0)
        (SeparableClosure (U.residueField u0)))) ≫ ·)
      (j.SpecMap_residueFieldMap_fromSpecResidueField u0).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ X.fromSpecResidueField (j u0)) (Spec.map_comp _ _).symm)))

theorem sep_open : @Algebra.IsSeparable (X.residueField (j u0)) (SeparableClosure (U.residueField u0)) _ _
    (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (j u0)) (SeparableClosure (U.residueField u0)) :=
    (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := U.residueField u0) (B₁ := SeparableClosure (U.residueField u0))
    (asIso (j.residueFieldMap u0)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (j.residueFieldMap u0).hom ((asIso (j.residueFieldMap u0)).inv.hom r) = r :=
    congrArg (fun f => f.hom r) (asIso (j.residueFieldMap u0)).inv_hom_id
  exact congrArg (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0))) e

end Push

section Orbit

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- The generic point of `Spec A` is `j u0` for a generic point `u0` of `U`. -/
theorem exists_gen_open [Nonempty U] :
    ∃ u0 : U, j u0 = GenBr.genPt A ∧ ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O := by
  obtain ⟨u0, hu0⟩ := EssSurj.genPt_mem A (Set.range j) j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ⟨u0, hu0, fun O hO hne => ?_⟩
  obtain ⟨v, hv, hjv⟩ := EssSurj.genPt_mem A (j '' O) (j.isOpenEmbedding.isOpenMap O hO) (hne.image _)
  exact (j.isOpenEmbedding.injective (hjv.trans hu0.symm)) ▸ hv

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- The specialization map on germs: the germ at `(W, a)` goes to the germ at `(W, spEta a)`. -/
theorem spEta_germ {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) (y : F.obj.obj (op W)) :
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom
        (((geomPtAt t).point.toPresheafFiber W a F.obj).hom y) =
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj).hom y := by
  have e1 : (geomPtAt t).point.toPresheafFiber W a F.obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F.obj =
      (geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  exact congrArg (fun φ => φ.hom y) e1

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- Naturality of the specialization map on fibre points. -/
theorem spEta_nat {V T : (Spec (CommRingCat.of A)).Etale} (g : V ⟶ T) (b : (geomPtAt t).point.fiber.obj V) :
    (geomPtAt (GenBr.genPt A)).point.fiber.map g ((spEta k A t ht).hom.app V b) =
      (spEta k A t ht).hom.app T ((geomPtAt t).point.fiber.map g b) := by
  have h := ConcreteCategory.congr_hom ((spEta k A t ht).hom.naturality g) b
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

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
theorem fix_mem (H : Subgroup G) [SMulCommClass H A B] (x : FixedPoints.subalgebra A B H) (h : H) :
    (h : G) • (x : B) = x :=
  x.2 h

end RamanujanPetersson.EtCompact.DecSep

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

/-- A product of elements of `B` outside a prime `P` is outside `P`. -/
theorem exists_prod_notMem (P : Ideal (integralClosure A Ω)) [P.IsPrime] (s : Multiset Ω)
    (hs : ∀ y ∈ s, ∃ b : integralClosure A Ω, (b : Ω) = y ∧ b ∉ P) :
    ∃ b : integralClosure A Ω, (b : Ω) = s.prod ∧ b ∉ P := by
  revert hs
  refine Multiset.induction_on s (fun _ => ⟨1, by simp, fun h => ?_⟩) (fun a s ih hs => ?_)
  · exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).2 h)
  · obtain ⟨b₁, hb₁, hb₁P⟩ := hs a (Multiset.mem_cons.2 (Or.inl rfl))
    obtain ⟨b₂, hb₂, hb₂P⟩ := ih fun y hy => hs y (Multiset.mem_cons.2 (Or.inr hy))
    refine ⟨b₁ * b₂, ?_, fun h => ?_⟩
    · rw [Multiset.prod_cons, ← hb₁, ← hb₂]
      rfl
    · rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h with h | h
      exacts [hb₁P h, hb₂P h]

variable [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [IsScalarTower A K Ω]
  [IsIntegrallyClosed A] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

variable (K) in
/-- **`f'(x) ∉ P`** when `x ∈ P` and every other conjugate of `x` lies outside `P`. -/
theorem deriv_notMem (P : Ideal (integralClosure A Ω)) (hP : P.IsPrime) (x : integralClosure A Ω) (hxP : x ∈ P)
    (hout : ∀ y : integralClosure A Ω, (y : Ω) ≠ x → minpoly K (y : Ω) = minpoly K (x : Ω) → y ∉ P) :
    aeval x (derivative (minpoly A (x : Ω))) ∉ P := by
  classical
  have := hP
  have hx : IsIntegral A (x : Ω) := ic_isIntegral x
  have hK : minpoly K (x : Ω) = (minpoly A (x : Ω)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hx
  obtain ⟨fΩ, hfΩ⟩ : ∃ p : Polynomial Ω, p = (minpoly A (x : Ω)).map (algebraMap A Ω) := ⟨_, rfl⟩
  have hfK : fΩ = (minpoly K (x : Ω)).map (algebraMap K Ω) := by
    rw [hfΩ, hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsepK : (minpoly K (x : Ω)).Separable := Algebra.IsSeparable.isSeparable K (x : Ω)
  have hspl : fΩ.Splits := by
    rw [hfK]
    exact IsSepClosed.splits_codomain (f := algebraMap K Ω) _ hsepK
  have hmon : fΩ.Monic := by
    rw [hfΩ]
    exact (minpoly.monic hx).map _
  have hnd : fΩ.roots.Nodup := by
    rw [hfK]
    exact nodup_roots hsepK.map
  have hroot : (x : Ω) ∈ fΩ.roots := by
    rw [mem_roots hmon.ne_zero, IsRoot, hfΩ, eval_map_algebraMap, minpoly.aeval]
  have hd := hspl.eval_root_derivative hmon hroot
  have hs : ∀ y ∈ (fΩ.roots.erase (x : Ω)).map ((x : Ω) - ·),
      ∃ b : integralClosure A Ω, (b : Ω) = y ∧ b ∉ P := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨hzx, hz⟩ := hnd.mem_erase_iff.1 hz
    have hz0 : aeval z (minpoly A (x : Ω)) = 0 := by
      rw [mem_roots hmon.ne_zero, IsRoot, hfΩ, eval_map_algebraMap] at hz
      exact hz
    let zB : integralClosure A Ω := ⟨z, mem_ic (isIntegral_of_root (minpoly.monic hx) hz0)⟩
    have hxK : IsIntegral K (x : Ω) := Algebra.IsSeparable.isIntegral K (x : Ω)
    have hzK : minpoly K z = minpoly K (x : Ω) := by
      refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxK) ?_ (minpoly.monic hxK)).symm
      rw [hK, aeval_map_algebraMap]
      exact hz0
    refine ⟨x - zB, rfl, fun h => hout zB hzx hzK ?_⟩
    have h2 := P.sub_mem hxP h
    rwa [sub_sub_cancel] at h2
  obtain ⟨b, hb, hbP⟩ := exists_prod_notMem P _ hs
  have he : aeval x (derivative (minpoly A (x : Ω))) = b := by
    apply Subtype.ext
    rw [coe_aeval, hb, ← hd, hfΩ, derivative_map, eval_map_algebraMap]
  rw [he]
  exact hbP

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

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

variable {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

variable (Λ : Type u) [CommRing Λ]

/-- `(j_* G)_(c t) ≅ (j'_* (i^* G))_t` for an open immersion `c`. -/
def stkBC [IsOpenImmersion c] (G : EtSh Λ U) (t : V) :
    stalk Λ ((push j Λ).obj G) (c t) ≅
      stalk Λ ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) t :=
  ((StkTr.resStkIso c Λ t).app ((push j Λ).obj G)).symm ≪≫
    ((geomPtAt t).stalkF Λ).mapIso ((pushResBC c j Λ).app G)

end Gen

section Chart

end Chart

section P1

variable (k : Type) [Field k]

theorem isClosed_p1Pt (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) : IsClosed ({p1Pt k s} : Set (A1 k)) := by
  have e : (p1Chart k s) ⁻¹' {s} = {p1Pt k s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact (p1Chart k s).isOpenEmbedding.injective (h.trans (p1Chart_p1Pt k s).symm)
    · rintro rfl
      exact p1Chart_p1Pt k s
  rw [← e]
  exact hs.preimage (p1Chart k s).continuous

end P1

end RamanujanPetersson.EtCompact.PushBC

end

end


