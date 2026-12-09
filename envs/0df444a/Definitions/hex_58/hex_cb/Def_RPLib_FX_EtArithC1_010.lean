-- Prove2me | Definitions.hex_58.hex_cb.Def_RPLib_FX_EtArithC1_010
-- name    : RPLib_FX_EtArithC1_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:26:54.573656+00:00
-- url     : https://prove2.me/theorems/58cb2a9f-7be7-5dc6-90e8-0a175879e45f
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 010
-- statement:
--   File 010 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_45.hex_01.Def_RPLib_FX_EtArithC1_007

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 010

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
-/

set_option autoImplicit false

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

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- An automorphism preserving `𝔓` fixes every generic lift `genL W a`. -/
theorem genL_fixed (σ : Ω ≃ₐ[R] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (W : (Spec (CommRingCat.of R)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ genL t 𝔓 hκ hker W a = genL t 𝔓 hκ hker W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  refine (congrArg (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ ·) (genL_eq t 𝔓 hκ hker W a P g a' h)).trans ?_
  refine Eq.trans ?_ (genL_eq t 𝔓 hκ hker W a P g a' h).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (gl_fixed t 𝔓 hκ hker σ hσ P a'))

end Fix

section SpFix

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R s.Ω)))
  (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))

/-- **Inertia fixes the specialization morphism**: `Spec σ ≫ (s ⟶ t̄) = (s ⟶ t̄)` when `σ 𝔓 ⊆ 𝔓`. -/
theorem autHom_spHom (σ : s.Ω ≃ₐ[R] s.Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) :
    s.autHom (Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω))) (tau_w s hs σ) ≫ spHom t s 𝔓 hκ hker hs =
      spHom t s 𝔓 hκ hker hs := by
  apply GrothendieckTopology.Point.hom_ext
  ext W a
  exact fiber_ext s (genL_fixed t 𝔓 hκ hker σ hσ W a)

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- `spT` is fixed by every `A`-automorphism of `Ω` preserving `PP A t`. -/
theorem autHom_spT (σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) (hσ : ∀ b, b ∈ PP A t → galB σ b ∈ PP A t) :
    (genS A).autHom (Spec.map (CommRingCat.ofHom (σ : (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) σ) ≫
      spT k A t ht = spT k A t ht :=
  haveI := isAlgClosed_Om k A t ht
  autHom_spHom t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A) σ hσ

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

end Conj

section Stab

end Stab

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

theorem autHom_spEta (σ : Gal (GenBr.genPt A)) (hσ : σ ∈ II A t) :
    (geomPtAt (GenBr.genPt A)).autHom (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) ≫
      spEta k A t ht = spEta k A t ht := by
  have h1 := autHom_spT k A t ht (conj A σ) (fun b hb => ((mem_II A t σ).1 hσ b).2 hb)
  show _ ≫ etaS A ≫ spT k A t ht = etaS A ≫ spT k A t ht
  rw [← Category.assoc, autHom_etaS, Category.assoc, h1]

/-- **C2 part 2**: the specialization map `F_t̄ → F_η̄` lands in the invariants of the inertia group `II A t`. -/
theorem sheafFiber_spEta_fixed (Λ : Type) [CommRing Λ] (σ : Gal (GenBr.genPt A)) (hσ : σ ∈ II A t) :
    GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht) ≫
        (geomPtAt (GenBr.genPt A)).stalkAut Λ (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) =
      GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht) :=
  (GrothendieckTopology.Point.Hom.sheafFiber_comp _ _).symm.trans
    (congrArg (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)) (autHom_spEta k A t ht σ hσ))

/-- Element form: `galRep σ` fixes every specialized germ, for `σ ∈ II A t`. -/
theorem galRep_spEta (Λ : Type) [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (σ : Gal (GenBr.genPt A))
    (hσ : σ ∈ II A t) (x : ((geomPtAt t).stalkF Λ).obj F) :
    galRep Λ F (GenBr.genPt A) σ
        (((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom x) =
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom x :=
  congrArg (fun f => (f.app F).hom x) (sheafFiber_spEta_fixed k A t ht Λ σ hσ)

end Main

end RamanujanPetersson.EtCompact.GenPt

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

omit [IsDomain A0] [IsDomain A] in
theorem trIso_galRep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) x0) :
    (trIso A0 A j' i Λ G η h0 h1).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) x0 σ m) =
      galRep Λ G x1 (trGal A0 A j' i η h0 h1 σ) ((trIso A0 A j' i Λ G η h0 h1).hom.hom m) := by
  subst h0 h1
  exact chainIso_galRep j' i Λ G η σ _ (galTr_chainGal j' i η σ).symm m

/-- **Galois equivariance of `genIso`.** -/
theorem genIso_galRep [Nonempty U'] (σ : Gal (GenBr.genPt A0))
    (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0)) :
    (genIso A0 A j' i Λ G).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0) σ m) =
      galRep Λ G (GenBr.genPt A) (genGal A0 A j' i σ) ((genIso A0 A j' i Λ G).hom.hom m) :=
  trIso_galRep A0 A j' i Λ G _ _ _ σ m

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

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

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`.** -/
theorem thetaP1_conj (σ : Gal (GenBr.genPt (Polynomial k))) (y : SeparableClosure (GenBr.genField A)) :
    thetaP1 j s σ y = phiP1 j s (conj (Polynomial k) σ ((phiP1 j s).symm y)) := by
  rw [thetaP1_apply]
  show _ = sepP1 j s ((sepE (Polynomial k)).symm (sepE (Polynomial k) (σ ((sepE (Polynomial k)).symm
    (sepE (Polynomial k) ((sepP1 j s).symm y))))))
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem phiP1_fixed (τ : Gal (GenBr.genPt A)) (a : Polynomial k) :
    τ (phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a)) =
      phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) := by
  obtain ⟨σ, rfl⟩ := (thetaP1 j s).surjective τ
  rw [thetaP1_conj, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- `Φ(k[X]) ⊆ κ(η)`: its elements are fixed by `Gal(Ω/κ(η))` (infinite Galois theory). -/
theorem phiP1_mem_bot (a : Polynomial k) :
    phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) ∈
      (⊥ : IntermediateField (GenBr.genField A) (SeparableClosure (GenBr.genField A))) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (⊥ : IntermediateField (GenBr.genField A) (SeparableClosure (GenBr.genField A))),
    IntermediateField.mem_fixedField_iff]
  intro τ _
  exact phiP1_fixed j s τ a

/-- **The base map** `ι_s : k[X] → κ(η_A)` of the chart at `s` (`Φ(k[X]) ⊆ κ(η)`). -/
def iotaP1 : Polynomial k →+* GenBr.genField A :=
  (IntermediateField.botEquiv (GenBr.genField A) (SeparableClosure (GenBr.genField A))).toAlgHom.toRingHom.comp
    ((iotaF j s).codRestrict _ (phiP1_mem_bot j s))

theorem iotaP1_spec (a : Polynomial k) :
    algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A)) (iotaP1 j s a) =
      phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) := by
  have h := congrArg Subtype.val ((IntermediateField.botEquiv (GenBr.genField A)
    (SeparableClosure (GenBr.genField A))).symm_apply_apply ((iotaF j s).codRestrict _ (phiP1_mem_bot j s) a))
  rw [IntermediateField.botEquiv_symm] at h
  exact h

end P1

end RamanujanPetersson.EtCompact.GenFld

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

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- The prime `𝔓' = Φ(𝔓)` of `integralClosure k[X] Ω_η` over `s`. -/
def PPq : Ideal (integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :=
  (PP (Polynomial k) (p1Pt k s)).comap (phiB j s hΦ).symm

instance PPq_isPrime : (PPq j s hΦ).IsPrime := by
  unfold PPq
  infer_instance

theorem mem_PPq (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    b ∈ PPq j s hΦ ↔ (phiB j s hΦ).symm b ∈ PP (Polynomial k) (p1Pt k s) := Iff.rfl

theorem phiB_symm_smul (σ : Gal (GenBr.genPt (Polynomial k)))
    (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    (phiB j s hΦ).symm (thetaP1 j s σ • b) = galB (conj (Polynomial k) σ) ((phiB j s hΦ).symm b) := by
  apply Subtype.ext
  show (phiP1 j s).symm (thetaP1 j s σ (b : SeparableClosure (GenBr.genField A))) =
    conj (Polynomial k) σ ((phiP1 j s).symm (b : SeparableClosure (GenBr.genField A)))
  rw [thetaP1_conj, RingEquiv.symm_apply_apply]

/-- **`σ ∈ II` iff `θ_s σ` stabilizes `𝔓'`.** -/
theorem stab_iff (σ : Gal (GenBr.genPt (Polynomial k))) :
    thetaP1 j s σ • PPq j s hΦ = PPq j s hΦ ↔ σ ∈ II (Polynomial k) (p1Pt k s) := by
  rw [mem_II]
  constructor
  · intro h b0
    have e := phiB_symm_smul j s hΦ σ (phiB j s hΦ b0)
    rw [AlgEquiv.symm_apply_apply] at e
    rw [← e, ← mem_PPq, ← h, Ideal.smul_mem_pointwise_smul_iff, mem_PPq, AlgEquiv.symm_apply_apply]
  · intro h
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e := phiB_symm_smul j s hΦ σ ((thetaP1 j s σ)⁻¹ • x)
    rw [smul_inv_smul] at e
    rw [mem_PPq, mem_PPq, e, h]

/-- `B/𝔓'` is the image of `k[X]` (from `PP_res`). -/
theorem PPq_res (hs : IsClosed ({s} : Set (P1 k)))
    (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    ∃ a : Polynomial k, b - algebraMap (Polynomial k) _ a ∈ PPq j s hΦ := by
  obtain ⟨a, ha⟩ := PP_res k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) ((phiB j s hΦ).symm b)
  refine ⟨a, ?_⟩
  rw [mem_PPq, map_sub, AlgEquiv.commutes]
  exact ha

/-- The prime `P_s = 𝔓' ∩ C` of the pro-chart `C = proChart A K k[X]`. -/
def chartPrime : Ideal (CurveCoh.proChart A K (Polynomial k)) :=
  (PPq j s hΦ).comap (InGal.embC A K (SeparableClosure (GenBr.genField A)) (Polynomial k))

/-- **The image of `II` in `π₁` is the inertia group of `P_s`.** -/
theorem map_II_eq (hs : IsClosed ({s} : Set (P1 k))) :
    ((II (Polynomial k) (p1Pt k s)).map
      (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))).map (GenBr.genToPi1 A K) =
      (chartPrime K j s hΦ).inertia (Pi1 A K) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact InGal.toPi1_mem_inertia A K (SeparableClosure (GenBr.genField A)) (GenBr.genField A) (Polynomial k)
      (PPq j s hΦ) (thetaP1 j s σ) ((stab_iff j s hΦ σ).2 hσ) (PPq_res j s hΦ hs)
  · intro g hg
    have hst : g • chartPrime K j s hΦ = chartPrime K j s hΦ :=
      Ideal.inertia_le_stabilizer (M := Pi1 A K) (chartPrime K j s hΦ) hg
    obtain ⟨τ, hτ, rfl⟩ := InGal.exists_lift_stab A K (SeparableClosure (GenBr.genField A)) (GenBr.genField A)
      (Polynomial k) (GenBr.fracIso A K).surjective (PPq j s hΦ) g hst
    refine ⟨τ, ⟨(thetaP1 j s).symm τ, (stab_iff j s hΦ _).1 ?_, ?_⟩, rfl⟩
    · rw [MulEquiv.apply_symm_apply]
      exact hτ
    · exact MulEquiv.apply_symm_apply _ _

end Gen

section Rep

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

end Tr

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (η : U')

/-- `chainIso` is natural in the sheaf. -/
theorem chainIso_natural {G G' : EtSh Λ Y} (φ : G ⟶ G') :
    ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (chainIso j' i Λ G' η).hom =
      (chainIso j' i Λ G η).hom ≫ ((geomPtAt (i η)).stalkF Λ).map φ := by
  have h1 := resTrIso_natural Λ j' η ((push j' Λ).map ((res i Λ).map φ))
  have h1' : ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G'))).inv =
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
        ((geomPtAt η).stalkF Λ).map ((res j' Λ).map ((push j' Λ).map ((res i Λ).map φ))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h2 : (res j' Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (resAdj j' Λ).counit.app ((res i Λ).obj G') =
      (resAdj j' Λ).counit.app ((res i Λ).obj G) ≫ (res i Λ).map φ :=
    (resAdj j' Λ).counit.naturality ((res i Λ).map φ)
  have h3 := resTrIso_natural Λ i η φ
  rw [chainIso_hom, chainIso_hom, reassoc_of% h1', ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc, h3]
  simp only [Category.assoc]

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

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `resTrIso⁻¹` is natural in the sheaf. -/
theorem resTrIso_inv_natural {U : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U) {F F' : EtSh Λ X}
    (φ : F ⟶ F') :
    ((geomPtAt (g y)).stalkF Λ).map φ ≫ (resTrIso g y Λ F').inv =
      (resTrIso g y Λ F).inv ≫ ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) := by
  rw [Iso.comp_inv_eq, Category.assoc, resTrIso_natural Λ g y φ, Iso.inv_hom_id_assoc]

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- The comparison iso of `(j_* G)_s̄` between the two chart restrictions. -/
def thetaIso (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ ((push j Λ).obj G) s ≅ stalk Λ ((push j Λ).obj G) s :=
  (eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))).symm ≪≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).symm ≪≫
    (StkTr.resStkIso (p1Chart k s) Λ (p1Pt k s)).app ((push j Λ).obj G) ≪≫
    eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))

/-- **`spHom' = θ ≫ spHom`.** -/
theorem spHom'_eq (G : EtSh Λ (Spec (CommRingCat.of A))) :
    spHom' j s hs G = (thetaIso j s G).hom ≫ SpNat.spHom j s hs G := by
  simp only [spHom', SpNat.spHom, thetaIso, stkBC, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_app_assoc]

end P1

end RamanujanPetersson.EtCompact.SpPr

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

end Chain

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The specialization map on global germs**: `κ_F (gg s F z) = gg (j η) F z`. -/
theorem spHom'_gg (F : EtSh Λ (P1 k)) (z : F.obj.obj (op (etId (P1 k)))) :
    (resTrIso j (GenBr.genPt A) Λ F).hom.hom ((spHom' j s hs ((res j Λ).obj F)).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app F)).hom (gg (geomPtAt s) F z))) =
    gg (geomPtAt (j (GenBr.genPt A))) F z := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  have hA := map_gg (geomPtAt s) ((resAdj j Λ).unit.app F) z
  have hB := eqToHom_gg ((push j Λ).obj ((res j Λ).obj F)) (p1Chart_p1Pt k s).symm
    ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z)
  have hC := resTrIso_inv_gg (p1Chart k s) (p1Pt k s) ((push j Λ).obj ((res j Λ).obj F))
    (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))) ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z)
  have hD := map_gg (geomPtAt (p1Pt k s)) ((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F))
    ((((push j Λ).obj ((res j Λ).obj F)).obj.map (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))).op).hom
      ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z))
  have hW : ((((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F)).hom.app (op (etId (A1 k)))).hom
      ((((push j Λ).obj ((res j Λ).obj F)).obj.map (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))).op).hom
        ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z))) =
      (F.obj.map (toId ((etComp j).obj ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k)))))).op).hom z :=
    restr3 F z ((etComp j).map (𝟙 ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k))))))
      ((etComp j).map ((etBC (p1Chart k s) j).inv.app (etId (A1 k))))
      ((etComp j).map ((etPull j).map (toId ((etComp (p1Chart k s)).obj (etId (A1 k))))))
      ((etCompAdj j).counit.app (etId (P1 k))) (toId _)
  have hE := sheafFiber_gg (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))
    ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj ((res j Λ).obj F)))
    ((F.obj.map (toId ((etComp j).obj ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k)))))).op).hom z)
  have hF := genIso_gg (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) j F z
    (toId _) (toId ((etComp j).obj (etId (Spec (CommRingCat.of A)))))
  have hG := resTrIso_gg j (GenBr.genPt A) F (toId ((etComp j).obj (etId (Spec (CommRingCat.of A))))) z
  show (resTrIso j (GenBr.genPt A) Λ F).hom.hom
      ((genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ
          ((res j Λ).obj F)).hom.hom
        (((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
          (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
            ((push (pullback.fst (p1Chart k s) j) Λ).obj
              ((res (pullback.snd (p1Chart k s) j) Λ).obj ((res j Λ).obj F)))).hom
          ((((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F))).hom
            ((resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj ((res j Λ).obj F))).inv.hom
              ((eqToHom (congrArg (stalk Λ ((push j Λ).obj ((res j Λ).obj F))) (p1Chart_p1Pt k s).symm)).hom
                ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app F)).hom (gg (geomPtAt s) F z))))))) = _
  exact (congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ hA).trans hB)).trans
    hC)).trans (hD.trans (congrArg _ hW)))).trans hE)).trans hF)).trans hG

/-- **`spOne`: the specialization map sends `1` to `1`**: `κ (1_s̄) = 1_{j η̄}` for the constant sheaf `Λ` on `P¹`. -/
theorem spOne :
    (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).hom.hom
      ((spHom' j s hs ((res j Λ).obj (unitSh Λ (P1 k)))).hom
        ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ s))) =
      oneStalk Λ (j (GenBr.genPt A)) := by
  rw [oneStalk_gg s, oneStalk_gg (j (GenBr.genPt A))]
  exact spHom'_gg j s hs (unitSh Λ (P1 k)) _

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end


