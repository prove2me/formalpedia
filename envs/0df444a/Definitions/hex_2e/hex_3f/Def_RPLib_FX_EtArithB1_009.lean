-- Prove2me | Definitions.hex_2e.hex_3f.Def_RPLib_FX_EtArithB1_009
-- name    : RPLib_FX_EtArithB1_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:54:25.96706+00:00
-- url     : https://prove2.me/theorems/2e3faa35-bf9f-58b0-afc4-b01891df0c5b
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 009
-- statement:
--   File 009 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_SpConj`: S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
--   * `S4.Def_RP_EtArith_B1_FrobW`: S4-EtArith-B1 (8) FrobW: `Frob_w ∈ Γ_geo · Φ_η^(deg w)`
--   * `S4.Def_RP_EtArith_B1_FrobCp`: S4-EtArith-B1 (8) FrobCp: the Frobenius element of a closed point in `Γ_G`, and its characteristic polynomial
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_ec.hex_31.Def_RPLib_FX_EtArithB1_006
import Definitions.hex_2b.hex_5e.Def_RPLib_FX_EtArithB1_007

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 009

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_SpConj`: S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
* `S4.Def_RP_EtArith_B1_FrobW`: S4-EtArith-B1 (8) FrobW: `Frob_w ∈ Γ_geo · Φ_η^(deg w)`
* `S4.Def_RP_EtArith_B1_FrobCp`: S4-EtArith-B1 (8) FrobCp: the Frobenius element of a closed point in `Γ_G`, and its characteristic polynomial
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

end Chart

section Lift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- (C2d-iii-b) `gl` is natural along maps of standard charts. -/
theorem gl_map (P P₄ : StandardEtalePair R) (k : specE R P₄.Ring ⟶ specE R P.Ring)
    (a₄ : (geomPtAt t).point.fiber.obj (specE R P₄.Ring)) :
    Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom) ≫ k.left =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P ((geomPtAt t).point.fiber.map k a₄)).toRingHom) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have hg : (gl t 𝔓 hκ hker P₄ a₄).comp (chartHom k) =
      gl t 𝔓 hκ hker P ((geomPtAt t).point.fiber.map k a₄) :=
    (genLift_comp 𝔓 P P₄ hκ hker (chartHom k) (psiS t P₄ a₄)).trans
      (congrArg (genLift 𝔓 P hκ hker) (AlgHom.ext fun c => (psiS_map t P P₄ k a₄ c).symm))
  rw [← hg]
  refine Eq.trans ?_ (Spec.map_comp (CommRingCat.ofHom (chartHom k).toRingHom)
    (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom)).symm
  exact congrArg (Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom) ≫ ·) (map_chartHom k).symm

/-- (C2d-iii-b) Chart independence: two standard charts of `(W, a)` give the same `Spec Ω ⟶ W`. -/
theorem gl_indep (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W)
    (P₁ P₂ : StandardEtalePair R) (g₁ : specE R P₁.Ring ⟶ W) (g₂ : specE R P₂.Ring ⟶ W)
    (a₁ : (geomPtAt t).point.fiber.obj (specE R P₁.Ring)) (a₂ : (geomPtAt t).point.fiber.obj (specE R P₂.Ring))
    (h₁ : (geomPtAt t).point.fiber.map g₁ a₁ = a) (h₂ : (geomPtAt t).point.fiber.map g₂ a₂ = a) :
    Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₁ a₁).toRingHom) ≫ g₁.left =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₂ a₂).toRingHom) ≫ g₂.left := by
  obtain ⟨⟨V₄, b⟩, u₁, u₂, hu⟩ := IsCofiltered.cospan
    (CategoryOfElements.homMk (⟨specE R P₁.Ring, a₁⟩ : (geomPtAt t).point.fiber.Elements) ⟨W, a⟩ g₁ h₁)
    (CategoryOfElements.homMk (⟨specE R P₂.Ring, a₂⟩ : (geomPtAt t).point.fiber.Elements) ⟨W, a⟩ g₂ h₂)
  have hu' : u₁.val ≫ g₁ = u₂.val ≫ g₂ := congrArg Subtype.val hu
  obtain ⟨P₄, g₄, a₄, h₄⟩ := exists_std t V₄ b
  have e₁ : (geomPtAt t).point.fiber.map (g₄ ≫ u₁.val) a₄ = a₁ := by
    rw [Functor.map_comp_apply, h₄]; exact u₁.property
  have e₂ : (geomPtAt t).point.fiber.map (g₄ ≫ u₂.val) a₄ = a₂ := by
    rw [Functor.map_comp_apply, h₄]; exact u₂.property
  have k₁ := gl_map t 𝔓 hκ hker P₁ P₄ (g₄ ≫ u₁.val) a₄
  have k₂ := gl_map t 𝔓 hκ hker P₂ P₄ (g₄ ≫ u₂.val) a₄
  rw [e₁] at k₁
  rw [e₂] at k₂
  have hL : (g₄ ≫ u₁.val).left ≫ g₁.left = (g₄ ≫ u₂.val).left ≫ g₂.left :=
    calc (g₄ ≫ u₁.val).left ≫ g₁.left = ((g₄ ≫ u₁.val) ≫ g₁).left := rfl
      _ = (g₄ ≫ u₁.val ≫ g₁).left := by rw [Category.assoc]
      _ = (g₄ ≫ u₂.val ≫ g₂).left := by rw [hu']
      _ = ((g₄ ≫ u₂.val) ≫ g₂).left := by rw [Category.assoc]
      _ = (g₄ ≫ u₂.val).left ≫ g₂.left := rfl
  refine (congrArg (· ≫ g₁.left) k₁.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ g₂.left) k₂)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P₄ a₄).toRingHom) ≫ ·) hL

/-- Any standard chart computes `genL`. -/
theorem genL_eq (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W)
    (P : StandardEtalePair R) (g : specE R P.Ring ⟶ W) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring))
    (h : (geomPtAt t).point.fiber.map g a' = a) :
    genL t 𝔓 hκ hker W a = Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) ≫ g.left :=
  gl_indep t 𝔓 hκ hker W a _ P _ g _ a' (exists_std t W a).choose_spec.choose_spec.choose_spec h

/-- `genL` is natural in `W`. -/
theorem genL_map {W W' : (Spec (CommRingCat.of R)).Etale} (f : W ⟶ W') (a : (geomPtAt t).point.fiber.obj W) :
    genL t 𝔓 hκ hker W' ((geomPtAt t).point.fiber.map f a) = genL t 𝔓 hκ hker W a ≫ f.left := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  have h' : (geomPtAt t).point.fiber.map (g ≫ f) a' = (geomPtAt t).point.fiber.map f a := by
    rw [Functor.map_comp_apply, h]
  rw [genL_eq t 𝔓 hκ hker W a P g a' h, genL_eq t 𝔓 hκ hker W' _ P (g ≫ f) a' h']
  exact (Category.assoc _ _ _).symm

end Lift

section Sp

variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R s.Ω)))

/-- The generic lift lies over `s`. -/
theorem genL_w (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))
    (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    genL t 𝔓 hκ hker W a ≫ W.hom = s.pt := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  refine (congrArg (· ≫ W.hom) (genL_eq t 𝔓 hκ hker W a P g a' h)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) ≫ ·)
    (MorphismProperty.Over.w g)).trans ?_
  refine Eq.trans ?_ hs.symm
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R P.Ring))
    (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom)).symm.trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun r => (gl t 𝔓 hκ hker P a').commutes r :
        (gl t 𝔓 hκ hker P a').toRingHom.comp (algebraMap R P.Ring) = algebraMap R s.Ω))

/-- (C2d-iv) The specialization map of fibre functors `(W, a) ↦ genL W a`. -/
def spNat (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω))) :
    (geomPtAt t).point.fiber ⟶ s.point.fiber where
  app W := TypeCat.ofHom fun a => (Over.homMk (genL t 𝔓 hκ hker W a) (genL_w t s 𝔓 hκ hker hs W a) :
    CategoryTheory.Over.mk s.pt ⟶ (Scheme.Etale.forget _).obj W)
  naturality W W' f := by
    ext a
    exact fiber_ext s (genL_map t 𝔓 hκ hker f a)

theorem spNat_left (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))
    (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    (s.liftOf ((spNat t s 𝔓 hκ hker hs).app W a)).left = genL t 𝔓 hκ hker W a :=
  rfl

/-- (C2d-iv) The specialization morphism of points `s ⟶ t̄`; its `sheafFiber` is the map of stalks `F_t̄ → F_s`. -/
def spHom (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω))) : s.point ⟶ (geomPtAt t).point :=
  ⟨spNat t s 𝔓 hκ hker hs⟩

end Sp

end RamanujanPetersson.EtCompact.GenPt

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

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- **The specialization morphism** `genS A ⟶ t̄` (stalk map `F_t̄ → F_{genS}`). -/
def spT : (genS A).point ⟶ (geomPtAt t).point :=
  haveI := isAlgClosed_Om k A t ht
  spHom t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A)

/-- **The specialization morphism** `η̄ ⟶ t̄`; its `sheafFiber` is the specialization map `F_t̄ → F_η̄`. -/
def spEta : (geomPtAt (GenBr.genPt A)).point ⟶ (geomPtAt t).point :=
  etaS A ≫ spT k A t ht

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtArith_B1_GalConj =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side

* `adAut t u ht : Aut_R(E) ≃* Aut_R(E)`, `g ↦ t g t⁻¹`, for a ring automorphism `t` of `E` that is semilinear over a
  ring automorphism `u` of `R` (`t ∘ algebraMap = algebraMap ∘ u`).
* For `s : K_U ≃+* K_U` semilinear over `τK : K ≃+* K` (e.g. `σ̃ = sigT φ`, which extends `Frob_K^m ⊗ id`):
  `adPi = adAut s τK` on `π₁(Spec A)`; **`sLift`**: an extension of `s` to `Ω = κ(η)^sep` along `genEmb`
  (`sLift_genEmb`), semilinear over `tauG = fracIso ∘ τK ∘ fracIso⁻¹` (`sLift_algebraMap`);
  `adGal = adAut sLift tauG` on `Gal(η)`, and **`genToPi1_adGal`**: `genToPi1 (adGal g) = adPi (genToPi1 g)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open EtSheaves EtSheaves.GenBr

noncomputable section

section AdAut

end AdAut

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))

/-- **`Ad(s̃)` on `Gal(η)`**. -/
abbrev adGal : Gal (genPt A) ≃* Gal (genPt A) :=
  adAut (sLift A K s τK hs) (tauG A K τK) (sLift_algebraMap A K s τK hs)

/-- **`genToPi1 (s̃ g s̃⁻¹) = s (genToPi1 g) s⁻¹`.** -/
theorem genToPi1_adGal (g : Gal (genPt A)) :
    genToPi1 A K (adGal A K s τK hs g) = adPi A K s τK hs (genToPi1 A K g) := by
  refine AlgEquiv.ext fun x => (genEmb A K).injective ?_
  rw [genEmb_genToPi1, adAut_apply, adAut_apply, sLift_symm_genEmb, ← genEmb_genToPi1, sLift_genEmb]

end Gen

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_FibSig =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`

`A` a domain with fraction field `K`, `τA : A ≃+* A`, `σ = specAut τA` on `Spec A`, `τK` the extension of `τA` to
`K` (`hτ`), `s : K_U ≃+* K_U` semilinear over `τK` (e.g. `σ̃ = sigT φ` of PI1-SIGMA (i)), `s̃ = sLift` its extension
to `Ω = κ(η)^sep`. Then `Spec s̃` is an isomorphism of geometric points `η̄ ≅ σ ∘ η̄` (`sigSp_comp`), and
* **`eG G : (σ^*G)_η̄ ≅ G_η̄`** (`pullStalkIso` then `stalkMor` along `Spec s̃⁻¹`), natural in `G` (`eG_natural`);
* **`galRep_eG`**: `eG (g · v) = (s̃⁻¹ g s̃) · eG v` for `g ∈ Gal(η)`;
* **`fibRep_eG`** (PI1-SIGMA (ii)): `eG (fibRep (σ^*G) h v) = fibRep G (s⁻¹ h s) (eG v)` for `h ∈ π₁(Spec A)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Pt

end Pt

section Fib

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
theorem adPi_symm_genToPi1 (g : Gal (genPt A)) :
    (adPi A K s τK hs).symm (genToPi1 A K g) = genToPi1 A K ((adGal A K s τK hs).symm g) := by
  rw [MulEquiv.symm_apply_eq, ← genToPi1_adGal, MulEquiv.apply_symm_apply]

end Fib

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_SpConj =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes

EtCompact's specialization morphism `spHom t s 𝔓 : s ⟶ t̄` depends on a prime `𝔓` of `integralClosure R Ω` over
the closed point `t`. For an `R`-automorphism `σ` of `Ω` carrying `𝔓` to `𝔓'` (`b ∈ 𝔓 ↔ galB σ b ∈ 𝔓'`):
* `genLift_conj`, `gl_conj`, `genL_conj`: `σ ∘ (generic lift at 𝔓) = (generic lift at 𝔓')`;
* **`autHom_spHom_conj`**: `autHom (Spec σ) ≫ spHom 𝔓 = spHom 𝔓'` (generalizes SpGerm's `autHom_spHom`);
* **`sheafFiber_spHom_conj`**: on stalks, `sp_𝔓' = σ · sp_𝔓` (`stalkAut` of `Spec σ` after `sp_𝔓`).
With GalTr's `exists_galB_conj`, any two specialization maps `F_t̄ → F_s` differ by a Galois element.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt

section GenLift

end GenLift

section Lift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))
  (𝔓' : Ideal (integralClosure R Ω)) [𝔓'.IsPrime]
  (hker' : RingHom.ker (chi t).hom = 𝔓'.comap (algebraMap R (integralClosure R Ω)))
  (σ : Ω ≃ₐ[R] Ω) (hσ : ∀ b, b ∈ 𝔓 ↔ galB σ b ∈ 𝔓')

include hσ in
theorem gl_conj (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    (σ : Ω →ₐ[R] Ω).comp (gl t 𝔓 hκ hker P a') = gl t 𝔓' hκ hker' P a' := by
  letI := (chi t).hom.toAlgebra
  exact genLift_conj 𝔓 P hκ hker 𝔓' hker' σ hσ (psiS t P a')

include hσ in
theorem genL_conj (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ genL t 𝔓 hκ hker W a = genL t 𝔓' hκ hker' W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  have h2 : CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom ≫ CommRingCat.ofHom (σ : Ω →+* Ω) =
      CommRingCat.ofHom (gl t 𝔓' hκ hker' P a').toRingHom := by
    ext x
    exact DFunLike.congr_fun (gl_conj t 𝔓 hκ hker 𝔓' hker' σ hσ P a') x
  have h3 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓' hκ hker' P a').toRingHom) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map h2)
  rw [genL_eq t 𝔓 hκ hker W a P g a' h, genL_eq t 𝔓' hκ hker' W a P g a' h]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) h3)

end Lift

section Sp

end Sp

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- **The lift of a specialized fibre point**: `Spec(sepE⁻¹) ≫ genL_t(W, a)`. -/
theorem spEta_left (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    [IsAlgClosed (Om t)] (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    ((geomPtAt (genPt A)).liftOf ((spEta k A t ht).hom.app W a)).left =
      Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
        SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
        genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W a := by
  rw [← eS_inv_left, ← spNat_left t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A) W a]
  rfl

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtSpecial_Sp =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves

`k` algebraically closed, `A` a finitely generated `k`-domain, `t` a closed point of `X = Spec A`, `η` its generic
point and `spEta k A t ht : η̄ ⟶ t̄` the specialization morphism of points (S4-EtCompact SpGerm).

* `spMap k A t ht F : F_t̄ ⟶ F_η̄` (the stalk map of `spEta`), `spMap_germ`, **`spMap_natural`** (natural in `F`).
* **`spMap_bijective`**: bijective once `F` is locally constant at `t` (`LisseAt`, e.g. `IsLisse.lisseAt`).
* **`spIso k A t ht F hF : F_t̄ ≃ₗ[Λ] F_η̄`** (named, `LinearEquiv.ofBijective` of `spMap`), `spIso_apply`,
  **`spIso_natural`**, `spIsoM` (the `ModuleCat` iso), `cospIso` (`F_t̄ ≃ F_t̄'` for two closed points).
* `galRep_II` (the decomposition group `II A t` acts trivially on `F_η̄`), **`fibRep_spIso`** / `fibRep_II`
  (`π₁`-equivariance: `fibRep (genToPi1 σ)` fixes `F_η̄` for `σ ∈ II A t`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- **The specialization map** `F_t̄ ⟶ F_η̄` at a closed point `t`: the stalk map of `spEta`. -/
def spMap (F : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ F t ⟶ stalk Λ F (GenBr.genPt A) :=
  (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F

theorem spMap_germ (F : EtSh Λ (Spec (CommRingCat.of A))) (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) (y : F.obj.obj (op W)) :
    (spMap k A t ht F).hom (((geomPtAt t).point.toPresheafFiber W a F.obj).hom y) =
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj).hom y :=
  sheafFiber_germ (spEta k A t ht) F W a y

/-- **The specialization map of a sheaf locally constant at `t` is bijective.** -/
theorem spMap_bijective {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : LisseAt Λ F t) :
    Function.Bijective (spMap k A t ht F).hom :=
  sheafFiber_bijective_of_lisseAt (spEta k A t ht) hF

/-- **The named specialization isomorphism** `F_t̄ ≃ₗ[Λ] F_η̄` of a sheaf locally constant at the closed point `t`
(for `IsLisse Λ F` use `hF.lisseAt t`). -/
def spIso (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) :
    stalk Λ F t ≃ₗ[Λ] stalk Λ F (GenBr.genPt A) :=
  LinearEquiv.ofBijective (spMap k A t ht F).hom (spMap_bijective k A t ht hF)

theorem spIso_apply (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) (x : stalk Λ F t) :
    spIso k A t ht F hF x = (spMap k A t ht F).hom x := rfl

section Pi1

end Pi1

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_B1_FrobW =====
section

/-!
# S4-EtArith-B1 (8) FrobW: `Frob_w ∈ Γ_geo · Φ_η^(deg w)`

For a Weil sheaf `(G, φ)` on `Spec A` (`σ = Spec τA`, Frobenius lift `s̃`) and a `k`-point `x` whose orbit points are
separable with closed centres, `spK x : G_{kPt x} → G_η̄` (`kPtStalkIso⁻¹` then the specialization map):
* `spK_stkT`: `spK (movePt x) ∘ stkT x = Φ_η ∘ g ∘ spK x` for some `g ∈ Gal(η)`;
* `spK_orbT`: `spK (x_i) ∘ orbT i x = h · Φ_η^i ∘ spK x` with `h ∈ Γ_geo`;
* **`spK_arithPt`**: at a point over `F_(q^r)` (`IsPtOver r x`), EtArith-P's arithmetic Frobenius `arithPt r x`
  is carried by `spK x` to `h · Φ_η^r`, `h ∈ Γ_geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

/-- **`sp_x : G_{kPt x} → G_η̄`**: `kPtStalkIso⁻¹`, then the specialization map at `ptCtr x`. -/
def spK (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x)
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) :
    ((EtArithA.kPt x).stalkF Λ).obj G ⟶ stalk Λ G (genPt A) :=
  (kPtStalkIso Λ x hx).inv.app G ≫ spMap k A (ptCtr x) hc G

/-- `spK` is insensitive to rewriting the point (`stkEq`). -/
theorem spK_stkEq {x x' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)} (h : x' = x) (hx : PtSep x)
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) (hx' : PtSep x')
    (hc' : IsClosed ({ptCtr x'} : Set (Spec (CommRingCat.of A))))
    (v : ((EtArithA.kPt x').stalkF Λ).obj G) :
    (spK k A Λ G x hx hc).hom ((stkEq (EtArithA.specAut τA) ⟨G, φG⟩ h).hom v) = (spK k A Λ G x' hx' hc').hom v := by
  subst h
  rfl

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_FrobCp =====
section

/-!
# S4-EtArith-B1 (8) FrobCp: the Frobenius element of a closed point in `Γ_G`, and its characteristic polynomial

For a lisse Weil sheaf `(G, φ)` on `Spec A` and a `k`-point `x` over `F_(q^r)` (orbit points separable with closed
centres), `spKL x : G_{kPt x} ≃ G_η̄` is the specialization isomorphism. Transporting EtArith-P's stalk Frobenius
along it gives the Frobenius element `Frob_x ∈ GL(G_η̄)`:
* `spKL_conj_arithPt`: `spKL.conj (arithPtL r x) = h · Φ_η^r` with `h ∈ Γ_geo` (so `Frob_x ∈ Φ_η^r Γ_geo`);
* `frobUnit_mem_GamG`: this element lies in `Γ_G`;
* `spKL_conj_frobPt`: the geometric Frobenius goes to `(h · Φ_η^r)⁻¹`;
* `charpoly_frobUnit`, `charpoly_frobUnit_inv`: the characteristic polynomials agree with those of EtArith-P's
  arithmetic / geometric stalk Frobenius (finite free stalks).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

/-- **The specialization isomorphism** `G_{kPt x} ≃ G_η̄` of a lisse sheaf. -/
def spKL (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x)
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) :
    ((EtArithA.kPt x).stalkF Λ).obj G ≃ₗ[Λ] stalk Λ G (genPt A) :=
  ((kPtStalkIso Λ x hx).app G).symm.toLinearEquiv.trans (spIso k A (ptCtr x) hc G (hG.lisseAt _))

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvC =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points

`B = integralClosure A Ω_genS`, `𝔓_t = PP A t` over a closed point `t` (`k` algebraically closed):
* `quot_surj`: `A → B/𝔓_t` is onto, so ring maps killing `𝔓_t` are fixed by their restriction to `A`
  (`ringHom_eq_of_PP`);
* `pre x : A →+* k` the ring map of a `k`-point, `ker_pre` (= `ker χ_{ptCtr x}`), `pre_movePt`
  (`pre (σx) ∘ τA = τk ∘ pre x`);
* **`redP x : B →+* k`**: kills `𝔓_{ptCtr x}` and restricts to `pre x` on `A` (`redP_PP`, `redP_alg`);
* **`redP_chain`**: for ring maps `γ_j` of `B` that are `τA`-semilinear on `A` and carry `𝔓_{x_j}` into
  `𝔓_{x_(j+1)}` along the orbit `x_j`, `redP x_n ∘ γ_(n-1) ∘ ⋯ ∘ γ_0 = τk^n ∘ redP x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtArithP

section Pt

end Pt

section Red

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem exists_redP (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) :
    ∃ red : integralClosure A (genS A).Ω →+* k, (∀ b ∈ PP A (ptCtr x), red b = 0) ∧
      ∀ a, red (algebraMap A _ a) = pre k A x a := by
  let q := Ideal.quotientMap (PP A (ptCtr x)) (algebraMap A (integralClosure A (genS A).Ω)) le_rfl
  have hq : Function.Bijective q := by
    refine ⟨Ideal.quotientMap_injective, fun y => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := quot_surj k A (ptCtr x) hc b
    exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact (Ideal.Quotient.eq.mpr ha).symm⟩
  let e := RingEquiv.ofBijective q hq
  have hker : ∀ a ∈ (PP A (ptCtr x)).comap (algebraMap A (integralClosure A (genS A).Ω)), pre k A x a = 0 :=
    fun a ha => by rw [← RingHom.mem_ker, ker_pre, PP_ker]; exact ha
  let xb := Ideal.Quotient.lift _ (pre k A x) hker
  refine ⟨xb.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _)), fun b hb => ?_, fun a => ?_⟩
  · show xb (e.symm (Ideal.Quotient.mk _ b)) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem (I := PP A (ptCtr x))).mpr hb, map_zero, map_zero]
  · have h1 : e.symm (Ideal.Quotient.mk _ (algebraMap A _ a)) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]
      show Ideal.Quotient.mk _ (algebraMap A _ a) = q (Ideal.Quotient.mk _ a)
      rw [Ideal.quotientMap_mk]
    show xb (e.symm (Ideal.Quotient.mk _ (algebraMap A _ a))) = _
    rw [h1]
    rfl

/-- **The residue map at a `k`-point**: `B → k`, killing `𝔓_{ptCtr x}`, `pre x` on `A`. -/
def redP (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) : integralClosure A (genS A).Ω →+* k :=
  (exists_redP k A x hc).choose

theorem redP_PP (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) (b : integralClosure A (genS A).Ω)
    (hb : b ∈ PP A (ptCtr x)) : redP k A x hc b = 0 :=
  (exists_redP k A x hc).choose_spec.1 b hb

theorem redP_alg (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) (a : A) :
    redP k A x hc (algebraMap A _ a) = pre k A x a :=
  (exists_redP k A x hc).choose_spec.2 a

theorem redP_congr {x x' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)} (h : x = x')
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A))))
    (hc' : IsClosed ({ptCtr x'} : Set (Spec (CommRingCat.of A)))) : redP k A x hc = redP k A x' hc' := by
  subst h
  rfl

end Red

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtF =====
section

/-!
# S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`

For `K` an `𝔽_q`-algebra and `φ ∈ π₁(A)` a Frobenius lift (`IsFrobLift A K q φ`, `q = #𝔽_q`):
* `SM M = {y ∈ K_U | y^(q^M) = y}` (`mem_SM`, finite: `finite_SM`); every `σ ∈ π₁` acts on it as a power of
  Frobenius (`exists_pow_on_SM`, from Mathlib's `bijective_frobeniusAlgHom_pow`);
* `frobLift_pow_apply`: `φ^j y = y^(q^j)` on constants;
* **`dense_geo_frob`**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` (infinite Galois correspondence);
* `OM M = Fix(K(SM M))`: open (`isOpen_OM`), contains `π₁^geo` (`geo_le_OM`), and **`deg_dvd`**:
  `φ^n ∈ OM M → M ∣ n` (a primitive `(q^M - 1)`-th root of unity in `K_U`, `Kummer.exists_zeta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtF

open RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

section Gen

end Gen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (Fq : Type) [Field Fq] [Fintype Fq]
  [Algebra Fq K]

/-- **Degree mod `M`**: `φ^n ∈ OM M → M ∣ n`. -/
theorem deg_dvd (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ} (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
    {φ : Pi1 A K} (hφ : IsFrobLift A K (Fintype.card Fq) φ) (M : ℕ) (n : ℤ) (hM : 0 < M)
    (h : φ ^ n ∈ OM A K Fq M) : (M : ℤ) ∣ n := by
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hpos : ∀ m, 0 < Fintype.card Fq ^ m := fun m => pow_pos (by omega) m
  have hN0 : 0 < Fintype.card Fq ^ M - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hM.ne' hq1)
  have : NeZero (Fintype.card Fq ^ M - 1) := ⟨hN0.ne'⟩
  have hNK : ((Fintype.card Fq ^ M - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (hpos M), Nat.cast_pow, hq, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow he.ne',
      zero_pow hM.ne', zero_sub, Nat.cast_one]
    exact neg_ne_zero.2 one_ne_zero
  obtain ⟨ζ, hζ, -⟩ := Kummer.exists_zeta A K p he (Fintype.card Fq ^ M - 1) hNK
  have hζM : ζ ^ Fintype.card Fq ^ M = ζ := by
    calc ζ ^ Fintype.card Fq ^ M = ζ ^ (Fintype.card Fq ^ M - 1) * ζ := by
          rw [← pow_succ, Nat.sub_add_cancel (hpos M)]
      _ = ζ := by rw [hζ.pow_eq_one, one_mul]
  have hζmem : ζ ∈ IntermediateField.adjoin K (SM A K Fq M : Set (maxUnram A K)) :=
    IntermediateField.subset_adjoin K _ ((mem_SM A K Fq M ζ).2 hζM)
  have key : ∀ m : ℕ, φ ^ m ∈ OM A K Fq M → M ∣ m := by
    intro m hm
    have h1 : (φ ^ m) ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hm ζ hζmem
    rw [frobLift_pow_apply hφ m ζ ⟨M, hM, hζM⟩] at h1
    have h2 : ζ ^ (Fintype.card Fq ^ m - 1) = 1 := by
      have h3 : ζ ^ (Fintype.card Fq ^ m - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel (hpos m), h1, one_mul]
      exact mul_right_cancel₀ (hζ.ne_zero hN0.ne') h3
    have hdvd := hζ.dvd_of_pow_eq_one _ h2
    have hg := Nat.pow_sub_one_gcd_pow_sub_one (Fintype.card Fq) M m
    rw [Nat.gcd_eq_left hdvd] at hg
    have h4 : Fintype.card Fq ^ M = Fintype.card Fq ^ (Nat.gcd M m) :=
      Nat.sub_one_cancel (hpos M) (hpos _) hg
    have h5 : M = Nat.gcd M m := Nat.pow_right_injective hq1 h4
    rw [h5]
    exact Nat.gcd_dvd_right M m
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact Int.natCast_dvd_natCast.2 (key m (by simpa using h))
  · rw [Int.dvd_neg]
    refine Int.natCast_dvd_natCast.2 (key m ?_)
    rw [zpow_neg, inv_mem_iff, zpow_natCast] at h
    exact h

end RamanujanPetersson.EtArithB1.ExtF

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtH =====
section

/-!
# S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)

For a lisse Weil sheaf `(G, φ_G)` on `A^1_k` (resp. `A^2_k`), `Λ` finite and a Frobenius lift
`φ ∈ π₁(A^1_{𝔽_q})` (resp. `A^2`), with the Weil structure taken along `σ̃ = sigTA1 φ` (resp. `sigTA2 φ`):
**`rhoArA1`** (resp. `rhoArA2`) `: π₁(A^1_{𝔽_q}) →* GL(G_η̄)` is the unique hom with open kernel with
`ρ ∘ cmp = ρ_geo` (`rhoArA1_cmp`) and `ρ(φ) = Φ_η` (`rhoArA1_phi`); `isOpen_ker_rhoArA1`,
`rhoArA1_unique`. Generic inputs: `isOpen_ker_rhoU`, `finite_units_stalk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo

section Gen

end Gen

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

include p hφ in
theorem degA1 (M : ℕ) (n : ℤ) (hM : 0 < M) (h : φ ^ n ∈ ExtF.OM Fq[X] (RatFunc Fq) Fq M) :
    (M : ℤ) ∣ n := by
  obtain ⟨e, -, he⟩ := FiniteField.card Fq p
  have : CharP (RatFunc Fq) p := charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  exact ExtF.deg_dvd Fq[X] (RatFunc Fq) Fq p e.pos he hφ M n hM h

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_Lefschetz_PtCov =====
section

/-!
# S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points

* `exists_unramSet_fix`: a finite unramified Galois level `L` containing a finite set of `K_U`, whose fixer in
  `π₁(U)` lies in a given open subgroup; `fix_of_resPt_eq_one`, `pi_eq_of_resPt_eq`, `piBar` (`π` through
  `Gal(L/K)`), `piBar_resPt`.
* `isConj_of_isFrobPt`: two Frobenius elements at the same point are conjugate modulo an open normal subgroup.
* `kStar hq n`: the constants `x ∈ K_U` with `x ^ (q ^ n) = x` (a finite field with an `Fq`-algebra structure),
  `incStar` into the pro-chart.
* `exists_normFrob`: at every point `u` (with `Fr ∘ u = u`, finite image) there are a point `w` of the pro-chart over
  `u` and a Frobenius element `F` (`w ∘ F = Fr ∘ w`) with `w = ιS` on `kStar` (normalization by `φ ^ j`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtCovLevel

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K}

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **Frobenius classes are well defined**: two Frobenius elements at the same point are conjugate modulo an open
subgroup `ker π`. -/
theorem isConj_of_isFrobPt {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hπ : IsOpen (π.ker : Set (Pi1 A K)))
    {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : A →+* Ω) (hfin : (Set.range u).Finite) {F F' : Pi1 A K}
    (hF : IsFrobPt A K Fr u F) (hF' : IsFrobPt A K Fr u F') : IsConj (π F) (π F') := by
  classical
  obtain ⟨L, hL, -, hfix⟩ := exists_unramSet_fix A K π.ker hπ ∅ (fun x hx => by simp at hx)
  have hLU : L ≤ maxUnram A K := le_maxUnram_of_mem hL
  haveI := hL.1
  haveI := hL.2.1
  haveI : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K L
  haveI : IsGaloisGroup (L ≃ₐ[K] L) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A (integralClosure A L) K L
  haveI : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
  have hker : ∀ σ : Pi1 A K, resPt A K hLU σ = 1 → π σ = 1 := fun σ hσ =>
    MonoidHom.mem_ker.1 (hfix σ (fix_of_resPt_eq_one hLU hσ))
  obtain ⟨w, hw, hwF⟩ := hF
  obtain ⟨w', hw', hwF'⟩ := hF'
  have hA : ∀ v : proChart A K A →+* Ω, v.comp (algebraMap A _) = u →
      (v.comp (jPt A K hLU)).comp (algebraMap A (integralClosure A L)) = u := fun v hv => RingHom.ext fun a => by
    show v (jPt A K hLU (algebraMap A _ a)) = u a
    rw [jPt_algebraMap]
    exact RingHom.congr_fun hv a
  haveI : Finite (integralClosure A L ⧸ RingHom.ker (w'.comp (jPt A K hLU))) :=
    finite_quot_ker _ (by rw [hA w' hw']; exact hfin)
  obtain ⟨g, hg⟩ := hom_smul_trans (A := A) (G := L ≃ₐ[K] L) (w.comp (jPt A K hLU)) (w'.comp (jPt A K hLU))
    ((hA w hw).trans (hA w' hw').symm)
  have hfr : ∀ (v : proChart A K A →+* Ω) (σ : Pi1 A K), (∀ b, v (σ • b) = Fr (v b)) →
      ∀ b, (v.comp (jPt A K hLU)) (resPt A K hLU σ • b) = Fr ((v.comp (jPt A K hLU)) b) := fun v σ hv b => by
    show v (jPt A K hLU (resPt A K hLU σ • b)) = Fr (v (jPt A K hLU b))
    rw [jPt_smul, hv]
  have heq : g * resPt A K hLU F' = resPt A K hLU F * g := by
    refine pt_smul_eq (G := L ≃ₐ[K] L) hL.2.2 (w.comp (jPt A K hLU)) fun b => ?_
    rw [mul_smul, mul_smul, ← hg, hfr w' F' hwF' b, hfr w F hwF, hg]
  obtain ⟨x, rfl⟩ := resPt_surjective A K hLU g
  have h2 : resPt A K hLU F' = resPt A K hLU (x⁻¹ * F * x) := by
    rw [map_mul, map_mul, map_inv, mul_assoc, ← heq, inv_mul_cancel_left]
  rw [isConj_iff]
  refine ⟨(π x)⁻¹, ?_⟩
  rw [inv_inv, pi_eq_of_resPt_eq hLU π hker h2, map_mul, map_mul, map_inv]

end PtCovLevel

section KStar

end KStar

end

end Lefschetz
end RamanujanPetersson


end


