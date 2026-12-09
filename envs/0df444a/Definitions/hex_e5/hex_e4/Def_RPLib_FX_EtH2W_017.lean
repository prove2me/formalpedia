-- Prove2me | Definitions.hex_e5.hex_e4.Def_RPLib_FX_EtH2W_017
-- name    : RPLib_FX_EtH2W_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:55:41.607522+00:00
-- url     : https://prove2.me/theorems/e5e4e833-91d2-5afd-a948-2cc65c84dbdf
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 017
-- statement:
--   File 017 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtCompact_BdLes`: S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_c3.hex_ed.Def_RPLib_FX_EtH2W_016

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 017

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtCompact_BdLes`: S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
-/

set_option autoImplicit false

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

/-- **A section with germ `m` at `b`**, for `m` fixed by the stabilizer of `b`. -/
theorem exists_sec_orb (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart x0 G)
    (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    ∃ y : G.obj.obj (op V), ((geomPtAt x0).point.toPresheafFiber V b G.obj).hom y = m := by
  obtain ⟨y, hy⟩ := exists_sec hgen hG hch (orbFun_equi hst)
  exact ⟨y, (hy b).trans (orbFun_self hst)⟩

end RamanujanPetersson.EtCompact.RelFull

end

end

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

/-- **The specialization morphism** `genS A ⟶ t̄` (stalk map `F_t̄ → F_{genS}`). -/
def spT : (genS A).point ⟶ (geomPtAt t).point :=
  haveI := isAlgClosed_Om k A t ht
  spHom t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A)

/-- **The specialization morphism** `η̄ ⟶ t̄`; its `sheafFiber` is the specialization map `F_t̄ → F_η̄`. -/
def spEta : (geomPtAt (GenBr.genPt A)).point ⟶ (geomPtAt t).point :=
  etaS A ≫ spT k A t ht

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

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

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

/-- A germ of `j_* G` at `t̄` whose specialization vanishes vanishes on a smaller neighbourhood. -/
theorem exists_restr_zero [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G)
    (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W)
    (y : ((push j Λ).obj G).obj.obj (op W))
    (h0 : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a)
      ((push j Λ).obj G).obj).hom y = 0) :
    ∃ (W' : (Spec (CommRingCat.of A)).Etale) (Fm : W' ⟶ W) (a' : (geomPtAt t).point.fiber.obj W'),
      (geomPtAt t).point.fiber.map Fm a' = a ∧ (((push j Λ).obj G).obj.map Fm.op).hom y = 0 := by
  obtain ⟨B, _, _, _, Fm, a', ha', huniq⟩ := exists_chart_lift A t W a
  refine ⟨LT.specEt A B, Fm, a', ha', ?_⟩
  refine restr_zero_of_uniq A j hG huniq ((spEta k A t ht).hom.app (LT.specEt A B) a') _ ?_
  refine germ_spEta_restr k A t ht ((push j Λ).obj G) Fm a' y ?_
  exact (congrArg (fun z => ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W z)
    ((push j Λ).obj G).obj).hom y) ha').trans h0

/-- **C3**: for `G` locally constant on `U`, the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective. -/
theorem spEta_injective [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app
      ((push j Λ).obj G)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨W, a, y, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective (A := ModuleCat.{0} Λ)
    (geomPtAt t).point (P := ((push j Λ).obj G).obj) ξ
  obtain ⟨W', Fm, a', ha', hy⟩ := exists_restr_zero k A t ht j hG W a y
    ((spEta_germ k A t ht ((push j Λ).obj G) W a y).symm.trans hξ)
  have hfin := Cech.germ_map ((push j Λ).obj G) Fm t a' y
  rw [hy, ha'] at hfin
  exact hfin.symm.trans (map_zero _)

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

theorem genL_sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd)).toRingHom) :=
  (genL_eq t 𝔓 hκ hker _ _ (sepPair x) (𝟙 _) _
    (Functor.map_id_apply _ _ _)).trans (Category.comp_id _)

/-- An automorphism fixing the generic lift of `sepPt` fixes `x`. -/
theorem fix_of_genL (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓)
    (σ : Ω ≃ₐ[R] Ω)
    (h : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
        genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd) =
      genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd)) :
    σ (x : Ω) = x := by
  rw [genL_sepPt] at h
  have h2 := Spec.map_injective ((Spec.map_comp _ _).trans h)
  have h3 : σ (gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X) =
      gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X :=
    congrArg (fun f => f.hom (sepPair x).X) h2
  rw [gl_sepPt_X] at h3
  exact h3

end Nbd

section Conj

end Conj

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **C4c**: for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
`(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point is fixed only by elements of the
stabilizer of `m`. -/
theorem exists_sepNbd [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (m : stalk Λ F (GenBr.genPt A)) (hm : ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m) :
    ∃ (x : integralClosure A (genS A).Ω) (hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t),
      ∀ σ : Gal (GenBr.genPt A),
        (galAct (GenBr.genPt A) σ).app (specE A (sepPair x).Ring)
            ((spEta k A t ht).hom.app (specE A (sepPair x).Ring) (sepPtA k A t ht x hd)) =
          (spEta k A t ht).hom.app (specE A (sepPair x).Ring) (sepPtA k A t ht x hd) →
        galRep Λ F (GenBr.genPt A) σ m = m := by
  have := isAlgClosed_Om k A t ht
  obtain ⟨x, hxP, hfix, hout⟩ := exists_sep_PP k A t ht F m hm
  have hsep : ∀ σ : Gal (GenBr.genPt A), conj A σ (x : (genS A).Ω) ≠ x → galB (conj A σ) x ∉ PP A t := by
    intro σ hσ
    by_cases hσm : galRep Λ F (GenBr.genPt A) σ m = m
    · exact absurd (congrArg Subtype.val (hfix σ hσm)) hσ
    · exact hout σ hσm
  have hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t := by
    let _ : Algebra (κ0 A) (genS A).Ω := (inferInstance : Algebra (κ0 A) (SeparableClosure (κ0 A)))
    have : IsScalarTower A (κ0 A) (genS A).Ω := GenFrac.towerΩ A
    have : Algebra.IsSeparable (κ0 A) (genS A).Ω :=
      (inferInstance : Algebra.IsSeparable (κ0 A) (SeparableClosure (κ0 A)))
    have : Normal (κ0 A) (genS A).Ω := (inferInstance : Normal (κ0 A) (SeparableClosure (κ0 A)))
    refine deriv_notMem (Ω := (genS A).Ω) (κ0 A) (PP A t) (PP_isPrime A t) x hxP fun y hyx hy => ?_
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := κ0 A) (genS A).Ω).1 hy
    obtain ⟨σ, hσ⟩ := conj_surj A τ
    have e : galB (conj A σ) x = y := Subtype.ext ((hσ (x : (genS A).Ω)).trans hτ)
    intro hyP
    refine hsep σ (fun h => hyx ?_) ?_
    · exact (congrArg Subtype.val e).symm.trans h
    · rw [e]
      exact hyP
  refine ⟨x, hd, fun σ hb => ?_⟩
  by_contra hσm
  let W := specE A (sepPair x).Ring
  let c := (spT k A t ht).hom.app W (sepPtA k A t ht x hd)
  let τS := (genS A).autHom (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
    (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) (conj A σ))
  have hcomm := congrArg (fun φ : (geomPtAt (GenBr.genPt A)).point ⟶ (genS A).point => φ.hom.app W c)
    (autHom_etaS A σ)
  have hb' : (etaS A).hom.app W (τS.hom.app W c) = (etaS A).hom.app W c := hcomm.symm.trans hb
  have hinj : ∀ z : (genS A).point.fiber.obj W, (ptIso (eS A)).hom.hom.app W ((etaS A).hom.app W z) = z :=
    fun z => congrArg (fun φ : (genS A).point ⟶ (genS A).point => φ.hom.app W z) (ptIso (eS A)).hom_inv_id
  have h4 : τS.hom.app W c = c :=
    (hinj _).symm.trans ((congrArg (fun z => (ptIso (eS A)).hom.hom.app W z) hb').trans (hinj c))
  have h5 : Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)) ≫
      genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W
        (sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd) =
      genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W
        (sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd) :=
    congrArg (fun z => ((genS A).liftOf z).left) h4
  have h6 := fix_of_genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd (conj A σ) h5
  have e7 : galB (conj A σ) x = x := Subtype.ext h6
  apply hout σ hσm
  rw [e7]
  exact hxP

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

variable {j u0 G}

/-- **Sections of `j_* G` with a prescribed generic germ** (abstract form). -/
theorem exists_push_sec (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart u0 G)
    (hone : ∀ (W : X.Etale) (d : (geomPtAt (j u0)).point.fiber.obj W), ∃ (W2 : X.Etale) (g : W2 ⟶ W)
      (d' : (geomPtAt (j u0)).point.fiber.obj W2), (geomPtAt (j u0)).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = j u0 → W2.hom w₂ = j u0 → w₁ = w₂)
    (W : X.Etale) (b : (geomPtAt (j u0)).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) (j u0))
    (hst : ∀ σ : Gal (j u0), (galAct (j u0) σ).app W b = b → galRep Λ ((push j Λ).obj G) (j u0) σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt (j u0)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  -- a representative `z2` of `m` at a lift `d'` above `b`, on a chart with one point over `j u0`
  obtain ⟨W0, c, z0, hz0⟩ :=
    (geomPtAt (j u0)).point.toPresheafFiber_jointly_surjective (P := ((push j Λ).obj G).obj) m
  let e1 : (geomPtAt (j u0)).point.fiber.Elements := ⟨W0, c⟩
  let e2 : (geomPtAt (j u0)).point.fiber.Elements := ⟨W, b⟩
  let h1 := IsCofiltered.minToLeft e1 e2
  let h2 := IsCofiltered.minToRight e1 e2
  let W1 : X.Etale := (IsCofiltered.min e1 e2).1
  let b1 : (geomPtAt (j u0)).point.fiber.obj W1 := (IsCofiltered.min e1 e2).2
  have hb1 : (geomPtAt (j u0)).point.fiber.map h1.1 b1 = c := h1.2
  have hb1' : (geomPtAt (j u0)).point.fiber.map h2.1 b1 = b := h2.2
  obtain ⟨W2, g2, d', hd', huniq⟩ := hone W1 b1
  let g : W2 ⟶ W := g2 ≫ h2.1
  have hg : (geomPtAt (j u0)).point.fiber.map g d' = b := by
    rw [Functor.map_comp_apply, hd', hb1']
  let z2 : ((push j Λ).obj G).obj.obj (op W2) := (((push j Λ).obj G).obj.map (g2 ≫ h1.1).op).hom z0
  have hz2 : ((geomPtAt (j u0)).point.toPresheafFiber W2 d' ((push j Λ).obj G).obj).hom z2 = m := by
    rw [Cech.germ_map, Functor.map_comp_apply, hd', hb1]
    exact hz0
  -- the transported data on `U`
  let bU : (geomPtAt u0).point.fiber.obj ((etPull j).obj W) := (openPtIso j u0).inv.hom.app W b
  let dU : (geomPtAt u0).point.fiber.obj ((etPull j).obj W2) := (openPtIso j u0).inv.hom.app W2 d'
  have hdU : (geomPtAt u0).point.fiber.map ((etPull j).map g) dU = bU :=
    (eInv_nat j u0 g d').trans (congrArg ((openPtIso j u0).inv.hom.app W) hg)
  have hz2U : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2) dU G.obj).hom z2 = pushTr j u0 G m := by
    rw [← hz2, ← pushTr_germ j u0 G W2 dU z2, eHom_inv j u0 W2 d']
  -- `pushTr m` is fixed by the stabilizer of `bU`
  have hstU : ∀ τ : Gal u0, (galAct u0 τ).app ((etPull j).obj W) bU = bU →
      galRep Λ G u0 τ (pushTr j u0 G m) = pushTr j u0 G m := by
    intro τ hτ
    let d'' : (geomPtAt (j u0)).point.fiber.obj W2 :=
      (openPtIso j u0).hom.hom.app W2 ((galAct u0 τ).app ((etPull j).obj W2) dU)
    have hpt : Cech.fpt (j u0) d' = Cech.fpt (j u0) d'' :=
      huniq _ _ (Cech.fib_over (j u0) d') (Cech.fib_over (j u0) d'')
    obtain ⟨σ, hσ⟩ := Cech.exists_galAct_eq_of_pt (j u0) d' d'' hpt
    have n1 := ConcreteCategory.congr_hom ((galAct (j u0) σ).naturality g) d'
    simp only [CategoryTheory.comp_apply] at n1
    have n2 := ConcreteCategory.congr_hom ((galAct u0 τ).naturality ((etPull j).map g)) dU
    simp only [CategoryTheory.comp_apply] at n2
    have hσb : (galAct (j u0) σ).app W b = b := by
      calc (galAct (j u0) σ).app W b
          = (galAct (j u0) σ).app W ((geomPtAt (j u0)).point.fiber.map g d') := by rw [hg]
        _ = (geomPtAt (j u0)).point.fiber.map g ((galAct (j u0) σ).app W2 d') := n1
        _ = (geomPtAt (j u0)).point.fiber.map g d'' := by rw [hσ]
        _ = (openPtIso j u0).hom.hom.app W ((comapPt j (geomPtAt u0)).fiber.map g
              ((galAct u0 τ).app ((etPull j).obj W2) dU)) := eHom_nat j u0 g _
        _ = (openPtIso j u0).hom.hom.app W ((galAct u0 τ).app ((etPull j).obj W) bU) := by
              rw [← hdU]
              exact congrArg ((openPtIso j u0).hom.hom.app W) n2.symm
        _ = (openPtIso j u0).hom.hom.app W bU := by rw [hτ]
        _ = b := eHom_inv j u0 W b
    have s1 : galRep Λ G u0 τ (pushTr j u0 G m) = ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2)
        ((galAct u0 τ).app ((etPull j).obj W2) dU) G.obj).hom z2 := by
      rw [← hz2U]
      exact Trans.galRep_germ u0 Λ G τ _ dU z2
    have s2 : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2)
        ((galAct u0 τ).app ((etPull j).obj W2) dU) G.obj).hom z2 =
        pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W2 d'' ((push j Λ).obj G).obj).hom z2) :=
      (pushTr_germ j u0 G W2 _ z2).symm
    have s3 : pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W2 d'' ((push j Λ).obj G).obj).hom z2) =
        pushTr j u0 G m := by
      rw [← hσ]
      exact congrArg (pushTr j u0 G) ((Trans.galRep_germ (j u0) Λ ((push j Λ).obj G) σ W2 d' z2).symm.trans
        ((congrArg (galRep Λ ((push j Λ).obj G) (j u0) σ) hz2).trans (hst σ hσb)))
    exact s1.trans (s2.trans s3)
  -- a section on `U` with germ `pushTr m` at `bU`
  obtain ⟨y, hy⟩ := exists_sec_orb hgen hG hch hstU
  refine ⟨y, ?_⟩
  -- its restriction to `W2` is `z2`: compare on `U`
  have e3 : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2) dU G.obj).hom
      ((G.obj.map ((etPull j).map g).op).hom y) = pushTr j u0 G m := by
    rw [Cech.germ_map, hdU]
    exact hy
  have hs' : (((push j Λ).obj G).obj.map g.op).hom y = z2 := by
    refine GenUniq.eq_of_germ u0 hgen hG ((etPull j).obj W2) _ _ fun a => ?_
    have hpt : Cech.fpt u0 dU = Cech.fpt u0 a :=
      uniq_pull j u0 W2 huniq _ _ (Cech.fib_over u0 dU) (Cech.fib_over u0 a)
    obtain ⟨τ, rfl⟩ := Cech.exists_galAct_eq_of_pt u0 dU a hpt
    exact (Trans.galRep_germ u0 Λ G τ _ dU ((G.obj.map ((etPull j).map g).op).hom y)).symm.trans
      ((congrArg (galRep Λ G u0 τ) (e3.trans hz2U.symm)).trans (Trans.galRep_germ u0 Λ G τ _ dU z2))
  have hfin : ((geomPtAt (j u0)).point.toPresheafFiber W ((geomPtAt (j u0)).point.fiber.map g d')
      ((push j Λ).obj G).obj).hom y = m :=
    (Cech.germ_map ((push j Λ).obj G) g (j u0) d' y).symm.trans
      ((congrArg ((geomPtAt (j u0)).point.toPresheafFiber W2 d' ((push j Λ).obj G).obj).hom hs').trans hz2)
  exact (congrArg (fun b' => ((geomPtAt (j u0)).point.toPresheafFiber W b' ((push j Λ).obj G).obj).hom y)
    hg).symm.trans hfin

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

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **C4d**: sections of `j_* G` over `W` with a prescribed generic germ at `b`, `G` lisse on `U ⊆ Spec A`. -/
theorem exists_push_sec_spec {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U]
    (G : EtSh Λ U) (hG : IsLisse Λ G) (W : (Spec (CommRingCat.of A)).Etale)
    (b : (geomPtAt (GenBr.genPt A)).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) (GenBr.genPt A))
    (hst : ∀ σ : Gal (GenBr.genPt A), (galAct (GenBr.genPt A) σ).app W b = b →
      galRep Λ ((push j Λ).obj G) (GenBr.genPt A) σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  obtain ⟨u0, hu0, hgen⟩ := GenPt.exists_gen_open A j
  exact exists_push_sec' hgen hG.isLocConst (hChart_open A j u0 hu0 G hG) (GenBr.genPt A) hu0 (hone_spec A)
    W b m hst

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A))
  (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- **C4**: for `G` lisse on a nonempty open `U ⊆ Spec A`, every element of `(j_* G)_η̄` fixed by the inertia
group `II A t` is the specialization of a germ at `t̄`. -/
theorem fixed_mem_range {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U]
    (G : EtSh Λ U) (hG : IsLisse Λ G) (m : stalk Λ ((push j Λ).obj G) (GenBr.genPt A))
    (hm : ∀ σ ∈ II A t, galRep Λ ((push j Λ).obj G) (GenBr.genPt A) σ m = m) :
    ∃ v : stalk Λ ((push j Λ).obj G) t,
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app
        ((push j Λ).obj G)).hom v = m := by
  obtain ⟨x, hd, hfix⟩ := exists_sepNbd k A t ht ((push j Λ).obj G) m hm
  obtain ⟨y, hy⟩ := exists_push_sec_spec A j G hG _ _ m hfix
  exact ⟨_, (spEta_germ k A t ht _ _ _ y).trans hy⟩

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

/-- The specialization map `F_t̄ → F_η̄^{II}`. -/
def spInv (F : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ F t →ₗ[Λ] invII A t F :=
  LinearMap.codRestrict (invII A t F)
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom
    (fun x => (mem_invII A t F _).2 fun σ hσ => galRep_spEta k A t ht Λ F σ hσ x)

theorem spInv_apply (F : EtSh Λ (Spec (CommRingCat.of A))) (x : stalk Λ F t) :
    (spInv k A t ht F x : stalk Λ F (GenBr.genPt A)) =
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F).hom x :=
  rfl

variable [IsIntegrallyClosed A] [IsNoetherianRing A] {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A))
  [IsOpenImmersion j] [Nonempty U]

theorem spInv_bijective (G : EtSh Λ U) (hG : IsLisse Λ G) :
    Function.Bijective (spInv k A t ht ((push j Λ).obj G)) := by
  refine ⟨fun x y hxy => spEta_injective k A t ht j hG.isLocConst (congrArg Subtype.val hxy), fun m => ?_⟩
  obtain ⟨v, hv⟩ := fixed_mem_range A k t ht j G hG m.1 ((mem_invII A t _ m.1).1 m.2)
  exact ⟨v, Subtype.ext hv⟩

/-- **(b2)**: `(j_* G)_t̄ ≃ M^{II}` for `G` lisse on a nonempty open `U ⊆ Spec A`. -/
def stalkEquiv (G : EtSh Λ U) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) t ≃ₗ[Λ] invII A t ((push j Λ).obj G) :=
  LinearEquiv.ofBijective (spInv k A t ht ((push j Λ).obj G)) (spInv_bijective k A t ht j G hG)

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The comparison `H^n(X, j_! G) → H^n(X, j_* G)`. -/
def cmp (G : EtSh Λ U) (n : ℕ) : H Λ ((lsh j Λ).obj G) n →+ H Λ ((push j Λ).obj G) n :=
  (Hmap Λ (bdSC j G).f n).comp (Hiso Λ (lshIso j G) n).toAddMonoidHom

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtH2W_ChLift =====
section

/-!
# S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
* `pb_shortExact`: pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact;
* `spInv_natural`, `spInv_oneStalk`: the specialisation `F_t̄ → F_η̄` is natural and keeps `1`;
* `FixLift`: `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`;
* `exists_lift_of_inv`: `(j_* g)_t̄` hits `x` once an `II`-fixed generic vector maps to `sp x` (`RelFull.stalkEquiv`);
* **`exists_lift_of_fix`** (LOC-CRIT): for `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`, if every
  lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`;
  `exists_lift_of_fix'`: the same for any `c : Λ_{Spec A} ⟶ j_* Q`; `gg_eq_ofSec`: global germs are images of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull

section PB

end PB

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- The specialisation map is natural. -/
theorem spInv_natural {F F' : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ F') (x : stalk Λ F t) :
    (spInv k A t ht F' ((((geomPtAt t).stalkF Λ).map φ).hom x) : stalk Λ F' (GenBr.genPt A)) =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ).hom (spInv k A t ht F x) := by
  rw [spInv_apply, spInv_apply]
  exact congrArg (fun ψ => ModuleCat.Hom.hom ψ x)
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).naturality φ)

/-- The specialisation map keeps `1`. -/
theorem spInv_oneStalk :
    (spInv k A t ht (unitSh Λ (Spec (CommRingCat.of A))) (oneStalk Λ t) :
      stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (GenBr.genPt A)) = oneStalk Λ (GenBr.genPt A) := by
  rw [spInv_apply, SpOne.oneStalk_gg, SpOne.oneStalk_gg]
  exact GGerm.sheafFiber_gg _ _ _

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

variable [IsIntegrallyClosed A] [IsNoetherianRing A] [Nonempty U]

/-- `(j_* g)_t̄` hits `x` once an `II A t`-fixed generic vector maps to `sp x`. -/
theorem exists_lift_of_inv {E L : EtSh Λ U} (hE : IsLisse Λ E) (hL : IsLisse Λ L) (g : E ⟶ L)
    (x : stalk Λ ((push j Λ).obj L) t) (w' : stalk Λ ((push j Λ).obj E) (GenBr.genPt A))
    (hw' : w' ∈ invII A t ((push j Λ).obj E))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map g)).hom w' =
      (spInv k A t ht _ x : stalk Λ ((push j Λ).obj L) (GenBr.genPt A))) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map g)).hom y = x := by
  refine ⟨(stalkEquiv k A t ht j E hE).symm ⟨w', hw'⟩, (spInv_bijective k A t ht j L hL).1 (Subtype.ext ?_)⟩
  rw [spInv_natural, ← h1]
  congr 1
  exact congrArg Subtype.val ((stalkEquiv k A t ht j E hE).apply_symm_apply ⟨w', hw'⟩)

include k ht in
/-- **LOC-CRIT on a chart.** If every lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ at `t̄` of
`s : Λ_U ⟶ Q` lifts through `(j_* I)_t̄ → (j_* Q)_t̄`. -/
theorem exists_lift_of_fix (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (s : unitSh Λ U ⟶ S.X₃)
    (hfix : ∀ (P : EtSh Λ U) (f : S.X₁ ⟶ P) (g : P ⟶ unitSh Λ U) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsLisse Λ P → FixLift A t j g) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt t).stalkF Λ).map (ParExt.unitPush j ≫ (push j Λ).map s)).hom (oneStalk Λ t) := by
  have hpb := pb_shortExact hS s
  have hP : IsLisse Λ (pullback S.g s) := isLisse_of_ext hG hpb
  obtain ⟨w', hw', h1⟩ := hfix _ _ _ _ hpb hP
  obtain ⟨y, hy⟩ := exists_lift_of_inv k A t ht j hP (isLisse_unitSh (Λ := Λ) (X := U)) (pullback.snd S.g s)
    ((((geomPtAt t).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ t)) w' hw' (h1.trans (by
      rw [spInv_natural, spInv_oneStalk]))
  refine ⟨(((geomPtAt t).stalkF Λ).map ((push j Λ).map (pullback.fst S.g s))).hom y, ?_⟩
  have e : (push j Λ).map (pullback.fst S.g s) ≫ (push j Λ).map S.g =
      (push j Λ).map (pullback.snd S.g s) ≫ (push j Λ).map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  have e2 := congrArg (fun φ => (((geomPtAt t).stalkF Λ).map φ).hom y) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e2 ⊢
  rw [e2, hy]

include k ht in
/-- **LOC-CRIT on a chart**, for any `c : Λ_{Spec A} ⟶ j_* Q` (adjunction `res j ⊣ push j`). -/
theorem exists_lift_of_fix' (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (c : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃)
    (hfix : ∀ (P : EtSh Λ U) (f : S.X₁ ⟶ P) (g : P ⟶ unitSh Λ U) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsLisse Λ P → FixLift A t j g) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt t).stalkF Λ).map c).hom (oneStalk Λ t) := by
  have hc : ParExt.unitPush j ≫ (push j Λ).map ((resUnitIsoOf (Λ := Λ) j).inv ≫
      ((resAdj j Λ).homEquiv _ _).symm c) = c := by
    rw [ParExt.unitPush, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc,
      ← (resAdj j Λ).homEquiv_unit, Equiv.apply_symm_apply]
  rw [← hc]
  exact exists_lift_of_fix k A t ht j S hS hG _ hfix

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtCompact_BdLes =====
section

/-!
# S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`

`bdδ j G n : H^n(X, Q) → H^(n+1)(X, j_! j^* j_* G)` and elementwise exactness **`bd_exact₃`** (at `H^n(X, Q)`) and
**`bd_exact₁`** (at `H^(n+1)(X, j_! j^* j_* G)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The boundary map `H^n(X, Q) → H^(n+1)(X, j_! j^* j_* G)`. -/
def bdδ (G : EtSh Λ U) (n : ℕ) : H Λ (bdQ j G) n →+ H Λ (bdSC j G).X₁ (n + 1) :=
  (bd_shortExact j G).extClass.postcomp _ rfl

/-- **Exactness at `H^(n+1)(X, j_! j^* j_* G)`** (elementwise): `f x = 0 → x ∈ range bdδ`. -/
theorem bd_exact₁ (G : EtSh Λ U) (n : ℕ) (x : H Λ (bdSC j G).X₁ (n + 1))
    (hx : Hmap Λ (bdSC j G).f (n + 1) x = 0) : ∃ z : H Λ (bdQ j G) n, bdδ j G n z = x :=
  Abelian.Ext.covariant_sequence_exact₁ _ (bd_shortExact j G) x hx rfl

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- On one etale chart over `t`, global germs of `jI_* Q` lift through `jI_* I`. -/
theorem exists_gg_lift (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂)
    (v : Spec (CommRingCat.of B)) (ht : IsClosed ({chMap k B v} : Set (A1 k)))
    {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] [Nonempty U]
    (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (hfix : FixAt k (chMap k B v) jI S.X₁)
    (z0 : ((res (chMap k B) Λ).obj ((push jI Λ).obj S.X₃)).obj.obj (op (etId _))) :
    ∃ y, (((geomPtAt v).stalkF Λ).map ((res (chMap k B) Λ).map ((push jI Λ).map S.g))).hom y =
      GGerm.gg (geomPtAt v) _ z0 := by
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨v⟩
  have : IsDedekindDomain B := isDedekindDomain_of_uniq k B huniq
  let _ : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have hv : IsClosed ({v} : Set (Spec (CommRingCat.of B))) := Cech.isClosed_pt (T := LT.specEt k[X] B) v ht
  have : Nonempty (pullback (chMap k B) jI : Scheme.{0}) := by
    obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
      (chMap k B).isOpenMap.isOpen_range jI.isOpenEmbedding.isOpen_range ⟨_, v, rfl⟩
      (Set.range_nonempty _)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
    exact ⟨z⟩
  obtain ⟨y, hy⟩ := exists_lift_of_fix' k B v hv (pullback.fst (chMap k B) jI)
    (S.map (res (pullback.snd (chMap k B) jI) Λ)) (hS.map_of_exact _) (PushBC.isLisse_res _ hG)
    (PtSec.ofSec ((((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃).hom.app
      (op (etId _))).hom z0)) (hfix B v rfl)
  refine exists_pre_of_natIso _ (PushBC.pushResBC (chMap k B) jI Λ) S.g
    (GGerm.gg (geomPtAt v) _ z0) ⟨y, hy.trans ?_⟩
  rw [GGerm.map_gg, gg_eq_ofSec]
  rfl

/-- **The local condition at a closed point** of `A¹` from fixed lifts on etale charts. -/
theorem epi_stalk_of_fixAt (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] [Nonempty U] (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (hfix : FixAt k t jI S.X₁) :
    Epi (((geomPtAt t).stalkF Λ).map ((push jI Λ).map S.g)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨W, a, z, rfl⟩ : ∃ (W : (A1 k).Etale) (a : (geomPtAt t).point.fiber.obj W)
      (z : ((push jI Λ).obj S.X₃).obj.obj (op W)),
      ((geomPtAt t).point.toPresheafFiber W a ((push jI Λ).obj S.X₃).obj).hom z = x := by
    obtain ⟨W, a, z, hz⟩ := (geomPtAt t).point.toPresheafFiber_jointly_surjective x
    exact ⟨W, a, z, hz⟩
  obtain ⟨B, _, _, _, Fm, a', rfl, huniq⟩ := GenPt.exists_chart_lift (A := k[X]) (t := t) W a
  have hw := congrArg (fun f => ModuleCat.Hom.hom f z)
    ((geomPtAt t).point.toPresheafFiber_w Fm a' ((push jI Λ).obj S.X₃).obj)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
  rw [← hw]
  obtain ⟨v, hv, hva⟩ : ∃ v : Spec (CommRingCat.of B), chMap k B v = t ∧ Cech.fpt t a' = v :=
    ⟨_, Cech.fib_over t a', rfl⟩
  subst hv
  have : Etale (LT.specEt k[X] B).hom := (LT.specEt k[X] B).prop
  have : Subsingleton (Gal ((LT.specEt k[X] B).hom v)) := CurveHn.gal_closed k k[X] (chMap k B v) ht
  exact germ_mem_range ((push jI Λ).map S.g) (LT.specEt k[X] B) v a' hva _
    (exists_gg_lift k B huniq v ht jI S hS hG hfix _)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Thm =====
section

/-!
# S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts

`k` algebraically closed, `t` a point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `WildAt k t jI G'`: on every etale chart `(Spec B, v)` over `t` (`B` a domain) there is a pro-(unit in `Λ`) subgroup
  `Pw ≤ Gal(η̄_B)`, normalised by the inertia `II B v`, with no nonzero `Pw`-fixed vector in the generic stalk of
  `G'` pulled back to `Spec B ×_{A¹} U` and pushed to `Spec B` (absolute wild inertia, chart form);
* `fixAt_of_wildAt`: `WildAt → FixAt` (`exists_fixed_push` at the generic point of the chart);
* **`hc2_eq_zero_of_wildAt`** (H2W, chart form): `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with `WildAt` at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- `exists_fixed_push` at a named point `x = j u0`. -/
theorem exists_fixed_push' {Y X : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y) (x : X) (hx : j u0 = x)
    {G P : EtSh Λ Y} {f : G ⟶ P} {g : P ⟶ unitSh Λ Y} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hP : IsLisse Λ P)
    (I Pw : Subgroup (Gal x)) (hPn : ∀ σ ∈ I, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) (hPu : ProUnit Λ Pw)
    (hM : ∀ m : stalk Λ ((push j Λ).obj G) x, (∀ π ∈ Pw, galRep Λ ((push j Λ).obj G) x π m = m) → m = 0) :
    ∃ w' : stalk Λ ((push j Λ).obj P) x, (∀ σ ∈ I, galRep Λ ((push j Λ).obj P) x σ w' = w') ∧
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map g)).hom w' =
        (((geomPtAt x).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ x) := by
  subst hx
  exact exists_fixed_push j u0 hS hP I Pw hPn hPu hM

omit [IsAlgClosed k] in
/-- **`WildAt → FixAt`.** -/
theorem fixAt_of_wildAt (t : A1 k) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] [Nonempty U]
    (G' : EtSh Λ U) (hW : WildAt k t jI G') : FixAt k t jI G' := by
  intro B _ _ _ _ v hv P f g w hS hP
  obtain ⟨Pw, hPn, hPu, hM⟩ := hW B v hv
  have := nonempty_pb_chMap k B v jI
  obtain ⟨u0, hu0⟩ : GenBr.genPt B ∈ Set.range (pullback.fst (chMap k B) jI) :=
    GenTr.genPt_mem B _ (pullback.fst (chMap k B) jI).isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  obtain ⟨w', hfix, heq⟩ := exists_fixed_push' (pullback.fst (chMap k B) jI) u0 _ hu0 hS hP
    (GenPt.II B v) Pw hPn hPu hM
  exact ⟨w', hfix, heq⟩

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IThm =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart

`WildBase t jI G'`: for every prime `Q` of `integralClosure A Ω_A` over `t` there is a subgroup `Pw` of
`Gal(genPt A)` inside the stabilizer of `Q`, normalised by that stabilizer, with `ProUnit Λ Pw`, and with no
nonzero `Pw`-fixed vector in the generic stalk of `(push jI) G'`. This is the absolute wild inertia at `t`
(the stabilizer of `Q` is the inertia group at `t`, the residue field being algebraically closed).

* `chart_wild`: on an étale chart `(B, v)` over `t` with trivial residue extension, `Pw.comap phi` works:
  normalised by `II B v` (`IStab.phi_mem_stab`), pro-unit (`IPro.proUnit_comap_phi`, as `Pw ⊆ range phi` by
  `IStab.exists_phi_of_stab`), no fixed vectors (`IStk.exists_stalkTr`).
* **`wildAt_of_wildBase`** (`A = k[X]`, `t` closed), and **`hc2_eq_zero_of_wildBase`**: H2W under `WildBase`
  at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtH2W.IPl

section Base

end Base

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- HEADLINE: absolute wild inertia at a closed point `t` of `A¹` gives `WildAt` (every étale chart over `t`). -/
theorem wildAt_of_wildBase (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] (G' : EtSh Λ U) (hW : WildBase t jI G') : WildAt k t jI G' := by
  intro B _ _ _ _ v hv
  have hAB := algebraMap_injective k B
  let _ : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have hvc : IsClosed ({v} : Set (Spec (CommRingCat.of B))) :=
    Cech.isClosed_pt (T := LT.specEt k[X] B) v (by
      rw [show (LT.specEt k[X] B).hom v = t from hv]
      exact ht)
  have hmax : v.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).mp hvc
  have hresB : ∀ c : B, ∃ a : k[X], c - algebraMap k[X] B a ∈ v.asIdeal := by
    intro c
    letI := Ideal.Quotient.field v.asIdeal
    have : Module.Finite k (B ⧸ v.asIdeal) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ v.asIdeal)
    obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ v.asIdeal)).2
      (Ideal.Quotient.mk v.asIdeal c)
    refine ⟨algebraMap k k[X] c0, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← IsScalarTower.algebraMap_apply k k[X] B,
      Ideal.Quotient.mk_algebraMap, hc0, sub_self]
  have : Etale (gM k[X] B) := etale_chMap k B
  have hW' : WildBase (gM k[X] B v) jI G' := by
    rw [show gM k[X] B v = t from hv]
    exact hW
  exact chart_wild k[X] B hAB v jI G' (fun b => GenPt.PP_res k B v hvc b) hresB hW'

end RamanujanPetersson.EtH2W

end

end


