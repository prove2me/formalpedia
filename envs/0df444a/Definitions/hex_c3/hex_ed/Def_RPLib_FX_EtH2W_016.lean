-- Prove2me | Definitions.hex_c3.hex_ed.Def_RPLib_FX_EtH2W_016
-- name    : RPLib_FX_EtH2W_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:28:39.25229+00:00
-- url     : https://prove2.me/theorems/c3edba07-a67a-5ed5-8082-027eff63d718
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 016
-- statement:
--   File 016 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_EtH2W_Red`: S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart
--   * `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
--   * `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_b5.hex_af.Def_RPLib_FX_EtH2W_013

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 016

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_EtH2W_Red`: S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart
* `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
* `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Gm =====
section

/-!
# S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)

* `LX k = k[X]_X`: a domain, a principal ideal ring; `Algebra (LX k) k(X)` with `IsScalarTower` and
  `IsFractionRing`; **`LX.unit_eq`**: every unit of `k[X]_X` is `c X^m` in `k(X)`.
* `chartGm k : Spec k[X]_X ⟶ P^1_k` (open immersion), **`P1.opensRange_chartGm`**: its range is the overlap
  `range chartA1 ⊓ range chartA1'`.
* **`P1.h2EquivGm`**: `H^2(P^1, Λ) ≃ H^1(G_m, Λ)` when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section LX

end LX

section Chart

variable (k : Type u) [Field k]

instance isOpenImmersion_chartGm : IsOpenImmersion (chartGm k) := by
  unfold chartGm
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap k[X] (LX k)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of k[X]) X
  infer_instance

end Chart

end RamanujanPetersson.EtCompact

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

/-- **Relative fullness**: an equivariant germ function on the lifts to `V` is the germ function of a section. -/
theorem exists_sec (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart x0 G) {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} (hμ : Equi x0 G μ) :
    ∃ y : G.obj.obj (op V), ∀ a, ((geomPtAt x0).point.toPresheafFiber V a G.obj).hom y = μ a := by
  let R : Sieve V :=
    { arrows := fun _ g => ∃ y, Good x0 G μ g y
      downward_closed := fun {W W'} {g} (hg : ∃ y, Good x0 G μ g y) k => by
        obtain ⟨y, hy⟩ := hg
        exact ⟨_, good_map g k hy⟩ }
  have hR : R ∈ X.smallEtaleTopology V := by
    refine (mem_smallEtale_iff V R).2 fun u => ?_
    obtain ⟨T, h, _, g, w, hw, ⟨M, ⟨e⟩⟩, huniq⟩ := hch V u
    exact ⟨_, g, w, exists_good_chart hμ h M e huniq g, hw⟩
  obtain ⟨s, hs, -⟩ := existsUnique_glueS G R hR (fun _ _ hg => Classical.choose hg) (by
    intro V₁ V₂ W g₁ g₂ h₁ h₂ k₁ k₂ hk
    refine GenUniq.eq_of_germ x0 hgen hG W _ _ fun a => ?_
    refine ((FullAbs.germ_map x0 G k₁ a _).trans (Classical.choose_spec h₁ _)).trans
      (Eq.trans ?_ ((FullAbs.germ_map x0 G k₂ a _).trans (Classical.choose_spec h₂ _)).symm)
    exact congrArg μ ((Functor.map_comp_apply (geomPtAt x0).point.fiber k₁ g₁ a).symm.trans
      ((congrArg (fun m => (geomPtAt x0).point.fiber.map m a) hk).trans
        (Functor.map_comp_apply (geomPtAt x0).point.fiber k₂ g₂ a))))
  refine ⟨s, fun a => ?_⟩
  obtain ⟨W, g, hg, b, rfl⟩ := (geomPtAt x0).point.jointly_surjective R hR a
  exact (FullAbs.germ_map x0 G g b s).symm.trans
    ((congrArg ((geomPtAt x0).point.toPresheafFiber W b G.obj).hom (hs g hg)).trans
      (Classical.choose_spec hg b))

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

end Lift

section Sp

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

/-- An automorphism preserving `𝔓` fixes the generic lift of a standard chart. -/
theorem gl_fixed (σ : Ω ≃ₐ[R] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (P : StandardEtalePair R)
    (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have h := genLift_fixed 𝔓 P hκ hker (psiS t P a') σ hσ
  have h2 : CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom ≫ CommRingCat.ofHom (σ : Ω →+* Ω) =
      CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom := by
    ext x
    exact DFunLike.congr_fun h x
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map h2)

end Fix

section SpFix

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

end Inst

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

omit [IsSepClosed Ω] in
theorem psiS_sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓)
    (c : (sepPair x).Ring) : psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd) c = sepWa t 𝔓 hκ hker x hd c := by
  have h : psi t (V := specE R (sepPair x).Ring) (B := CommRingCat.of (sepPair x).Ring)
      (𝟙 (Spec (CommRingCat.of (sepPair x).Ring))) (sepPt t 𝔓 hκ hker x hd) =
      CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd) := by
    apply Spec.map_injective
    exact (Spec.map_preimage _).trans (Category.comp_id _)
  exact congrArg (fun f => f.hom c) h

/-- **The generic lift of `sepPt` sends `X ↦ x`.** -/
theorem gl_sepPt_X (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X = (x : Ω) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have hu : IsUnit (aeval (x : Ω) (sepPair x).g) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hd ?_
    have h1 : aeval x (derivative (minpoly R (x : Ω))) = 0 := Subtype.ext ((coe_aeval _ x _).trans h0)
    rw [h1]
    exact 𝔓.zero_mem
  let ψ : (sepPair x).Ring →ₐ[R] Ω := (sepPair x).lift (x : Ω) ⟨minpoly.aeval R (x : Ω), hu⟩
  have e1 : psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X =
      (quotEquiv 𝔓 hκ hker).symm (Ideal.Quotient.mk 𝔓 x) :=
    (psiS_sepPt t 𝔓 hκ hker x hd _).trans ((sepPair x).lift_X _ _)
  have h := genLift_unique 𝔓 (sepPair x) hκ hker (psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd)) ψ x
    ((sepPair x).lift_X _ _).symm
    ((congrArg (quotEquiv 𝔓 hκ hker) e1).trans (AlgEquiv.apply_symm_apply _ _)).symm
  exact (DFunLike.congr_fun h (sepPair x).X).symm.trans ((sepPair x).lift_X _ _)

end Nbd

section Conj

end Conj

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- `sepPt` at the prime `PP A t`. -/
def sepPtA (x : integralClosure A (genS A).Ω)
    (hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t) :
    (geomPtAt t).point.fiber.obj (specE A (sepPair x).Ring) :=
  haveI := isAlgClosed_Om k A t ht
  sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_PushStk =====
section

/-!
# S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`

* **`pushStkIso j u F : (j_* F)_{j u} ≅ F_u`** for an open immersion `j` (`resTrIso⁻¹` and the counit iso),
  `pushStkIso_hom`, **`pushStkIso_natural`**;
* `isClosed_of_not_mem_range`: for a nonempty open `j : Spec A ⟶ P¹`, every point off the image is closed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.PushStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.SpPr

section Gen

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u : U)

/-- **Naturality of `pushStkIso`.** -/
theorem pushStkIso_natural {F F' : EtSh Λ U} (φ : F ⟶ F') :
    ((geomPtAt (j u)).stalkF Λ).map ((push j Λ).map φ) ≫ (pushStkIso j u F').hom =
      (pushStkIso j u F).hom ≫ ((geomPtAt u).stalkF Λ).map φ := by
  have n1 := resTrIso_inv_natural j u ((push j Λ).map φ)
  have n2 : ((geomPtAt u).stalkF Λ).map ((res j Λ).map ((push j Λ).map φ)) ≫
      ((geomPtAt u).stalkF Λ).map ((resAdj j Λ).counit.app F') =
      ((geomPtAt u).stalkF Λ).map ((resAdj j Λ).counit.app F) ≫ ((geomPtAt u).stalkF Λ).map φ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((resAdj j Λ).counit.naturality φ)
  rw [pushStkIso_hom, pushStkIso_hom]
  exact paste2 n1 n2

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_EtCompact_ParSuf =====
section

/-!
# S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary

* `map_shortExact_of_epi` (generic): a right adjoint keeps a short exact sequence short exact once the last map
  stays epi;
* `epi_push_stalk_range`: over `j u`, `j_* φ` is epi on stalks when `φ` is epi at `u` (`pushStkIso_natural`);
* `epi_push_stalk_bdry`: at a boundary point `s`, `(j_* g)_s̄` is epi once an `I_s`-fixed vector maps to `1`
  (`stalkEquivInert'`, `spHom'_natural`, every element of `(Λ_U)_η̄` is a multiple of `1`);
* **`epi_push`**: `j_* g` is epi when `g` is epi and every boundary point has an inertia-fixed lift of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParSuf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.SpPr

section Adj

end Adj

section Range

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Over a point of `U`, `j_*` keeps stalk maps epi. -/
theorem epi_push_stalk_range {F F' : EtSh Λ U} (φ : F ⟶ F') (u : U)
    (hφ : Epi (((geomPtAt u).stalkF Λ).map φ)) :
    Epi (((geomPtAt (j u)).stalkF Λ).map ((push j Λ).map φ)) := by
  rw [(Iso.eq_comp_inv (PushStk.pushStkIso j u F')).2 (PushStk.pushStkIso_natural j u φ)]
  infer_instance

end Range

section Bdry

end Bdry

end RamanujanPetersson.EtCompact.ParSuf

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

/-- **`0 → j_! j^* j_* G → j_* G → Q → 0` is short exact.** -/
theorem bd_shortExact (G : EtSh Λ U) : (bdSC j G).ShortExact :=
  have := mono_lshAdj_counit j Λ ((push j Λ).obj G)
  Cech.cokSC_shortExact _

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- The boundary sheaf has zero generic stalk. -/
theorem P1.isZero_bdQ (hη : P1.genPt k ∈ Set.range j) (G : EtSh Λ U) :
    IsZero (Cech.Mx (bdQ j G) (P1.genPt k)) := by
  obtain ⟨t, ht⟩ := hη
  rw [← ht]
  exact StkTr.isZero_cokernel_counit j _ t

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtH2W_Red =====
section

/-!
# S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart

`j : U ⟶ X` an open immersion, `N` on `U`, `I = Injective.under N`, `pushπ = j_*(I ⟶ I/N)`.
* **`epi_pushπ_of_bdry`**: `j_* I ⟶ j_* (I/N)` is epi once it is epi on the stalks at the points outside `j(U)`
  (inside, `ParSuf.epi_push_stalk_range`);
* **`epi_stalk_push_of_chart`**: for an open immersion `c : V ⟶ X` and `t : V`, the stalk map of `j_* φ` at `c t` is
  epi once the stalk map of `j'_*(i^* φ)` at `t` is (`j' = fst : V ×_X U ⟶ V`, `i = snd`; `PushBC.stkBC`,
  `SpNat.stkBC_natural`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **`R¹j_* N = 0` from the boundary**: `j_* I ⟶ j_* (I/N)` is epi when its stalks at the points outside `j(U)`
are. -/
theorem epi_pushπ_of_bdry (N : EtSh Λ U)
    (hb : ∀ x : X, x ∉ Set.range j → Epi (((geomPtAt x).stalkF Λ).map (LerayG.pushπ (push j Λ) N))) :
    Epi (LerayG.pushπ (push j Λ) N) := by
  rw [epi_iff_stalk]
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx
    exact ParSuf.epi_push_stalk_range j (cokernel.π (Injective.ι N)) u inferInstance
  · exact hb x hx

/-- **Chart transport**: the stalk map of `j_* φ` at `c t` is epi when that of `j'_*(i^* φ)` at `t` is. -/
theorem epi_stalk_push_of_chart {V : Scheme.{u}} (c : V ⟶ X) [IsOpenImmersion c] (t : V) {F F' : EtSh Λ U}
    (φ : F ⟶ F')
    (h : Epi (((geomPtAt t).stalkF Λ).map
      ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ)))) :
    Epi (((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ)) := by
  have hA : ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) =
      (PushBC.stkBC c j Λ F t).hom ≫
        ((geomPtAt t).stalkF Λ).map ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ)) ≫
          (PushBC.stkBC c j Λ F' t).inv := by
    rw [← Category.assoc, ← SpNat.stkBC_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hA]
  infer_instance

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Bdry =====
section

/-!
# S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k`, `G` lisse on
`A¹`. Write `c∞ = p1Chart k ∞ : A¹ ⟶ P¹` (the chart at infinity), `t∞ = p1Pt k ∞` (its origin),
`j' = fst : A¹ ×_{P¹} A¹ ⟶ A¹` and `i = snd` (the punctured chart).
* **`hc2_eq_zero_of_chart`**: if the stalk map at `t∞` of `j'_* i^*(I ⟶ I/G)` is epi then `H²_c(A¹, G) = 0`
  (`epi_pushπ_of_bdry`: the boundary of `j` is `{∞}` (`P1.mem_range_chartA1_iff`); `epi_stalk_push_of_chart`;
  `hc2_eq_zero_of_epi`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

/-- `R¹j_* G = 0` from the local condition at `∞`. -/
theorem epi_pushπ_of_locInf (G : EtSh Λ (A1 k)) (hG : LocInf k G) :
    Epi (LerayG.pushπ (push (chartA1 k) Λ) G) := by
  refine epi_pushπ_of_bdry (chartA1 k) G (fun x hx => ?_)
  have hx' : x = P1.infPt k := by
    by_contra hne
    exact hx ((P1.mem_range_chartA1_iff (K := k) x).2 hne)
  subst hx'
  have := epi_stalk_push_of_chart (chartA1 k) (PushBC.p1Chart k (P1.infPt k)) (PushBC.p1Pt k (P1.infPt k))
    (cokernel.π (Injective.ι G)) hG
  rwa [PushBC.p1Chart_p1Pt] at this

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Wild =====
section

/-!
# S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`, `x = j u0`, `0 → G → P → Λ_Y → 0` short exact on `Y` with `P` lisse.
* **`exists_fixed_push`**: if `Pw ≤ Gal x` is pro-(unit in `Λ`), normalised by `I ≤ Gal x`, and `(j_* G)_x̄^{Pw} = 0`,
  then `(j_* g)_x̄` hits `(unitPush)_x̄ 1` at an `I`-fixed vector (`exists_fixed_lift_of_wild` on the extension
  `(j_* G)_x̄ → (j_* P)_x̄ → Λ`, built through `pushGenIso` from `isRepExt_stalk` at `u0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- `Gal x` acts trivially on `(j_* Λ_Y)_{j u0}`. -/
theorem galRep_pushUnit (σ : Gal (j u0)) (m : stalk Λ ((push j Λ).obj (unitSh Λ Y)) (j u0)) :
    galRep Λ ((push j Λ).obj (unitSh Λ Y)) (j u0) σ m = m := by
  obtain ⟨n, rfl⟩ :=
    (asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.surjective m
  have := congrArg (fun φ => φ n) (galRep_natural Λ (ParExt.unitPush (Λ := Λ) j) (j u0) σ)
  simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at this
  exact this.symm

theorem pushCoord_one : pushCoord j u0
    ((((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)).hom (oneStalk Λ (j u0))) = 1 := by
  show unitCoord Λ (j u0) ((asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.symm
    ((asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv (oneStalk Λ (j u0)))) = 1
  rw [LinearEquiv.symm_apply_apply, unitCoord_oneStalk]

/-- **LOC-VAN on the stalk of `j_*` at a point of the open.** -/
theorem exists_fixed_push {G P : EtSh Λ Y} {f : G ⟶ P} {g : P ⟶ unitSh Λ Y} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hP : IsLisse Λ P)
    (I Pw : Subgroup (Gal (j u0))) (hPn : ∀ σ ∈ I, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) (hPu : ProUnit Λ Pw)
    (hM : ∀ m : stalk Λ ((push j Λ).obj G) (j u0),
      (∀ π ∈ Pw, galRep Λ ((push j Λ).obj G) (j u0) π m = m) → m = 0) :
    ∃ w' : stalk Λ ((push j Λ).obj P) (j u0), (∀ σ ∈ I, galRep Λ ((push j Λ).obj P) (j u0) σ w' = w') ∧
      (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map g)).hom w' =
        (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (j u0)) := by
  have h0 := isRepExt_stalk (x := u0) hS
  let i := (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map f)).hom
  let q := (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map g)).hom
  have hqi : ∀ n, q (i n) = 0 := fun n => by
    show (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map f) ≫
      ((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map g)).hom n = 0
    rw [← Functor.map_comp, ← Functor.map_comp, w, Functor.map_zero, Functor.map_zero]
    rfl
  have hR : IsRepExt (galRep Λ ((push j Λ).obj G) (j u0)) (galRep Λ ((push j Λ).obj P) (j u0)) i
      (pushCoord j u0 ∘ₗ q) := by
    refine ⟨fun n1 n2 h => ?_, ?_, fun σ => galRep_natural Λ _ (j u0) σ, fun σ => ?_⟩
    · have h' := congrArg (pushGenIso j u0 P).hom.hom h
      rw [pushGenIso_natural_apply, pushGenIso_natural_apply] at h'
      exact (pushGenIso j u0 G).toLinearEquiv.injective (h0.inj h')
    · ext m
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
      constructor
      · rintro ⟨n, rfl⟩
        rw [hqi, map_zero]
      · intro hm
        have hq : q m = 0 := pushCoord_injective j u0 (by rw [map_zero]; exact hm)
        have h1 : (((geomPtAt u0).stalkF Λ).map g).hom ((pushGenIso j u0 P).hom.hom m) = 0 := by
          rw [← pushGenIso_natural_apply]
          show (pushGenIso j u0 _).hom.hom (q m) = 0
          rw [hq, map_zero]
        have h2 : (pushGenIso j u0 P).hom.hom m ∈
            LinearMap.ker (unitCoord Λ u0 ∘ₗ (((geomPtAt u0).stalkF Λ).map g).hom) := by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, h1, map_zero]
        rw [← h0.exact] at h2
        obtain ⟨n0, hn0⟩ := h2
        refine ⟨(pushGenIso j u0 G).inv.hom n0, (pushGenIso j u0 P).toLinearEquiv.injective ?_⟩
        show (pushGenIso j u0 P).hom.hom (i _) = (pushGenIso j u0 P).hom.hom m
        rw [pushGenIso_natural_apply, ← hn0]
        congr 1
        show ((pushGenIso j u0 G).inv ≫ (pushGenIso j u0 G).hom).hom n0 = n0
        rw [Iso.inv_hom_id]
        rfl
    · apply LinearMap.ext
      intro m
      have := congrArg (fun φ => φ m) (galRep_natural Λ ((push j Λ).map g) (j u0) σ)
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this, galRep_pushUnit]
  have : Module.Finite Λ (stalk Λ P u0) := hP.finite_stalkF (geomPtAt u0)
  have : Module.Finite Λ (stalk Λ ((push j Λ).obj P) (j u0)) :=
    Module.Finite.equiv (pushGenIso j u0 P).toLinearEquiv.symm
  have hρE := isOpen_ker_galRep_of_finite ((push j Λ).obj P) (j u0) inferInstance
  have := hS.epi_g
  have hsurj : Function.Surjective (((geomPtAt u0).stalkF Λ).map g).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨e0, he0⟩ := hsurj ((pushGenIso j u0 (unitSh Λ Y)).hom.hom
    ((((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)).hom (oneStalk Λ (j u0))))
  have hw : q ((pushGenIso j u0 P).inv.hom e0) =
      (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)).hom (oneStalk Λ (j u0)) := by
    apply (pushGenIso j u0 (unitSh Λ Y)).toLinearEquiv.injective
    show (pushGenIso j u0 _).hom.hom (q _) = (pushGenIso j u0 _).hom.hom _
    rw [pushGenIso_natural_apply, ← he0]
    congr 1
    show ((pushGenIso j u0 P).inv ≫ (pushGenIso j u0 P).hom).hom e0 = e0
    rw [Iso.inv_hom_id]
    rfl
  obtain ⟨w', hw'1, hw'fix⟩ := exists_fixed_lift_of_wild hR hρE ((pushGenIso j u0 P).inv.hom e0)
    (by rw [LinearMap.comp_apply, hw, pushCoord_one]) I Pw hPn hPu hM
  refine ⟨w', hw'fix, pushCoord_injective j u0 ?_⟩
  rw [pushCoord_one]
  exact hw'1

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPro =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map

* `proUnit_comap`: for `φ : G₁ →* G₂` such that every open `N ≤ G₁` contains `φ⁻¹ N'` for an open normal
  `N' ≤ G₂`, `ProUnit Λ P → P ≤ range φ → ProUnit Λ (P.comap φ)`.
* `phi_apply`: `phi σ = T⁻¹ ∘ σ ∘ T` for `T := GalTrE.sepE ∘ sepCongr⁻¹`.
* `phi_open`: `phi` has the property above (Krull topology: a finite subextension `E` upstairs, a basis of `E`
  pulled back by `T`, the normal closure of what it generates downstairs).
* **`proUnit_comap_phi`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPro

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- HEADLINE: `ProUnit` pulls back along `phi`. -/
theorem proUnit_comap_phi {Λ : Type*} [CommRing Λ] (P : Subgroup (Gal (GenBr.genPt A)))
    (hP : P ≤ (phi A B hAB).range) (h : ProUnit Λ P) : ProUnit Λ (P.comap (phi A B hAB)) :=
  proUnit_comap (phi A B hAB) P hP (phi_open A B hAB) h

end RamanujanPetersson.EtH2W.IPro

end

end

-- ===== S4.Def_RP_EtH2W_IStab =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs

For `A → B` injective and étale, `v ∈ Spec B`, put `QA := fA⁻¹ (PP B v)`, a prime of `integralClosure A Ω_A`
over `gM v` (`QA_comap`), where `fA x = EE x`. Then `phi` maps `II B v` into the stabilizer of `QA`
(`phi_mem_stab`), and, when every element of `integralClosure B Ω_B` is congruent mod `PP B v` to an element
of `A` (trivial residue extension), every element of that stabilizer is in the range of `phi`
(`exists_phi_of_stab`, through `IFld.fix_of_stab` and `IPl.exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IStab

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

attribute [local instance] towerAB

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- HEADLINE: with trivial residue extension at `v`, the stabilizer of `QA` lies in the range of `phi`. -/
theorem exists_phi_of_stab [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal)
    (π : Gal (GenBr.genPt A)) (hπ : ∀ y, galB (GenPt.conj A π) y ∈ QA A B hAB v ↔ y ∈ QA A B hAB v) :
    ∃ σ, phi A B hAB σ = π := by
  have := isAlg_B A B hAB
  have hPv : ∀ c : B, c ∈ v.asIdeal → algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v := by
    intro c hc
    rw [← Ideal.mem_comap, ← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]
    exact hc
  have hA : ∀ a : A, algebraMap A (GenPt.genS B).Ω a = 0 → a = 0 := fun a ha =>
    hAB ((GenPt.genS_inj B ((show algebraMap B (GenPt.genS B).Ω (algebraMap A B a) = 0 from ha).trans
      (map_zero _).symm)).trans (map_zero _).symm)
  have hstd : ∃ f : B, algebraMap B (integralClosure B (GenPt.genS B).Ω) f ∉ GenPt.PP B v ∧
      Algebra.IsStandardEtale A (Localization.Away f) := by
    have : v.asIdeal.IsPrime := v.isPrime
    have : Algebra.IsEtaleAt A v.asIdeal := Algebra.FormallyEtale.comp A B (Localization.AtPrime v.asIdeal)
    obtain ⟨f, hf, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) v.asIdeal
    refine ⟨f, fun h => hf ?_, hstd⟩
    rw [← EtPi1Geo.chi_eq_zero_iff, ← RingHom.mem_ker, GenPt.PP_ker]
    exact h
  have hres : ∀ x : integralClosure A (GenPt.genS B).Ω, ∃ a : A,
      IFld.eT x - algebraMap A (integralClosure B (GenPt.genS B).Ω) a ∈ GenPt.PP B v := by
    intro x
    obtain ⟨c, hc⟩ := hPP (IFld.eT x)
    obtain ⟨a, ha⟩ := hresB c
    refine ⟨a, ?_⟩
    have e : IFld.eT x - algebraMap A (integralClosure B (GenPt.genS B).Ω) a =
        (IFld.eT x - algebraMap B (integralClosure B (GenPt.genS B).Ω) c) +
          algebraMap B (integralClosure B (GenPt.genS B).Ω) (c - algebraMap A B a) := by
      rw [map_sub, IsScalarTower.algebraMap_apply A B (integralClosure B (GenPt.genS B).Ω)]
      abel
    rw [e]
    exact (GenPt.PP B v).add_mem hc (hPv _ ha)
  let ρ : (GenPt.genS B).Ω ≃ₐ[A] (GenPt.genS B).Ω :=
    (Ealg A B hAB).symm.trans ((GenPt.conj A π).trans (Ealg A B hAB))
  have hρ : ∀ x : integralClosure A (GenPt.genS B).Ω,
      IFld.eT (galB ρ x) ∈ GenPt.PP B v ↔ IFld.eT x ∈ GenPt.PP B v := by
    intro x
    have h := hπ ((Ealg A B hAB).symm.mapIntegralClosure x)
    have e1 : fA A B hAB (galB (GenPt.conj A π) ((Ealg A B hAB).symm.mapIntegralClosure x)) =
        IFld.eT (galB ρ x) := Subtype.ext rfl
    have e2 : fA A B hAB ((Ealg A B hAB).symm.mapIntegralClosure x) = IFld.eT x :=
      Subtype.ext ((Ealg A B hAB).apply_symm_apply (x : (GenPt.genS B).Ω))
    rw [QA, Ideal.mem_comap, Ideal.mem_comap, e1, e2] at h
    exact h
  refine exists_phi_eq A B hAB π fun b => ?_
  exact IFld.fix_of_stab hA (GenPt.PP B v) hstd hres ρ hρ b

end RamanujanPetersson.EtH2W.IStab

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

variable {Λ : Type} [CommRing Λ]

/-- HEADLINE: `WildBase` gives the chart condition on an étale chart with trivial residue extension. -/
theorem chart_wild (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.Etale A B] (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]
    (v : Spec (CommRingCat.of B)) {U : Scheme.{0}} (jI : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion jI]
    (G' : EtSh Λ U)
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) (hW : WildBase (gM A B v) jI G') :
    ∃ Pw : Subgroup (Gal (GenBr.genPt B)), (∀ σ ∈ GenPt.II B v, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) ∧
      ProUnit Λ Pw ∧
      ∀ m : stalk Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
          (GenBr.genPt B), (∀ π ∈ Pw, galRep Λ _ (GenBr.genPt B) π m = m) → m = 0 := by
  obtain ⟨Pw, hPs, hPn, hPu, hPm⟩ := hW (IStab.QA A B hAB v) inferInstance (IStab.QA_comap A B hAB v)
  have hrange : Pw ≤ (phi A B hAB).range := fun π hπ =>
    MonoidHom.mem_range.mpr (IStab.exists_phi_of_stab A B hAB v hPP hresB π (hPs π hπ))
  refine ⟨Pw.comap (phi A B hAB), fun σ hσ π hπ => ?_, IPro.proUnit_comap_phi A B hAB Pw hrange hPu,
    fun m hm => ?_⟩
  · rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hPn _ (IStab.phi_mem_stab A B hAB v σ hσ) _ hπ
  · obtain ⟨T, hT⟩ := IStk.exists_stalkTr A B hAB jI G'
    apply T.injective
    rw [map_zero]
    refine hPm (T m) fun π hπ => ?_
    obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.mp (hrange hπ)
    rw [← hT, hm σ hπ]

end Base

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_WInf =====
section

/-!
# S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`

* `tInf k`, `jInf k`, `sInf k`: the point `∞` on the `∞`-chart `k[X]` (`X = 1/T`) and the overlap
  `U∞ = Spec k[X] ×_{P¹} A¹` with its two open immersions;
* **`WInf k G`** `:= WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)` (absolute wild inertia at `∞`);
* `WGen k G` (generic-stalk form, along `θ∞ = thetaP1 (chartA1 k) ∞`) and **`wInf_of_wGen`**;
* `WTame k F`: `Pw` acts trivially on the generic stalk of `F`;
* **`hc2_eq_zero_of_wInf`**: `H²_c(A¹, G) = 0` for `G` lisse with `WInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k]

variable {Λ : Type} [CommRing Λ]

/-- **`WGen ⇒ WInf`** (through `AbsWild.wildBase_of_pw` and `GenTr.genIso`). -/
theorem wInf_of_wGen {p : ℕ} [Fact p.Prime] [CharP k p] {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) {m : ℕ}
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (G : EtSh Λ (A1 k)) (hG : WGen k G) : WInf k G := by
  refine AbsWild.wildBase_of_pw k hl hΛ (tInf k) (isClosed_tInf k) (jInf k) _ fun Q hQ hQt v hv => ?_
  have : Nonempty (Spec (CommRingCat.of k[X])) := ⟨GenBr.genPt _⟩
  have h := hG Q hQ hQt ((GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).hom.hom v) fun π hπ => by
    have h2 := GenTr.genIso_galRep k[X] k[X] (jInf k) (sInf k) Λ G π v
    rw [hv π hπ] at h2
    exact h2.symm
  exact (GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).toLinearEquiv.map_eq_zero_iff.1 h

end RamanujanPetersson.EtH2W

end

end


