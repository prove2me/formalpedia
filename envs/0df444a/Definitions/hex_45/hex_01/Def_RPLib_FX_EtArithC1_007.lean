-- Prove2me | Definitions.hex_45.hex_01.Def_RPLib_FX_EtArithC1_007
-- name    : RPLib_FX_EtArithC1_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:16:08.971859+00:00
-- url     : https://prove2.me/theorems/45014187-1d87-52f6-b933-ab88e349b368
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 007
-- statement:
--   File 007 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_7a.hex_7f.Def_RPLib_FX_EtArithC1_004

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 007

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
-/

set_option autoImplicit false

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

/-- **The Galois transport** `Gal(g y) → Gal(y)` along the open immersion `g`. -/
def galTr (σ : Gal (g y)) : Gal y :=
  AlgEquiv.ofRingEquiv (f := galTrR g y σ) (fun r => galTrR_fix g y σ r)

theorem galTr_apply (σ : Gal (g y)) (x : SeparableClosure (U.residueField y)) :
    galTr g y σ x = sepO g y (σ ((sepO g y).symm x)) := rfl

/-- `galTr` is a group homomorphism. -/
def galTrHom : Gal (g y) →* Gal y where
  toFun := galTr g y
  map_one' := AlgEquiv.ext fun x => (sepO g y).apply_symm_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun z => sepO g y (σ z)) ((sepO g y).symm_apply_apply (ρ ((sepO g y).symm x))).symm

theorem galTr_left (σ : Gal (g y)) :
    (eO g y).hom.left ≫ galSpec (g y) σ ≫ (eO g y).inv.left = galSpec y (galTr g y σ) := by
  change Spec.map (CommRingCat.ofHom (sepO g y : SeparableClosure (X.residueField (g y)) →+*
      SeparableClosure (U.residueField y))) ≫ galSpec (g y) σ ≫ Spec.map (CommRingCat.ofHom
      ((sepO g y).symm : SeparableClosure (U.residueField y) →+* SeparableClosure (X.residueField (g y)))) =
    galSpec y (galTr g y σ)
  rw [galSpec, galSpec, ← Spec.map_comp, ← Spec.map_comp]
  rfl

variable (Λ : Type u) [CommRing Λ]

/-- **Galois equivariance of `resTrIso`**: `galRep (g^* F) y (galTr σ)` corresponds to `galRep F (g y) σ`. -/
theorem stalkAut_resTr (F : EtSh Λ X) (σ : Gal (g y)) :
    ((geomPtAt y).stalkAut Λ (galSpec y (galTr g y σ)) (galSpec_comp y _)).app ((res g Λ).obj F) ≫
        (resTrIso g y Λ F).hom =
      (resTrIso g y Λ F).hom ≫ ((geomPtAt (g y)).stalkAut Λ (galSpec (g y) σ) (galSpec_comp (g y) σ)).app F := by
  have hτs : ((eO g y).hom.left ≫ galSpec (g y) σ ≫ (eO g y).inv.left) ≫ ((geomPtAt y).map g).pt =
      ((geomPtAt y).map g).pt := by
    rw [galTr_left]
    exact map_aut g (geomPtAt y) (galSpec_comp y _)
  have hP := stalkAut_ptIso Λ (eO g y) (galSpec (g y) σ) (galSpec_comp (g y) σ) hτs
  have hP' : (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv ≫
      (geomPtAt (g y)).stalkAut Λ (galSpec (g y) σ) (galSpec_comp (g y) σ) =
      ((geomPtAt y).map g).stalkAut Λ _ hτs ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, ← hP, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA := resFib_stalkAut g (geomPtAt y) Λ (galSpec_comp y (galTr g y σ)) F
  have hC := stalkAut_congr Λ ((geomPtAt y).map g) (map_aut g (geomPtAt y) (galSpec_comp y (galTr g y σ))) hτs
    (galTr_left g y σ).symm
  rw [resTrIso_hom]
  erw [← Category.assoc, hA, hC, Category.assoc, ← NatTrans.comp_app, ← hP', NatTrans.comp_app, Category.assoc]
  rfl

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

theorem orbFun_equi (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    Equi x0 G (orbFun x0 G b m) := by
  intro σ a
  by_cases ha : ∃ τ : Gal x0, (galAct x0 τ).app V b = a
  · obtain ⟨τ, rfl⟩ := ha
    rw [← galAct_mul, orbFun_val hst (σ * τ), orbFun_val hst τ, galRep_mul_apply]
  · have ha' : ¬ ∃ τ : Gal x0, (galAct x0 τ).app V b = (galAct x0 σ).app V a := by
      rintro ⟨τ, hτ⟩
      refine ha ⟨σ⁻¹ * τ, ?_⟩
      rw [galAct_mul, hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
    unfold orbFun
    rw [dif_neg ha, dif_neg ha', map_zero]

theorem orbFun_self (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    orbFun x0 G b m b = m := by
  have h := orbFun_val hst 1
  rw [galAct_one, map_one] at h
  exact h

end RamanujanPetersson.EtCompact.RelFull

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

/-- On a chart with one generic prime, a section of `j_* G` with one vanishing generic germ is zero. -/
theorem restr_zero_of_uniq [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂)
    (b₀ : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B))
    (z : ((push j Λ).obj G).obj.obj (op (LT.specEt A B)))
    (hz : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber (LT.specEt A B) b₀ ((push j Λ).obj G).obj).hom z = 0) :
    z = 0 := by
  obtain ⟨u0, hu0, hgen⟩ := exists_gen_open A j
  have key : ∀ x : Spec (CommRingCat.of A), x = GenBr.genPt A →
      ∀ b : (geomPtAt x).point.fiber.obj (LT.specEt A B),
        ((geomPtAt x).point.toPresheafFiber (LT.specEt A B) b ((push j Λ).obj G).obj).hom z = 0 := by
    rintro x rfl b
    exact germs_zero_of_uniq A ((push j Λ).obj G) huniq b₀ z hz b
  exact push_eq_zero j u0 hgen hG (LT.specEt A B) z (key _ hu0)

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

end Act

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **C4b**: a separating element of `PP A t` for the stabilizer of an `II`-fixed generic germ. -/
theorem exists_sep_PP {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (m : stalk Λ F (GenBr.genPt A)) (hm : ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m) :
    ∃ x : integralClosure A (genS A).Ω, x ∈ PP A t ∧
      (∀ σ : Gal (GenBr.genPt A), galRep Λ F (GenBr.genPt A) σ m = m → galB (conj A σ) x = x) ∧
      ∀ σ : Gal (GenBr.genPt A), galRep Λ F (GenBr.genPt A) σ m ≠ m → galB (conj A σ) x ∉ PP A t := by
  let _ : MulSemiringAction (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) := actB A
  let _ : TopologicalSpace (integralClosure A (genS A).Ω) := ⊥
  have : DiscreteTopology (integralClosure A (genS A).Ω) := ⟨rfl⟩
  have e : ∀ (σ : Gal (GenBr.genPt A)) (b : integralClosure A (genS A).Ω), galB (conj A σ) b = σ • b :=
    fun σ b => Subtype.ext rfl
  have : SMulCommClass (Gal (GenBr.genPt A)) A (integralClosure A (genS A).Ω) :=
    ⟨fun σ a b => Subtype.ext (by
      change conj A σ (a • (b : (genS A).Ω)) = a • conj A σ (b : (genS A).Ω)
      exact map_smul _ _ _)⟩
  have : ContinuousSMul (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun b => ?_
    let y := (sepE A).symm (b : (genS A).Ω)
    have hy : IsIntegral ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) y :=
      Algebra.IsIntegral.isIntegral y
    have : FiniteDimensional ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
        (IntermediateField.adjoin ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) {y}) :=
      IntermediateField.adjoin.finiteDimensional hy
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin
      ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) {y}).fixingSubgroup) (fun σ hσ => ?_)
      (IntermediateField.fixingSubgroup_isOpen _)
    have h1 : σ y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y
      (IntermediateField.mem_adjoin_simple_self _ y)
    refine MulAction.mem_stabilizer_iff.2 (Subtype.ext ?_)
    change sepE A (σ ((sepE A).symm (b : (genS A).Ω))) = (b : (genS A).Ω)
    rw [h1]
    exact (sepE A).apply_symm_apply _
  -- the stabilizer of `m`
  let H : Subgroup (Gal (GenBr.genPt A)) :=
    { carrier := {σ | galRep Λ F (GenBr.genPt A) σ m = m}
      mul_mem' := fun {σ ρ} hσ hρ => by
        change galRep Λ F (GenBr.genPt A) (σ * ρ) m = m
        rw [map_mul, Module.End.mul_apply]
        rw [show galRep Λ F (GenBr.genPt A) ρ m = m from hρ]
        exact hσ
      one_mem' := by
        change galRep Λ F (GenBr.genPt A) 1 m = m
        rw [map_one, Module.End.one_apply]
      inv_mem' := fun {σ} hσ => by
        change galRep Λ F (GenBr.genPt A) σ⁻¹ m = m
        have h2 : galRep Λ F (GenBr.genPt A) σ m = m := hσ
        conv_lhs => rw [← h2]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  obtain ⟨H0, hH0o, hH0⟩ := exists_open_fix Λ F (GenBr.genPt A) m
  have hHo : IsOpen (H : Set (Gal (GenBr.genPt A))) := Subgroup.isOpen_mono (fun σ hσ => hH0 σ hσ) hH0o
  have : (PP A t).IsPrime := (exists_PP A t).choose_spec.1
  have : (PP A t).IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) (PP A t) ?_
    rw [← PP_ker A t]
    exact RingHom.ker_isMaximal_of_surjective _ (chi_surjective k A t ht)
  have hD : ∀ g : Gal (GenBr.genPt A), g • PP A t = PP A t → g ∈ H := by
    intro g hg
    refine hm g ((mem_II A t g).2 fun b => ?_)
    rw [e]
    conv_lhs => rw [← hg]
    exact Ideal.smul_mem_pointwise_smul_iff
  obtain ⟨x, hxP, hxH, hxout⟩ := DecSep.exists_sep (A := A) (PP A t) H hHo hD
  refine ⟨x, hxP, fun σ hσ => (e σ x).trans (hxH ⟨σ, hσ⟩), fun σ hσ h => hxout σ (fun h' => hσ h') ?_⟩
  rw [← e]
  exact h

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

/-- `pushTr` on germs: the germ at `e(a')` goes to the germ at `a'`. -/
theorem pushTr_germ (W : X.Etale) (a' : (comapPt j (geomPtAt u0)).fiber.obj W)
    (z : ((push j Λ).obj G).obj.obj (op W)) :
    pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W ((openPtIso j u0).hom.hom.app W a')
      ((push j Λ).obj G).obj).hom z) =
      ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W) a' G.obj).hom z := by
  have h2 : (geomPtAt (j u0)).point.toPresheafFiber W ((openPtIso j u0).hom.hom.app W a') ((push j Λ).obj G).obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) (openPtIso j u0).inv).app
        ((push j Λ).obj G).obj =
      (comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, eInv_hom]
  have h1 := congrArg (fun φ => φ.hom z) (germ_pushFib Λ j (geomPtAt u0) G W a')
  exact (congrArg (pushFib Λ j (geomPtAt u0) G).hom (congrArg (fun φ => φ.hom z) h2)).trans h1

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

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTrInv_apply (τ : Gal y) (x : SeparableClosure (X.residueField (g y))) :
    galTrInv g y τ x = (sepO g y).symm (τ (sepO g y x)) := rfl

/-- **`galTr` is an isomorphism of groups.** -/
def galTrEquiv : Gal (g y) ≃* Gal y where
  toFun := galTr g y
  invFun := galTrInv g y
  left_inv σ := AlgEquiv.ext fun x => by
    rw [galTrInv_apply, galTr_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv τ := AlgEquiv.ext fun x => by
    rw [galTr_apply, galTrInv_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' a b := (galTrHom g y).map_mul a b

theorem galTrEquiv_apply (σ : Gal (g y)) : galTrEquiv g y σ = galTr g y σ := rfl

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- **Galois equivariance of `chainIso`** for `σ`, `σ'` with the same transport to `Gal η`. -/
theorem chainIso_stalkAut (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ') :
    ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app
        ((push j' Λ).obj ((res i Λ).obj G)) ≫ (chainIso j' i Λ G η).hom =
      (chainIso j' i Λ G η).hom ≫
        ((geomPtAt (i η)).stalkAut Λ (galSpec (i η) σ') (galSpec_comp (i η) σ')).app G := by
  have e1 := stalkAut_resTr j' η Λ ((push j' Λ).obj ((res i Λ).obj G)) σ
  have e2 := stalkAut_resTr i η Λ G σ'
  rw [h] at e1
  have e1' : ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app
        ((push j' Λ).obj ((res i Λ).obj G)) ≫ (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv =
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
        ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).app
          ((res j' Λ).obj ((push j' Λ).obj ((res i Λ).obj G))) := by
    erw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  have hN := ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).naturality
    ((resAdj j' Λ).counit.app ((res i Λ).obj G))
  rw [chainIso_hom, reassoc_of% e1']
  erw [← reassoc_of% hN, e2]
  rfl

theorem chainIso_galRep (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ')
    (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η)) :
    (chainIso j' i Λ G η).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η) σ m) =
      galRep Λ G (i η) σ' ((chainIso j' i Λ G η).hom.hom m) :=
  congrArg (fun f => ModuleCat.Hom.hom f m) (chainIso_stalkAut j' i Λ G η σ σ' h)

/-- The Galois isomorphism `Gal (j' η) ≃* Gal (i η)` through `Gal η`. -/
def chainGal : Gal (j' η) ≃* Gal (i η) := (galTrEquiv j' η).trans (galTrEquiv i η).symm

theorem galTr_chainGal (σ : Gal (j' η)) : galTr i η (chainGal j' i η σ) = galTr j' η σ :=
  (galTrEquiv i η).apply_symm_apply (galTrEquiv j' η σ)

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

/-- The matching isomorphism of generic Galois groups. -/
def genGal [Nonempty U'] : Gal (GenBr.genPt A0) ≃* Gal (GenBr.genPt A) :=
  trGal A0 A j' i (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- The generic Galois isomorphism `θ_s : Gal(η̄_{A¹}) ≃* Gal(η̄_A)` on the chart at `s`. -/
def thetaP1 (s : P1 k) : Gal (GenBr.genPt (Polynomial k)) ≃* Gal (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genGal (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)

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

theorem chainGal_apply (σ : Gal (j' η)) (x : SeparableClosure (Y.residueField (i η))) :
    chainGal j' i η σ x = chainSep j' i η (σ ((chainSep j' i η).symm x)) := rfl

end Chain

section Tr

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

theorem trGal_apply (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (x : SeparableClosure ((Spec (CommRingCat.of A)).residueField x1)) :
    trGal A0 A j' i η h0 h1 σ x = trSep A0 A j' i η h0 h1 (σ ((trSep A0 A j' i η h0 h1).symm x)) := by
  subst h0 h1
  rfl

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- The field isomorphism `Ω_{η, A¹} ≃ Ω_{η, A}` behind `thetaP1 j s`. -/
def sepP1 : SeparableClosure (GenBr.genField (Polynomial k)) ≃+* SeparableClosure (GenBr.genField A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  trSep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)
    (genEta (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_fst (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_snd (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))

theorem thetaP1_apply (σ : Gal (GenBr.genPt (Polynomial k))) (x : SeparableClosure (GenBr.genField A)) :
    thetaP1 j s σ x = sepP1 j s (σ ((sepP1 j s).symm x)) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  trGal_apply (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)
    (genEta (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_fst (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_snd (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)) σ x

/-- `Φ : Ω_genS(A¹) ≃ Ω_{η, A}`: `sepE` (SpInv) followed by `sepP1`. -/
def phiP1 : (genS (Polynomial k)).Ω ≃+* SeparableClosure (GenBr.genField A) :=
  (sepE (Polynomial k)).symm.trans (sepP1 j s)

/-- `Φ ∘ algebraMap : k[X] → Ω_{η, A}`. -/
def iotaF : Polynomial k →+* SeparableClosure (GenBr.genField A) :=
  (phiP1 j s : (genS (Polynomial k)).Ω →+* SeparableClosure (GenBr.genField A)).comp
    (algebraMap (Polynomial k) (genS (Polynomial k)).Ω)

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

theorem embC_coe (c : proChart A K R0) : (embC A K Ω R0 c : Ω) = emb A K Ω (c : maxUnram A K) := rfl

/-- `toPi1` on the pro-chart: `embC (toPi1 σ • c) = σ • embC c`. -/
theorem embC_toPi1 (σ : Ω ≃ₐ[κ] Ω) (c : proChart A K R0) :
    embC A K Ω R0 (toPi1 A K Ω κ σ • c) = σ • embC A K Ω R0 c :=
  Subtype.ext (emb_toPi1 A K Ω κ σ (c : maxUnram A K))

/-- **Stabilizers of `𝔓` restrict into the inertia of `P' = 𝔓 ∩ C`** when `B/𝔓` is the image of `R0`. -/
theorem toPi1_mem_inertia (PP : Ideal (integralClosure R0 Ω)) (σ : Ω ≃ₐ[κ] Ω) (hσ : σ • PP = PP)
    (hres : ∀ b : integralClosure R0 Ω, ∃ r : R0, b - algebraMap R0 (integralClosure R0 Ω) r ∈ PP) :
    toPi1 A K Ω κ σ ∈ (PP.comap (embC A K Ω R0)).inertia (Pi1 A K) := by
  refine AddSubgroup.mem_inertia.2 fun c => ?_
  show embC A K Ω R0 (toPi1 A K Ω κ σ • c - c) ∈ PP
  rw [map_sub, embC_toPi1]
  obtain ⟨r, hr⟩ := hres (embC A K Ω R0 c)
  have hfix : σ • algebraMap R0 (integralClosure R0 Ω) r = algebraMap R0 (integralClosure R0 Ω) r :=
    Subtype.ext (fix_R0 Ω κ R0 σ r)
  have h1 : σ • (embC A K Ω R0 c - algebraMap R0 (integralClosure R0 Ω) r) ∈ PP := by
    rw [← hσ]
    exact Ideal.smul_mem_pointwise_smul σ _ PP hr
  rw [smul_sub, hfix] at h1
  have := PP.sub_mem h1 hr
  rwa [sub_sub_sub_cancel_right] at this

section Lift

variable (h : Function.Surjective (algebraMap K κ))

theorem mem_Eκ (x : Ω) : x ∈ Eκ A K Ω κ h ↔ ∃ e, emb A K Ω e = x := Iff.rfl

theorem fixE_R0 (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) (r : R0) : τ (algebraMap R0 Ω r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 κ Ω, IsScalarTower.algebraMap_apply κ (Eκ A K Ω κ h) Ω, AlgEquiv.commutes]

instance smulComm_E : SMulCommClass (Ω ≃ₐ[Eκ A K Ω κ h] Ω) R0 Ω where
  smul_comm σ r x := by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul, fixE_R0 A K Ω κ R0 h σ r]

/-- `τ ∈ Gal(Ω/E_κ)` as an element of `Gal(Ω/κ)`. -/
abbrev resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) : Ω ≃ₐ[κ] Ω := τ.restrictScalars κ

theorem toPi1_resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) : toPi1 A K Ω κ (resκ A K Ω κ h τ) = 1 :=
  (toPi1_eq_one_iff A K Ω κ _).2 fun x => by
    have hx : emb A K Ω x ∈ Eκ A K Ω κ h := ⟨x, rfl⟩
    exact τ.commutes ⟨emb A K Ω x, hx⟩

/-- `C = proChart` as an algebra over which `B` lives, through `embC`. -/
abbrev algCB : Algebra (proChart A K R0) (integralClosure R0 Ω) := (embC A K Ω R0).toAlgebra

attribute [local instance high] algCB

/-- The scalar action of `C` on `B` (high priority: the generic `SMul` search on subalgebras times out). -/
abbrev smulCB : SMul (proChart A K R0) (integralClosure R0 Ω) := @Algebra.toSMul _ _ _ _ (algCB A K Ω R0)

attribute [local instance high] smulCB

theorem algebraMap_CB (c : proChart A K R0) :
    algebraMap (proChart A K R0) (integralClosure R0 Ω) c = embC A K Ω R0 c := rfl

instance smulCommCB : SMulCommClass (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (proChart A K R0) (integralClosure R0 Ω) where
  smul_comm τ c b := by
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def]
    show τ ((embC A K Ω R0 c : Ω) * (b : Ω)) = (embC A K Ω R0 c : Ω) * τ (b : Ω)
    rw [map_mul, embC_coe]
    have hx : emb A K Ω (c : maxUnram A K) ∈ Eκ A K Ω κ h := ⟨_, rfl⟩
    exact congrArg (· * τ (b : Ω)) (τ.commutes ⟨_, hx⟩)

variable [IsGalois κ Ω]

/-- **`B^{Gal(Ω/E_κ)} = C`**: infinite Galois theory (`InfiniteGalois.fixedField_fixingSubgroup`). -/
theorem isInvariant_CB : Algebra.IsInvariant (proChart A K R0) (integralClosure R0 Ω) (Ω ≃ₐ[Eκ A K Ω κ h] Ω) := by
  refine ⟨fun b hb => ?_⟩
  have hmem : (b : Ω) ∈ IntermediateField.fixedField (Eκ A K Ω κ h).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact congrArg Subtype.val (hb ((Eκ A K Ω κ h).fixingSubgroupEquiv ⟨σ, hσ⟩))
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
  obtain ⟨e, he⟩ := hmem
  have hint : IsIntegral R0 e := by
    have hb' : IsIntegral R0 (embR0 A K Ω R0 e) := he ▸ b.2
    exact (isIntegral_algHom_iff (embR0 A K Ω R0) (emb A K Ω).toRingHom.injective).1 hb'
  exact ⟨⟨e, hint⟩, Subtype.ext he⟩

attribute [local instance] isInvariant_CB

attribute [local instance] topB

instance contB : ContinuousSMul (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (integralClosure R0 Ω) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun b => ?_
  have e : (MulAction.stabilizer (Ω ≃ₐ[Eκ A K Ω κ h] Ω) b : Set (Ω ≃ₐ[Eκ A K Ω κ h] Ω)) =
      MulAction.stabilizer (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (b : Ω) := by
    ext τ
    exact ⟨fun hτ => congrArg Subtype.val hτ, fun hτ => Subtype.ext hτ⟩
  rw [e]
  exact stabilizer_isOpen_of_isIntegral (b : Ω)

theorem smul_resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) (J : Ideal (integralClosure R0 Ω)) : resκ A K Ω κ h τ • J = τ • J := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact Iff.rfl

omit [IsGalois κ Ω] in
theorem comap_smul (σ : Ω ≃ₐ[κ] Ω) (PP : Ideal (integralClosure R0 Ω)) :
    (σ • PP).comap (embC A K Ω R0) = toPi1 A K Ω κ σ • PP.comap (embC A K Ω R0) := by
  ext c
  rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_comap, ← map_inv, embC_toPi1]

include h in
/-- **Lifting**: every `g ∈ π₁` stabilizing `P' = 𝔓 ∩ C` is `toPi1 σ` for some `σ ∈ Gal(Ω/κ)` stabilizing `𝔓`. -/
theorem exists_lift_stab (PP : Ideal (integralClosure R0 Ω)) [PP.IsPrime] (g : Pi1 A K)
    (hg : g • PP.comap (embC A K Ω R0) = PP.comap (embC A K Ω R0)) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ • PP = PP ∧ toPi1 A K Ω κ σ = g := by
  obtain ⟨σ1, rfl⟩ := toPi1_surjective A K Ω κ h g
  have hQ : (σ1 • PP).IsPrime := Ideal.IsPrime.smul σ1
  have hPQ : (σ1 • PP).under (proChart A K R0) = PP.under (proChart A K R0) := by
    change (σ1 • PP).comap (embC A K Ω R0) = PP.comap (embC A K Ω R0)
    rw [comap_smul, hg]
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := proChart A K R0)
    (G := Ω ≃ₐ[Eκ A K Ω κ h] Ω) (σ1 • PP) PP hPQ
  refine ⟨resκ A K Ω κ h τ * σ1, ?_, ?_⟩
  · rw [mul_smul, smul_resκ, ← hτ]
  · rw [map_mul, toPi1_resκ, one_mul]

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

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- `Φ` as a `k[X]`-algebra isomorphism. -/
def phiA : (genS (Polynomial k)).Ω ≃ₐ[Polynomial k] SeparableClosure (GenBr.genField A) :=
  AlgEquiv.ofRingEquiv (f := phiP1 j s) hΦ

/-- `Φ` on the integral closures of `k[X]`. -/
def phiB : integralClosure (Polynomial k) (genS (Polynomial k)).Ω ≃ₐ[Polynomial k]
    integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
  (phiA j s hΦ).mapIntegralClosure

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

end Chain

section Gen

end Gen

section BC

end BC

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The specialization map `(j_* G)_s̄ ⟶ G_η̄`** (any `G`): transport to the chart point, `stkBC`, the
specialization `sheafFiber spEta` on the chart, and `genIso`. -/
def spHom (G : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≫
    (stkBC (p1Chart k s) j Λ G (p1Pt k s)).hom ≫
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
        ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
    (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom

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

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The germ-computable specialization map `(j_* G)_s̄ ⟶ G_η̄`**: as `spHom`, with the chart restriction done
by `resTrIso`. -/
def spHom' (G : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).inv ≫
    ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G) ≫
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
        ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
    (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end


