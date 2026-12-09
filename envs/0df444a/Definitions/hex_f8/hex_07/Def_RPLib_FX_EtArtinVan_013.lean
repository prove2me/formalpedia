-- Prove2me | Definitions.hex_f8.hex_07.Def_RPLib_FX_EtArtinVan_013
-- name    : RPLib_FX_EtArtinVan_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:05:12.051065+00:00
-- url     : https://prove2.me/theorems/f807b392-1ba5-551f-a902-7dddae71bc0c
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 013
-- statement:
--   File 013 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
--   * `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_GenUniq`: S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs
--   * `S4.Def_RP_EtSheaves_ChartSch`: S4-EtSheaves, O10f part e2: charts for lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
--   * `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--   * `S4.Def_RP_EtArtinVan_Desc5`: S4-EtArtinVan, part `Desc5`: the class group of `integralClosure k[X] L` is `l`-divisible
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f4.hex_8b.Def_RPLib_FX_EtArtinVan_012

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 013

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_FVRes`: S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse
* `S4.Def_RP_EtSheaves_StalkFV`: S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`
* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_GenUniq`: S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs
* `S4.Def_RP_EtSheaves_ChartSch`: S4-EtSheaves, O10f part e2: charts for lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_CechSky`: S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)
* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_Chart`: S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)
* `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
* `S4.Def_RP_EtArtinVan_Desc5`: S4-EtArtinVan, part `Desc5`: the class group of `integralClosure k[X] L` is `l`-divisible
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_FVRes =====
section

/-!
# S4-EtSheaves, part O10d-2(iii): `F_V` becomes constant on the Galois cover, so it is lisse

For `T` etale over `Y`, restriction along the section `ι 1` is an isomorphism `F_V(T) ≅ V_X(T)` (`eT`: a section of
`F_V` is determined by `s(1)`, and `τ ↦ ρ(τ⁻¹) v` glues to a section of `F_V`, `glueV`). These are natural in `T`, so
`π^* F_V ≅ π^* V_X ≅ V_Y` (`resIso`, `pullIso`), and `F_V` is lisse for finite `V` since `π` is surjective
(`isLisse_FV`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ] {V : Type}
  [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

/-- **`F_V(T) ≅ V_X(T)`** for `T` etale over `Y`: restriction along `ι 1`. -/
def eT (T : (SY C).Etale) : (FV C Λ ρ).obj.obj (op (tx T)) ≃ₗ[Λ] (VX A Λ V).obj.obj (op (tx T)) where
  toFun s := ((VX A Λ V).obj.map (sec T 1).op).hom s.1
  map_add' s t := map_add _ s.1 t.1
  map_smul' c s := map_smul _ c s.1
  invFun v := ⟨glueV Λ ρ T v, glueV_mem Λ ρ T v⟩
  left_inv s := Subtype.ext ((secMap_bijective Λ (VX A Λ V) T).1 (funext fun τ => by
    change ((VX A Λ V).obj.map (sec T τ).op).hom (glueV Λ ρ T _) =
      ((VX A Λ V).obj.map (sec T τ).op).hom s.1
    rw [sec_glueV]
    have h := (mem_FV_iff Λ ρ T s.1).1 s.2 τ 1
    rw [one_mul] at h
    exact h.symm))
  right_inv v := by
    change ((VX A Λ V).obj.map (sec T 1).op).hom (glueV Λ ρ T v) = v
    rw [sec_glueV, th_app_one]

theorem eT_apply (T : (SY C).Etale) (s : (FV C Λ ρ).obj.obj (op (tx T))) :
    eT Λ ρ T s = ((VX A Λ V).obj.map (sec T 1).op).hom s.1 := rfl

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_StalkFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-b): the stalk of `F_V` is `V`, with the Galois action through `ρ`

For a geometric point `t` of `Y = Spec B`, the stalk of `F_V` at `t ≫ π` is `V` (`stalkFV`: restriction to `Y`
(`resFibIso`), `F_V|_Y ≅ V_X|_Y` (`resIso`), constant stalks). Its inverse sends `v` to the germ of the section
`unitFV v` of `F_V` over `Y` (`stalkFV_inv`). The element `g ∈ G` acting on `Y` over `X` moves `unitFV v` to
`unitFV (ρ g v)` (`map_actE_unitFV`), so an automorphism `τ` of `Spec Ω` over `X` with `τ ≫ t = t ≫ g_Y` acts on the
stalk by `ρ g` (`stalkAut_stalkFV_inv`). Every such `τ` determines a unique `g` (`existsUnique_act`, trivial inertia),
`actOf`, multiplicative in `τ` (`actOf_comp`), and `τ` acts on the stalk by `ρ (actOf τ)` (`stalkAut_stalkFV`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ] {V : Type}
  [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

/-- The section of `F_V` over `Y` corresponding to `v` (constant on `Y`). -/
def unitFV (v : V) : (FV C Λ ρ).obj.obj (op (tx (etId (SY C)))) :=
  (eT Λ ρ (etId (SY C))).symm ((constUnit (ModuleCat.of Λ V) (tx (etId (SY C)))).hom v)

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GalFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`

Every geometric point `s` of `X = Spec A` lifts to `Y = Spec B` (`exists_lift`); for a lift `l`, the stalk of `F_V`
at `s` is `V` (`stalkFVAt`), an automorphism `τ` of `Spec Ω` over `X` moves `l` by a unique `actOfL τ ∈ G`
(`actOfL_eq_iff`, multiplicative: `actOfL_comp`) and acts on the stalk by `ρ (actOfL τ)` (`stalkAut_stalkFVAt`).
At `x̄ = geomPtAt x` this gives a hom `galFV : Gal(κ(x)^sep/κ(x)) →* G` with open kernel (`isOpen_ker_galFV`, via
the regular representation and discreteness of stalks), and the Galois representation on `(F_V)_x̄` is
`ρ ∘ galFV` (`galRep_FV`, `stalkFVAt_galRep`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

section Act

variable (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C)

theorem actOfL_spec (hl : l ≫ pr C = s.pt) (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) :
    τ ≫ l = l ≫ act C (actOfL s l hl τ hτ) :=
  actOf_spec (liftPt s l) τ (liftPt_comp s l hl τ hτ)

end Act

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GenUniq =====
section

/-!
# S4-EtSheaves, O10f part b: sections of a locally constant sheaf are determined by their generic germs

Let `x0 : X` lie in every nonempty open subset of `X` (a generic point) and `G` be a locally constant etale sheaf on
`X`. A section `d ∈ G(W)` over an etale `W → X` whose germs at all lifts of the geometric point `geomPtAt x0` vanish is
zero (`eq_zero_of_germ`); hence two sections with the same generic germs are equal (`eq_of_germ`).

Proof: near any `w ∈ W` take a chart `U → X` trivialising `G`, `G|_U ≅ M_U`; on `W ×_X U` the section `d` becomes a
section of the constant sheaf `M`, which is locally (on some `V1 ∋` a point over `w`) a constant `n ∈ M`. The image of
`V1` in `X` is a nonempty open, so it meets `x0`; the germ of `d` at a lift of `geomPtAt x0` through `V1` is `n`, so
`n = 0`. Thus `d` vanishes on a covering of `W`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace GenUniq

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X)

/-- **Generic germs detect zero**: a section of a locally constant sheaf whose germs at all lifts of the generic
geometric point vanish is zero. -/
theorem eq_zero_of_germ (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) {G : EtSh Λ X}
    (hG : IsLocConst Λ G) (W : X.Etale) (d : G.obj.obj (op W))
    (h : ∀ a : (geomPtAt x0).point.fiber.obj W, ((geomPtAt x0).point.toPresheafFiber W a G.obj).hom d = 0) :
    d = 0 := by
  let R : Sieve W :=
    { arrows := fun _ f => (G.obj.map f.op).hom d = 0
      downward_closed := fun {_ _} {f} (hf : (G.obj.map f.op).hom d = 0) g => by
        show (G.obj.map (g ≫ f).op).hom d = 0
        exact (map_map_apply G f g d).symm.trans ((congrArg (G.obj.map g.op).hom hf).trans (map_zero _)) }
  have hR : R ∈ X.smallEtaleTopology W :=
    (mem_smallEtale_iff W R).2 fun w => exists_zero_nbhd x0 hgen hG W d h w
  exact sep_eq G R hR d 0 fun _ f (hf : (G.obj.map f.op).hom d = 0) => hf.trans (map_zero _).symm

end GenUniq

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_ChartSch =====
section

/-!
# S4-EtSheaves, O10f part e2: charts for lisse sheaves on `Spec A`

Let `A` be a noetherian integrally closed domain and `G` a lisse etale sheaf on `Spec A`. Then `G` has charts at the
generic point (`hChart`): every point `u` of every etale `U → Spec A` has an etale neighbourhood `T → Spec A` over `U`
on which `G` is constant and which has at most one point over the generic point.

Proof: take a trivialising `U₁ → Spec A` for `G` at the image of `u`, a point `p` of `U ×_{Spec A} U₁` over `u`, an
affine open `Spec R ⊆ U ×_{Spec A} U₁` around `p` (`R` is etale over `A`), and the localisation
`Spec (R_{f₀})_{f₁} ⊆ Spec R` of `ChartAlg.exists_chartAlg` (`chart_of` assembles the chart).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace ChartSch

section Abstract

end Abstract

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on `Spec A` have charts at the generic point.** -/
theorem hChart (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    FullAbs.HChart (GenBr.genPt A) G := by
  intro U u
  have : Etale U.hom := U.prop
  obtain ⟨U₁, v₁, hv₁, M, -, ⟨e⟩⟩ := hG (U.hom u)
  have : Etale U₁.hom := U₁.prop
  obtain ⟨p, hp₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := U₁.hom) u v₁ hv₁.symm
  let 𝒱 := (pullback U.hom U₁.hom).affineOpenCover
  obtain ⟨q, hq⟩ := 𝒱.covers p
  let b1 := 𝒱.f (𝒱.idx p)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (b1 ≫ pullback.snd U.hom U₁.hom ≫ U₁.hom)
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
      U₁.hom (pullback.snd U.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w)))) =
      Spec.map ψ (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w)) := by
    intro w
    rw [hψ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  refine ChartSch.chart_of (GenBr.genPt A) u
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀))) ≫ b1) M e P₀ ?_ ?_
  · have h1 : pullback.fst U.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀))) = u :=
      ((congrArg (pullback.fst U.hom U₁.hom) (congrArg b1 hin)).trans
        (congrArg (pullback.fst U.hom U₁.hom) hq)).trans hp₁
    exact h1
  · intro w₁ w₂ h₁ h₂
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₁ h₂
    have e₁ := congrArg PrimeSpectrum.asIdeal ((key w₁).symm.trans h₁)
    have e₂ := congrArg PrimeSpectrum.asIdeal ((key w₂).symm.trans h₂)
    exact huniq w₁ w₂ e₁ e₂

end Spec

end ChartSch

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_CechSky =====
section

/-!
# S4-EtCompact: Cech complexes of skyscraper sheaves and of products of them (O8c (B), file C2a)

* `Cech.ExtraCodeg.ofIso`, `Cech.ExtraCodeg.ofPi`: extra codegeneracies transport along isomorphisms of
  cosimplicial modules and pass to products.
* `Cech.fiber_map_surjective`: a point of a site is surjective on fibres along a covering arrow.
* `Cech.skyCodeg`: for a point `Φ` and an arrow `f` with a section of `Φ.fiber.map f`, the Cech cosimplicial module
  `n ↦ (Φ.skyscraperPresheaf M)(N_n)` of `f` has extra codegeneracies.
* **`Cech.godCodeg`, `Cech.god_cech_exactAt`**: for a covering arrow `f` and any family of points, the Cech complex
  of `f` with values in the product sheaf `∏ᵢ (Φ i).skyscraperSheaf (M i)` is exact in degrees `≥ 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe v u w w'

section Transfer

end Transfer

section Sky

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasFiniteWidePullbacks C] [LocallySmall.{w} C] (Φ : GrothendieckTopology.Point.{w} J) {Λ : Type w'} [CommRing Λ] (M : ModuleCat.{w} Λ)
  {V W : C} (f : V ⟶ W)

variable {ι : Type w} (Φs : ι → GrothendieckTopology.Point.{w} J) (Ms : ι → ModuleCat.{w} Λ)

/-- Extra codegeneracies of the Cech cosimplicial module of the product sheaf, along a covering arrow. -/
def godCodeg (hf : Sieve.ofArrows _ (fun _ : Unit => f) ∈ J W) :
    ExtraCodeg ((Arrow.mk f).cechNerve.rightOp ⋙ (∏ᶜ fun i => (Φs i).skyscraperSheaf (Ms i)).obj) :=
  ExtraCodeg.ofIso (godCechIso f Φs Ms) (ExtraCodeg.ofPi _ fun i =>
    skyCodeg (Φs i) (Ms i) f (fun w => (fiber_map_surjective (Φs i) f hf w).choose)
      (fun w => (fiber_map_surjective (Φs i) f hf w).choose_spec))

end Sky

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_LerayG =====
section

/-!
# S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)

Generic part (`LerayG`): `adj : L ⊣ R` between abelian categories, `L` preserving monomorphisms, `eAB : L A ≅ B`.
For `N : D` with injective presentation `N ↪ I ↠ Qt N`:
* `R1 R N := coker(R I → R (Qt N))` (`= R¹R N`), short exact `presA : 0 → R N → R I → C → 0` and
  `presB : 0 → C → R (Qt N) → R1 → 0`;
* `lift_push`: lifting `A`-sections along `R φ` from lifting `B`-sections along `φ`.
Under `hη : Ext²(B, -) = 0` and `hR : R1 R (Qt M) = 0` for all `M` (`R²R = 0`):
* **`H_push_Qt_eq_zero`**: `Ext^(m+1)(A, R (Qt M)) = 0`;
* **`H_push_eq_zero_of_R1`**: `Ext^(n+3)(A, R N) = 0` if `Ext^(n+1)(A, R1 R N) = 0`;
* **`H_push_two_eq_zero`**: `Ext²(A, R N) = 0` if every `A`-section of `R1 R N` lifts to `R (Qt N)`.
Specialised to `pull g ⊣ push g`, `A = Λ_X`, `B = Λ_Y` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

variable [R.PreservesZeroMorphisms]

include adj in
theorem presA_shortExact (N : D) : (presA R N).ShortExact where
  exact := by
    let φ : presA R N ⟶ presI R N :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := Abelian.image.ι (pushπ R N)
        comm₁₂ := by simp
        comm₂₃ := by
          show 𝟙 _ ≫ pushπ R N = Abelian.factorThruImage (pushπ R N) ≫ Abelian.image.ι (pushπ R N)
          rw [Abelian.image.fac, Category.id_comp] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (presI_exact adj N)
  mono_f := by
    have := plim adj
    exact R.map_mono _

variable [L.PreservesMonomorphisms]

variable {A : C} {B : D} (eAB : L.obj A ≅ B)

variable [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **`Ext^(m+1)(A, R (I/M)) = 0`** under `Ext²(B, -) = 0` and `R²R = 0`. -/
theorem H_push_Qt_eq_zero (hη : ∀ (M : D) (e : Ext.{w} B M 2), e = 0)
    (hR : ∀ M : D, IsZero (R1 R (Qt M))) :
    ∀ (m : ℕ) (M : D) (e : Ext.{w} A (R.obj (Qt M)) (m + 1)), e = 0 := by
  intro m
  induction m with
  | zero =>
    intro M e
    have hS := push_injPres_shortExact adj (Qt M) (hR M)
    have : Injective (presI R (Qt M)).X₂ := injective_push adj (Injective.under (Qt M))
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _)
      (show 0 + 1 = 0 + 1 from rfl)
    obtain ⟨a, ha⟩ := lift_push adj eAB (cokernel.π (Injective.ι (Qt M)))
      (lift_of_ext_one B (injPres_shortExact (Qt M)) (H_Qt_one_eq_zero hη M)) (Ext.homEquiv₀ x₃)
    have hx : x₃ = (Ext.mk₀ a).comp (Ext.mk₀ (R.map (cokernel.π (Injective.ι (Qt M))))) (zero_add 0) := by
      rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_homEquiv₀_apply]
    have hc : (Ext.mk₀ (R.map (cokernel.π (Injective.ι (Qt M))))).comp hS.extClass (zero_add 1) = 0 :=
      hS.comp_extClass
    rw [hx, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero]
  | succ m ih =>
    intro M e
    have hS := push_injPres_shortExact adj (Qt M) (hR M)
    have : Injective (presI R (Qt M)).X₂ := injective_push adj (Injective.under (Qt M))
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _)
      (show m + 1 + 1 = m + 1 + 1 from rfl)
    rw [ih (Qt M) x₃, Ext.zero_comp]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Chart =====
section

/-!
# S4-EtCompact, part 55: affine charts with one generic point (F7d of plan v5)

`A` a noetherian integrally closed domain.

* **`exists_chart`**: every point of an étale `V ⟶ Spec A` is hit by `specEt A B ⟶ V` with at most one prime of `B`
  over `(0)` (`ChartAlg.exists_chartAlg` on an affine refinement);
* `subsingleton_pull` (then `g^* Spec B` has one point), `exists_prime_le` (going-down), `nonempty_fib`, `ker_le`
  (`ker φ_a ⊆ P₀` for every fibre point `a` and every prime `P₀`), `alg_injective`;
* **`exists_chart_sc`**: for `φ : G ⟶ C` epi and `b : Λ ⟶ C`, a chart `B` at `x` with a prime `P₀` over `x` on which
  `b(1)` lifts to `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Chart

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A]

section B

end B

variable (A) [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **Charts with one generic point.** -/
theorem exists_chart (V : (Spec (CommRingCat.of A)).Etale) (v : V.left) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (F : specEt A B ⟶ V)
      (P₀ : PrimeSpectrum B), F.left P₀ = v ∧
      ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
        P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂ := by
  obtain ⟨R, _, _, _, F, r, hr⟩ := Supp.exists_affine A V v
  let r' : PrimeSpectrum R := r
  have : r'.asIdeal.IsPrime := r'.isPrime
  obtain ⟨f₀, f₁, P₀, hP₀, huniq⟩ := ChartAlg.exists_chartAlg (A := A) (R := R) r'.asIdeal
  have key : ∀ P : Ideal (Localization.Away f₁),
      ((P.comap (algebraMap (Localization.Away f₀) (Localization.Away f₁))).comap
        (algebraMap R (Localization.Away f₀))).comap (algebraMap A R) =
      P.comap (algebraMap A (Localization.Away f₁)) := by
    intro P
    rw [Ideal.comap_comap, Ideal.comap_comap,
      IsScalarTower.algebraMap_eq A (Localization.Away f₀) (Localization.Away f₁),
      IsScalarTower.algebraMap_eq A R (Localization.Away f₀)]
  refine ⟨Localization.Away f₁, inferInstance, inferInstance, inferInstance,
    specEtMap (IsScalarTower.toAlgHom A (Localization.Away f₀) (Localization.Away f₁)) ≫
      specEtMap (IsScalarTower.toAlgHom A R (Localization.Away f₀)) ≫ F, P₀, ?_, ?_⟩
  · have hq : PrimeSpectrum.comap (algebraMap R (Localization.Away f₀))
        (PrimeSpectrum.comap (algebraMap (Localization.Away f₀) (Localization.Away f₁)) P₀) = r' :=
      PrimeSpectrum.ext hP₀
    exact (congrArg (fun z => F.left z) hq).trans hr
  · intro P₁ P₂ h₁ h₂
    exact huniq P₁ P₂ ((key _).trans h₁) ((key _).trans h₂)

end RamanujanPetersson.EtCompact.Chart

end

end

-- ===== S4.Def_RP_EtCompact_LerayG2 =====
section

/-!
# S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`):
* **`H_push_one_eq_zero`**: `Ext¹(A, R F) = 0` when `Ext¹(B, F) = 0` (the edge `H¹(X, g_*F) ↪ H¹(Y, F)`);
* **`H_push_two_eq_zero'`**: `Ext²(A, R N) = 0` when `Ext²(B, -) = 0` and every `A`-section of `R¹R N` lifts to
  `R (I/N)` (no `R²R = 0` needed);
* **`H_push_three_eq_zero`**: `Ext³(A, R N) = 0` when moreover `Ext¹(A, R¹R N) = 0` and the sections of
  `R¹R (I/N)` lift.
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **`Ext¹(A, R F) = 0`** when `Ext¹(B, F) = 0`. -/
theorem H_push_one_eq_zero (F : D) (h1 : ∀ e : Ext.{w} B F 1, e = 0) (e : Ext.{w} A (R.obj F) 1) :
    e = 0 := by
  have : Injective (presA R F).X₂ := injective_push adj (Injective.under F)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj F) e
    (Ext.eq_zero_of_injective _) (show 0 + 1 = 1 from rfl)
  obtain ⟨a, ha⟩ := lift_push adj eAB (cokernel.π (Injective.ι F))
    (lift_of_ext_one B (injPres_shortExact F) h1) (Ext.homEquiv₀ x₃ ≫ Abelian.image.ι (pushπ R F))
  have ha' : a ≫ Abelian.factorThruImage (pushπ R F) = Ext.homEquiv₀ x₃ := by
    rw [← cancel_mono (Abelian.image.ι (pushπ R F)), Category.assoc, Abelian.image.fac]
    exact ha
  have hx : x₃ = (Ext.mk₀ a).comp (Ext.mk₀ (Abelian.factorThruImage (pushπ R F))) (zero_add 0) := by
    rw [Ext.mk₀_comp_mk₀, ha', Ext.mk₀_homEquiv₀_apply]
  have hc : (Ext.mk₀ (Abelian.factorThruImage (pushπ R F))).comp (presA_shortExact adj F).extClass
      (zero_add 1) = 0 := (presA_shortExact adj F).comp_extClass
  rw [hx, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CurveHn =====
section

/-!
# S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)

* `gal_closed`: closed points of a finite type `k`-algebra (`k` algebraically closed) have trivial Galois groups
  (Mathlib `residueFieldIsoBase`);
* **`H_add_three_eq_zero`**: `H^(n+3)(Spec A, Λ) = 0` for a noetherian integrally closed domain of dimension `≤ 1`
  with `H²(η, -) = 0`, `R²g_* = 0` and Galois-trivial closed points (`R1Gen.H_push_gen_eq_zero` +
  `SgUnit.unitIsoPush`);
* **`A1.H_add_three_eq_zero`**, **`Gm.H_add_three_eq_zero`**: the hypotheses hold for `k[X]`, `k[X]_X` (Tsen +
  `R2Gen.isZero_R1_qt_of_C1`);
* **`P1.H_add_three_eq_zero`**: `H^(n+3)(P¹, Λ) = 0` (`P1.subsingleton_h_add_three`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

section Closed

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

include k

/-- Closed points of `Spec A`, `A` of finite type over `k = k̄`, have trivial Galois groups. -/
theorem gal_closed (y : Spec (CommRingCat.of A)) (hy : IsClosed ({y} : Set (Spec (CommRingCat.of A)))) :
    Subsingleton (Gal y) := by
  have := isAlgClosed_residue k A y hy
  exact gal_subsingleton y

end Closed

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

instance isIso_indMap : IsIso (indMap (C := C) (V := V) Λ) := by
  have : ∀ U : ((SX A).Etale)ᵒᵖ, IsIso ((indMap (C := C) (V := V) Λ).hom.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (indMap_bijective Λ U.unop)
  have : IsIso (indMap (C := C) (V := V) Λ).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf _ _).map (indMap (C := C) (V := V) Λ)) := by assumption
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- **`F_{Ind V} ≅ SV = π_* π^* V_X`.** -/
def indIso : FV C Λ (indRep (C := C) (V := V) Λ) ≅ SV C Λ V := asIso (indMap Λ)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover

`C` a Galois cover `π : Y = Spec B → X = Spec A` with group `G`.

* `prEt C`: `π` as an etale `X`-scheme; **`card_fiber`**: every geometric fibre of `π` has `|G|` points;
* `push_pr_preservesFiniteColimits`: `π_*` is exact;
* `svIso : SV ≅ π_* π^* V_X` (definitional), `resVX : π^* V_X ≅ V_Y`.
`finH` (`H^n(X, π_* G) ≃ H^n(Y, G)`) is in `FinH2`, `svH` (`H^n(X, SV) ≃ H^n(Y, V_Y)`) in `FinH3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- **Geometric fibres of `π` have `|G|` points.** -/
theorem card_fiber (y : SX A) : Nat.card ((geomPtAt y).point.fiber.obj (prEt C)) = Nat.card C.G := by
  obtain ⟨l, hl⟩ := exists_lift (C := C) (geomPtAt y)
  exact (Nat.card_congr (Equiv.ofBijective _ (fibAct_bijective C y l hl))).symm

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc5 =====
section

/-!
# S4-EtArtinVan, part `Desc5`: the class group of `integralClosure k[X] L` is `l`-divisible

`comp_eq`: `eLF` intertwines `k[X] → L` with `k̄[X] → F̄` along `mapEquiv sigmaK`;
**`classGroup_div`**: for `k = k̄` algebraic over a finite field, `L / k(X)` finite separable inside
`Ω = (k(X))^alg` and `l ≠ char k`, every class of `ClassGroup (integralClosure k[X] L)` is an `l`-th power.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem comp_eq (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (hL : L = (RatFunc k)⟮α⟯) :
    (algebraMap (JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)))[X]
        (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)))).comp
      (mapEquiv (sigmaK (Fp := Fp) E α)).toRingHom =
    (eLF (Fp := Fp) E α L hL).toRingHom.comp (algebraMap k[X] L) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · apply Subtype.ext
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, mapEquiv_apply, map_C]
    rw [JacFrob.algebraMap_polyK, aeval_C, JacFrob.coe_algebraMap_kF, coe_sigmaK (Fp := Fp) E α, coe_eLF (Fp := Fp) E α L hL, coe_algebraMap_L,
      algebraMap_poly_eq_aeval, aeval_C]
  · apply Subtype.ext
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, mapEquiv_apply, map_X]
    rw [coe_X (Fp := Fp) E α, coe_eLF (Fp := Fp) E α L hL, coe_algebraMap_L, algebraMap_poly_eq_aeval, aeval_X]

end Final

end Main

/-- **Class-group divisibility over `k̄`**: for `k = k̄` algebraic over a finite field `Fp`, `L / k(X)` finite
separable inside `Ω = (k(X))^alg` and `l ≠ char k`, every ideal class of `k[X]`'s integral closure in `L`
is an `l`-th power. -/
theorem classGroup_div (Fp : Type) [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
    [Algebra.IsAlgebraic Fp k] (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)))
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (c : ClassGroup (integralClosure k[X] L)) : ∃ c', c' ^ l = c := by
  obtain ⟨E, α, hE, ⟨f0, hmon, hsep0, heval⟩, hL⟩ := exists_desc (Fp := Fp) L
  haveI : Finite E := Module.finite_of_finite Fp
  letI : Fintype E := Fintype.ofFinite E
  letI : DecidableEq (RatFunc E) := Classical.decEq _
  have hint : IsIntegral (RatFunc E) α := ⟨f0, hmon, heval⟩
  have hsepα : IsSeparable (RatFunc E) α := hsep0.of_dvd (minpoly.dvd _ _ heval)
  haveI := functionField_Fun E hint
  haveI := isSeparable_Fun E hsepα
  exact ClDiv.classGroup_pow_surj_of_ringEquiv
    (integralClosureEquiv (mapEquiv (sigmaK (Fp := Fp) E α)) (eLF (Fp := Fp) E α L hL)
      (comp_eq (Fp := Fp) E α L hL)).symm (classGroup_fbar E α l hl) c

end RamanujanPetersson.EtArtinVan.Desc


end


