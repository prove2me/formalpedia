-- Prove2me | Definitions.hex_8a.hex_3c.Def_RPLib_FX_EtArtinVan_031
-- name    : RPLib_FX_EtArtinVan_031
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:12:13.059173+00:00
-- url     : https://prove2.me/theorems/8a3c0288-387d-595e-821b-f0f0eb9ab53b
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 031
-- statement:
--   File 031 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
--   * `S4.Def_RP_EtCompact_Step`: S4-EtCompact, part 59: the local step at a point (F7e4 of plan v5)
--   * `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_10.hex_c2.Def_RPLib_FX_EtArtinVan_030

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 031

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtSub`: S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point
* `S4.Def_RP_EtCompact_Step`: S4-EtCompact, part 59: the local step at a point (F7e4 of plan v5)
* `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_PtSub =====
section

/-!
# S4-EtCompact, A2: Galois cohomology of an open subgroup over a field point

`X ≅ Spec κ(x0)`, `H ≤ Gal x0` an open subgroup.

* `inj_extend`: for an injective sheaf `I`, the stalk `I_x̄` is injective among discrete Galois modules;
* **`coboundary_of_injective_sub`**: `H`-cocycles in `I_x̄` are coboundaries (co-induction `CoInd` + `inj_extend`);
* `PtH2Sub`, `ptH2Sub_of_hypL`: `H²(H, F_x̄) = 0` from `HypL ℓ (Gal x0)` (`hypL_subgroup`);
* **`coboundary_of_coker_sub`**: `H`-cocycles in `(I/F)_x̄` are coboundaries when `H²(H, F_x̄) = 0`;
* **`lift_fixed_sub`**: an `H`-fixed element of `(I/N)_x̄` lifts to an `H`-fixed element of `I_x̄` when
  `H¹(H, N_x̄) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSub

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **`I_x̄` is injective among discrete Galois modules** for an injective sheaf `I`. -/
theorem inj_extend (I : EtSh Λ X) [Injective I] {A B : Type u} [AddCommGroup A] [Module Λ A]
    [AddCommGroup B] [Module Λ B] {ρA : Representation Λ (Gal x0) A} {ρB : Representation Λ (Gal x0) B}
    (hA : IsDiscreteRep ρA) (hB : IsDiscreteRep ρB) (j : A →ₗ[Λ] B) (hj : Function.Injective j)
    (hjeq : ∀ σ, j ∘ₗ ρA σ = ρB σ ∘ₗ j) (f : A →ₗ[Λ] stalk Λ I x0)
    (hf : ∀ σ, f ∘ₗ ρA σ = galRep Λ I x0 σ ∘ₗ f) :
    ∃ g : B →ₗ[Λ] stalk Λ I x0, g ∘ₗ j = f ∧ ∀ σ, g ∘ₗ ρB σ = galRep Λ I x0 σ ∘ₗ g := by
  obtain ⟨EA, eA, heA⟩ := specField_essSurj x0 Λ ρA hA
  obtain ⟨EB, eB, heB⟩ := specField_essSurj x0 Λ ρB hB
  let jl : stalk Λ EA x0 →ₗ[Λ] stalk Λ EB x0 := eB.symm.toLinearMap ∘ₗ j ∘ₗ eA.toLinearMap
  have hjl : ∀ σ : Gal x0, jl ∘ₗ galRep Λ EA x0 σ = galRep Λ EB x0 σ ∘ₗ jl := fun σ =>
    LinearMap.ext fun v => by
      apply eB.injective
      show eB (eB.symm (j (eA (galRep Λ EA x0 σ v)))) = eB (galRep Λ EB x0 σ (eB.symm (j (eA v))))
      rw [heB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, heA]
      exact LinearMap.congr_fun (hjeq σ) (eA v)
  let fl : stalk Λ EA x0 →ₗ[Λ] stalk Λ I x0 := f ∘ₗ eA.toLinearMap
  have hfl : ∀ σ : Gal x0, fl ∘ₗ galRep Λ EA x0 σ = galRep Λ I x0 σ ∘ₗ fl := fun σ =>
    LinearMap.ext fun v => by
      show f (eA (galRep Λ EA x0 σ v)) = galRep Λ I x0 σ (f (eA v))
      rw [heA]
      exact LinearMap.congr_fun (hf σ) (eA v)
  let J : EA ⟶ EB := (specField_homEquiv x0 Λ EA EB).symm ⟨jl, hjl⟩
  have hJ : (((geomPtAt x0).stalkF Λ).map J).hom = jl :=
    congrArg Subtype.val ((specField_homEquiv x0 Λ EA EB).apply_symm_apply ⟨jl, hjl⟩)
  let F : EA ⟶ I := (specField_homEquiv x0 Λ EA I).symm ⟨fl, hfl⟩
  have hF : (((geomPtAt x0).stalkF Λ).map F).hom = fl :=
    congrArg Subtype.val ((specField_homEquiv x0 Λ EA I).apply_symm_apply ⟨fl, hfl⟩)
  have hmono : Mono J := by
    rw [mono_iff_stalk Λ J]
    intro x
    have := subsingleton_of_isIso x0
    rw [Subsingleton.elim x x0, ModuleCat.mono_iff_injective]
    show Function.Injective (((geomPtAt x0).stalkF Λ).map J).hom
    rw [hJ]
    exact eB.symm.injective.comp (hj.comp eA.injective)
  let r : EB ⟶ I := Injective.factorThru F J
  have hjr : J ≫ r = F := Injective.comp_factorThru F J
  refine ⟨(((geomPtAt x0).stalkF Λ).map r).hom ∘ₗ eB.symm.toLinearMap, ?_, fun σ => ?_⟩
  · refine LinearMap.ext fun a => ?_
    obtain ⟨v, rfl⟩ := eA.surjective a
    have h1 : (((geomPtAt x0).stalkF Λ).map (J ≫ r)).hom v = (((geomPtAt x0).stalkF Λ).map F).hom v := by
      rw [hjr]
    rw [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hJ, hF] at h1
    exact h1
  · refine LinearMap.ext fun b => ?_
    obtain ⟨w, rfl⟩ := eB.surjective b
    show (((geomPtAt x0).stalkF Λ).map r).hom (eB.symm (ρB σ (eB w))) =
      galRep Λ I x0 σ ((((geomPtAt x0).stalkF Λ).map r).hom (eB.symm (eB w)))
    rw [← heB, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (galRep_natural Λ r x0 σ) w

end RamanujanPetersson.EtCompact.PtSub

end

end

-- ===== S4.Def_RP_EtCompact_Step =====
section

/-!
# S4-EtCompact, part 59: the local step at a point (F7e4 of plan v5)

`A` a noetherian integrally closed domain, `g = gen A`, `ι : Ns ⟶ I`, `p : I ⟶ Q` on `Spec κ(η)` exact on stalks,
`c : g_* Q ⟶ C` epi killing `g_* p`, `b : Λ ⟶ C`.

* `eq_of_bot`: over a one-point `g^* Spec B`, two primes of `B` over `(0)` agree;
* **`exists_kill`**: the Kummer condition at one fibre point for elements `u i ∉ P₀` lifts `q` to `I` on an étale
  neighbourhood of `P₀`;
* **`gen_good`**: the generic point lies in `Good b`;
* **`exists_step`**: at `x = (π)`, a global `a : Λ ⟶ g_* Q` with `x ∈ Good (b - a ≫ c)` and `D(π) ⊆ Good (a ≫ c)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Step

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A]

variable {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} {ι : Ns ⟶ I} {p : I ⟶ Q}

/-- **Killing `q` near `P₀`.** -/
theorem exists_kill (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom)
    (hN' : ∀ (σ : Gal (x0 A)) (n : stalk Λ Ns (x0 A)),
      galRep Λ I (x0 A) σ ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom n) = (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    [Subsingleton ((etPull (gen A)).obj (specEt A B)).left] (P₀ : PrimeSpectrum B)
    (q : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B)))) {k : ℕ} (u : Fin k → B)
    (e : Fin k → stalk Λ Ns (x0 A)) (hu : ∀ i, u i ∉ P₀.asIdeal) (a₀ : Fib A B)
    (h₀ : KCe.KCAt A ι p hζ q u e a₀) :
    ∃ (V' : (Spec (CommRingCat.of A)).Etale) (G : V' ⟶ specEt A B) (w : V'.left), G.left w = P₀ ∧
      ∃ f : I.obj.obj (op ((etPull (gen A)).obj V')),
        (p.hom.app _).hom f = (Q.obj.map ((etPull (gen A)).map G).op).hom q := by
  have hkce := KCe.kc_of_one hex hι hN' hζ hζG q u e a₀ h₀
  have hh : (∏ i, u i) ∉ P₀.asIdeal := Submonoid.prod_mem P₀.asIdeal.primeCompl fun i _ => hu i
  let B' := Localization.Away (∏ i, u i)
  have hunit : ∀ i, IsUnit (algebraMap B B' (u i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd (algebraMap B B') (Finset.dvd_prod_of_mem u (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit (∏ i, u i))
  have hkc : KC A ι p hζ B' ((Q.obj.map ((etPull (gen A)).map
      (specEtMap (IsScalarTower.toAlgHom A B B'))).op).hom q) (fun i => (hunit i).unit) e :=
    KCe.kce_map hζ (IsScalarTower.toAlgHom A B B') q u e hkce
  obtain ⟨V', F, hF, f, hf⟩ := LT.exists_lift hex hdA hζ hζG k B' _ _ e hkc
  have hr := PrimeSpectrum.localization_away_comap_range B' (∏ i, u i)
  obtain ⟨c₀, hc₀⟩ : P₀ ∈ Set.range (PrimeSpectrum.comap (algebraMap B B')) := by
    rw [hr]
    exact hh
  obtain ⟨v', hv'⟩ := hF c₀
  refine ⟨V', F ≫ specEtMap (IsScalarTower.toAlgHom A B B'), v', ?_, f, ?_⟩
  · show (specEtMap (IsScalarTower.toAlgHom A B B')).left (F.left v') = P₀
    rw [hv']
    exact hc₀
  · rw [hf, Functor.map_comp, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **The generic point is good** for every `b`. -/
theorem gen_good (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Mono ι] [Epi p]
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C) [Epi c]
    (hc : (push (gen A) Λ).map p ≫ c = 0) (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C)
    (x : Spec (CommRingCat.of A)) (hx : x.asIdeal = ⊥) : x ∈ Supp.Good A b := by
  have hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ ι).1 inferInstance (x0 A))
  have hN' : ∀ (σ : Gal (x0 A)) (n : stalk Λ Ns (x0 A)), galRep Λ I (x0 A) σ
      ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom n) = (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n := by
    intro σ n
    have h1 := LinearMap.congr_fun (galRep_natural Λ ι (x0 A) σ) n
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hN]
  obtain ⟨B, _, _, _, P₀, hP₀, hsub, ⟨a₀⟩, hker, s, hs⟩ := Chart.exists_chart_sc A c b x
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B))),
      (c.hom.app (op (specEt A B))).hom s₀ = Supp.sc b (specEt A B) := ⟨s, hs⟩
  have hep : Epi (((geomPtAt (x0 A)).stalkF Λ).map p) := (epi_iff_stalk Λ p).1 inferInstance (x0 A)
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective _).1 hep
    (((geomPtAt (x0 A)).point.toPresheafFiber _ a₀ Q.obj).hom s₀)
  obtain ⟨k, γ, c', e, hγ0, hγd, hobs⟩ := KDecAt.exists_dec hex hι hN' hdA hζ hζG hd s₀ a₀ m hm
  have hP₀b : P₀.asIdeal.comap (algebraMap A B) = ⊥ := (congrArg PrimeSpectrum.asIdeal hP₀).trans hx
  have hkb : (RingHom.ker (phiB A a₀)).comap (algebraMap A B) = ⊥ := by
    ext z
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, Ideal.mem_bot]
    exact ⟨fun h => Chart.alg_injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have hPk := congrArg PrimeSpectrum.asIdeal (eq_of_bot P₀ ⟨_, RingHom.ker_isPrime (phiB A a₀)⟩ hP₀b hkb)
  have hu : ∀ i, c' i ∉ P₀.asIdeal := fun i h => by
    rw [hPk] at h
    exact hγ0 i ((pow_eq_zero_iff (NeZero.ne d)).1 ((hγd i).trans (RingHom.mem_ker.1 h)))
  obtain ⟨V', G, w, hw, f, hf⟩ := exists_kill hex hι hN' hdA hζ hζG P₀ s₀ c' e hu a₀ ⟨m, hm, γ, hγd, hobs⟩
  refine ⟨V', w, (congrArg (fun φ => φ w) (MorphismProperty.Over.w G)).symm.trans
    ((congrArg (fun z => (specEt A B).hom z) hw).trans hP₀), ?_⟩
  rw [← Supp.sc_map b G, ← hs₀]
  have h2 := congrArg (fun ψ => ψ.hom s₀) (c.hom.naturality G.op)
  simp only [ModuleCat.hom_comp] at h2
  refine h2.symm.trans ?_
  show (c.hom.app (op V')).hom ((Q.obj.map ((etPull (gen A)).map G).op).hom s₀) = 0
  rw [← hf]
  refine (congrArg (fun ψ => (ψ.hom.app (op V')).hom f) hc).trans ?_
  simp
  rfl

end RamanujanPetersson.EtCompact.Step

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

end LerayG

open RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **`H²(X, g_*N) = 0`** when `H²(Y, -) = 0` and every global section of `R¹g_* N` lifts to `g_*(I/N)`. -/
theorem H_push_two_eq_zero' (hη : ∀ (M : EtSh Λ Y) (e : H Λ M 2), e = 0) (N : EtSh Λ Y)
    (hs : ∀ b : unitSh Λ X ⟶ R1 g Λ N,
      ∃ a : unitSh Λ X ⟶ (push g Λ).obj (Qt Λ N), a ≫ cokernel.π (LerayG.pushπ (push g Λ) N) = b)
    (e : H Λ ((push g Λ).obj N) 2) : e = 0 := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.H_push_two_eq_zero' (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) hη N hs e

end RamanujanPetersson.EtCompact

end

end


