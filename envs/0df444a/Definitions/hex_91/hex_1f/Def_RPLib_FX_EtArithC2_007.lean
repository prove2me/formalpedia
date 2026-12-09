-- Prove2me | Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
-- name    : RPLib_FX_EtArithC2_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:17:17.835919+00:00
-- url     : https://prove2.me/theorems/911f539f-3ba6-53b6-a345-735d84ec53c0
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 007
-- statement:
--   File 007 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLpsi_PtAut`: S4-EtLpsi, part 2: stalks of a pullback are equivariant
--   * `S4.Def_RP_Lefschetz_TwistCount`: S4-Lefschetz, L6a: the Lefschetz trace formula mod `l^n` on the cone complex, as a sum over points
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtPi1Punct_Fg`: S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`
--   * `S4.Def_RP_EtPi1Punct_RfL`: S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_EtPi1Punct_CmpG`: S4-EtPi1Punct (a): `cmpG : π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)` and the field identification `iotaG`
--   * `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
--   * `S4.Def_RP_Lefschetz_OCone`: S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)
--   * `S4.Def_RP_EtArith_C2_RfU`: S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtSum`: S4-EtArith-C2 T3d: the Lefschetz point sum of `ρ_G` on `A¹`
--   * `S4.Def_RP_EtArith_C2_LevH`: S4-EtArith-C2 T5 (level): the cone terms are free, and `H²_c = 0` gives `- Tr(frob^m | H¹_c)`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_bc.hex_91.Def_RPLib_FX_Lisse2D_080

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 007

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLpsi_PtAut`: S4-EtLpsi, part 2: stalks of a pullback are equivariant
* `S4.Def_RP_Lefschetz_TwistCount`: S4-Lefschetz, L6a: the Lefschetz trace formula mod `l^n` on the cone complex, as a sum over points
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtPi1Punct_Fg`: S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`
* `S4.Def_RP_EtPi1Punct_RfL`: S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_EtPi1Punct_CmpG`: S4-EtPi1Punct (a): `cmpG : π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)` and the field identification `iotaG`
* `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
* `S4.Def_RP_Lefschetz_OCone`: S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)
* `S4.Def_RP_EtArith_C2_RfU`: S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtSum`: S4-EtArith-C2 T3d: the Lefschetz point sum of `ρ_G` on `A¹`
* `S4.Def_RP_EtArith_C2_LevH`: S4-EtArith-C2 T5 (level): the cone terms are free, and `H²_c = 0` gives `- Tr(frob^m | H¹_c)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLpsi_PtAut =====
section

/-!
# S4-EtLpsi, part 2: stalks of a pullback are equivariant

For `f : X ⟶ Y`, a geometric point `s` of `X` and an automorphism `τ` of `Spec Ω` over `X` (hence over `Y` through
`s ≫ f`), the stalk isomorphism `pullStalkIso : (f^*F)_s ≅ F_(s ≫ f)` intertwines the two actions of `τ`
(**`stalkAut_pullStalkIso`**). Proof: on fibres, `fiberMapIso` is the adjunction bijection of
`Over.map f ⊣ Over.pullback f`, natural in the source (`fiberMapIso_hom_autHom`); on germs, `pullStalkIso_germ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

/-- **`pullStalkIso` is equivariant** (morphism form). -/
theorem stalkAut_pullStalkIso {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (F : EtSh Λ Y) :
    (s.stalkAut Λ τ hτ).app ((pull f Λ).obj F) ≫ (pullStalkIso f Λ s).hom.app F =
      (pullStalkIso f Λ s).hom.app F ≫ ((s.map f).stalkAut Λ τ (map_aut f s hτ)).app F :=
  ModuleCat.hom_ext (LinearMap.ext fun x => stalkAut_pullStalkIso_apply f s hτ F x)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_Lefschetz_TwistCount =====
section

/-!
# S4-Lefschetz, L6a: the Lefschetz trace formula mod `l^n` on the cone complex, as a sum over points

* `ptCount_eq_card`, `sum_class_ptCount`: `Σ_c L(c) χ(c) = Σ_{u ∈ S} χ([g u])` when `L([γ]) = #{u ∈ S | g u ~ γ}`;
* **`lefschetz_twist`**: for a lisse `τ : Gf → GL(M)` over `ℤ/l^n` (through `π : π₁(U) → Gf`),
  `Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_{u ∈ U(F_{q^m})} Tr(τ(π F_u)⁻¹ | M)`, with `F` the geometric
  Frobenius `φ⁻¹` on the cone complex `K(M)` and `F_u` (arithmetic) Frobenius elements at the `F_{q^m}`-points `u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings

section Gen

theorem ptCount_eq_card {X G : Type} [Group G] [DecidableEq (ConjClasses G)] (S : Finset X) (g : X → G) (γ : G) :
    ptCount S g γ = (S.filter fun u => ConjClasses.mk (g u) = ConjClasses.mk γ).card := by
  unfold ptCount
  congr 1
  ext u
  simp only [Finset.mem_filter, ConjClasses.mk_eq_mk_iff_isConj]

/-- **Class sums to point sums.** -/
theorem sum_class_ptCount {Λ : Type} [CommRing Λ] {G : Type} [Group G] [Fintype (ConjClasses G)] {X : Type}
    (S : Finset X) (g : X → G) (L : ConjClasses G → Λ) (hL : ∀ γ, L (ConjClasses.mk γ) = (ptCount S g γ : Λ))
    (χ : ConjClasses G → Λ) :
    ∑ c, L c * χ c = ∑ u ∈ S, χ (ConjClasses.mk (g u)) := by
  classical
  calc ∑ c, L c * χ c = ∑ c, ∑ u ∈ S.filter (fun u => ConjClasses.mk (g u) = c), χ c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
        rw [hL, ptCount_eq_card, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ u ∈ S, χ (ConjClasses.mk (g u)) := Finset.sum_fiberwise' S (fun u => ConjClasses.mk (g u)) χ

end Gen

section Main

end Main

end

end Lefschetz
end RamanujanPetersson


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

/-- Cancel `Spec e` on the left. -/
theorem specMap_cancel {Ω : Type} [CommRing Ω] (e : Ω ≃+* Ω) {Z : Scheme.{0}} {f g : Spec (CommRingCat.of Ω) ⟶ Z}
    (h : Spec.map (CommRingCat.ofHom (e : Ω →+* Ω)) ≫ f = g) :
    f = Spec.map (CommRingCat.ofHom (e.symm : Ω →+* Ω)) ≫ g := by
  have hid : CommRingCat.ofHom (e : Ω →+* Ω) ≫ CommRingCat.ofHom (e.symm : Ω →+* Ω) = 𝟙 _ := by
    ext x
    simp
  rw [← h, ← Category.assoc, ← Spec.map_comp, hid, Spec.map_id, Category.id_comp]

section Conj

end Conj

section Pts

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_Phi =====
section

/-!
# S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`

FibSig's setting (`σ = specAut τA` on `Spec A`, `s` semilinear over `τK`, `eG : (σ^*G)_η̄ ≅ G_η̄`), and a lisse
sheaf `G` with a Weil structure `φG : σ^*G ≅ G` (the fields of EtArith-A's `WeilSh`):
* **`phiIso` / `PhiU`**: `Φ_η := φ_η̄ ∘ e_G⁻¹ ∈ GL(G_η̄)`; `rhoU = ρ_geo` (`fibRep`) with values in `GL(G_η̄)`;
* **`phi_fibRep`**: `Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`, i.e. `Φ ρ(g) Φ⁻¹ = ρ(Ad(σ̃) g)` (`PhiU_conj`);
* **`GamGeo = ρ_geo(π₁)`, `GamG = ⟨GamGeo, Φ_η⟩`**: `GamGeo_normal` (normal in `GamG`), `mem_GamG_iff`
  (`GamG = GamGeo · Φ_η^ℤ`), `isCyclic_GamG_quot` (`GamG / GamGeo` cyclic, generated by `Φ_η`);
* instance links: `adPi_sigTA1/2` (`Ad(s)` for `s = sigTA1/2 φ` is `adSigA1/2 φ` of PI1-SIGMA (i)).
Group theory (`supZpow`, `mem_sup_zpowers_iff`, `normal_sup_zpowers`, `isCyclic_sup_zpowers_quot`,
`mem_normalizer_range`) is generic.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Grp

end Grp

theorem modIso_inv_hom {R : Type} [Ring R] {M N : ModuleCat.{0} R} (e : M ≅ N) (x : M) :
    e.inv.hom (e.hom.hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x

theorem modIso_hom_inv {R : Type} [Ring R] {M N : ModuleCat.{0} R} (e : M ≅ N) (y : N) :
    e.hom.hom (e.inv.hom y) = y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) y

section Phi

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K) (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c)) (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- `ρ_geo` with values in `GL(G_η̄)`. -/
def rhoU (hG : IsLisse Λ G) : Pi1 A K →* (Module.End Λ (stalk Λ G (genPt A)))ˣ :=
  (EssSurj.fibRep A K G hG).toHomUnits

omit [IsNoetherianRing A] in
theorem coe_rhoU (hG : IsLisse Λ G) (g : Pi1 A K) :
    ((rhoU A K Λ G hG g : (Module.End Λ (stalk Λ G (genPt A)))ˣ) : Module.End Λ (stalk Λ G (genPt A))) =
      EssSurj.fibRep A K G hG g := rfl

end Phi

section Links

open Polynomial

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Punct_Fg =====
section

/-!
# S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`

* `x0 g = T + 1/g` (transcendental, `ν∞(x0) = exp 1` for every `g`, including `g = 0`);
* `Fg k g`: a type synonym of `k(T)` with `Algebra (RatFunc k) (Fg k g)` given by `x ↦ x0 g`
  (`phi`), the tower `k → k[x] → k(x) → Fg`, `FunctionField k (Fg k g)` and separability over `k(x)`
  (`X` is a simple root of `g(Y)(x0 - Y) - 1`, because `g' ≠ g²`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial WithZero

namespace RamanujanPetersson.EtPi1Punct

open RamanujanPetersson.EtPi1Geo Places

section X0

end X0

namespace Fg

end Fg

section Sep

theorem isSeparable_of_aeval_derivative {E L : Type*} [Field E] [Field L] [Algebra E L] {x : L} {P : E[X]}
    (hP0 : aeval x P = 0) (hP1 : aeval x (derivative P) ≠ 0) : IsSeparable E x := by
  have hP : P ≠ 0 := by rintro rfl; simp at hP1
  have hi : IsIntegral E x := (show IsAlgebraic E x from ⟨P, hP, hP0⟩).isIntegral
  obtain ⟨h, hh⟩ := minpoly.dvd E x hP0
  show (minpoly E x).Separable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hi)]
  intro hd
  apply hP1
  rw [hh, derivative_mul, hd, zero_mul, zero_add, aeval_mul, minpoly.aeval, zero_mul]

end Sep

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_RfL =====
section

/-!
# S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`

`Fg k g` is `k(T)` over `k(x)`, `x = T + 1/g`. With the `T`-structure **`tMap : k[T] → Fg k g`** (not an instance):
* `tF = T` is integral over `k[x]` (**`isIntegral_tF`**: `g(T)(x - T) = 1`, leading coefficient `-lc(g)` a unit),
  so is `1/g = x - T`; hence **`rhoR : k[T]_g →+* R_fin`** (`IsLocalization.Away.lift`), `rhoR_algebraMap`;
* the local algebras **`algAR`** (`k[T]_g → R_fin`) and **`algAF`** (`k[T]_g → Fg k g` through `R_fin`),
  `tower_AR`, **`isFractionRing_AF`**, **`isIntegral_AR`** (`R_fin` is integral over `k[T]_g`: `x = T + 1/g`);
* **`hUg : maxUnram k[T]_g (Fg k g) = maxUnram R_fin (Fg k g)`** (`maxUnram_eq_tower`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz

variable {k : Type} [Field k] (g : k[X])

/-- `g(Y)(x - Y) - 1` over `k[x]`. -/
def polyT : k[X][X] := g.map (algebraMap k k[X]) * (C X - X) - 1

theorem leadingCoeff_polyT {g : k[X]} (hg : g ≠ 0) : (polyT g).leadingCoeff = C (-g.leadingCoeff) := by
  have hB : (C (X : k[X]) - X : k[X][X]) = -(X - C X) := (neg_sub _ _).symm
  have hA0 : g.map (algebraMap k k[X]) ≠ 0 := Polynomial.map_ne_zero hg
  have hdeg : degree (1 : k[X][X]) < degree (g.map (algebraMap k k[X]) * (C X - X)) := by
    rw [degree_one, degree_mul, hB, degree_neg, degree_X_sub_C, degree_eq_natDegree hA0]
    exact_mod_cast Nat.succ_pos _
  rw [polyT, leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_mul, hB, leadingCoeff_neg, leadingCoeff_X_sub_C,
    leadingCoeff_map_of_injective (algebraMap k k[X]).injective, mul_neg_one, Polynomial.algebraMap_eq, C_neg]

variable [Fintype k] [DecidableEq (RatFunc k)] {g}

omit [Fintype k] [DecidableEq (RatFunc k)] in
theorem isDomain_away (hg : g ≠ 0) : IsDomain (Localization.Away g) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hg)

end RamanujanPetersson.EtPi1Punct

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

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

theorem isOpen_ker_rhoU (hG : IsLisse Λ G) : IsOpen ((rhoU A K Λ G hG).ker : Set (Pi1 A K)) := by
  show IsOpen (((EssSurj.fibRep A K G hG).toHomUnits).ker : Set (Pi1 A K))
  rw [MonoidHom.ker_toHomUnits]
  exact EssSurj.isOpen_ker_fibRep A K G hG

end Gen

section A1

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtPi1Punct_CmpG =====
section

/-!
# S4-EtPi1Punct (a): `cmpG : π₁(K[T]_g, FK) ≃ₜ* π₁^geo(R_fin, Fg k g)` and the field identification `iotaG`

* `geoCongrOf h q : π₁^geo(A, K) ≃ₜ* π₁^geo(B, K)` for `K_U(A) = K_U(B)` (`pi1Congr` restricted), `coe_geoCongrOf`;
* **`cmpG`** = `cmp` for `A' = k[T]_g` (InstG's local algebras) followed by `geoCongrOf hUg`;
* **`iotaG : maxUnram (K[T]_g) FK ≃+* maxUnram R_fin (Fg k g)`** (values of `iota`, through `iota0G`/`iotaInvG`),
  `iotaG_apply`, `coe_iotaG`, `iota0G_apply`;
* **`rG σ`** (`= cmpG σ` in `π₁(R_fin)`) with **`hrG : iotaG (σ y) = rG σ (iotaG y)`**;
* restriction lemmas **`iotaG_tMap`** (`ι(P(T)) = P(T)`) and `iotaG_isConst` (constants go to constants).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz CurveCoh EtPi1Geo

section GeoCongr

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

/-- `π₁^geo(A, K) ≃ₜ* π₁^geo(B, K)` when `K_U(A) = K_U(B)` (`pi1Congr` restricted). -/
def geoCongrOf (h : maxUnram A K = maxUnram B K) (q : ℕ) : pi1geo A K q ≃ₜ* pi1geo B K q where
  toFun g := ⟨pi1Congr h (g : Pi1 A K), (pi1Congr_mem_pi1geo_iff h q (g : Pi1 A K)).2 g.2⟩
  invFun g := ⟨(pi1Congr h).symm (g : Pi1 B K),
    (pi1Congr_mem_pi1geo_iff h q _).1 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact g.2)⟩
  left_inv g := Subtype.ext ((pi1Congr h).symm_apply_apply (g : Pi1 A K))
  right_inv g := Subtype.ext ((pi1Congr h).apply_symm_apply (g : Pi1 B K))
  map_mul' a b := Subtype.ext (map_mul (pi1Congr h) (a : Pi1 A K) b)
  continuous_toFun := ((pi1Congr h).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((pi1Congr h).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_geoCongrOf (h : maxUnram A K = maxUnram B K) (q : ℕ) (g : pi1geo A K q) :
    ((geoCongrOf h q g : pi1geo B K q) : Pi1 B K) = pi1Congr h (g : Pi1 A K) := rfl

end GeoCongr

section CmpG

end CmpG

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtArith_C2_PushFr =====
section

/-!
# S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly

Setting of C2 SpIP: `j : U = Spec A ⟶ P¹` open, `s` closed with chart `A¹ = Spec k[X]` and `p1Pt k s`, `H` on the
chart, `G` lisse on `U`, `e : G|_V ≅ H|_V`; now `H` carries a Weil structure `φH` for `σ = specAut τA` on `A¹`, and
`x : Spec k ⟶ A¹` is a `k`-point over `F_(q^r)` centred at `p1Pt k s`.
* `kSt : H_{kPt x} ≅ H_{p1Pt k s}` (`kPtStalkIso`), `spP1_kSt`: `spP1 ∘ kSt = genP1 ∘ sp_x` (B1 `spK`);
* `frobGen = genP1 ∘ Φ_H ∘ genP1⁻¹` on `G_η̄` and `genP1_phiG`: `genP1 ∘ (Φ_H ρ_H(g)) = frobGen ρ_G(θ g) ∘ genP1`
  (`θ = thetaP1 j s`, so the geometric part acts through `Gal(η_U)` and `π₁(U)`);
* **`spP1_arithPt`**: `spP1 (Frob_x y) = w (spP1 y)`, `w = ∏_{i<r} frobGen ∘ ρ_G(θ g_i)`, with EtArith-B1's
  Frobenius conditions `StepCond` for the `g_i` at `x` (any `H`, I2 + Frobenius);
* **I1 for `j_* G`** (`H = pushC j s G`, `e = eC`, any Weil structure `φ` on it): `pushKEquiv :
  (j_* G)_{kPt x} ≃ₗ (G_η̄)^{I_s}` (bijective: C2 PushSt) and **`pushSt_arithPt`**: it carries `Frob_x` to `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

variable (K0 : Type) [Field K0] [Algebra (Polynomial k) K0] [IsFractionRing (Polynomial k) K0] (τA : Polynomial k ≃+* Polynomial k) (s0 : maxUnram (Polynomial k) K0 ≃+* maxUnram (Polynomial k) K0) (τK : K0 ≃+* K0) (hs0 : ∀ c : K0, s0 (algebraMap K0 (maxUnram (Polynomial k) K0) c) = algebraMap K0 (maxUnram (Polynomial k) K0) (τK c)) (hτ : ∀ a : Polynomial k, τK (algebraMap (Polynomial k) K0 a) = algebraMap (Polynomial k) K0 (τA a)) (τk : k ≃+* k)

/-! ### I1 for `j_* G` -/

theorem isoLE_apply {M N : ModuleCat.{0} Λ} (i : M ≅ N) (y : M) : i.toLinearEquiv y = i.hom.hom y := rfl

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_Lefschetz_OCone =====
section

/-!
# S4-Lefschetz, L7f5: `ConeHyp` along an `O`-tower free over `ℤ/l^N` (e.g. `O/l^n`, `O` finite free over `ℤ_l`)

* `exists_exact_nilp`: in a finite local ring, a generator `ϖ` of the maximal ideal has an exact nilpotency index.
* `OTower T l`: a good tower whose levels `Λ(n+1)` have principal maximal ideal and are free of finite rank over
  some `ℤ/l^N` (for the `l`-adic tower `O/l^n` of a DVR `O` finite free over `ℤ_l`, see `Def_RP_Lefschetz_OInst`).
* `coneHyp_O`: for a function field `K/𝔽_q` with full constant field and `l ∤ q`, every `RepTower` over such a
  tower on `π₁(U)` satisfies `ConeHyp` for `Γ = π₁^geo` and the boundary inertia groups (`cone_free_O`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue

/-- In a finite local ring, a generator of the maximal ideal is nilpotent of some exact index. -/
theorem exists_exact_nilp {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {ϖ : R}
    (h : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) : ∃ a : ℕ, ϖ ^ a = 0 ∧ ∀ b < a, ϖ ^ b ≠ 0 := by
  classical
  haveI : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, h] at hk
  have hnil : ∃ a, ϖ ^ a = 0 := ⟨k, by
    have hm : ϖ ^ k ∈ Ideal.span {ϖ} ^ k := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) k
    rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hm
    exact hm⟩
  exact ⟨Nat.find hnil, Nat.find_spec hnil, fun b hb => Nat.find_min hnil hb⟩

section OCone

end OCone

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_C2_RfU =====
section

/-!
# S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`

`rhoR hg : k[T]_g → R_fin(Fg k g)` (S4-EtPi1Punct) is bijective (`k[T]_g` is integrally closed and `R_fin` is
integral over it). Hence a ring map `u : R_fin → Ω` that is the structure map on `k` is `uU a` for
`a = u(T)` with `g(a) ≠ 0`; `iotaSU` embeds the constants `kStar` into an algebraically closed `Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithC2

open Polynomial Places Lefschetz RamanujanPetersson.EtPi1Punct

variable {k : Type} [Field k] [Fintype k] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0)

variable {Ω : Type} [Field Ω] [Algebra k Ω]

theorem isUnit_evalG {a : Ω} (ha : (g.map (algebraMap k Ω)).eval a ≠ 0) :
    IsUnit (eval₂RingHom (algebraMap k Ω) a g) := by
  rw [coe_eval₂RingHom, ← eval_map]
  exact ha.isUnit

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PtSum =====
section

/-!
# S4-EtArith-C2 T3d: the Lefschetz point sum of `ρ_G` on `A¹`

For B1's arithmetic representation `ρ_G` (C1's `rhoR` on `π₁(R_fin, F_q(T))`) and every auxiliary degree `rr`,
`Σ_{a ∈ A¹(F_{q^m})} Tr(Frob_a | G_ā)` is a valid Lefschetz point sum (`IsPtSum`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open Polynomial Places Lefschetz CurveCoh EtPi1Geo RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1

section Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [Algebra Fq k] (τk : k ≃+* k)

omit [Field Fq] [Algebra Fq k] in
theorem frPow_apply (hτk : ∀ z, τk z = z ^ Fintype.card Fq) (m : ℕ) (z : k) :
    ((τk : k →+* k) ^ m) z = z ^ (Fintype.card Fq ^ m) := by
  rw [RingHom.coe_pow]
  induction m generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, RingEquiv.coe_toRingHom, hτk, ← pow_mul, pow_succ']

theorem frPow_algebraMap (hτk : ∀ z, τk z = z ^ Fintype.card Fq) (m : ℕ) (c : Fq) :
    ((τk : k →+* k) ^ m) (algebraMap Fq k c) = algebraMap Fq k c := by
  rw [frPow_apply Fq k τk hτk, ← map_pow, FiniteField.pow_card_pow]

end Gen

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_LevH =====
section

/-!
# S4-EtArith-C2 T5 (level): the cone terms are free, and `H²_c = 0` gives `- Tr(frob^m | H¹_c)`

For a representation `ρ` of `π₁(R_fin, K)` with open kernel on a finite free module over a finite local ring `Λ`
(principal maximal ideal, free over `ℤ/l^N`, `l ≠ p`): the cone terms `K¹, K²` are finite free over `Λ`; if the
pi1-model `H²_c` vanishes then `H¹_c` is free and the alternating cone trace of `ψ^m` is `- Tr(frob(ψ)^m | H¹_c)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace EtArithC2

noncomputable section

open CurveCoh PerfectCx Lefschetz

section Pow

end Pow

open Places GalCover CP4a

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

/-- The alternating cone trace `Tr(ψ^m | K⁰) - Tr(frob₁^m | K¹) + Tr(frob₂^m | K²)` of `ρ` (canonical boundary
data `trueTau`, `trueH` at `∞`). -/
def coneTr {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 (Rfin Fq K) K) M) (ψ : Pi1 (Rfin Fq K) K) (m : ℕ) : Λ :=
  LinearMap.trace Λ M (ρ ψ ^ m) -
      LinearMap.trace Λ _ (frob1 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq)) ψ
        (trueTau (bdryInf Fq K) ψ) (trueH (bdryInf Fq K) ψ) ^ m) +
    LinearMap.trace Λ _ (frob2 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia ψ
        (trueTau (bdryInf Fq K) ψ) (trueH (bdryInf Fq K) ψ) (trueCompat (bdryInf Fq K) ψ) ^ m)

end

end EtArithC2
end RamanujanPetersson


end


