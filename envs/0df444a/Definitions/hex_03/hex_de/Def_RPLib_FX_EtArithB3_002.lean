-- Prove2me | Definitions.hex_03.hex_de.Def_RPLib_FX_EtArithB3_002
-- name    : RPLib_FX_EtArithB3_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:55:26.215624+00:00
-- url     : https://prove2.me/theorems/03de0ffb-5635-55e6-8a3c-7a6943e9c6f9
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 002
-- statement:
--   File 002 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_EtArith_B3_PullB`: S4-EtArith-B3 (c), step PullB: `i^* F_V(Y, ρ) ≅ F_V(Y', ρ' )` with `piRep ρ' = piRep ρ ∘ i_*`
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_36.hex_d1.Def_RPLib_FX_EtP1_05

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 002

Declarations of the formalization of arithmetic monodromy along a closed immersion Spec B → Spec A of
normal noetherian domains (B = A/P, A_P a discrete valuation ring): a point w : O_A → O_B of the
pro-charts over A → B (IsPullPt, exists_pullPt), the induced continuous map iStar w hw : Pi1 B L →* Pi1 A K
onto the decomposition group of ker w (iStar_spec, continuous_iStar), the transport of Frobenius elements
(isFrobAt_iStar, isFrobPt_iStar) and the pull-back of the lisse sheaf F_V along i (pull_FV_iso), re-hosted
declaration by declaration from the library modules below, on top of the Galois cover, étale fundamental
group and étale sheaf libraries RPLib_FX_EtP1_*, RPLib_FX_EtPBC* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_EtArith_B3_PullB`: S4-EtArith-B3 (c), step PullB: `i^* F_V(Y, ρ) ≅ F_V(Y', ρ' )` with `piRep ρ' = piRep ρ ∘ i_*`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_FVFull =====
section

/-!
# S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful

* `Spec A` is connected for a domain `A` (`preconnectedSpace_SX`).
* `FV_hom_ext`: maps `F_V ⟶ F_W` (finite `V`, `W`) agreeing on one stalk (read through `stalkFVAt`) are equal.
* For `C = coverOf L` (`L` finite Galois unramified over `A`), `galFV = resL ∘ genToPi1` at the generic point is onto
  `G = Gal(L/K)` (`galFV_gen_surjective`).
* `genMap φ : V → W`, the generic-stalk map of `φ : F_V ⟶ F_W`, is `G`-equivariant (`genMap_equivariant`).
* **`FV_full`**: every `φ : F_V ⟶ F_W` is `FVMap (genMap φ)`; `genMap_FVMap`; **`homEquiv`**:
  `(F_V ⟶ F_W) ≃ {f : V →ₗ W // f G-equivariant}`; `FVMap_id`, `FVMap_comp` (functoriality).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Ext

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
  (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W)

/-- **Maps `F_V ⟶ F_W` are determined by one stalk** (read through `stalkFVAt`). -/
theorem FV_hom_ext [Module.Finite Λ V] [Module.Finite Λ W] {φ ψ : FV C Λ ρV ⟶ FV C Λ ρW} (s : GeomPt (SX A))
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (h : ∀ w, (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom w) =
      (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map ψ).hom w)) : φ = ψ :=
  stalk_faithful (isLisse_FV Λ ρV) (isLisse_FV Λ ρW).isLocConst s
    (ModuleCat.hom_ext (LinearMap.ext fun w =>
      (iso_hom_inv_apply Λ (stalkFVAt Λ ρW s l hl) _).symm.trans
        ((congrArg (stalkFVAt Λ ρW s l hl).inv.hom (h w)).trans
          (iso_hom_inv_apply Λ (stalkFVAt Λ ρW s l hl) _))))

end Ext

section Full

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

variable (Λ : Type) [CommRing Λ] {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
  (ρV : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)

/-- `FVMap` of the identity. -/
theorem FVMap_id [Module.Finite Λ V] :
    FVMap Λ ρV ρV LinearMap.id (fun g => by rw [LinearMap.id_comp, LinearMap.comp_id]) = 𝟙 _ :=
  FV_hom_ext Λ ρV ρV (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) fun w => by
    rw [stalkFVAt_FVMap_hom, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
      LinearMap.id_apply]

/-- **Functoriality**: `FVMap g ∘ FVMap f = FVMap (g ∘ f)`. -/
theorem FVMap_comp {U : Type} [AddCommGroup U] [Module Λ U] [Module.Finite Λ V] [Module.Finite Λ U]
    (ρU : Representation Λ (coverOf A K L hL).G U) (f : V →ₗ[Λ] W)
    (hf : ∀ g : (coverOf A K L hL).G, f ∘ₗ ρV g = ρW g ∘ₗ f) (k : W →ₗ[Λ] U)
    (hk : ∀ g : (coverOf A K L hL).G, k ∘ₗ ρW g = ρU g ∘ₗ k) :
    FVMap Λ ρV ρW f hf ≫ FVMap Λ ρW ρU k hk =
      FVMap Λ ρV ρU (k ∘ₗ f) (fun g => by
        rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hk, LinearMap.comp_assoc]) :=
  FV_hom_ext Λ ρV ρU (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) fun w => by
    rw [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, stalkFVAt_FVMap_hom,
      stalkFVAt_FVMap_hom, stalkFVAt_FVMap_hom, LinearMap.comp_apply]

end Full

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtArith_B3_Act =====
section

/-!
# S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart

`A` a normal domain (the chart of `A^2`), `K = Frac A`, `B` an `A`-algebra (the curve `C = Spec B ⊂ Spec A`),
`L = Frac B`, `O_A = proChart A K A`, `O_B = proChart B L B`, and `w : O_A → O_B` a ring map restricting to
`A → B` (`IsPullPt w`).
* `splits_minpoly`: `minpoly A b` splits in `O_A`; hence **`smul_mem_range`**: `σ • w b ∈ range w` for `σ ∈ π₁(B)`;
* `resAut w hw σ`: the induced automorphism of `O_A ⧸ ker w` over `A ⧸ (ker w).under A`;
* `exists_stab`: `Stab(Q) ↠ Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (profinite Mathlib theorem; local copy of CP4a's lemma);
* `exists_lift`, `lift_unique`: some unique `δ ∈ π₁(A)` has `w (δ • b) = σ • w b` (trivial inertia);
* **`iStar w hw : π₁(B) →* π₁(A)`** with `iStar_spec` and `iStar_smul_ker` (it lands in the decomposition group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section Act

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

omit [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] in
/-- A root of the image of a split monic polynomial over a domain lies in the image. -/
theorem mem_range_of_splits {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] {f : R[X]}
    (hf : f.Splits) (hm : f.Monic) (i : R →+* S) {x : S} (hx : (f.map i).eval x = 0) : x ∈ i.range := by
  rw [hf.eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod, Multiset.map_map, eval_multiset_prod,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hx
  obtain ⟨r, -, hr⟩ := hx
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hr
  exact ⟨r, (sub_eq_zero.1 hr).symm⟩

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbL =====
section

/-!
# S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)

* `rangeAutG`, `resAutG`, **`exists_lift_fin`**: for a finite group `G` acting on `R` with
  `Algebra.IsInvariant A R G`, a ring map `φ : R → T` into a domain and a ring automorphism `τ` of `T`
  preserving `φ(R)` and fixing `φ(A)`, some `g ∈ G` has `φ (g • y) = τ (φ y)` (Mathlib's
  `Ideal.Quotient.stabilizerHom_surjective`);
* `splits_minpoly_O0`, `aeval_minpoly_O0`: for `L0` Galois over `K`, `minpoly A y` splits in
  `integralClosure A L0`;
* `aeval_psi_minpoly`, **`mem_range_of_aeval`**: for `ψ0 : integralClosure A L0 → Ω` compatible with
  `A → B → L → Ω`, every root in `Ω` of `minpoly A y` (pushed to `L`) is in the range of `ψ0`;
  `algHom_mem_range`: so `σ (ψ0 y) ∈ range ψ0` for every `L`-algebra map `σ : Ω → Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section LiftFin

end LiftFin

section Roots

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [IsGalois K L0]

/-- `minpoly A y` splits in `integralClosure A L0`. -/
theorem splits_minpoly_O0 (y : integralClosure A L0) :
    ((minpoly A (y : L0)).map (algebraMap A (integralClosure A L0))).Splits := by
  have hy : IsIntegral A (y : L0) := y.2
  have hK : minpoly K (y : L0) = (minpoly A (y : L0)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hy
  have hsp : ((minpoly A (y : L0)).map (algebraMap A L0)).Splits := by
    have h := Normal.splits (inferInstance : Normal K L0) (y : L0)
    rwa [hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  refine Splits.of_splits_map_of_injective (i := algebraMap (integralClosure A L0) L0)
    Subtype.val_injective ?_ fun r hr => ?_
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
    have hr0 : aeval r (minpoly A (y : L0)) = 0 := by
      rw [mem_roots', IsRoot.def, eval_map_algebraMap] at hr
      exact hr.2
    have hri : IsIntegral A r := ⟨_, minpoly.monic hy, by rwa [← aeval_def]⟩
    exact ⟨⟨r, hri⟩, rfl⟩

theorem aeval_minpoly_O0 (y : integralClosure A L0) : aeval y (minpoly A (y : L0)) = 0 := by
  apply Subtype.val_injective
  rw [Polynomial.aeval_subalgebra_coe]
  exact minpoly.aeval A _

variable {Ω : Type} [Field Ω] [Algebra L Ω] (ψ0 : integralClosure A L0 →+* Ω)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) = algebraMap L Ω (algebraMap B L (algebraMap A B a)))

include hψ0

theorem psi_comp_algebraMap :
    ψ0.comp (algebraMap A (integralClosure A L0)) =
      (algebraMap L Ω).comp ((algebraMap B L).comp (algebraMap A B)) :=
  RingHom.ext hψ0

/-- `ψ0 y` is a root of `minpoly A y` pushed to `L`. -/
theorem aeval_psi_minpoly (y : integralClosure A L0) :
    aeval (ψ0 y) ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
  rw [aeval_def, eval₂_map, ← psi_comp_algebraMap L0 ψ0 hψ0, ← hom_eval₂, ← aeval_def,
    aeval_minpoly_O0, map_zero]

/-- **Roots lie in the range**: a root in `Ω` of `minpoly A y` (pushed to `L`) is some `ψ0 y'`. -/
theorem mem_range_of_aeval (y : integralClosure A L0) {r : Ω}
    (hr : aeval r ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0) :
    r ∈ ψ0.range := by
  have hy : IsIntegral A (y : L0) := y.2
  refine mem_range_of_splits (splits_minpoly_O0 L0 y) ((minpoly.monic hy).map _) ψ0 ?_
  rw [Polynomial.map_map, psi_comp_algebraMap L0 ψ0 hψ0, ← Polynomial.map_map, eval_map_algebraMap]
  exact hr

/-- `L`-algebra maps `Ω → Ω` preserve the range of `ψ0`. -/
theorem algHom_mem_range (σ : Ω →ₐ[L] Ω) (y : integralClosure A L0) : σ (ψ0 y) ∈ ψ0.range := by
  refine mem_range_of_aeval L0 ψ0 hψ0 y ?_
  rw [Polynomial.aeval_algHom_apply, aeval_psi_minpoly L0 ψ0 hψ0, map_zero]

end Roots

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbU =====
section

/-!
# S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified

`L0 ∈ unramSet A K`, `ψ0 : integralClosure A L0 → L̄` compatible with `A → B → L` (`hψ0`).
`Lpsi ψ0 = L(ψ0(O_{L0}))`:
* `normal_Lpsi` (roots of `minpoly A y` lie in `range ψ0`), `isSeparable_Lpsi` (SepT, needs the
  Dedekind localization `Rp` of `A` at `P = ker (A → B)`), `finiteDimensional_Lpsi` (`A` noetherian);
* `psiL`, `psiB`: `ψ0` into `Lpsi ψ0` and into `integralClosure B (Lpsi ψ0)`;
* **`isUnramifiedSub_Lpsi`**: inertia of `Gal(Lpsi/L)` is trivial (lift to `Gal(L0/K)`, which lands in
  an inertia group of `L0`, trivial);
* **`mem_unramSet_Lpsi`**: `Lpsi ψ0 ∈ unramSet B L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section EmbU

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]

/-- The level `L(ψ0(O_{L0}))` inside `L̄`. -/
abbrev Lpsi (ψ0 : integralClosure A L0 →+* AlgebraicClosure L) :
    IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L (Set.range ψ0)

variable (ψ0 : integralClosure A L0 →+* AlgebraicClosure L)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) =
    algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))

/-- `ψ0` into `Lpsi ψ0`. -/
def psiL : integralClosure A L0 →+* Lpsi L0 ψ0 where
  toFun y := ⟨ψ0 y, IntermediateField.subset_adjoin L _ ⟨y, rfl⟩⟩
  map_one' := Subtype.ext (map_one ψ0)
  map_mul' x y := Subtype.ext (map_mul ψ0 x y)
  map_zero' := Subtype.ext (map_zero ψ0)
  map_add' x y := Subtype.ext (map_add ψ0 x y)

theorem coe_psiL (y : integralClosure A L0) : ((psiL L0 ψ0 y : Lpsi L0 ψ0) : AlgebraicClosure L) = ψ0 y :=
  rfl

/-- The inclusion `Lpsi ψ0 → L̄` over `B`. -/
def valB : Lpsi L0 ψ0 →ₐ[B] AlgebraicClosure L :=
  { (Lpsi L0 ψ0).val.toRingHom with commutes' := fun _ => rfl }

include hψ0

theorem normal_Lpsi : Normal L (Lpsi L0 ψ0) := by
  refine IntermediateField.normal_iff_forall_map_le.2 fun σ => ?_
  show (IntermediateField.adjoin L (Set.range ψ0)).map σ ≤ IntermediateField.adjoin L (Set.range ψ0)
  rw [IntermediateField.adjoin_map]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  obtain ⟨y', hy'⟩ := algHom_mem_range L0 ψ0 hψ0 σ y
  rw [← hy']
  exact IntermediateField.subset_adjoin L _ ⟨y', rfl⟩

theorem isIntegral_psi (y : integralClosure A L0) : IsIntegral B (ψ0 y) := by
  have hy : IsIntegral A (y : L0) := y.2
  refine ⟨(minpoly A (y : L0)).map (algebraMap A B), (minpoly.monic hy).map _, ?_⟩
  have h := aeval_psi_minpoly L0 ψ0 hψ0 y
  rw [aeval_def, eval₂_map] at h
  rw [eval₂_map, IsScalarTower.algebraMap_eq B L (AlgebraicClosure L), RingHom.comp_assoc]
  exact h

/-- `ψ0` into `integralClosure B (Lpsi ψ0)`. -/
def psiB : integralClosure A L0 →+* integralClosure B (Lpsi L0 ψ0) where
  toFun y := ⟨psiL L0 ψ0 y,
    (isIntegral_algHom_iff (valB L0 ψ0) fun _ _ h => Subtype.val_injective h).1
      (isIntegral_psi L0 ψ0 hψ0 y)⟩
  map_one' := Subtype.ext (map_one (psiL L0 ψ0))
  map_mul' x y := Subtype.ext (map_mul (psiL L0 ψ0) x y)
  map_zero' := Subtype.ext (map_zero (psiL L0 ψ0))
  map_add' x y := Subtype.ext (map_add (psiL L0 ψ0) x y)

theorem aeval_psiL (y : integralClosure A L0) :
    aeval (psiL L0 ψ0 y) ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
  have h1 : (Lpsi L0 ψ0).val
      (aeval (psiL L0 ψ0 y) ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B)))) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]
    exact aeval_psi_minpoly L0 ψ0 hψ0 y
  exact (map_eq_zero_iff _ (Lpsi L0 ψ0).val.toRingHom.injective).1 h1

/-- `Gal(Lpsi/L)` preserves `range psiL`. -/
theorem galAut_mem_range (τ : Lpsi L0 ψ0 ≃ₐ[L] Lpsi L0 ψ0) (y : integralClosure A L0) :
    τ (psiL L0 ψ0 y) ∈ (psiL L0 ψ0).range := by
  have h0 : aeval (τ (psiL L0 ψ0 y))
      ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
    have h := Polynomial.aeval_algHom_apply τ.toAlgHom (psiL L0 ψ0 y)
      ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B)))
    rw [aeval_psiL L0 ψ0 hψ0, map_zero] at h
    exact h
  have h1 : aeval ((Lpsi L0 ψ0).val (τ (psiL L0 ψ0 y)))
      ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
    rw [Polynomial.aeval_algHom_apply, h0, map_zero]
  obtain ⟨y', hy'⟩ := mem_range_of_aeval L0 ψ0 hψ0 y h1
  exact ⟨y', Subtype.ext hy'⟩

theorem finiteDimensional_Lpsi [IsNoetherianRing A] : FiniteDimensional L (Lpsi L0 ψ0) := by
  haveI : Module.Finite A (integralClosure A L0) :=
    IsIntegralClosure.finite A K L0 (integralClosure A L0)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A L0)
  have heq : Lpsi L0 ψ0 = IntermediateField.adjoin L (ψ0 '' (s : Set (integralClosure A L0))) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ Submodule.span A (s : Set (integralClosure A L0)) := by
        rw [hs]
        exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx => exact IntermediateField.subset_adjoin L _ ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, hψ0]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) hx
    · exact IntermediateField.adjoin_le_iff.2
        ((Set.image_subset_range _ _).trans (IntermediateField.subset_adjoin L _))
  rw [heq]
  haveI : Finite (ψ0 '' (s : Set (integralClosure A L0))) := (s.finite_toSet.image _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

end EmbU

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_PullB =====
section

/-!
# S4-EtArith-B3 (c), step PullB: `i^* F_V(Y, ρ) ≅ F_V(Y', ρ' )` with `piRep ρ' = piRep ρ ∘ i_*`

* `conjRep e ρ`: a representation transported along a linear equivalence `e`;
* `FVMap_congr`, `fvIsoOfEquiv`: `F_V ≅ F_W` for an equivariant linear equivalence `V ≃ W` (FVFull's `FVMap`);
* **`pull_FV_iso`** (B3 (c), FVRes pullIso along `i`): for `F_V = FV (coverOf A K L1 hL1) Λ ρ` with `V` finite,
  `i^* F_V ≅ FV (coverOf B L L2 hL2) Λ ρ2` for a finite unramified Galois `L2/L` and a representation `ρ2` on the
  SAME `V` with `piRep ρ2 = piRep ρ ∘ i_*` (EssSurj on `B`, transported along `PullA.ePull`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtSheaves.EssSurj GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Conj

variable {Λ : Type} [CommRing Λ] {G M N : Type} [Monoid G] [AddCommGroup M] [Module Λ M] [AddCommGroup N]
  [Module Λ N]

/-- `ρ` transported along `e : M ≃ N`. -/
def conjRep (e : M ≃ₗ[Λ] N) (ρ : Representation Λ G M) : Representation Λ G N where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

theorem conjRep_apply (e : M ≃ₗ[Λ] N) (ρ : Representation Λ G M) (g : G) (v : N) :
    conjRep e ρ g v = e (ρ g (e.symm v)) := rfl

end Conj

section Iso

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)
  (Λ : Type) [CommRing Λ] {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

theorem FVMap_congr (ρV : Representation Λ (coverOf A K L1 hL1).G V)
    (ρW : Representation Λ (coverOf A K L1 hL1).G W) {f f' : V →ₗ[Λ] W}
    (hf : ∀ g, f ∘ₗ ρV g = ρW g ∘ₗ f) (hf' : ∀ g, f' ∘ₗ ρV g = ρW g ∘ₗ f') (h : f = f') :
    FVMap Λ ρV ρW f hf = FVMap Λ ρV ρW f' hf' := by
  subst h
  rfl

/-- **`F_V ≅ F_W`** for an equivariant linear equivalence `e : V ≃ W`. -/
def fvIsoOfEquiv [Module.Finite Λ V] [Module.Finite Λ W] (ρV : Representation Λ (coverOf A K L1 hL1).G V)
    (ρW : Representation Λ (coverOf A K L1 hL1).G W) (e : V ≃ₗ[Λ] W)
    (he : ∀ g, e.toLinearMap ∘ₗ ρV g = ρW g ∘ₗ e.toLinearMap) :
    FV (coverOf A K L1 hL1) Λ ρV ≅ FV (coverOf A K L1 hL1) Λ ρW where
  hom := FVMap Λ ρV ρW e.toLinearMap he
  inv := FVMap Λ ρW ρV e.symm.toLinearMap (fun g => by
    ext v
    have h := LinearMap.congr_fun (he g) (e.symm v)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h ⊢
    rw [← h, LinearEquiv.symm_apply_apply])
  hom_inv_id := by
    rw [FVMap_comp]
    exact (FVMap_congr L1 hL1 Λ ρV ρV _ _ (LinearEquiv.symm_comp e)).trans (FVMap_id _ _ L1 hL1 Λ ρV)
  inv_hom_id := by
    rw [FVMap_comp]
    exact (FVMap_congr L1 hL1 Λ ρW ρW _ _ (LinearEquiv.comp_symm e)).trans (FVMap_id _ _ L1 hL1 Λ ρW)

end Iso

section ToLE

/-- A `ModuleCat` isomorphism intertwining `r` and `s` gives a linear equivalence that does. -/
theorem toLE_conj {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (I : M ≅ N) {G : Type} (r : G → M → M)
    (s : G → N → N) (h : ∀ g y, I.hom.hom (r g y) = s g (I.hom.hom y)) (g : G) (y : M) :
    I.toLinearEquiv (r g y) = s g (I.toLinearEquiv y) := by
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply]
  exact h g y

end ToLE

section Pull

end Pull

end RamanujanPetersson.EtArithB3

end

end


