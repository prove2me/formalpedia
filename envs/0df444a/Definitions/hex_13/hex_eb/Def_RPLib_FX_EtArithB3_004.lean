-- Prove2me | Definitions.hex_13.hex_eb.Def_RPLib_FX_EtArithB3_004
-- name    : RPLib_FX_EtArithB3_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:57:41.040996+00:00
-- url     : https://prove2.me/theorems/13eb6f2a-7cdb-563f-9cc1-1504233462f2
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 004
-- statement:
--   File 004 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtPi1_Frob`: S4-EtPi1, O7 (part 1): Frobenius elements of `π₁(Spec A)` at closed points
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--   * `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
--   * `S4.Def_RP_EtArith_B3_PullA`: S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_2b.hex_5e.Def_RPLib_FX_EtArithB1_007

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 004

Declarations of the formalization of arithmetic monodromy along a closed immersion Spec B → Spec A of
normal noetherian domains (B = A/P, A_P a discrete valuation ring): a point w : O_A → O_B of the
pro-charts over A → B (IsPullPt, exists_pullPt), the induced continuous map iStar w hw : Pi1 B L →* Pi1 A K
onto the decomposition group of ker w (iStar_spec, continuous_iStar), the transport of Frobenius elements
(isFrobAt_iStar, isFrobPt_iStar) and the pull-back of the lisse sheaf F_V along i (pull_FV_iso), re-hosted
declaration by declaration from the library modules below, on top of the Galois cover, étale fundamental
group and étale sheaf libraries RPLib_FX_EtP1_*, RPLib_FX_EtPBC* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtPi1_Frob`: S4-EtPi1, O7 (part 1): Frobenius elements of `π₁(Spec A)` at closed points
* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
* `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
* `S4.Def_RP_EtArith_B3_PullA`: S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_GalSurj =====
section

/-!
# S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf

For `π₁ = Pi1 A K = Gal(K_U/K)` and a finite unramified Galois `L ⊆ K_U` with cover `C = coverOf L`:
* `resL_surjective`, `isOpen_ker_resL`: restriction `resL : π₁ ↠ Gal(L/K)` is onto with open kernel;
* `exists_resL_ker_le`: every open subgroup of `π₁` contains `ker resL` for some such `L`;
* `factorRep`: a representation `ρ'` of `π₁` with `ker resL ≤ ker ρ'` factors as `ρ ∘ resL` (`factorRep_resL`);
* `isOpen_ker_piRep`: for every `G`-module `V`, the `π₁`-representation `ρ ∘ resL` has open kernel;
* **`exists_lisse_of_rep`**: a representation of `π₁` on a finite `Λ`-module with open kernel is, up to
  isomorphism of the stalk, the Galois representation on the generic stalk `(F_V)_η̄` of the lisse sheaf `F_V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

variable {A K} (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem factorRep_comp (ρ' : Representation Λ (Pi1 A K) V) (hk : (resL A K L hL).ker ≤ ρ'.ker) :
    (factorRep L hL Λ ρ' hk).comp (resL A K L hL) = ρ' :=
  MonoidHom.ext (factorRep_resL L hL Λ ρ' hk)

/-- The `π₁`-representation of `F_V` at the generic point: `ρ ∘ resL`. -/
abbrev piRep (ρ : Representation Λ (coverOf A K L hL).G V) : Representation Λ (Pi1 A K) V :=
  ρ.comp (resL A K L hL)

variable (A K)

/-- **Essential surjectivity at the generic fibre.** A representation `ρ'` of `π₁ = Pi1 A K` on a finite
`Λ`-module `V` with open kernel factors as `ρ ∘ resL` through a finite unramified Galois `Gal(L/K)`, the sheaf
`F_V` of `coverOf L` is lisse, and its generic stalk is `V` with Galois action `ρ' ∘ genToPi1`. -/
theorem exists_lisse_of_rep [Module.Finite Λ V] (ρ' : Representation Λ (Pi1 A K) V)
    (hρ : IsOpen (ρ'.ker : Set (Pi1 A K))) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
      (ρ : Representation Λ (coverOf A K L hL).G V),
      piRep L hL Λ ρ = ρ' ∧ IsLisse Λ (FV (coverOf A K L hL) Λ ρ) ∧
      ∃ e : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) ≅ ModuleCat.of Λ V,
        ∀ (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)),
          e.hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
            ρ' (genToPi1 A K σ) (e.hom.hom w) := by
  obtain ⟨L, hL, hk⟩ := exists_resL_ker_le A K ρ'.ker hρ
  refine ⟨L, hL, factorRep L hL Λ ρ' hk, factorRep_comp L hL Λ ρ' hk, isLisse_FV Λ _,
    stalkFVAt Λ _ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL), fun σ w => ?_⟩
  rw [stalkFVGen_galRep, factorRep_resL]

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_EssSurj =====
section

/-!
# S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations

`A` is a noetherian integrally closed domain with fraction field `K`, `η` the generic point of `Spec A`.
* `full`: every Galois-equivariant map of generic stalks `F_η̄ → G_η̄` (`G` lisse) is the stalk of a sheaf map;
* `fibRep`: the Galois action on the generic stalk of a lisse `F` factors through `π₁ = Pi1 A K`, with open kernel
  (`isOpen_ker_fibRep`);
* `nonempty_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic;
* **`essSurj`**: every lisse `F` is isomorphic to the sheaf `F_V` of its fibre representation `V = F_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.EssSurj

open GenBr TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Full

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on `Spec A` with equivariantly isomorphic generic stalks are isomorphic.** -/
theorem nonempty_iso_of_stalk {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v)) :
    Nonempty (F ≅ G) := by
  have hinv : ∀ (σ : Gal (genPt A)) (w : stalk Λ G (genPt A)),
      e.inv.hom (galRep Λ G (genPt A) σ w) = galRep Λ F (genPt A) σ (e.inv.hom w) := by
    intro σ w
    have h := he σ (e.inv.hom w)
    rw [iso_inv_hom_apply] at h
    rw [← h, iso_hom_inv_apply]
  obtain ⟨φ, hφ⟩ := full A hG e.hom.hom he
  obtain ⟨ψ, hψ⟩ := full A hF e.inv.hom hinv
  let s := geomPtAt (genPt A)
  have h1 : φ ≫ ψ = 𝟙 F := stalk_faithful hF hF.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show ((s.stalkF Λ).map ψ).hom (((s.stalkF Λ).map φ).hom v) = v
    rw [hφ, hψ]
    exact iso_hom_inv_apply Λ e v)
  have h2 : ψ ≫ φ = 𝟙 G := stalk_faithful hG hG.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    show ((s.stalkF Λ).map φ).hom (((s.stalkF Λ).map ψ).hom w) = w
    rw [hφ, hψ]
    exact iso_inv_hom_apply Λ e w)
  exact ⟨⟨φ, ψ, h1, h2⟩⟩

end Full

section Rep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Essential surjectivity (O10f)**: every lisse sheaf `F` on `Spec A` is isomorphic to the sheaf `F_V` of a
representation of a finite unramified Galois group `Gal(L/K)` on `V = F_η̄` inflating to the fibre
representation of `F`. -/
theorem essSurj (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
      (ρ : Representation Λ (coverOf A K L hL).G (stalk Λ F (genPt A))),
      piRep L hL Λ ρ = fibRep A K F hF ∧ Nonempty (F ≅ FV (coverOf A K L hL) Λ ρ) := by
  have : Module.Finite Λ (stalk Λ F (genPt A)) := hF.finite_stalkF _
  obtain ⟨L, hL, ρ, hρ, hlis, e, he⟩ :=
    exists_lisse_of_rep A K Λ (fibRep A K F hF) (isOpen_ker_fibRep A K F hF)
  have he' : ∀ (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)),
      e.hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
        galRep Λ F (genPt A) σ (e.hom.hom w) := fun σ w =>
    (he σ w).trans (LinearMap.congr_fun (fibRep_genToPi1 A K F hF σ) _)
  obtain ⟨E⟩ := nonempty_iso_of_stalk A hlis hF e he'
  exact ⟨L, hL, ρ, hρ, ⟨E.symm⟩⟩

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

end

end

-- ===== S4.Def_RP_EtPi1_Frob =====
section

/-!
# S4-EtPi1, O7 (part 1): Frobenius elements of `π₁(Spec A)` at closed points

`A` a noetherian integrally closed domain, `K = Frac A`, `B = proChart A K A` the integral closure of `A` in `K_U`.

* `inertia_proChart_eq_bot`: every inertia group of `π₁ = Gal(K_U/K)` at a prime `M` of `B` is trivial (restrict to
  the finite unramified Galois levels `L ∈ unramSet A K`, which exhaust `K_U`);
* `IsFrobAt σ M P`: `σ • b ≡ b ^ #(A/P) (mod M)` for all `b`;
* `exists_isFrobAt`: at a maximal `P` with finite residue field and any prime `M` over it a Frobenius exists
  (`Lefschetz.exists_frob_pro` with `Ω = (B/M)^alg` and the `#(A/P)`-power Frobenius of `Ω`);
* `isFrobAt_unique`: it is unique (trivial inertia), `frobAt P M`;
* `isFrobAt_smul`, `frobAt_smul`: `Frob_{τM} = τ Frob_M τ⁻¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise

namespace RamanujanPetersson
namespace EtPi1

open CurveCoh GalCover Lefschetz

noncomputable section

section Frob

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- **Inertia in `π₁(Spec A)` is trivial** at every prime of the pro-chart. -/
theorem inertia_proChart_eq_bot (M : Ideal (proChart A K A)) [M.IsPrime] : M.inertia (Pi1 A K) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun τ hτ => ?_
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K {(x : AlgebraicClosure K)}
    (fun y hy => by rw [Finset.mem_singleton] at hy; exact hy ▸ x.2)
  have hLU : L ≤ maxUnram A K :=
    le_iSup (fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L, hL⟩
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have hxL : (x : AlgebraicClosure K) ∈ L :=
    hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
  have hQ : (M.comap (jPt A K hLU)).IsPrime := Ideal.comap_isPrime _ _
  have hres : resPt A K hLU τ ∈ (M.comap (jPt A K hLU)).inertia (L ≃ₐ[K] L) := fun b =>
    Ideal.mem_comap.2 (by rw [map_sub, jPt_smul]; exact hτ (jPt A K hLU b))
  rw [hL.2.2 _ hQ, Subgroup.mem_bot] at hres
  have h := resPt_apply A K hLU τ ⟨x, hxL⟩
  rw [hres, AlgEquiv.one_apply] at h
  apply Subtype.ext
  exact h.symm

end Frob

end

end EtPi1
end RamanujanPetersson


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

/-- **Uniqueness of the lift** (inertia of `π₁(A)` is trivial). -/
theorem lift_unique (w : proChart A K A →+* proChart B L B) {σ : Pi1 B L} {δ δ' : Pi1 A K}
    (h : ∀ b, w (δ • b) = σ • w b) (h' : ∀ b, w (δ' • b) = σ • w b) : δ = δ' := by
  haveI : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  have hmem : δ⁻¹ * δ' ∈ (RingHom.ker w).inertia (Pi1 A K) := fun b => by
    show (δ⁻¹ * δ') • b - b ∈ RingHom.ker w
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    apply MulAction.injective σ
    show σ • w ((δ⁻¹ * δ') • b) = σ • w b
    rw [← h, ← h', smul_smul, mul_inv_cancel_left]
  rw [inertia_proChart_eq_bot A K, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem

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

variable {A R T : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing T] [IsDomain T]
  (G : Type) [Group G] [Finite G] [MulSemiringAction G R] [SMulCommClass G A R]
  [Algebra.IsInvariant A R G]

/-- `τ` on the subring `φ.range`. -/
def rangeAutG (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) : φ.range ≃+* φ.range where
  toFun y := ⟨τ y, by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact h1 b⟩
  invFun y := ⟨τ.symm y, by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact h2 b⟩
  left_inv y := Subtype.ext (τ.symm_apply_apply _)
  right_inv y := Subtype.ext (τ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul τ _ _)
  map_add' x y := Subtype.ext (map_add τ _ _)

theorem quotientKerEquivRange_mk' (φ : R →+* T) (b : R) :
    ((RingHom.quotientKerEquivRange φ (Ideal.Quotient.mk _ b) : φ.range) : T) = φ b := rfl

/-- The automorphism of `R ⧸ ker φ` induced by `τ`. -/
def resAutG (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) (hA : ∀ a, τ (φ (algebraMap A R a)) = φ (algebraMap A R a)) :
    (R ⧸ RingHom.ker φ) ≃ₐ[A ⧸ (RingHom.ker φ).under A] (R ⧸ RingHom.ker φ) :=
  AlgEquiv.ofRingEquiv (f := ((RingHom.quotientKerEquivRange φ).trans (rangeAutG φ τ h1 h2)).trans
    (RingHom.quotientKerEquivRange φ).symm) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
      apply Subtype.ext
      show τ ((RingHom.quotientKerEquivRange φ (Ideal.Quotient.mk _ (algebraMap A R a)) :
          φ.range) : T) = _
      rw [quotientKerEquivRange_mk', hA]
      rfl)

theorem resAutG_mk (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) (hA : ∀ a, τ (φ (algebraMap A R a)) = φ (algebraMap A R a))
    (b : R) :
    ((RingHom.quotientKerEquivRange φ (resAutG φ τ h1 h2 hA (Ideal.Quotient.mk _ b)) : φ.range) : T) =
      τ (φ b) := by
  show ((RingHom.quotientKerEquivRange φ ((RingHom.quotientKerEquivRange φ).symm
    (rangeAutG φ τ h1 h2 (RingHom.quotientKerEquivRange φ (Ideal.Quotient.mk _ b)))) : φ.range) : T) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- **Lift** of `τ` to the decomposition group of `ker φ` (finite `G`). -/
theorem exists_lift_fin (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) (hA : ∀ a, τ (φ (algebraMap A R a)) = φ (algebraMap A R a)) :
    ∃ g : G, ∀ y, φ (g • y) = τ (φ y) := by
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨⟨g, hg⟩, hgσ⟩ := Ideal.Quotient.stabilizerHom_surjective G ((RingHom.ker φ).under A)
    (RingHom.ker φ) (resAutG φ τ h1 h2 hA)
  refine ⟨g, fun y => ?_⟩
  have hq : Ideal.Quotient.mk (RingHom.ker φ) (g • y) =
      resAutG φ τ h1 h2 hA (Ideal.Quotient.mk (RingHom.ker φ) y) := by
    rw [← hgσ]
    rfl
  have h := congrArg (fun z => ((RingHom.quotientKerEquivRange φ z : φ.range) : T)) hq
  rw [quotientKerEquivRange_mk', resAutG_mk] at h
  exact h

end LiftFin

section Roots

end Roots

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepL =====
section

/-!
# S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization

`L0` a finite Galois subextension of `K̄/K` unramified over `A` (`IsUnramifiedSub A K L0`), `Rp` a
Dedekind subring of `K` containing `A` (in use: the localization of `A` at a height-one prime).
* `iO`: the inclusion `integralClosure A L0 → integralClosure Rp L0`, `Gal(L0/K)`-equivariant;
* `inertia_S_eq_bot`: every inertia group of `Gal(L0/K)` on `integralClosure Rp L0` is trivial;
* `isGaloisGroup_S`: `Gal(L0/K)` is a Galois group of `integralClosure Rp L0` over `Rp`;
* **`isGalois_quot_S`**: for `Q` maximal over a maximal `p ⊂ Rp`, the residue extension is Galois
  (SepD: finite flat with trivial inertia);
* `exists_sep_poly`: a lift `G' ∈ Rp[X]` of a separable residue polynomial with `G'(s) ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson
open scoped Pointwise

section SepL

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

theorem mk_aeval_map (p : Ideal Rp) (Q : Ideal (integralClosure Rp L0)) [Q.LiesOver p]
    (s : integralClosure Rp L0) (G' : Polynomial Rp) :
    Ideal.Quotient.mk Q (Polynomial.aeval s G') =
      Polynomial.aeval (Ideal.Quotient.mk Q s) (G'.map (Ideal.Quotient.mk p)) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  rfl

variable [FiniteDimensional K L0] [IsGalois K L0] [IsDedekindDomain Rp]

theorem algebraMap_S_injective : Function.Injective (algebraMap Rp (integralClosure Rp L0)) := by
  intro x y hxy
  have h := congrArg (fun z : integralClosure Rp L0 => (z : L0)) hxy
  change algebraMap Rp L0 x = algebraMap Rp L0 y at h
  rw [IsScalarTower.algebraMap_apply Rp K L0 x, IsScalarTower.algebraMap_apply Rp K L0 y] at h
  exact Subtype.ext ((algebraMap K L0).injective h)

theorem isGaloisGroup_S : IsGaloisGroup (L0 ≃ₐ[K] L0) Rp (integralClosure Rp L0) := by
  haveI : IsFractionRing (integralClosure Rp L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension K L0
  exact IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) Rp (integralClosure Rp L0) K L0

end SepL

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepT =====
section

/-!
# S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover

`B = A/P` (`hP : a ∈ P ↔ a ↦ 0 in B`), `L = Frac B`, `Rp ⊂ K` the localization of `A` at `P`, assumed
Dedekind (a DVR in use). For `L0 ∈ unramSet A K` and a ring map `ψ : integralClosure A L0 → Ω` into a
field over `L`, compatible with `A → B → L` (`hψ`):
* `thetaP`: `A_P → L`, killing the maximal ideal (`thetaP_maximal`), `thetaBar : A_P/p → L`;
* `isSeparable_of_le_ker`: if `ker ψ ⊇ Q ∩ O_{L0}` for a maximal `Q ⊂ integralClosure Rp L0`, every `ψ y`
  is separable over `L` (SepL + clearing denominators: `integerNormalization`);
* **`isSeparable_psi`**: every `ψ y` is separable over `L` (translate `Q` by `Gal(L0/K)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section SepT

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp]

include hP

theorem algebraMap_AL_ne_zero {a : A} (ha : a ∉ P) :
    algebraMap B L (algebraMap A B a) ≠ 0 := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective B L)]
  exact fun h => ha ((hP a).2 h)

/-- `A_P → L` through `B = A/P`. -/
def thetaP : Rp →+* L :=
  IsLocalization.lift (M := P.primeCompl) (S := Rp) (g := (algebraMap B L).comp (algebraMap A B))
    fun s => isUnit_iff_ne_zero.2 (algebraMap_AL_ne_zero P hP s.2)

theorem thetaP_algebraMap (a : A) :
    thetaP P hP Rp (algebraMap A Rp a) = algebraMap B L (algebraMap A B a) :=
  IsLocalization.lift_eq _ a

/-- `A_P / p → L` for an ideal `p` killed by `thetaP`. -/
def thetaBar (p : Ideal Rp) (hp : ∀ x ∈ p, thetaP (L := L) P hP Rp x = 0) : Rp ⧸ p →+* L :=
  Ideal.Quotient.lift p (thetaP P hP Rp) hp

theorem thetaBar_mk_algebraMap (p : Ideal Rp) (hp : ∀ x ∈ p, thetaP (L := L) P hP Rp x = 0) (a : A) :
    thetaBar P hP Rp p hp (Ideal.Quotient.mk p (algebraMap A Rp a)) =
      algebraMap B L (algebraMap A B a) := by
  rw [thetaBar, Ideal.Quotient.lift_mk, thetaP_algebraMap]

theorem thetaP_maximal [IsLocalRing Rp] (x : Rp) (hx : x ∈ IsLocalRing.maximalIdeal Rp) :
    thetaP (L := L) P hP Rp x = 0 := by
  obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.surj P.primeCompl x
  have ha : a ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Rp P a ‹_›]
    change algebraMap A Rp a ∈ _
    rw [← hy]
    exact Ideal.mul_mem_right _ _ hx
  have h1 := congrArg (thetaP (L := L) P hP Rp) hy
  rw [map_mul, thetaP_algebraMap, thetaP_algebraMap, (hP a).1 ha, map_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right (algebraMap_AL_ne_zero (L := L) P hP s.2)

end SepT

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_PullA =====
section

/-!
# S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`

`i = iSp : Spec B → Spec A` for `A → B` (in use: the closed immersion of a curve), `w` a pro-chart point
(`IsPullPt w`), `i_* = iStar w hw`, `F_V = FV (coverOf A K L1 hL1) Λ ρ`.
* `jL`, `gamB`: `O_{L1} → O_A → O_B → K_U(B) → κ(η_B)^sep`; `lB = Spec gamB` lifts the geometric point
  `sB = η̄_B ≫ i` of `Spec A` to the cover (`hlB`);
* `actOfL_galSpec`: `σ ∈ Gal(η_B)` acts on the lift through `resL (i_* (genToPi1 σ))` (cf. GalGen's `galFV_gen`);
* `pullConj`, `fibRep_conj`: generic conjugation lemmas for `pullStalkIso` (all heavy data abstracted, so kernel
  checks stay cheap); `ePullE_conj`, `ePullE_fib`: the same for `F_V` with the stalk isomorphism `E` abstracted;
* the stalk isomorphism is `pullStalkIso ≪≫ stalkFVAt sB lB hlB : (i^* F_V)_{η̄_B} ≅ (F_V)_{sB} ≅ V`;
* **`ePull_fibRep`**: it sends `fibRep (i^* F_V) g` to `piRep ρ (i_* g)` for all `g ∈ π₁(B)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec
  RamanujanPetersson.EtSheaves.EssSurj RamanujanPetersson.EtLpsi RamanujanPetersson.EtArithB1 GalCover
  RamanujanPetersson.CurveCoh RamanujanPetersson.EtPi1

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Gen

end Gen

section PullA

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [IsIntegrallyClosed B] [Algebra A B] (w : proChart A K A →+* proChart B L B) (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]
  (ρ : Representation Λ (coverOf A K L1 hL1).G V)

theorem piRep_eq (x : Pi1 A K) : piRep L1 hL1 Λ ρ x = ρ (resL A K L1 hL1 x) :=
  MonoidHom.comp_apply _ _ _

end PullA

end RamanujanPetersson.EtArithB3

end

end


