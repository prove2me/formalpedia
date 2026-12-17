-- Prove2me | Definitions.hex_7d.hex_2e.Def_RPLib_FX_MoA_001
-- name    : RPLib_FX_MoA_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:19:46.275288+00:00
-- url     : https://prove2.me/theorems/7d2ec14d-133a-5d83-b603-38c8825ba991
-- title:
--   Katz's fourth-moment reduction, library file 001
-- statement:
--   File 001 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_Degeneration_PU1`: S4-Degeneration, pullback is unital (part 1): stalks of `tensPre`
--   * `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
--   * `S4.Def_RP_Degeneration_K8TS`: S4-Degeneration, K8a D4a (part 1): stalk maps along morphisms of points are monoidal
--   * `S4.Def_RP_Degeneration_K8TS2`: S4-Degeneration, K8a D4a (part 2): the stalk of a pullback is monoidal
--   * `S4.Def_RP_EtCupB_Pst`: S4-EtCup-B, file 36: naturality of the stalk pairings
--   * `S4.Def_RP_EtCupB_Ppf`: S4-EtCup-B, file 38: perfect pairings of lisse sheaves
--   * `S4.Def_RP_EtCupB_Fwi`: S4-EtCup-B, file 46a: the data of the relative line `pr : A¹_S ⟶ S`
--   * `S4.Def_RP_EtCupB_Wfb`: S4-EtCup-B, file 49: `W∞` of the fibres of the consumers' kernels
--   * `S4.Def_RP_EtCupB_Tpa`: S4-EtCup-B, file 47: the stalks of a tensor product of pairings
--   * `S4.Def_RP_EtLpsi_Dual`: S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`
--   * `S4.Def_RP_EtCupB_Fpr`: S4-EtCup-B, file 48: the perfect pairings of the consumers' kernels
--   * `S4.Def_RP_MomentA_Cha`: S4-MomentA, file 11: the two sheaf isomorphisms of a chain step
--   * `S4.Def_RP_MomentA_Gbv`: S4-MomentA, file 25: the rows `G` and `Ḡ` on `A²` live in degree 1 only
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_aa.hex_73.Def_RPLib_FX_EtCupB_002
import Definitions.hex_51.hex_8a.Def_RPLib_FX_EtCupB_003
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001

/-!
# Katz's fourth-moment reduction, library file 001

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_Degeneration_PU1`: S4-Degeneration, pullback is unital (part 1): stalks of `tensPre`
* `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
* `S4.Def_RP_Degeneration_K8TS`: S4-Degeneration, K8a D4a (part 1): stalk maps along morphisms of points are monoidal
* `S4.Def_RP_Degeneration_K8TS2`: S4-Degeneration, K8a D4a (part 2): the stalk of a pullback is monoidal
* `S4.Def_RP_EtCupB_Pst`: S4-EtCup-B, file 36: naturality of the stalk pairings
* `S4.Def_RP_EtCupB_Ppf`: S4-EtCup-B, file 38: perfect pairings of lisse sheaves
* `S4.Def_RP_EtCupB_Fwi`: S4-EtCup-B, file 46a: the data of the relative line `pr : A¹_S ⟶ S`
* `S4.Def_RP_EtCupB_Wfb`: S4-EtCup-B, file 49: `W∞` of the fibres of the consumers' kernels
* `S4.Def_RP_EtCupB_Tpa`: S4-EtCup-B, file 47: the stalks of a tensor product of pairings
* `S4.Def_RP_EtLpsi_Dual`: S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`
* `S4.Def_RP_EtCupB_Fpr`: S4-EtCup-B, file 48: the perfect pairings of the consumers' kernels
* `S4.Def_RP_MomentA_Cha`: S4-MomentA, file 11: the two sheaf isomorphisms of a chain step
* `S4.Def_RP_MomentA_Gbv`: S4-MomentA, file 25: the rows `G` and `Ḡ` on `A²` live in degree 1 only
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **`⊗` preserves `IsLisseProj`.** -/
theorem IsLisseProj.tens {F G : EtSh Λ X} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G) :
    IsLisseProj Λ (F ⊗ G) := by
  intro x
  obtain ⟨U, u, hu, M, hM, hMP, ⟨e⟩⟩ := hF x
  obtain ⟨V, v, hv, N, hN, hNP, ⟨e'⟩⟩ := hG x
  obtain ⟨W, w, hw, a, b, ha, hb⟩ := exists_common_refinement U V u v (hv.trans hu.symm)
  have : Etale W.hom := W.prop
  refine ⟨W, w, hw.trans hu, M ⊗ N, ?_, ?_, ⟨pullTensIso Λ W.hom F G ≪≫ tensorIso
    ((pullCongr Λ ha).app F ≪≫ restrictLocalIso U M e a)
    ((pullCongr Λ hb).app G ≪≫ restrictLocalIso V N e' b) ≪≫ constTensIso Λ W.left M N⟩⟩
  · change Module.Finite Λ (TensorProduct Λ M N)
    infer_instance
  · change Module.Projective Λ (TensorProduct Λ M N)
    infer_instance

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_Degeneration_PU1 =====
section

/-!
# S4-Degeneration, pullback is unital (part 1): stalks of `tensPre`

* **`fib_tensPre_μ`**: the presheaf-fibre `μ` followed by the fibre of `tensPre` is the (Mathlib, localized) `μ`
  of the sheaf fibre;
* **`fib_ptm_μ`**: through `sheafFiberComapIso`, the stalk of `pullTensMap` is the sheaf-fibre `μ` (L1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section L1

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

/-- **Stalks of `pullTensMap`** in Mathlib's monoidal structure of the sheaf fibres: through the
comparison `c = sheafFiberComapIso`, `pullTensMap` is `μ` of the fibre at `s ≫ f` against `μ` at `s`. -/
theorem fib_ptm_μ (F G : EtSh Λ Y) :
    Functor.LaxMonoidal.μ (comapPt f s).sheafFiber F G ≫
        (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).hom.app
          (F ⊗ G) ≫ s.point.sheafFiber.map (pullTensMap Λ f F G) =
      ((s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).hom.app F ⊗ₘ
          (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).hom.app G) ≫
        Functor.LaxMonoidal.μ s.point.sheafFiber ((pull f Λ).obj F) ((pull f Λ).obj G) := by
  have h := fib_tensUnitPre Λ f s F G
  erw [← comapIso_hom_app, ← comapIso_hom_app, ← tensPre_tensUnit, Functor.map_comp, Category.assoc] at h
  rw [fib_pullTensMap Λ f s F G, ← fib_tensPre_μ Λ (comapPt f s) F G, Category.assoc]
  erw [h]
  rw [Functor.Monoidal.μ_δ_assoc, fib_tensPre_μ]

end L1

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtLpsi_DualBij =====
section

/-!
# S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism

**`bijective_of_pair`** (algebra): for `A ≅ C ≅ D ≅ Λ` (free of rank one), `c : A → C` and `ev : C ⊗ B → D`, if
`ev ∘ (c ⊗ 1)` is surjective then `c` is bijective. **`isIso_of_pair`** is its `ModuleCat` form, and
**`isIso_curry`**: for an isomorphism `μ : P ⊗ F ≅ G` of etale sheaves whose stalks `P_s`, `Hom(F, G)_s`, `G_s` are
free of rank one, `curry μ : P ⟶ Hom(F, G)` is an isomorphism (stalks: `ev_s ∘ (curry_s ⊗ 1)` is the stalk of
`tensPre ≫ μ`, read through `δ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section Alg

variable {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- **A rank-one pairing detects bijectivity.** -/
theorem bijective_of_pair (eA : A ≃ₗ[R] R) (eC : C ≃ₗ[R] R) (eD : D ≃ₗ[R] R) (c : A →ₗ[R] C)
    (ev : C ⊗[R] B →ₗ[R] D) (h : Function.Surjective (ev ∘ₗ c.rTensor B)) : Function.Bijective c := by
  have hc : ∀ a, eC (c a) = eA a * eC (c (eA.symm 1)) := fun a => by
    have ha : eA a • eA.symm 1 = a := by
      rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [← ha]
    rw [_root_.map_smul, _root_.map_smul, smul_eq_mul]
  have himg : ∀ t, ∃ r, eD ((ev ∘ₗ c.rTensor B) t) = eC (c (eA.symm 1)) * r := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
    | tmul a b =>
      refine ⟨eA a * eD (ev (eC.symm 1 ⊗ₜ b)), ?_⟩
      have hca : c a = (eA a * eC (c (eA.symm 1))) • eC.symm 1 := by
        apply eC.injective
        rw [_root_.map_smul, hc, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, hca, ← TensorProduct.smul_tmul', _root_.map_smul,
        _root_.map_smul, smul_eq_mul]
      ring
    | add t t' ht ht' =>
      obtain ⟨r, hr⟩ := ht
      obtain ⟨r', hr'⟩ := ht'
      exact ⟨r + r', by rw [map_add, map_add, hr, hr', mul_add]⟩
  obtain ⟨t, ht⟩ := h (eD.symm 1)
  obtain ⟨r, hr⟩ := himg t
  rw [ht, LinearEquiv.apply_symm_apply] at hr
  have hu : IsUnit (eC (c (eA.symm 1))) := IsUnit.of_mul_eq_one r hr.symm
  refine ⟨fun a a' haa => ?_, fun y => ?_⟩
  · have h2 := congrArg eC haa
    rw [hc, hc a'] at h2
    exact eA.injective (hu.mul_right_cancel h2)
  · refine ⟨eA.symm (eC y * ↑hu.unit⁻¹), eC.injective ?_⟩
    rw [hc, LinearEquiv.apply_symm_apply, mul_assoc, IsUnit.val_inv_mul, mul_one]

end Alg

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **`bijective_of_pair` in `ModuleCat`.** -/
theorem isIso_of_pair {A B C D : ModuleCat.{u} Λ} (eA : A ≅ ModuleCat.of Λ Λ) (eC : C ≅ ModuleCat.of Λ Λ)
    (eD : D ≅ ModuleCat.of Λ Λ) (c : A ⟶ C) (ev : C ⊗ B ⟶ D) [IsIso ((c ▷ B) ≫ ev)] : IsIso c := by
  have hb := (ConcreteCategory.bijective_of_isIso ((c ▷ B) ≫ ev)).2
  have hc := bijective_of_pair eA.toLinearEquiv eC.toLinearEquiv eD.toLinearEquiv c.hom ev.hom hb
  exact (ConcreteCategory.isIso_iff_bijective c).2 hc

variable {X : Scheme.{u}}

/-- **A rank-one pairing of sheaves curries to an isomorphism.** -/
theorem isIso_curry {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) [IsIso μ]
    (hP : ∀ s : GeomPt X, Nonempty ((s.stalkF Λ).obj P ≅ ModuleCat.of Λ Λ))
    (hH : ∀ s : GeomPt X, Nonempty ((s.stalkF Λ).obj (homSh F G) ≅ ModuleCat.of Λ Λ))
    (hG : ∀ s : GeomPt X, Nonempty ((s.stalkF Λ).obj G ≅ ModuleCat.of Λ Λ)) : IsIso (curry μ) := by
  rw [isIso_iff_stalk]
  intro x
  obtain ⟨eP⟩ := hP (geomPtAt x)
  obtain ⟨eH⟩ := hH (geomPtAt x)
  obtain ⟨eG⟩ := hG (geomPtAt x)
  have hμ : IsIso μ.hom := Functor.map_isIso (ObjectProperty.ι _) μ
  have e1 : ((geomPtAt x).point.presheafFiber.map (curry μ).hom ▷ (geomPtAt x).point.presheafFiber.obj F.obj) ≫
      inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber (homSh F G).obj F.obj) ≫
        (geomPtAt x).point.presheafFiber.map (evPre F G) =
      inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber P.obj F.obj) ≫
        (geomPtAt x).point.presheafFiber.map (tensPre Λ P F) ≫ (geomPtAt x).point.presheafFiber.map μ.hom := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, Functor.OplaxMonoidal.δ_natural_left, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Functor.map_comp, curry_ev, Functor.map_comp]
  have : IsIso (((geomPtAt x).point.presheafFiber.map (curry μ).hom ▷
      (geomPtAt x).point.presheafFiber.obj F.obj) ≫
      inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber (homSh F G).obj F.obj) ≫
        (geomPtAt x).point.presheafFiber.map (evPre F G)) := by
    rw [e1]; infer_instance
  exact isIso_of_pair (B := (geomPtAt x).point.presheafFiber.obj F.obj) eP eH eG
    ((geomPtAt x).point.presheafFiber.map (curry μ).hom)
    (inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber (homSh F G).obj F.obj) ≫
      (geomPtAt x).point.presheafFiber.map (evPre F G))

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_Degeneration_K8TS =====
section

/-!
# S4-Degeneration, K8a D4a (part 1): stalk maps along morphisms of points are monoidal

For a morphism of points `h : Φ₁ ⟶ Φ₂` of the small étale site:
* `pf_μ_natural`: `h.presheafFiber` commutes with `μ` (from `presheafFiber_δ_natural`, `μ = δ⁻¹`);
* **`sf_μ_natural`**: `h.sheafFiber` commutes with Mathlib's `μ` of the sheaf fibres (through `fib_tensPre_μ`);
* `ptIso_μ`: the same for `ptIsoSheafFiber` (with PU1 `fib_ptm_μ` this makes `pullStalkIso` monoidal).
These feed `eG` (and the Frobenius `phiIso`) of a tensor product of Weil sheaves.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi

universe u

variable (Λ : Type u) [CommRing Λ]

/-- Morphisms of points commute with `μ` of the presheaf fibres. -/
theorem pf_μ_natural {Z : Scheme.{u}} {Φ₁ Φ₂ : Point.{u} Z.smallEtaleTopology} (h : Φ₁ ⟶ Φ₂)
    (P Q : Z.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) :
    Functor.LaxMonoidal.μ Φ₂.presheafFiber P Q ≫ h.presheafFiber.app (P ⊗ Q) =
      (h.presheafFiber.app P ⊗ₘ h.presheafFiber.app Q) ≫ Functor.LaxMonoidal.μ Φ₁.presheafFiber P Q := by
  have hδ := presheafFiber_δ_natural h P Q
  rw [← cancel_mono (Functor.OplaxMonoidal.δ Φ₁.presheafFiber P Q)]
  simp only [Category.assoc, hδ, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- **Morphisms of points commute with `μ` of the sheaf fibres.** -/
theorem sf_μ_natural {Z : Scheme.{u}} {Φ₁ Φ₂ : Point.{u} Z.smallEtaleTopology} (h : Φ₁ ⟶ Φ₂)
    (A B : EtSh Λ Z) :
    Functor.LaxMonoidal.μ (Φ₂.sheafFiber (A := ModuleCat.{u} Λ)) A B ≫ h.sheafFiber.app (A ⊗ B) =
      (h.sheafFiber.app A ⊗ₘ h.sheafFiber.app B) ≫
        Functor.LaxMonoidal.μ (Φ₁.sheafFiber (A := ModuleCat.{u} Λ)) A B := by
  rw [← fib_tensPre_μ Λ Φ₂ A B, ← fib_tensPre_μ Λ Φ₁ A B]
  have hn := h.presheafFiber.naturality (tensPre Λ A B)
  erw [Category.assoc, hn, ← Category.assoc, pf_μ_natural Λ h A.obj B.obj, Category.assoc]

/-- `ptIsoSheafFiber` commutes with `μ`. -/
theorem ptIso_μ {Z : Scheme.{u}} {Φ₁ Φ₂ : Point.{u} Z.smallEtaleTopology} (e : Φ₁ ≅ Φ₂) (A B : EtSh Λ Z) :
    Functor.LaxMonoidal.μ (Φ₂.sheafFiber (A := ModuleCat.{u} Λ)) A B ≫ (ptIsoSheafFiber Λ e).hom.app (A ⊗ B) =
      ((ptIsoSheafFiber Λ e).hom.app A ⊗ₘ (ptIsoSheafFiber Λ e).hom.app B) ≫
        Functor.LaxMonoidal.μ (Φ₁.sheafFiber (A := ModuleCat.{u} Λ)) A B :=
  sf_μ_natural Λ e.hom A B

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_Degeneration_K8TS2 =====
section

/-!
# S4-Degeneration, K8a D4a (part 2): the stalk of a pullback is monoidal

* **`pullStalkIso_μ`**: `pullStalkIso` (`(f^*F)_s ≅ F_{s ≫ f}`) is monoidal against `pullTensMap` and Mathlib's `μ`
  of the sheaf fibres (S4-Degeneration PU1 `fib_ptm_μ` for `sheafFiberComapIso`, `ptIso_μ` for the point iso).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi

universe u

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

theorem pullStalkIso_hom_app (A : EtSh Λ Y) :
    (pullStalkIso f Λ s).hom.app A =
      (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).inv.app A ≫
        (ptIsoSheafFiber Λ (comapPtIso f s)).hom.app A := rfl

/-- **The stalk of a pullback is monoidal**: `pullStalkIso` against `pullTensMap` and `μ`. -/
theorem pullStalkIso_μ (F G : EtSh Λ Y) :
    Functor.LaxMonoidal.μ s.point.sheafFiber ((pull f Λ).obj F) ((pull f Λ).obj G) ≫
        s.point.sheafFiber.map (inv (pullTensMap Λ f F G)) ≫ (pullStalkIso f Λ s).hom.app (F ⊗ G) =
      ((pullStalkIso f Λ s).hom.app F ⊗ₘ (pullStalkIso f Λ s).hom.app G) ≫
        Functor.LaxMonoidal.μ (s.map f).point.sheafFiber F G := by
  have h1 := fib_ptm_μ Λ f s F G
  have h2 := ptIso_μ Λ (comapPtIso f s) F G
  refine (cancel_epi ((s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
    (ModuleCat.{u} Λ)).hom.app F ⊗ₘ (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
    (ModuleCat.{u} Λ)).hom.app G)).1 ?_
  rw [pullStalkIso_hom_app, pullStalkIso_hom_app, pullStalkIso_hom_app, ← tensorHom_comp_tensorHom,
    Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
    id_tensorHom_id, Category.id_comp, ← h2]
  erw [← reassoc_of% h1]
  erw [← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app_assoc]

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtCupB_Pst =====
section

/-!
# S4-EtCup-B, file 36: naturality of the stalk pairings

* `stkPair_eq_μ`: `stkPair s φ = μ_s ≫ φ_s` with Mathlib's `μ` of the sheaf fibre;
* `cPair_tensorHom`: `cPair s ((f ⊗ g) ≫ φ) a b = cPair s φ (f_s a) (g_s b)`; `cPair_comp`: postcomposition;
* **`cPair_pull_closed`**: at a closed point `y` of `X`, the stalk pairing of `k^*φ` is that of `φ` at `k y`
  (through `stalkPullClosedIso`); `bijective_cPair_pull`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite GrothendieckTopology TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.Degeneration

section Alg

theorem pullPair_alg {C : Type*} [Category C] [MonoidalCategory C] {A1 B1 AB1 AB1' T1 A2 B2 AB2 T2 A3 B3 AB3 T3 : C}
    (μ1 : A1 ⊗ B1 ⟶ AB1) (i : AB1 ⟶ AB1') (p : AB1' ⟶ T1) (ψA : A1 ⟶ A2) (ψB : B1 ⟶ B2) (ψAB : AB1' ⟶ AB2)
    (ψT : T1 ⟶ T2) (μ2 : A2 ⊗ B2 ⟶ AB2) (h1 : μ1 ≫ i ≫ ψAB = (ψA ⊗ₘ ψB) ≫ μ2) (q : AB2 ⟶ T2)
    (n1 : p ≫ ψT = ψAB ≫ q) (χA : A2 ⟶ A3) (χB : B2 ⟶ B3) (χAB : AB2 ⟶ AB3) (χT : T2 ⟶ T3) (μ3 : A3 ⊗ B3 ⟶ AB3)
    (h2 : μ2 ≫ χAB = (χA ⊗ₘ χB) ≫ μ3) (r : AB3 ⟶ T3) (n2 : q ≫ χT = χAB ≫ r) :
    (μ1 ≫ i ≫ p) ≫ ψT ≫ χT = ((ψA ≫ χA) ⊗ₘ (ψB ≫ χB)) ≫ μ3 ≫ r := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [← reassoc_of% h2, ← n2, ← reassoc_of% h1, ← reassoc_of% n1]

/-- The curried form of an identity of pairings. -/
theorem pairMod_alg {Λ : Type} [CommRing Λ] {A1 B1 T1 A2 B2 T2 : ModuleCat.{0} Λ} {P : A1 ⊗ B1 ⟶ T1} {t : T1 ⟶ T2}
    {f : A1 ⟶ A2} {g : B1 ⟶ B2} {Q : A2 ⊗ B2 ⟶ T2} (h : P ≫ t = (f ⊗ₘ g) ≫ Q) (a : A1) (b : B1) :
    t.hom (TensorProduct.curry P.hom a b) = TensorProduct.curry Q.hom (f.hom a) (g.hom b) :=
  ConcreteCategory.congr_hom h (a ⊗ₜ[Λ] b)

end Alg

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

theorem cPair_comp (s : GeomPt X) {A B T T' : EtSh Λ X} (φ : A ⊗ B ⟶ T) (g : T ⟶ T') (a : stkM s A) (b : stkM s B) :
    cPair s (φ ≫ g) a b = ((s.stalkF Λ).map g).hom (cPair s φ a b) := by
  change (stkPair s (φ ≫ g)).hom (a ⊗ₜ b) = ((s.stalkF Λ).map g).hom ((stkPair s φ).hom (a ⊗ₜ b))
  rw [stkPair_eq_μ, stkPair_eq_μ, Functor.map_comp, ← Category.assoc]
  rfl

section Pull

variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (k : X ⟶ S) [LocallyOfFiniteType (k ≫ gS)]

theorem stkPair_pull_closed (y : X) (hy : IsClosed ({y} : Set X)) {A B T : EtSh Λ S} (φ : A ⊗ B ⟶ T) :
    stkPair (geomPtAt y) (inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ (stalkPullClosedIso Λ gS k y hy T).hom =
      ((stalkPullClosedIso Λ gS k y hy A).hom ⊗ₘ (stalkPullClosedIso Λ gS k y hy B).hom) ≫
        stkPair (geomPtAt (k y)) φ := by
  rw [stkPair_eq_μ, stkPair_eq_μ, Functor.map_comp]
  exact pullPair_alg _ _ _ _ _ _ _ _ (pullStalkIso_μ Λ k (geomPtAt y) A B) _
    ((pullStalkIso k Λ (geomPtAt y)).hom.naturality φ) _ _ _ _ _ (ptIso_μ Λ _ A B) _
    ((ptIsoSheafFiber Λ _).hom.naturality φ)

/-- **The stalk pairing of a pulled back pairing** at a closed point. -/
theorem cPair_pull_closed (y : X) (hy : IsClosed ({y} : Set X)) {A B T : EtSh Λ S} (φ : A ⊗ B ⟶ T)
    (a : stkM (geomPtAt y) ((pull k Λ).obj A)) (b : stkM (geomPtAt y) ((pull k Λ).obj B)) :
    (stalkPullClosedIso Λ gS k y hy T).hom.hom (cPair (geomPtAt y) (inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) a b) =
      cPair (geomPtAt (k y)) φ ((stalkPullClosedIso Λ gS k y hy A).hom.hom a)
        ((stalkPullClosedIso Λ gS k y hy B).hom.hom b) :=
  pairMod_alg (stkPair_pull_closed gS k y hy φ) a b

end Pull

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Ppf =====
section

/-!
# S4-EtCup-B, file 38: perfect pairings of lisse sheaves

For `F`, `G` lisse with projective values and `e : F ⊗ G ⟶ Λ` with `curry e` an isomorphism:
* `cPair_bijective_of_curry`: every stalk pairing of `e` is bijective;
* **`isIso_curry_swap_lisse`**: `curry (swap ≫ e)` is an isomorphism;
* **`isIso_curry_pullPair`**: `curry` of the pulled back pairing is an isomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtCupA RamanujanPetersson.EtPBC.EtMV

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

section Geo

end Geo

section Pull

variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (k : X ⟶ S) [LocallyOfFiniteType (k ≫ gS)]

include gS in
/-- Perfectness of stalk pairings passes to the pullback, at closed points. -/
theorem cPair_pull_bijective (y : X) (hy : IsClosed ({y} : Set X)) {A B T : EtSh Λ S} (φ : A ⊗ B ⟶ T) {T' : EtSh Λ X}
    (t : (pull k Λ).obj T ≅ T') (h : Function.Bijective (cPair (geomPtAt (k y)) φ)) :
    Function.Bijective (cPair (geomPtAt y) ((inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ t.hom)) := by
  let eA : stkM (geomPtAt y) ((pull k Λ).obj A) ≃ₗ[Λ] stkM (geomPtAt (k y)) A :=
    (stalkPullClosedIso Λ gS k y hy A).toLinearEquiv
  let eB : stkM (geomPtAt y) ((pull k Λ).obj B) ≃ₗ[Λ] stkM (geomPtAt (k y)) B :=
    (stalkPullClosedIso Λ gS k y hy B).toLinearEquiv
  let eT : stkM (geomPtAt y) ((pull k Λ).obj T) ≃ₗ[Λ] stkM (geomPtAt (k y)) T :=
    (stalkPullClosedIso Λ gS k y hy T).toLinearEquiv
  let et : stkM (geomPtAt y) ((pull k Λ).obj T) ≃ₗ[Λ] stkM (geomPtAt y) T' :=
    (((geomPtAt y).stalkF Λ).mapIso t).toLinearEquiv
  have key : ∀ a b, cPair (geomPtAt y) ((inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ t.hom) a b =
      et (eT.symm (cPair (geomPtAt (k y)) φ (eA a) (eB b))) := fun a b => by
    refine (cPair_comp (geomPtAt y) _ t.hom a b).trans (congrArg et ?_)
    rw [LinearEquiv.eq_symm_apply]
    exact cPair_pull_closed gS k y hy φ a b
  have h3 : (cPair (geomPtAt y) ((inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ t.hom) : _ → _) =
      (LinearEquiv.arrowCongr eB.symm (eT.symm.trans et)) ∘ cPair (geomPtAt (k y)) φ ∘ eA := by
    funext a
    refine LinearMap.ext fun b => (key a b).trans ?_
    simp [LinearEquiv.arrowCongr_apply]
  rw [h3]
  exact (LinearEquiv.bijective _).comp (h.comp eA.bijective)

include gS in
/-- **The pullback of a perfect pairing is perfect.** -/
theorem isIso_curry_pullPair [Finite Λ] {F G : EtSh Λ S} (hG : IsLisseProj Λ G) (e : F ⊗ G ⟶ unitSh Λ S)
    (he : IsIso (EtLpsi.curry e)) : IsIso (EtLpsi.curry (pullPair Λ k e)) := by
  refine isIso_curry_lisse (k ≫ gS) (hG.pull k).isLisse _ fun x hx => ?_
  have h := cPair_pull_bijective gS k x hx e (pullUnit Λ k).symm (cPair_bijective_of_curry hG e he _)
  rwa [Category.assoc] at h

end Pull

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fwi =====
section

/-!
# S4-EtCup-B, file 46a: the data of the relative line `pr : A¹_S ⟶ S`

* `FibWInf`: `W∞` on every `K`-rational fibre; `fibWInf_pair`: it passes through a perfect pairing;
* `trOver`: the trace `R² pr_! Λ ≅ Λ(-1)` (an isomorphism);
* `kunHyp_over`: `KunHyp` from `W∞` of the fibres and freeness of `R¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

/-- `W∞` on every `K`-rational fibre of a sheaf on `A¹_S`. -/
def FibWInf (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] {S : Scheme.{0}}
    (gS : S ⟶ Spec (CommRingCat.of K)) (F : EtSh Λ (pullback (A1.toSpecK K) gS)) : Prop :=
  ∀ (s : GeomPt S) [IsIso (s.pt ≫ gS)], EtH2W.WInf K ((pull (fibSec K gS s) Λ).obj F)

section Tr

end Tr

section Main

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ)
  [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}}
  [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

omit [IsNoetherianRing Λ] [IsLocalRing Λ] [Module.Injective Λ Λ] in
/-- `W∞` of the fibres passes through a perfect pairing. -/
theorem fibWInf_pair {F G : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ (pullback (A1.toSpecK K) gS)) (he : IsIso (curry e)) (hW : FibWInf K gS F) :
    FibWInf K gS G := by
  intro s hs
  have h2 : LocallyOfFiniteType (fibSec K gS s ≫ pullback.snd (A1.toSpecK K) gS ≫ gS) := by
    rw [← pullback.condition, ← Category.assoc, fibSec_fst, Category.id_comp]; infer_instance
  exact wInf_pair K Λ (hF.pull _) (hG.pull _) (pullPair Λ (fibSec K gS s) e)
    (isIso_curry_pullPair (pullback.snd (A1.toSpecK K) gS ≫ gS) (fibSec K gS s) hG e he) (hW s)

end Main

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Wfb =====
section

/-!
# S4-EtCup-B, file 49: `W∞` of the fibres of the consumers' kernels

* `wInf_of_iso`: `W∞` is invariant under isomorphisms;
* **`fibWInf_g2`**: `famSh (T^N + aT + bT^e) F` has `W∞` on every fibre when all `∞`-breaks of `F` are `< N` (S4-MomentA);
* **`fibWInf_line`**: `lineSh 0 (x) G` has `W∞` on every fibre when all `∞`-breaks of `G` are `> 1` (S4-FourierC).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtPBC RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA
  RamanujanPetersson.EtFinite Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **`W∞` on the fibres `F ⊗ L_ψ(T^N + aT + bT^e)`** of S4-AuxSheaf's kernel. -/
theorem fibWInf_g2 (F : EtSh Λ (A1 K)) (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N)
    (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ)) :
    FibWInf K (AnP.toSpecK K 2) (famSh Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) F) := by
  intro s hs
  obtain ⟨a, ha⟩ := exists_fibSec_liftP K (AnP.toSpecK K 2) s (zc K 0)
  obtain ⟨b, hb⟩ := exists_fibSec_liftP K (AnP.toSpecK K 2) s (zc K 1)
  have hf := fibSec_famFn K (AnP.toSpecK K 2) s (X ^ N) X (X ^ e) (zc K 0) (zc K 1) a b ha hb
  have hdeg := natDegree_g2 K N e a b hN he
  have hFb' : EtH2W.UpperTriv K F ((X ^ N + C a * X + C b * X ^ e : K[X]).natDegree : ℚ) := by
    rw [hdeg]
    exact hFb
  exact wInf_of_iso K (fibFamIsoF Fq K Λ ψ (AnP.toSpecK K 2) s _ _ hf F).symm
    (EtH2W.wInf_tens_Lpsi_brk Fq ψ K l hl m hΛ F (X ^ N + C a * X + C b * X ^ e) (by rw [hdeg]; omega)
      (by rw [hdeg]; exact hpN) hψ hFb')

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Tpa =====
section

/-!
# S4-EtCup-B, file 47: the stalks of a tensor product of pairings

* `bijective_tens`: the tensor product of two perfect pairings of finite free modules is perfect;
* `tensPair e₁ e₂ m : (A₁ ⊗ A₂) ⊗ (B₁ ⊗ B₂) ⟶ T` and **`cPair_tensPair`**: its stalk pairing on pure tensors;
* **`bijective_cPair_tensPair`**: perfect stalks from perfect stalks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite GrothendieckTopology TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLpsi

section Alg

variable {Λ M₁ M₂ N₁ N₂ T₁ T₂ T : Type} [CommRing Λ] [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
  [AddCommGroup N₁] [Module Λ N₁] [AddCommGroup N₂] [Module Λ N₂] [AddCommGroup T₁] [Module Λ T₁] [AddCommGroup T₂]
  [Module Λ T₂] [AddCommGroup T] [Module Λ T]

/-- **The tensor product of perfect pairings is perfect.** -/
theorem bijective_tens [Module.Free Λ N₁] [Module.Finite Λ N₁] [Module.Free Λ N₂] [Module.Finite Λ N₂]
    (P₁ : M₁ →ₗ[Λ] N₁ →ₗ[Λ] T₁) (P₂ : M₂ →ₗ[Λ] N₂ →ₗ[Λ] T₂) (h₁ : Function.Bijective P₁) (h₂ : Function.Bijective P₂)
    (t₁ : T₁ ≃ₗ[Λ] Λ) (t₂ : T₂ ≃ₗ[Λ] Λ) (c : T₁ ⊗[Λ] T₂ ≃ₗ[Λ] T) (Q : M₁ ⊗[Λ] M₂ →ₗ[Λ] N₁ ⊗[Λ] N₂ →ₗ[Λ] T)
    (h : ∀ a₁ a₂ b₁ b₂, Q (a₁ ⊗ₜ a₂) (b₁ ⊗ₜ b₂) = c (P₁ a₁ b₁ ⊗ₜ P₂ a₂ b₂)) : Function.Bijective Q := by
  let t : T ≃ₗ[Λ] Λ := (c.symm.trans (TensorProduct.congr t₁ t₂)).trans (TensorProduct.lid Λ Λ)
  let D₁ : M₁ ≃ₗ[Λ] Module.Dual Λ N₁ := (LinearEquiv.ofBijective P₁ h₁).trans (LinearEquiv.congrRight t₁)
  let D₂ : M₂ ≃ₗ[Λ] Module.Dual Λ N₂ := (LinearEquiv.ofBijective P₂ h₂).trans (LinearEquiv.congrRight t₂)
  let E : M₁ ⊗[Λ] M₂ ≃ₗ[Λ] Module.Dual Λ (N₁ ⊗[Λ] N₂) :=
    (TensorProduct.congr D₁ D₂).trans (TensorProduct.dualDistribEquiv Λ N₁ N₂)
  have hQ : ((LinearEquiv.congrRight t).toLinearMap ∘ₗ Q : M₁ ⊗[Λ] M₂ →ₗ[Λ] N₁ ⊗[Λ] N₂ →ₗ[Λ] Λ) = E.toLinearMap := by
    refine TensorProduct.ext' fun a₁ a₂ => TensorProduct.ext' fun b₁ b₂ => ?_
    change t (Q (a₁ ⊗ₜ a₂) (b₁ ⊗ₜ b₂)) = t₁ (P₁ a₁ b₁) * t₂ (P₂ a₂ b₂)
    rw [h]
    change TensorProduct.lid Λ Λ (TensorProduct.congr t₁ t₂ (c.symm (c (P₁ a₁ b₁ ⊗ₜ P₂ a₂ b₂)))) = _
    rw [LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]
  have hE : Function.Bijective ((LinearEquiv.congrRight t : (N₁ ⊗[Λ] N₂ →ₗ[Λ] T) ≃ₗ[Λ] _) ∘ Q) := by
    have h0 : ((LinearEquiv.congrRight t : (N₁ ⊗[Λ] N₂ →ₗ[Λ] T) ≃ₗ[Λ] _) ∘ Q) = E := by
      funext x
      exact congrArg (fun f => f x) hQ
    rw [h0]
    exact E.bijective
  exact (Function.Bijective.of_comp_iff' (LinearEquiv.bijective _) _).1 hE

end Alg

attribute [local instance] Sheaf.braidedCategory

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- The sheaf fibre is braided. -/
@[reducible] def laxBraidedFib (s : GeomPt X) : (s.point.sheafFiber (A := ModuleCat.{0} Λ)).LaxBraided where
  braided P Q := by
    have h := stkPair_swap s (𝟙 (Q ⊗ P : EtSh Λ X))
    rw [stkPair_eq_μ, stkPair_eq_μ, Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

/-- **The tensor product of two pairings.** -/
def tensPair {A₁ A₂ B₁ B₂ T₁ T₂ T : EtSh Λ X} (e₁ : A₁ ⊗ B₁ ⟶ T₁) (e₂ : A₂ ⊗ B₂ ⟶ T₂) (m : T₁ ⊗ T₂ ⟶ T) :
    (A₁ ⊗ A₂) ⊗ (B₁ ⊗ B₂) ⟶ T := tensorμ A₁ A₂ B₁ B₂ ≫ (e₁ ⊗ₘ e₂) ≫ m

theorem stkPair_tensPair (s : GeomPt X) {A₁ A₂ B₁ B₂ T₁ T₂ T : EtSh Λ X} (e₁ : A₁ ⊗ B₁ ⟶ T₁) (e₂ : A₂ ⊗ B₂ ⟶ T₂)
    (m : T₁ ⊗ T₂ ⟶ T) :
    (Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) A₁ A₂ ⊗ₘ
        Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) B₁ B₂) ≫ stkPair s (tensPair e₁ e₂ m) =
      tensorμ (stkM s A₁) (stkM s A₂) (stkM s B₁) (stkM s B₂) ≫ (stkPair s e₁ ⊗ₘ stkPair s e₂) ≫ stkPair s m := by
  let _ := laxBraidedFib (Λ := Λ) s
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc (s.point.sheafFiber (A := ModuleCat.{0} Λ)) A₁ A₂ B₁ B₂
    ((s.point.sheafFiber (A := ModuleCat.{0} Λ)).map ((e₁ ⊗ₘ e₂) ≫ m))
  rw [stkPair_eq_μ, stkPair_eq_μ, stkPair_eq_μ, stkPair_eq_μ, tensPair, Functor.map_comp]
  refine Eq.trans h.symm ?_
  rw [Functor.map_comp, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_assoc]
  rfl

/-- **The stalk pairing of `tensPair` on pure tensors.** -/
theorem cPair_tensPair (s : GeomPt X) {A₁ A₂ B₁ B₂ T₁ T₂ T : EtSh Λ X} (e₁ : A₁ ⊗ B₁ ⟶ T₁) (e₂ : A₂ ⊗ B₂ ⟶ T₂)
    (m : T₁ ⊗ T₂ ⟶ T) (a₁ : stkM s A₁) (a₂ : stkM s A₂) (b₁ : stkM s B₁) (b₂ : stkM s B₂) :
    cPair s (tensPair e₁ e₂ m)
        ((Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) A₁ A₂).hom (a₁ ⊗ₜ[Λ] a₂))
        ((Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) B₁ B₂).hom (b₁ ⊗ₜ[Λ] b₂)) =
      (stkPair s m).hom (cPair s e₁ a₁ b₁ ⊗ₜ[Λ] cPair s e₂ a₂ b₂) :=
  congrArg (fun t => t.hom ((a₁ ⊗ₜ[Λ] a₂) ⊗ₜ[Λ] (b₁ ⊗ₜ[Λ] b₂))) (stkPair_tensPair s e₁ e₂ m)

theorem isIso_μ_fib (s : GeomPt X) (P Q : EtSh Λ X) :
    IsIso (Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) P Q) := by
  have h : (tensStalk s P Q).inv = Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) P Q := by
    rw [← Degeneration.fib_tensPre_μ Λ s.point P Q]
    change inv (Functor.OplaxMonoidal.δ s.point.presheafFiber P.obj Q.obj) ≫
      s.point.presheafFiber.map (tensPre Λ P Q) = _
    congr 1
  rw [← h]
  infer_instance

theorem isIso_stkPair (s : GeomPt X) {A B T : EtSh Λ X} (m : A ⊗ B ⟶ T) [IsIso m] : IsIso (stkPair s m) := by
  have := isIso_μ_fib (Λ := Λ) s A B
  rw [stkPair_eq_μ]
  infer_instance

/-- **Perfect stalks of `tensPair`.** -/
theorem bijective_cPair_tensPair (s : GeomPt X) {A₁ A₂ B₁ B₂ T₁ T₂ T : EtSh Λ X} (e₁ : A₁ ⊗ B₁ ⟶ T₁)
    (e₂ : A₂ ⊗ B₂ ⟶ T₂) (m : T₁ ⊗ T₂ ⟶ T) [IsIso m] (f₁ : Module.Free Λ (stkM s B₁)) (f₂ : Module.Free Λ (stkM s B₂))
    (g₁ : Module.Finite Λ (stkM s B₁)) (g₂ : Module.Finite Λ (stkM s B₂)) (t₁ : stkM s T₁ ≃ₗ[Λ] Λ)
    (t₂ : stkM s T₂ ≃ₗ[Λ] Λ) (h₁ : Function.Bijective (cPair s e₁)) (h₂ : Function.Bijective (cPair s e₂)) :
    Function.Bijective (cPair s (tensPair e₁ e₂ m)) := by
  have i1 := isIso_stkPair (Λ := Λ) s m
  have i2 := isIso_μ_fib (Λ := Λ) s A₁ A₂
  have i3 := isIso_μ_fib (Λ := Λ) s B₁ B₂
  let u : stkM s A₁ ⊗[Λ] stkM s A₂ ≃ₗ[Λ] stkM s (A₁ ⊗ A₂) :=
    (asIso (Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) A₁ A₂)).toLinearEquiv
  let v : stkM s B₁ ⊗[Λ] stkM s B₂ ≃ₗ[Λ] stkM s (B₁ ⊗ B₂) :=
    (asIso (Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) B₁ B₂)).toLinearEquiv
  let c : stkM s T₁ ⊗[Λ] stkM s T₂ ≃ₗ[Λ] stkM s T := (asIso (stkPair s m)).toLinearEquiv
  have h := bijective_tens (cPair s e₁) (cPair s e₂) h₁ h₂ t₁ t₂ c
    ((cPair s (tensPair e₁ e₂ m)).compl₁₂ u.toLinearMap v.toLinearMap) fun a₁ a₂ b₁ b₂ =>
      cPair_tensPair s e₁ e₂ m a₁ a₂ b₁ b₂
  have h3 : Function.Bijective ((LinearEquiv.congrLeft (stkM s T) Λ v.symm : _ ≃ₗ[Λ] _) ∘
      (cPair s (tensPair e₁ e₂ m)) ∘ u) := by
    have h0 : ((LinearEquiv.congrLeft (stkM s T) Λ v.symm : _ ≃ₗ[Λ] _) ∘ (cPair s (tensPair e₁ e₂ m)) ∘ u) =
        (cPair s (tensPair e₁ e₂ m)).compl₁₂ u.toLinearMap v.toLinearMap := by
      funext x
      refine LinearMap.ext fun y => ?_
      rfl
    rw [h0]
    exact h
  exact (Function.Bijective.of_comp_iff _ u.bijective).1
    ((Function.Bijective.of_comp_iff' (LinearEquiv.bijective _) _).1 h3)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtLpsi_Dual =====
section

/-!
# S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`

`L_ψ` is lisse with projective stalks (**`isLisseProj_Lu`**, **`isLisseProj_Lpsi`**), so the stalks of
`L_ψ(f)^∨` are free of rank one (**`dual_stalk_rank1`**). The pairing **`dualPair : L_ψ(-f) ⊗ L_ψ(f) ⟶ Λ_X`**
(`sumIso`, `L_ψ(-f + f) = L_ψ(0)`, `zeroIso`) is an isomorphism, hence its curry is: **`dualIso : L_ψ(-f) ≅
L_ψ(f)^∨`** (`isIso_curry`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **`L_ψ` is lisse with projective stalks.** -/
theorem isLisseProj_Lu : IsLisseProj Λ (Lu Fq Λ ψ) := fun x => by
  obtain ⟨y, hy⟩ := pr_surjective (asCover Fq) x
  exact ⟨MorphismProperty.Over.mk ⊤ (pr (asCover Fq)) inferInstance, y, hy, ModuleCat.of Λ Λ,
    inferInstanceAs (Module.Finite Λ Λ), inferInstanceAs (Module.Projective Λ Λ), ⟨pullIso Λ (asRep Fq Λ ψ)⟩⟩

theorem isLisseProj_Lpsi (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    IsLisseProj Λ (Lpsi Fq Λ ψ X ι f) :=
  IsLisseProj.pull (cls Fq X ι f) (isLisseProj_Lu Fq Λ ψ)

variable {Λ} in
/-- The dual of a lisse sheaf with a stalk free of rank one has that stalk free of rank one. -/
theorem dual_stalk_rank1 {X : Scheme.{0}} {F : EtSh Λ X} (hF : IsLisseProj Λ F) (s : GeomPt X)
    (e : (s.stalkF Λ).obj F ≅ ModuleCat.of Λ Λ) :
    Nonempty ((s.stalkF Λ).obj (dualSh F) ≅ ModuleCat.of Λ Λ) := by
  obtain ⟨d⟩ := hF.stalk_dual s
  exact ⟨d ≪≫ (e.toLinearEquiv.symm.dualMap.trans (LinearMap.ringLmapEquivSelf Λ Λ Λ)).toModuleIso⟩

/-- **The pairing** `L_ψ(-f) ⊗ L_ψ(f) ≅ L_ψ(-f + f) = L_ψ(0) ≅ Λ_X`. -/
def dualPair (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    Lpsi Fq Λ ψ X ι (-f) ⊗ Lpsi Fq Λ ψ X ι f ⟶ unitSh Λ X :=
  (sumIso Fq Λ ψ X ι (-f) f).inv ≫ (lpsiCongr Fq Λ ψ rfl (neg_add_cancel f)).hom ≫ (zeroIso Fq Λ ψ X ι).hom

instance (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) : IsIso (dualPair Fq Λ ψ X ι f) := by
  unfold dualPair; infer_instance

theorem isIso_curry_dualPair (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    IsIso (curry (dualPair Fq Λ ψ X ι f)) :=
  isIso_curry (dualPair Fq Λ ψ X ι f) (fun s => ⟨stalkIso Fq Λ ψ X ι (-f) s⟩)
    (fun s => dual_stalk_rank1 (isLisseProj_Lpsi Fq Λ ψ X ι f) s (stalkIso Fq Λ ψ X ι f s))
    (fun s => ⟨constStalkIso Λ s (ModuleCat.of Λ Λ)⟩)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtCupB_Fpr =====
section

/-!
# S4-EtCup-B, file 48: the perfect pairings of the consumers' kernels

* **`isIso_curry_tensPair`**: the tensor product of perfect pairings of locally free sheaves is perfect;
* `lpsiPair : L_ψ(f) ⊗ L_ψ(-f) ⟶ Λ`;
* **`famPair`** : `famSh Fn M ⊗ famSh (-Fn) N ⟶ Λ` (S4-MomentA), **`linePair`** : `lineSh 0 l M ⊗ lineSh 0 (-l) N ⟶ Λ`
  (S4-FourierC), from a pairing `M ⊗ N ⟶ Λ`, with their perfectness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Tens

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- The multiplication `Λ_X ⊗ Λ_X ≅ Λ_X`. -/
def unitMul (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : unitSh Λ X ⊗ unitSh Λ X ≅ unitSh Λ X := λ_ (unitSh Λ X)

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] {K : Type} [Field K] (gX : X ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gX]

include gX in
/-- **The tensor product of perfect pairings of locally free sheaves is perfect.** -/
theorem isIso_curry_tensPair {A₁ A₂ B₁ B₂ : EtSh Λ X} (hB₁ : IsLisseProj Λ B₁) (hB₂ : IsLisseProj Λ B₂)
    (e₁ : A₁ ⊗ B₁ ⟶ unitSh Λ X) (e₂ : A₂ ⊗ B₂ ⟶ unitSh Λ X) (h₁ : IsIso (curry e₁)) (h₂ : IsIso (curry e₂)) :
    IsIso (curry (tensPair e₁ e₂ (unitMul Λ X).hom)) :=
  isIso_curry_lisse gX (hB₁.tens hB₂).isLisse _ fun x hx =>
    bijective_cPair_tensPair (geomPtAt x) e₁ e₂ (unitMul Λ X).hom (freeClosed_of_proj hB₁ x hx).1
      (freeClosed_of_proj hB₂ x hx).1 (freeClosed_of_proj hB₁ x hx).2 (freeClosed_of_proj hB₂ x hx).2
      (unitStk (geomPtAt x)) (unitStk (geomPtAt x)) (cPair_bijective_of_curry hB₁ e₁ h₁ (geomPtAt x))
      (cPair_bijective_of_curry hB₂ e₂ h₂ (geomPtAt x))

end Tens

section Lpsi

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {X : Scheme.{0}}
  (ι : Fq →+* Γ(X, ⊤))

/-- **`L_ψ(f) ⊗ L_ψ(-f) ⟶ Λ`.** -/
def lpsiPair (f : Γ(X, ⊤)) : Lpsi Fq Λ ψ X ι f ⊗ Lpsi Fq Λ ψ X ι (-f) ⟶ unitSh Λ X :=
  (tensSwap (Lpsi Fq Λ ψ X ι f) (Lpsi Fq Λ ψ X ι (-f))).hom ≫ dualPair Fq Λ ψ X ι f

theorem isIso_curry_lpsiPair [Finite Λ] {K : Type} [Field K] (gX : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gX] (f : Γ(X, ⊤)) : IsIso (curry (lpsiPair Fq Λ ψ ι f)) :=
  isIso_curry_swap_lisse gX (isLisseProj_Lpsi Fq Λ ψ X ι (-f)) (isLisseProj_Lpsi Fq Λ ψ X ι f) _
    (isIso_curry_dualPair Fq Λ ψ X ι f)

end Lpsi

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

section Aux

variable {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

theorem isLisseProj_famSh (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) {M : EtSh Λ (A1 K)} (hM : IsLisseProj Λ M) :
    IsLisseProj Λ (famSh Fq K Λ ψ gS Fn M) :=
  (isLisseProj_Lpsi Fq Λ ψ _ _ Fn).tens (hM.pull _)

/-- **The pairing of the family sheaves** `L_ψ(Fn) ⊗ pr^*M` and `L_ψ(-Fn) ⊗ pr^*N`. -/
def famPair (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) {M N : EtSh Λ (A1 K)} (e : M ⊗ N ⟶ unitSh Λ (A1 K)) :
    famSh Fq K Λ ψ gS Fn M ⊗ famSh Fq K Λ ψ gS (-Fn) N ⟶ unitSh Λ (pullback (A1.toSpecK K) gS) :=
  tensPair (lpsiPair Fq Λ ψ _ Fn) (pullPair Λ (pullback.fst (A1.toSpecK K) gS) e) (unitMul Λ _).hom

theorem isIso_curry_famPair (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) {M N : EtSh Λ (A1 K)} (hN : IsLisseProj Λ N)
    (e : M ⊗ N ⟶ unitSh Λ (A1 K)) (he : IsIso (curry e)) : IsIso (curry (famPair Fq K Λ ψ gS Fn e)) := by
  have h1 : LocallyOfFiniteType (pullback.fst (A1.toSpecK K) gS ≫ A1.toSpecK K) := by
    rw [pullback.condition]; infer_instance
  exact isIso_curry_tensPair (pullback.snd (A1.toSpecK K) gS ≫ gS) (isLisseProj_Lpsi Fq Λ ψ _ _ (-Fn)) (hN.pull _)
    (lpsiPair Fq Λ ψ _ Fn) (pullPair Λ (pullback.fst (A1.toSpecK K) gS) e) 
    (isIso_curry_lpsiPair Fq Λ ψ _ (pullback.snd (A1.toSpecK K) gS ≫ gS) Fn)
    (isIso_curry_pullPair (A1.toSpecK K) (pullback.fst (A1.toSpecK K) gS) hN e he)

end Aux

end Fam

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_MomentA_Cha =====
section

/-!
# S4-MomentA, file 11: the two sheaf isomorphisms of a chain step

Over `g : S ⟶ S₀`, with `G = R^1 pr_!(L_ψ(Fn) ⊗ pr_T^*M)` on `S₀`:
* **`chnL`**: `g^*(G ⊗ H) ⊗ W ≅ R^1 pr_!(L_ψ(bcM^♯ Fn) ⊗ pr_T^*M) ⊗ (g^*H ⊗ W)`;
* **`chnR`**: `Φ ⊗ pr^*(g^*H ⊗ W) ≅ (pr ≫ g)^*H ⊗ (Φ ⊗ pr^*W)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

/-- `A ⊗ (B ⊗ C) ≅ B ⊗ (A ⊗ C)` for etale sheaves. -/
def tens12 {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (A B C : EtSh Λ X) :
    A ⊗ (B ⊗ C) ≅ B ⊗ (A ⊗ C) :=
  (α_ A B C).symm ≪≫ whiskerRightIso (tensSwap A B) C ≪≫ α_ B A C

/-- The right-hand regrouping: `Φ ⊗ r^*(g^*H ⊗ W) ≅ (r ≫ g)^*H ⊗ (Φ ⊗ r^*W)`. -/
def chnR {Λ : Type} [CommRing Λ] {X S S₀ : Scheme.{0}} (r : X ⟶ S) (g : S ⟶ S₀) (rg : X ⟶ S₀)
    (e : rg = r ≫ g) (H : EtSh Λ S₀) (W : EtSh Λ S) (Φ : EtSh Λ X) :
    Φ ⊗ (pull r Λ).obj ((pull g Λ).obj H ⊗ W) ≅
      (pull rg Λ).obj H ⊗ (Φ ⊗ (pull r Λ).obj W) :=
  whiskerLeftIso Φ (pullTensIsoGen Λ r ((pull g Λ).obj H) W ≪≫
      whiskerRightIso ((EtPBC.C1.pullCompIso' Λ r g rg e).app H).symm _) ≪≫
    tens12 Φ ((pull rg Λ).obj H) ((pull r Λ).obj W)

section Fam

end Fam

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Gbv =====
section

/-!
# S4-MomentA, file 25: the rows `G` and `Ḡ` on `A²` live in degree 1 only

* **`auxR_van`**: `R^q pr_!(pr^*F ⊗ L_ψ(T^N + z₀T + z₁T^e)) = 0` for `q ≠ 1`;
* **`auxRbar_van`**: the same for `pr^*F^∨ ⊗ L_ψ(-(T^N + z₀T + z₁T^e))` (W∞ passes through the
  perfect pairing `famPair (evU F)`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D

section Van

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F) (N e : ℕ) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))

include p hl hΛ' hF hN he hpN hψ hFb in
theorem auxRbar_van (q : ℕ) (hq : q ≠ 1) :
    IsZero (((A1.cptOver K (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (-(g2Fn K N e)) (dualSh F))) :=
  van_over_of_wInf Fq K Λ l hl m (smul_eq_zero_of_cast hΛ') p (AnP.toSpecK K 2)
    (isLisseProj_famSh Fq K Λ ψ _ _ hF.dual).isLisse
    (fibWInf_pair K Λ (AnP.toSpecK K 2) (isLisseProj_famSh Fq K Λ ψ _ (g2Fn K N e) hF)
      (isLisseProj_famSh Fq K Λ ψ _ _ hF.dual)
      (famPair Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) (evU F))
      (isIso_curry_famPair Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) hF.dual (evU F)
        (isIso_curry_evU (A1.toSpecK K) hF))
      (fibWInf_g2 Fq K Λ ψ l hl m hΛ' F N e hN he hpN hψ hFb)) q hq

end Van

end RamanujanPetersson.MomentA

end

end


