-- Prove2me | Definitions.hex_ac.hex_aa.Def_RPLib_FX_EtOrth_001
-- name    : RPLib_FX_EtOrth_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T03:53:15.040407+00:00
-- url     : https://prove2.me/theorems/acaa703c-169c-5956-99cd-3f32d9891be5
-- title:
--   Low-degree Leray isomorphism for étale cohomology with compact supports, library file 001
-- statement:
--   File 001 of the library for the low-degree Leray isomorphism in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_Low1G`: S4-EtOrth, part 1: low-degree Leray, generic form (LOW1)
--   * `S4.Def_RP_EtOrth_Low1`: S4-EtOrth, part 2: low-degree Leray for étale sheaves and compact supports (LOW1)
--
--   **Formalization note.** One file of a library formalizing the low-degree Leray isomorphism for étale cohomology with compact supports: for $X_0$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $Y$ an $S$-scheme with a compactification over $S$, $f\colon X_0 \times_S Y \to Y$ the projection and $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$): if $R^0 f_! F = 0$, then $H^0_c(X_0 \times_S Y, F) = 0$ and $H^0_c(Y, R^1 f_! F) \cong H^1_c(X_0 \times_S Y, F)$. It also contains the abstract low-degree statement ($\operatorname{Ext}^0(A, R^1 N) \cong \operatorname{Ext}^1(LA, N)$ for an exact left adjoint $L$ when $R^0 N = 0$). It builds on the proper base change and one-row Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), §5.1, Lecture Notes in Math. 305, Springer (1973); A. Grothendieck, Sur quelques points d'algèbre homologique, Tôhoku Math. J. 9 (1957) (spectral sequence of a composite functor); C. A. Weibel, An Introduction to Homological Algebra, Cambridge University Press (1994), §5.8; J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001
import Definitions.hex_62.hex_42.Def_RPLib_FX_EtPBCC3_022

/-!
# One-row Leray isomorphism for étale cohomology with compact supports, library file 001

Declarations of the formalization of the one-row compactly supported Leray isomorphism
H^m_c(Y, R^i f_! F) ≅ H^(m+i)_c(X_0 ×_S Y, F) (when R^q f_! F = 0 for q ≠ i) for étale sheaves of
Λ-modules, together with the abstract one-row Grothendieck spectral sequence it uses, re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_Low1G`: S4-EtOrth, part 1: low-degree Leray, generic form (LOW1)
* `S4.Def_RP_EtOrth_Low1`: S4-EtOrth, part 2: low-degree Leray for étale sheaves and compact supports (LOW1)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_Low1G =====
section

/-!
# S4-EtOrth, part 1: low-degree Leray, generic form (LOW1)

`adj : L ⊣ R`, `L` exact, enough injectives, `P : InjectiveResolution N`. Without any vanishing of the higher
`R^q N`:
* `phi1_surjective_zero`, `ker_beta1_eq_zero`: the degree-`0` cases of the GS1 lemmas (the edge map is bijective in
  degree `0` for every object);
* **`low1Equiv`**: if `R N` is injective then `Ext^0(A, R¹ N) ≃+ Ext^1(L A, N)`;
* **`low1EquivOfZero`**: the same when `R N` is a zero object;
* **`subsingleton_ext_zero`**: `Ext^0(L A, N)` is a subsingleton when `R N` is a zero object;
* **`low1Gen`**, **`subsingleton_ext_zero_of_iso`**: the same transported along isomorphisms `A' ≅ L A`,
  `B ≅ R¹ N`, `N ≅ N'` (one application at the étale level keeps the kernel cost low).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D) {N : C} (P : InjectiveResolution N)

attribute [local instance] Ext.subsingleton_of_injective

omit [R.Additive] [PreservesFiniteLimits R] [EnoughInjectives C] in
/-- `Φ : Ext^0(A, R(Qc P)) → Ext^1(L A, N)` is onto, with no vanishing hypothesis. -/
theorem phi1_surjective_zero : Function.Surjective (phi1 adj A P 0) := by
  intro y
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (L.obj A) (presQ_shortExact P) y
    (by subsingleton) rfl
  obtain ⟨x, rfl⟩ := (edge_zero_bijective adj A (Qc P)).2 x₃
  exact ⟨x, hx₃⟩

/-- `ker β = ker Φ` in degree `0`, with no vanishing hypothesis. -/
theorem ker_beta1_eq_zero [Injective (R.obj N)] :
    (beta1 A P (R := R) 0).ker = (phi1 adj A P 0).ker := by
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have := injective_imSC_X₁ P R
  ext x
  simp only [AddMonoidHom.mem_ker, beta1_apply, phi1_apply]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ A (baseSC_shortExact P R) x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ A (imSC_shortExact P R) y rfl (by subsingleton)
    have e1 : (z.comp (Ext.mk₀ (Abelian.factorThruImage (Rπ P R))) (add_zero 0)).comp
        (Ext.mk₀ (Abelian.image.ι (Rπ P R))) (add_zero 0) = z.comp (Ext.mk₀ (R.map (cokernel.π (P.ι.f 0))))
          (add_zero 0) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Abelian.image.fac]
    change (edge adj A (Qc P) 0 ((z.comp (Ext.mk₀ (Abelian.factorThruImage (Rπ P R))) (add_zero 0)).comp
        (Ext.mk₀ (Abelian.image.ι (Rπ P R))) (add_zero 0))).comp (presQ_shortExact P).extClass rfl = 0
    rw [e1, edge_comp_mk₀, Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (by omega),
      (presQ_shortExact P).comp_extClass, Ext.comp_zero]
  · intro hx
    obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ (L.obj A) (presQ_shortExact P) _ rfl hx
    obtain ⟨z, rfl⟩ := (edge_zero_bijective adj A _).2 w
    have hx' : x = z.comp (Ext.mk₀ (R.map (cokernel.π (P.ι.f 0)))) (add_zero 0) := by
      apply (edge_zero_bijective adj A (Qc P)).1
      rw [edge_comp_mk₀]
      exact hw.symm
    rw [hx', Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    change z.comp (Ext.mk₀ (Rπ P R ≫ cokernel.π (Rπ P R))) (add_zero 0) = 0
    rw [cokernel.condition, Ext.mk₀_zero, Ext.comp_zero]

/-- `Ext^0(A, coker Rπ) ≃+ Ext^1(L A, N)`. -/
def low1Coker [Injective (R.obj N)] : Ext A (cokernel (Rπ P R)) 0 ≃+ Ext (L.obj A) N 1 :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (beta1_surjective adj A P 0)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_beta1_eq_zero adj A P)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (phi1_surjective_zero adj A P)))

/-- **Low-degree Leray (generic)**: `Ext^0(A, R¹ N) ≃+ Ext^1(L A, N)` when `R N` is injective. -/
def low1Equiv [Injective (R.obj N)] : Ext A ((R.rightDerived 1).obj N) 0 ≃+ Ext (L.obj A) N 1 :=
  (extIsoR A (r1Iso P R) 0).trans (low1Coker adj A P)

/-- `low1Equiv` when `R N` is a zero object. -/
def low1EquivOfZero (hN : IsZero (R.obj N)) :
    Ext A ((R.rightDerived 1).obj N) 0 ≃+ Ext (L.obj A) N 1 :=
  haveI : Injective (R.obj N) := Injective.of_iso hN.isoZero.symm inferInstance
  low1Equiv adj A P

omit [PreservesFiniteLimits R] [EnoughInjectives C] [R.Additive] [Abelian D] [HasExt.{w} D] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
include adj in
/-- `Ext^0(L A, N)` vanishes when `R N` is a zero object. -/
theorem subsingleton_ext_zero (hN : IsZero (R.obj N)) : Subsingleton (Ext (L.obj A) N 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := (Ext.mk₀_bijective (L.obj A) N).2 x
  obtain ⟨y', rfl⟩ := (Ext.mk₀_bijective (L.obj A) N).2 y
  congr 1
  exact (adj.homEquiv A N).injective (hN.eq_of_tgt _ _)

section Gen

variable {E : Type u} [Category.{v} E] [Abelian E] [HasExt.{w} E]

/-- Precomposition with an isomorphism `A ≅ A'`: `Ext A' B n ≃+ Ext A B n`. -/
def extIsoL {A A' : E} (e : A ≅ A') (B : E) (n : ℕ) : Ext A' B n ≃+ Ext A B n where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by simp [Ext.mk₀_id_comp]
  right_inv x := by simp [Ext.mk₀_id_comp]
  map_add' x y := by simp [Ext.comp_add]

end Gen

/-- **`low1EquivOfZero` transported along `A' ≅ L A`, `B ≅ R¹ N`, `N ≅ N'`**:
`Ext^0(A, B) ≃+ Ext^1(A', N')` when `R N` is a zero object. -/
def low1Gen (hN : IsZero (R.obj N)) {A' N' : C} {B : D} (eA : A' ≅ L.obj A)
    (eB : B ≅ (R.rightDerived 1).obj N) (eN : N ≅ N') : Ext A B 0 ≃+ Ext A' N' 1 :=
  (extIsoR A eB 0).trans ((low1EquivOfZero adj A P hN).trans ((extIsoL eA N 1).trans (extIsoR A' eN 1)))

omit [PreservesFiniteLimits R] [EnoughInjectives C] [R.Additive] [Abelian D] [HasExt.{w} D] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
include adj in
/-- `Ext^0(A', N')` vanishes when `R N` is a zero object, `A' ≅ L A` and `N ≅ N'`. -/
theorem subsingleton_ext_zero_of_iso (hN : IsZero (R.obj N)) {A' N' : C} (eA : A' ≅ L.obj A)
    (eN : N ≅ N') : Subsingleton (Ext A' N' 0) := by
  have := subsingleton_ext_zero adj A hN
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : Ext A' N' 0, z = ((Ext.mk₀ eA.hom).comp ((Ext.mk₀ eA.inv).comp
      (z.comp (Ext.mk₀ eN.inv) (add_zero 0)) (zero_add 0)) (zero_add 0)).comp (Ext.mk₀ eN.hom) (add_zero 0) := by
    intro z
    simp [Ext.mk₀_id_comp]
  rw [h x, h y, Subsingleton.elim ((Ext.mk₀ eA.inv).comp (x.comp (Ext.mk₀ eN.inv) (add_zero 0)) (zero_add 0))
    ((Ext.mk₀ eA.inv).comp (y.comp (Ext.mk₀ eN.inv) (add_zero 0)) (zero_add 0))]

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_Low1 =====
section

/-!
# S4-EtOrth, part 2: low-degree Leray for étale sheaves and compact supports (LOW1)

Built from the generic `low1Gen` / `subsingleton_ext_zero_of_iso` (Low1G) in one application each, to keep the
kernel cost low. In the S4-EtLeray D2 setting (`c0 : Cpt f0`, `d : Cpt g`, `X = X0 ×_S Y ⟶ Y`, `H_c(X)` by `c0.prod d`,
  `R^q f_!` by `c0.baseChange g`), if `R^0 f_! F = 0`:
  **`hc0_subsingleton`**: `H^0_c(X, F) = 0`;
  `isZero_push_ext`: `π_* (prod.ext F) = 0`.
(`hcLow1Equiv` is in `Def_RP_EtOrth_Low1E`.)
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `R^0 f_! F = 0 ⟹ π_* (prod.ext F) = 0`. -/
theorem isZero_push_ext {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (h0 : IsZero (((c0.baseChange g).Rshriek Λ 0).obj F)) :
    IsZero ((push (prodPr c0 d) Λ).obj (((c0.prod d).ext Λ).obj F)) :=
  haveI : PreservesLimitsOfSize (push (prodPr c0 d) Λ) := (pullAdj (prodPr c0 d) Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push (prodPr c0 d) Λ) := inferInstance
  IsZero.of_iso (IsZero.of_iso (Functor.map_isZero _ h0) (keyIso c0 d gZ hP 0 F))
    ((push (prodPr c0 d) Λ).rightDerivedZeroIsoSelf.app _).symm

/-- **`H^0_c(X, F) = 0`** when `R^0 f_! F = 0`. -/
theorem hc0_subsingleton {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (h0 : IsZero (((c0.baseChange g).Rshriek Λ 0).obj F)) :
    Subsingleton ((c0.prod d).Hc Λ Set.univ F 0) :=
  subsingleton_ext_zero_of_iso (pullAdj (prodPr c0 d) Λ) (unitSh Λ d.P) (isZero_push_ext c0 d gZ hP F h0)
    (EtMV.pullUnit Λ (prodPr c0 d)) (((c0.prod d).ext Λ).mapIso (cutUnivIso F).symm)

end RamanujanPetersson.EtOrth

end

end


