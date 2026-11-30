-- Prove2me | Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001
-- name    : RPLib_FX_EtLerayHcL_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T15:13:54.537605+00:00
-- url     : https://prove2.me/theorems/e8cd41e0-7f00-5d16-b19d-4482c7f92204
-- title:
--   One-row Leray isomorphism for étale cohomology with compact supports, library file 001
-- statement:
--   File 001 of the library for the one-row Leray isomorphism in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLeray_Edge`: S4-EtLeray, part 1: the Leray edge map along an adjunction
--   * `S4.Def_RP_EtLeray_Acyc`: S4-EtLeray, part 4: the edge map is bijective on `R`-acyclic objects (one-row Leray, row `0`)
--   * `S4.Def_RP_EtLeray_GS1`: S4-EtLeray, part 5: one-row Leray, row `1`
--   * `S4.Def_RP_EtLeray_GSn`: S4-EtLeray, part 6: one-row Leray in every row
--   * `S4.Def_RP_EtLeray_Sh`: S4-EtLeray, part 7: one-row Leray for étale sheaves
--   * `S4.Def_RP_EtLeray_HcL`: S4-EtLeray, part 13: one-row Leray for compact supports (P5)
--
--   **Formalization note.** One file of a library formalizing the one-row Leray isomorphism for étale cohomology with compact supports: for $X_0$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $Y$ an $S$-scheme with a compactification over $S$, $f\colon X_0 \times_S Y \to Y$ the projection and $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$): if $R^q f_! F = 0$ for $q \ne i$, then $H^m_c(Y, R^i f_! F) \cong H^{m+i}_c(X_0 \times_S Y, F)$. It also contains the abstract one-row Grothendieck spectral sequence ($\operatorname{Ext}^m(A, R^i N) \cong \operatorname{Ext}^{m+i}(LA, N)$ for an exact left adjoint $L$ when $R^q N = 0$ for $q \ne i$). It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), §5.1, Lecture Notes in Math. 305, Springer (1973); A. Grothendieck, Sur quelques points d'algèbre homologique, Tôhoku Math. J. 9 (1957) (spectral sequence of a composite functor); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_d1.hex_38.Def_RPLib_FX_EtPBCC3_019

/-!
# One-row Leray isomorphism for étale cohomology with compact supports, library file 001

Declarations of the formalization of the one-row compactly supported Leray isomorphism
H^m_c(Y, R^i f_! F) ≅ H^(m+i)_c(X_0 ×_S Y, F) (when R^q f_! F = 0 for q ≠ i) for étale sheaves of
Λ-modules, together with the abstract one-row Grothendieck spectral sequence it uses, re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLeray_Edge`: S4-EtLeray, part 1: the Leray edge map along an adjunction
* `S4.Def_RP_EtLeray_Acyc`: S4-EtLeray, part 4: the edge map is bijective on `R`-acyclic objects (one-row Leray, row `0`)
* `S4.Def_RP_EtLeray_GS1`: S4-EtLeray, part 5: one-row Leray, row `1`
* `S4.Def_RP_EtLeray_GSn`: S4-EtLeray, part 6: one-row Leray in every row
* `S4.Def_RP_EtLeray_Sh`: S4-EtLeray, part 7: one-row Leray for étale sheaves
* `S4.Def_RP_EtLeray_HcL`: S4-EtLeray, part 13: one-row Leray for compact supports (P5)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLeray_Edge =====
section

/-!
# S4-EtLeray, part 1: the Leray edge map along an adjunction

For an adjunction `L ⊣ R` between abelian categories with `L` exact (`L : D ⥤ C`, `R : C ⥤ D`), the edge map
`edge adj A N n : Ext^n(A, R N) → Ext^n(L A, N)`, `x ↦ L(x) ∘ mk₀ ε_N`, is natural in `N`
(`edge_comp_mk₀`) and compatible with connecting maps of short exact sequences that stay short exact under `R`
(`edge_comp_extClass`). In degree `0` it is the adjunction bijection (`edge_mk₀`, `edge_zero_bijective`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- **The Leray edge map** `Ext^n(A, R N) → Ext^n(L A, N)`, `x ↦ L(x) ∘ mk₀ ε_N`. -/
def edge (A : D) (N : C) (n : ℕ) : Ext A (R.obj N) n →+ Ext (L.obj A) N n where
  toFun x := (x.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app N)) (add_zero n)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' x y := by simp [Ext.mapExactFunctor_add]

theorem edge_apply (A : D) (N : C) (n : ℕ) (x : Ext A (R.obj N) n) :
    edge adj A N n x = (x.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app N)) (add_zero n) :=
  rfl

theorem edge_mk₀ (A : D) (N : C) (g : A ⟶ R.obj N) :
    edge adj A N 0 (Ext.mk₀ g) = Ext.mk₀ ((adj.homEquiv A N).symm g) := by
  rw [edge_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_counit]

theorem edge_zero_bijective (A : D) (N : C) : Function.Bijective (edge adj A N 0) := by
  have h : (edge adj A N 0 : Ext A (R.obj N) 0 → Ext (L.obj A) N 0) =
      Ext.mk₀ ∘ (adj.homEquiv A N).symm ∘ Ext.homEquiv₀ := by
    funext x
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective A (R.obj N)).2 x
    simp only [Function.comp_apply, edge_mk₀]
    congr 2
    exact (Ext.homEquiv₀.apply_symm_apply y).symm
  rw [h]
  exact (Ext.mk₀_bijective _ _).comp ((adj.homEquiv A N).symm.bijective.comp Ext.homEquiv₀.bijective)

theorem edge_comp_mk₀ (A : D) {N N' : C} (h : N ⟶ N') {n : ℕ} (x : Ext A (R.obj N) n) :
    edge adj A N' n (x.comp (Ext.mk₀ (R.map h)) (add_zero n)) =
      (edge adj A N n x).comp (Ext.mk₀ h) (add_zero n) := by
  simp only [edge_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by simp),
    Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by simp), Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  exact congrArg (fun f => (Ext.mapExactFunctor L x).comp (Ext.mk₀ f) (add_zero n)) (adj.counit_naturality h)

variable [R.Additive]

/-- The counit as a morphism of short complexes `L R S ⟶ S`. -/
@[simps]
def counitSC (S : ShortComplex C) : (S.map R).map L ⟶ S where
  τ₁ := adj.counit.app S.X₁
  τ₂ := adj.counit.app S.X₂
  τ₃ := adj.counit.app S.X₃
  comm₁₂ := (adj.counit_naturality S.f).symm
  comm₂₃ := (adj.counit_naturality S.g).symm

set_option backward.isDefEq.respectTransparency false in
theorem edge_comp_extClass (A : D) {S : ShortComplex C} (hS : S.ShortExact) (hRS : (S.map R).ShortExact)
    {n : ℕ} (x : Ext A (S.map R).X₃ n) :
    edge adj A S.X₁ (n + 1) (x.comp hRS.extClass rfl) = (edge adj A S.X₃ n x).comp hS.extClass rfl := by
  have hn := (hRS.map_of_exact L).extClass_naturality hS (counitSC adj S)
  simp only [counitSC_τ₁, counitSC_τ₃] at hn
  rw [edge_apply, edge_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc (x.mapExactFunctor L) (hRS.map_of_exact L).extClass
      (Ext.mk₀ (adj.counit.app S.X₁)) rfl (add_zero 1) (by omega), hn,
    ← Ext.comp_assoc (x.mapExactFunctor L) (Ext.mk₀ (adj.counit.app S.X₃)) hS.extClass
      (add_zero n) (zero_add 1) (by omega)]

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_Acyc =====
section

/-!
# S4-EtLeray, part 4: the edge map is bijective on `R`-acyclic objects (one-row Leray, row `0`)

`adj : L ⊣ R`, `L : D ⥤ C` exact, `C` with enough injectives. If `R^(q+1) N = 0` for all `q`, then
**`edge_bijective`**: `Ext^n(A, R N) → Ext^n(L A, N)` is bijective for every `n` (induction on `n`, five lemma,
dimension shift `N ↪ P⁰ ↠ Qc P`); **`edgeEquiv`** is the resulting isomorphism.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [EnoughInjectives C]

attribute [local instance] Ext.subsingleton_of_injective in
/-- **The edge map is bijective on `R`-acyclic objects.** -/
theorem edge_bijective (A : D) (n : ℕ) :
    ∀ (N : C), (∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj N)) →
      Function.Bijective (edge adj A N n) := by
  have : PreservesLimitsOfSize R := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits R := inferInstance
  have : L.PreservesMonomorphisms := inferInstance
  have hRI : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  induction n with
  | zero => exact fun N _ => edge_zero_bijective adj A N
  | succ n ih =>
    intro N hN
    let P : InjectiveResolution N := injectiveResolution N
    let S := presQ P
    have hS : S.ShortExact := presQ_shortExact P
    have hRS : (S.map R).ShortExact := presQ_map_shortExact P R (hN 0)
    have hQ : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj (Qc P)) :=
      fun q => (hN (q + 1)).of_iso (dsIso P R q)
    have hP0 : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj (P.cocomplex.X 0)) :=
      fun q => R.isZero_rightDerived_obj_injective_succ q _
    have : Injective (S.map R).X₂ := Functor.PreservesInjectiveObjects.injective_obj
      (inferInstance : Injective (P.cocomplex.X 0))
    have : Injective S.X₂ := (inferInstance : Injective (P.cocomplex.X 0))
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (edge adj A S.X₂ n) (edge adj A S.X₃ n) (edge adj A S.X₁ (n + 1))
      (by ext x; exact (edge_comp_mk₀ adj A S.g x).symm)
      (by ext x; exact (edge_comp_extClass adj A hS hRS x).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hRS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (L.obj A) hS n (n + 1) rfl))
      (ih _ hP0).surjective (ih _ hQ)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ hRS y₁ (by subsingleton) rfl)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (by subsingleton) rfl)

/-- **One-row Leray, row `0`**: `Ext^n(A, R N) ≃+ Ext^n(L A, N)` for `R`-acyclic `N`. -/
def edgeEquiv (A : D) (N : C) (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj N)) (n : ℕ) :
    Ext A (R.obj N) n ≃+ Ext (L.obj A) N n :=
  AddEquiv.ofBijective (edge adj A N n) (edge_bijective adj A n N hN)

theorem edgeEquiv_apply (A : D) (N : C) (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj N)) (n : ℕ)
    (x : Ext A (R.obj N) n) : edgeEquiv adj A N hN n x = edge adj A N n x :=
  rfl

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_GS1 =====
section

/-!
# S4-EtLeray, part 5: one-row Leray, row `1`

`adj : L ⊣ R`, `L` exact, enough injectives. If `R N` is injective and `R^(q+2) N = 0` for all `q`, then
**`row1Equiv`**: `Ext^m(A, R¹ N) ≃+ Ext^(m+1)(L A, N)` for every `m`.
Proof: `Φ = δ ∘ edge : Ext^m(A, R(Qc P)) → Ext^(m+1)(L A, N)` and `β : Ext^m(A, R(Qc P)) → Ext^m(A, coker Rπ)`
are surjective with the same kernel (the image of `Ext^m(A, R P⁰)`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v v' u u'

section

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]

/-- Postcomposition with an isomorphism, as an additive equivalence. -/
def extIsoR (A : D) {X Y : D} (e : X ≅ Y) (n : ℕ) : Ext A X n ≃+ Ext A Y n where
  toFun x := x.comp (Ext.mk₀ e.hom) (add_zero n)
  invFun y := y.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv x := by
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  right_inv y := by
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
  map_add' x y := Ext.add_comp _ _ _ _

theorem extIsoR_apply (A : D) {X Y : D} (e : X ≅ Y) (n : ℕ) (x : Ext A X n) :
    extIsoR A e n x = x.comp (Ext.mk₀ e.hom) (add_zero n) :=
  rfl

end

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D) {N : C} (P : InjectiveResolution N)

/-- `Φ : Ext^m(A, R(Qc P)) → Ext^(m+1)(L A, N)`, `x ↦ edge(x) ∘ δ`. -/
def phi1 (m : ℕ) : Ext A (R.obj (Qc P)) m →+ Ext (L.obj A) N (m + 1) :=
  ((presQ_shortExact P).extClass.postcomp (L.obj A) rfl).comp (edge adj A (Qc P) m)

theorem phi1_apply (m : ℕ) (x : Ext A (R.obj (Qc P)) m) :
    phi1 adj A P m x = (edge adj A (Qc P) m x).comp (presQ_shortExact P).extClass rfl :=
  rfl

/-- `β : Ext^m(A, R(Qc P)) → Ext^m(A, coker Rπ)`. -/
def beta1 (m : ℕ) : Ext A (R.obj (Qc P)) m →+ Ext A (cokernel (Rπ P R)) m :=
  (Ext.mk₀ (cokernel.π (Rπ P R))).postcomp A (add_zero m)

theorem beta1_apply (m : ℕ) (x : Ext A (R.obj (Qc P)) m) :
    beta1 A P m x = x.comp (Ext.mk₀ (cokernel.π (Rπ P R))) (add_zero m) :=
  rfl

variable (hN : ∀ q : ℕ, IsZero ((R.rightDerived (q + 2)).obj N))

include hN in
theorem qc_acyclic : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj (Qc P)) :=
  fun q => (hN q).of_iso (dsIso P R q)

attribute [local instance] Ext.subsingleton_of_injective

include hN in
theorem phi1_surjective (m : ℕ) : Function.Surjective (phi1 adj A P m) := by
  intro y
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (L.obj A) (presQ_shortExact P) y
    (by subsingleton) rfl
  obtain ⟨x, rfl⟩ := (edge_bijective adj A m (Qc P) (qc_acyclic P hN)).2 x₃
  exact ⟨x, hx₃⟩

include adj in
theorem beta1_surjective [Injective (R.obj N)] (m : ℕ) : Function.Surjective (beta1 A P (R := R) m) := by
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have : Injective (Abelian.image (Rπ P R)) := injective_im P R
  intro z
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ A (baseSC_shortExact P R) z rfl (by subsingleton)
  exact ⟨x, hx⟩

include hN in
theorem ker_beta1_eq [Injective (R.obj N)] (m : ℕ) :
    (beta1 A P (R := R) m).ker = (phi1 adj A P m).ker := by
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have hP0 : ∀ q : ℕ, IsZero ((R.rightDerived (q + 1)).obj (P.cocomplex.X 0)) :=
    fun q => R.isZero_rightDerived_obj_injective_succ q _
  have := injective_imSC_X₁ P R
  ext x
  simp only [AddMonoidHom.mem_ker, beta1_apply, phi1_apply]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ A (baseSC_shortExact P R) x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ A (imSC_shortExact P R) y rfl (by subsingleton)
    have e1 : (z.comp (Ext.mk₀ (Abelian.factorThruImage (Rπ P R))) (add_zero m)).comp
        (Ext.mk₀ (Abelian.image.ι (Rπ P R))) (add_zero m) = z.comp (Ext.mk₀ (R.map (cokernel.π (P.ι.f 0))))
          (add_zero m) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Abelian.image.fac]
    change (edge adj A (Qc P) m ((z.comp (Ext.mk₀ (Abelian.factorThruImage (Rπ P R))) (add_zero m)).comp
        (Ext.mk₀ (Abelian.image.ι (Rπ P R))) (add_zero m))).comp (presQ_shortExact P).extClass rfl = 0
    rw [e1, edge_comp_mk₀, Ext.comp_assoc _ _ _ (add_zero m) (zero_add 1) (by omega),
      (presQ_shortExact P).comp_extClass, Ext.comp_zero]
  · intro hx
    obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ (L.obj A) (presQ_shortExact P) _ rfl hx
    obtain ⟨z, rfl⟩ := (edge_bijective adj A m _ hP0).2 w
    have hx' : x = z.comp (Ext.mk₀ (R.map (cokernel.π (P.ι.f 0)))) (add_zero m) := by
      apply (edge_bijective adj A m (Qc P) (qc_acyclic P hN)).1
      rw [edge_comp_mk₀]
      exact hw.symm
    rw [hx', Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    change z.comp (Ext.mk₀ (Rπ P R ≫ cokernel.π (Rπ P R))) (add_zero m) = 0
    rw [cokernel.condition, Ext.mk₀_zero, Ext.comp_zero]

include hN in
/-- `Ext^m(A, coker Rπ) ≃+ Ext^(m+1)(L A, N)`. -/
def row1Coker [Injective (R.obj N)] (m : ℕ) : Ext A (cokernel (Rπ P R)) m ≃+ Ext (L.obj A) N (m + 1) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (beta1_surjective adj A P m)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_beta1_eq adj A P hN m)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (phi1_surjective adj A P hN m)))

include hN in
/-- **One-row Leray, row `1`**: `Ext^m(A, R¹ N) ≃+ Ext^(m+1)(L A, N)` when `R N` is injective and
`R^(q+2) N = 0` for all `q`. -/
def row1Equiv [Injective (R.obj N)] (m : ℕ) :
    Ext A ((R.rightDerived 1).obj N) m ≃+ Ext (L.obj A) N (m + 1) :=
  (extIsoR A (r1Iso P R) m).trans (row1Coker adj A P hN m)

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_GSn =====
section

/-!
# S4-EtLeray, part 6: one-row Leray in every row

`adj : L ⊣ R`, `L : D ⥤ C` exact, `C` with enough injectives, `R` left exact.
* `deltaEquiv`: `Ext^(k+1)(X, Qc P) ≃+ Ext^(k+2)(X, N)` (connecting map of `N ↪ P⁰ ↠ Qc P`, `P⁰` injective);
* `rowEquiv j`: `R N` injective and `R^(q+1) N = 0` for `q ≠ j` ⇒
  `Ext^m(A, R^(j+1) N) ≃+ Ext^(m+(j+1))(L A, N)` (row `1` is `row1Equiv`; induction by dimension shift);
* **`lerayRowEquiv`** (one-row Leray): `R^q N = 0` for all `q ≠ i` ⇒ `Ext^m(A, R^i N) ≃+ Ext^(m+i)(L A, N)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v v' u u'

section Delta

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

attribute [local instance] Ext.subsingleton_of_injective

/-- The connecting map `Ext^k(X, Qc P) → Ext^k'(X, N)` (`k + 1 = k'`). -/
def deltaQ (X : C) {N : C} (P : InjectiveResolution N) (k k' : ℕ) (h : k + 1 = k') :
    Ext X (Qc P) k →+ Ext X N k' :=
  (presQ_shortExact P).extClass.postcomp X h

theorem deltaQ_apply (X : C) {N : C} (P : InjectiveResolution N) (k k' : ℕ) (h : k + 1 = k')
    (x : Ext X (Qc P) k) : deltaQ X P k k' h x = x.comp (presQ_shortExact P).extClass h :=
  rfl

/-- In positive degrees the connecting map is bijective (`P⁰` is injective). -/
theorem deltaQ_bijective (X : C) {N : C} (P : InjectiveResolution N) (k k' : ℕ) (h : k + 1 + 1 = k') :
    Function.Bijective (deltaQ X P (k + 1) k' h) := by
  subst h
  have : Injective (presQ P).X₂ := (inferInstance : Injective (P.cocomplex.X 0))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [deltaQ_apply] at hx
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X (presQ_shortExact P) x rfl hx
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro y
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ X (presQ_shortExact P) y (by subsingleton) rfl
    exact ⟨x, hx⟩

/-- `Ext^(k+1)(X, Qc P) ≃+ Ext^k'(X, N)` for `k + 2 = k'`. -/
def deltaEquiv (X : C) {N : C} (P : InjectiveResolution N) (k k' : ℕ) (h : k + 1 + 1 = k') :
    Ext X (Qc P) (k + 1) ≃+ Ext X N k' :=
  AddEquiv.ofBijective (deltaQ X P (k + 1) k' h) (deltaQ_bijective X P k k' h)

end Delta

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D)

/-- Rows `j + 1 ≥ 1`: `R N` injective, `R^(q+1) N = 0` for `q ≠ j` ⇒
`Ext^m(A, R^(j+1) N) ≃+ Ext^(m+(j+1))(L A, N)`. -/
def rowEquiv : (j : ℕ) → (N : C) → Injective (R.obj N) →
    (∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj N)) → (m : ℕ) →
    Ext A ((R.rightDerived (j + 1)).obj N) m ≃+ Ext (L.obj A) N (m + (j + 1))
  | 0, N, hI, hN, m =>
    haveI : Injective (R.obj N) := hI
    row1Equiv adj A (injectiveResolution N) (fun q => hN (q + 1) (by omega)) m
  | j + 1, N, hI, hN, m =>
    haveI : Injective (R.obj N) := hI
    haveI : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
    (extIsoR A (dsIso (injectiveResolution N) R j).symm m).trans
      ((rowEquiv j (Qc (injectiveResolution N))
        (injective_RQc (injectiveResolution N) R (hN 0 (by omega)))
        (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) R q)) m).trans
        (deltaEquiv (L.obj A) (injectiveResolution N) (m + j) (m + (j + 1 + 1)) (by omega)))

/-- **One-row Leray**: if `R^q N = 0` for all `q ≠ i`, then `Ext^m(A, R^i N) ≃+ Ext^(m+i)(L A, N)`. -/
def lerayRowEquiv : (i : ℕ) → (N : C) → (∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N)) → (m : ℕ) →
    Ext A ((R.rightDerived i).obj N) m ≃+ Ext (L.obj A) N (m + i)
  | 0, N, hN, m =>
    (extIsoR A (R.rightDerivedZeroIsoSelf.app N) m).trans
      (edgeEquiv adj A N (fun q => hN (q + 1) (by omega)) m)
  | j + 1, N, hN, m =>
    rowEquiv adj A j N
      ((hN 0 (by omega)).of_iso (R.rightDerivedZeroIsoSelf.app N).symm).injective
      (fun q hq => hN (q + 1) (by omega)) m

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_Sh =====
section

/-!
# S4-EtLeray, part 7: one-row Leray for étale sheaves

For `h : X ⟶ Y` and an étale sheaf `N` on `X` with `R^q h_* N = 0` for all `q ≠ i`:
* **`lerayPushEquiv`**: `H^m(Y, R^i h_* N) ≃+ H^(m+i)(X, N)`;
* `lerayPushEquiv_zero`: the case `i = 0` (`h_*`-acyclic `N`): `H^m(Y, h_* N) ≃+ H^m(X, N)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **One-row Leray for `h_*`**: if `R^q h_* N = 0` for all `q ≠ i`, then
`H^m(Y, R^i h_* N) ≃+ H^(m+i)(X, N)`. -/
def lerayPushEquiv {X Y : Scheme.{u}} (h : X ⟶ Y) (N : EtSh Λ X) (i : ℕ)
    (hN : ∀ q : ℕ, q ≠ i → IsZero (((push h Λ).rightDerived q).obj N)) (m : ℕ) :
    H Λ (((push h Λ).rightDerived i).obj N) m ≃+ H Λ N (m + i) :=
  haveI : PreservesLimitsOfSize (push h Λ) := (pullAdj h Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push h Λ) := inferInstance
  (lerayRowEquiv (pullAdj h Λ) (unitSh Λ Y) i N hN m).trans
    (extIsoLeft (EtMV.pullUnit Λ h) N (m + i))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_HcL =====
section

/-!
# S4-EtLeray, part 13: one-row Leray for compact supports (P5)

For `X := X0 ×_S Y ⟶ Y` with compactifications `c0 : Cpt f0`, `d : Cpt g`, `H_c` of `X` computed by
`c0.prod d` and `R^q f_!` computed by `c0.baseChange g`:
* `prodPr c0 d : P0 ×_S Pd ⟶ Pd`; `hcUnivExtEquiv c F n : H^n_c(X, F) ≃+ H^n(P, c.ext F)`;
* **`hcLerayEquiv`**: if `R^q f_! F = 0` for `q ≠ i`, then `H^m_c(Y, R^i f_! F) ≃+ H^(m+i)_c(X, F)`
  (`Zd` of finite type over a field, proper base change for `P0 ×_S Zd ⟶ Zd` at the closed points off `Y`).
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `H^n_c(X, F) ≃+ H^n(P, c.ext F)`. -/
def hcUnivExtEquiv {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (F : EtSh Λ X) (n : ℕ) :
    c.Hc Λ Set.univ F n ≃+ H Λ ((c.ext Λ).obj F) n :=
  Hiso Λ ((c.ext Λ).mapIso (cutUnivIso F)) n

end RamanujanPetersson.EtLeray

end

end


