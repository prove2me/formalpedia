-- Prove2me | Definitions.hex_6b.hex_e0.Def_HodgeComputerFormal_CechDeRham_Support1
-- name    : HodgeComputerFormal_CechDeRham_Support1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:11:15.459536+00:00
-- url     : https://prove2.me/theorems/6be09dcd-d20b-57d9-9d3b-1da38dc68618
-- title:
--   HodgeComputer definitions: CechDeRham Support1
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Support1` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

namespace KComplex

variable {K : Type u} [CommRing K]

lemma d_comp_d_apply (A : KComplex.{u, v} K) (n : ℤ) (a : A.obj n) :
    A.d (n + 1) (A.d n a) = 0 :=
  LinearMap.congr_fun (A.d_comp_d n) a

/-- Canonical cohomology transport along `m = n`. -/
def H_equiv (A : KComplex.{u, v} K) {m n : ℤ} (h : m = n) : A.H m ≃ₗ[K] A.H n := by
  subst h; exact LinearEquiv.refl K _

lemma _root_.HodgeComputer.CechDeRham.KChainMap.comp_assoc {A B C D : KComplex.{u, v} K}
    (h : KChainMap C D) (g : KChainMap B C) (f : KChainMap A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma _root_.HodgeComputer.CechDeRham.KChainMap.id_comp {A B : KComplex.{u, v} K} (f : KChainMap A B) :
    (KChainMap.id B).comp f = f := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma _root_.HodgeComputer.CechDeRham.KChainMap.comp_id {A B : KComplex.{u, v} K} (f : KChainMap A B) :
    f.comp (KChainMap.id A) = f := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma _root_.HodgeComputer.CechDeRham.deRhamMap_comp_apply {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap (g.comp f) p ω = deRhamMap g p (deRhamMap f p ω) :=
  LinearMap.congr_fun (deRhamMap_comp g f p) ω

lemma _root_.HodgeComputer.CechDeRham.refinementMap_isQuasiIso {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j, V.open_ j ≤ U.open_ (ρ j)) :
    (refinementMap sX U V ρ hρ).IsQuasiIso := by
  intro n
  rw [refinementMap_mapH_eq_coverIso]
  exact (coverIso sX U V n).bijective

/-- Kernel subcomplex `ker(φ)` of a chain map `φ : A → B`. -/
def ker {A B : KComplex.{u, v} K} (φ : KChainMap A B) : KComplex.{u, v} K where
  obj n := LinearMap.ker (φ.f n)
  d n :=
    { toFun := fun a => ⟨A.d n a.1, by
        rw [LinearMap.mem_ker, ← φ.comm_apply n a.1, LinearMap.mem_ker.mp a.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add (A.d n) _ _)
      map_smul' := fun r a => Subtype.ext (map_smul (A.d n) r a.1) }
  d_comp_d n := LinearMap.ext fun a => Subtype.ext (A.d_comp_d_apply n a.1)

/-- Canonical inclusion `ker(φ) → A`. -/
def kerIncl {A B : KComplex.{u, v} K} (φ : KChainMap A B) :
    KChainMap (ker φ) A where
  f n := (LinearMap.ker (φ.f n)).subtype
  comm _ := LinearMap.ext fun _ => rfl

/-- Canonical chain map `ker(φ) → Fib(φ)` sending `a ↦ (a.1, 0)`. -/
def kerToFib {A B : KComplex.{u, v} K} (φ : KChainMap A B) :
    KChainMap (ker φ) (fib φ) where
  f n :=
    { toFun := fun a => (a.1, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }
  comm n := LinearMap.ext fun a => Prod.ext rfl (by
    change B.objEq (add_sub_cancel_right n 1).symm
        (φ.f n a.1 - B.dEq (sub_add_cancel n 1) 0) = 0
    rw [LinearMap.mem_ker.mp a.2, map_zero, sub_self, map_zero])

lemma fibProj_comp_kerToFib {A B : KComplex.{u, v} K} (φ : KChainMap A B) :
    (fibProj φ).comp (kerToFib φ) = kerIncl φ := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma fibMap_proj_mapH {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂)
    (hsq : φ₂.comp pA = pB.comp φ₁) (n : ℤ) (z : (fib φ₁).H n) :
    (fibProj φ₂).mapH n ((fibMap pA pB hsq).mapH n z) =
      pA.mapH n ((fibProj φ₁).mapH n z) :=
  LinearMap.congr_fun
    (show ((fibProj φ₂).mapH n).comp ((fibMap pA pB hsq).mapH n) =
        (pA.mapH n).comp ((fibProj φ₁).mapH n) by
      rw [← KChainMap.mapH_comp, fibMap_proj, KChainMap.mapH_comp]) z

def fibCompIncl {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C) :
    KChainMap (fib f) (fib (g.comp f)) :=
  fibMap (KChainMap.id A) g (by apply KChainMap.ext; intro n; rfl)

/-- Connecting map `H^n(Fib g) →ₗ[K] H^{n+1}(Fib f)` for composable chain maps `f : A → B`,
`g : B → C`, defined as `fibConnecting f (n + 1) ∘ fibProj g`. -/
def fibCompConnecting {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C)
    (n : ℤ) : (fib g).H n →ₗ[K] (fib f).H (n + 1) :=
  (fibConnecting f (n + 1)).comp
    ((B.H_equiv (add_sub_cancel_right n 1).symm).toLinearMap.comp ((fibProj g).mapH n))

/-- Helper: naturality of `fibCompIncl` in a 3×2 commuting diagram. -/
lemma fibCompIncl_natural {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁) :
    (fibCompIncl f₂ g₂).comp (fibMap pA pB h1) =
      (fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
        KChainMap.comp_assoc])).comp (fibCompIncl f₁ g₁) := by
  apply KChainMap.ext; intro n
  refine LinearMap.ext fun x => Prod.ext rfl ?_
  exact LinearMap.congr_fun (congrArg (fun φ => φ.f (n - 1)) h2) x.2

/-- Helper: naturality of `fibCompMap` in a 3×2 commuting diagram. -/
lemma fibCompMap_natural {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁) :
    (fibCompMap f₂ g₂).comp
      (fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
        KChainMap.comp_assoc])) =
      (fibMap pB pC h2).comp (fibCompMap f₁ g₁) := by
  apply KChainMap.ext; intro n
  refine LinearMap.ext fun x => Prod.ext ?_ rfl
  exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) h1) x.1

/-- Helper: naturality of `fibCompConnecting` in a 3×2 commuting diagram. -/
lemma fibCompConnecting_natural {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁) (n : ℤ) :
    ((fibMap pA pB h1).mapH (n + 1)).comp (fibCompConnecting f₁ g₁ n) =
      (fibCompConnecting f₂ g₂ n).comp ((fibMap pB pC h2).mapH n) := by
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, fibCompConnecting, LinearEquiv.coe_coe]
  have h1' := LinearMap.congr_fun (fibMap_connecting pA pB h1 (n + 1))
    (B₁.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g₁).mapH n z))
  simp only [LinearMap.comp_apply] at h1'
  rw [h1']
  congr 1
  have hcomm_H : ∀ (i j : ℤ) (hij : i = j) (u : B₁.H i),
      pB.mapH j (B₁.H_equiv hij u) = B₂.H_equiv hij (pB.mapH i u) := by
    intro i j hij u; subst hij; rfl
  rw [hcomm_H n (n + 1 - 1) (add_sub_cancel_right n 1).symm,
      ← fibMap_proj_mapH pB pC h2 n z]

/-- Bundled homological algebra theorems on kernels and octahedral fiber triangles. -/
structure SupportHomAlgBundle : Prop where
  kerToFib_isQuasiIso :
    ∀ {K : Type u} [CommRing K] {A B : KComplex.{u, v} K} (φ : KChainMap A B),
      (∀ n, Function.Surjective (φ.f n)) → (kerToFib φ).IsQuasiIso
  fibComp_exact_at_mid :
    ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
      (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib (g.comp f)).H n),
      (fibCompMap f g).mapH n z = 0 ↔
        ∃ w : (fib f).H n, (fibCompIncl f g).mapH n w = z
  fibComp_exact_at_right :
    ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
      (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib g).H n),
      fibCompConnecting f g n z = 0 ↔
        ∃ w : (fib (g.comp f)).H n, (fibCompMap f g).mapH n w = z
  fibComp_exact_at_left :
    ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
      (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib f).H (n + 1)),
      (fibCompIncl f g).mapH (n + 1) z = 0 ↔
        ∃ w : (fib g).H n, fibCompConnecting f g n w = z
  fibComp_five_lemma :
    ∀ {K : Type u} [CommRing K] {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
      {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
      {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
      (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
      (hsqf : f₂.comp pA = pB.comp f₁) (hsqg : g₂.comp pB = pC.comp g₁)
      (hsqgf : (g₂.comp f₂).comp pA = pC.comp (g₁.comp f₁)),
      (fibMap pA pB hsqf).IsQuasiIso → (fibMap pB pC hsqg).IsQuasiIso →
      (fibMap pA pC hsqgf).IsQuasiIso
  fibCompMap_bijective_of_fib_vanish :
    ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
      (f : KChainMap A B) (g : KChainMap B C) (n : ℤ),
      Subsingleton ((fib f).H n) → Subsingleton ((fib f).H (n + 1)) →
      Function.Bijective ((fibCompMap f g).mapH n)
  fib_vanish_of_comp_and_right :
    ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
      (f : KChainMap A B) (g : KChainMap B C) (n : ℤ),
      Subsingleton ((fib (g.comp f)).H n) → Subsingleton ((fib g).H (n - 1)) →
      Subsingleton ((fib f).H n)
  mapH_bijective_of_fib_vanish :
    ∀ {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
      (f : KChainMap A B) (n : ℤ),
      Subsingleton ((fib f).H n) → Subsingleton ((fib f).H (n + 1)) →
      Function.Bijective (f.mapH n)

end KComplex

section OpenCovers

variable {K : Type u} [CommRing K]

/-- Every open subscheme of a separated scheme is separated. -/
instance isSeparated_opens {X : Scheme.{u}} [X.IsSeparated] (U : X.Opens) :
    U.toScheme.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from U.ι]; infer_instance⟩

/-- Convert a finite family of affine opens of `X` whose supremum is `U` into a
`FinAffineCover U.toScheme`. -/
def FinAffineCover.ofOpensFamily {X : Scheme.{u}} {U : X.Opens} {m : ℕ}
    (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i : Fin m, V i = U) : FinAffineCover U.toScheme where
  m := m
  open_ i := U.ι ⁻¹ᵁ V i
  isAffine i := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hVle i)]
    exact hVaff i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i : Fin m, U.ι ⁻¹ᵁ V i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : U.ι x ∈ ⨆ i : Fin m, V i := by rw [hcov]; exact x.2
    rw [Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hi⟩

/-- Push a `FinAffineCover U.toScheme` forward to a family of affine opens of `X` inside `U`. -/
def FinAffineCover.toAmbient {X : Scheme.{u}} {U : X.Opens} (Cov : FinAffineCover U.toScheme) :
    Fin Cov.m → X.Opens :=
  fun i => U.ι ''ᵁ Cov.open_ i

lemma FinAffineCover.toAmbient_le {X : Scheme.{u}} {U : X.Opens}
    (Cov : FinAffineCover U.toScheme) (i : Fin Cov.m) : Cov.toAmbient i ≤ U :=
  U.ι_image_le (Cov.open_ i)

lemma FinAffineCover.toAmbient_isAffine {X : Scheme.{u}} {U : X.Opens}
    (Cov : FinAffineCover U.toScheme) (i : Fin Cov.m) : IsAffineOpen (Cov.toAmbient i) :=
  U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (Cov.isAffine i)

lemma FinAffineCover.toAmbient_iSup {X : Scheme.{u}} {U : X.Opens}
    (Cov : FinAffineCover U.toScheme) : ⨆ i : Fin Cov.m, Cov.toAmbient i = U := by
  apply Opens.ext; ext x
  change x ∈ ⨆ i : Fin Cov.m, U.ι ''ᵁ Cov.open_ i ↔ x ∈ U
  simp only [Opens.mem_iSup]
  constructor
  · rintro ⟨i, hx⟩; exact Cov.toAmbient_le i hx
  · intro hx
    have hmem : (⟨x, hx⟩ : U.toScheme) ∈ ⨆ i : Fin Cov.m, Cov.open_ i := by
      rw [Cov.covers]; trivial
    obtain ⟨i, hi⟩ : ∃ i : Fin Cov.m, (⟨x, hx⟩ : U.toScheme) ∈ Cov.open_ i :=
      TopologicalSpace.Opens.mem_iSup.mp hmem
    exact ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩

/-- Disjoint-union cover of two finite families of affine opens covering `U` and `V` (`U ⊔ V = W`). -/
def FinAffineCover.sumOpens {X : Scheme.{u}} {U V : X.Opens}
    (CovU : FinAffineCover U.toScheme) (CovV : FinAffineCover V.toScheme) :
    FinAffineCover (U ⊔ V).toScheme :=
  FinAffineCover.ofOpensFamily
    (Fin.append CovU.toAmbient CovV.toAmbient)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact (CovU.toAmbient_le i).trans le_sup_left
      · rw [Fin.append_right]; exact (CovV.toAmbient_le j).trans le_sup_right)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact CovU.toAmbient_isAffine i
      · rw [Fin.append_right]; exact CovV.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append CovU.toAmbient CovV.toAmbient k ↔ x ∈ U ⊔ V
      simp only [Opens.mem_iSup, Opens.mem_sup]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · rw [Fin.append_left] at hk; exact Or.inl (CovU.toAmbient_le i hk)
        · rw [Fin.append_right] at hk; exact Or.inr (CovV.toAmbient_le j hk)
      · rintro (hx | hx)
        · have hx' : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at hx'; obtain ⟨i, hi⟩ := hx'
          exact ⟨Fin.castAdd CovV.m i, by rw [Fin.append_left]; exact hi⟩
        · have hx' : x ∈ ⨆ j, CovV.toAmbient j := by rw [CovV.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at hx'; obtain ⟨j, hj⟩ := hx'
          exact ⟨Fin.natAdd CovU.m j, by rw [Fin.append_right]; exact hj⟩)

/-- If `U` and `V` admit finite affine covers in a separated scheme `X`, so does `U ⊓ V`. -/
def FinAffineCover.interOpens {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (CovU : FinAffineCover U.toScheme) (CovV : FinAffineCover V.toScheme) :
    FinAffineCover (U ⊓ V).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun k : Fin (CovU.m * CovV.m) =>
      CovU.toAmbient (finProdFinEquiv.symm k).1 ⊓ CovV.toAmbient (finProdFinEquiv.symm k).2)
    (fun k => le_inf
      (inf_le_left.trans (CovU.toAmbient_le _))
      (inf_le_right.trans (CovV.toAmbient_le _)))
    (fun k => (CovU.toAmbient_isAffine _).inf (CovV.toAmbient_isAffine _))
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k : Fin (CovU.m * CovV.m),
          CovU.toAmbient (finProdFinEquiv.symm k).1 ⊓ CovV.toAmbient (finProdFinEquiv.symm k).2 ↔
        x ∈ U ⊓ V
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨k, h1, h2⟩
        exact ⟨CovU.toAmbient_le _ h1, CovV.toAmbient_le _ h2⟩
      · rintro ⟨hxU, hxV⟩
        have hU : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hxU
        have hV : x ∈ ⨆ j, CovV.toAmbient j := by rw [CovV.toAmbient_iSup]; exact hxV
        rw [Opens.mem_iSup] at hU hV
        obtain ⟨i, hi⟩ := hU
        obtain ⟨j, hj⟩ := hV
        refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
        · simpa using hi
        · simpa using hj)

/-- A single affine open `V` admits the 1-open cover `{⊤}` of `V.toScheme`. -/
def FinAffineCover.ofIsAffineOpen {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    FinAffineCover V.toScheme :=
  FinAffineCover.ofOpensFamily (fun _ : Fin 1 => V) (fun _ => le_refl V) (fun _ => hV)
    (by apply Opens.ext; ext x; simp)

end OpenCovers

end HodgeComputer.CechDeRham


