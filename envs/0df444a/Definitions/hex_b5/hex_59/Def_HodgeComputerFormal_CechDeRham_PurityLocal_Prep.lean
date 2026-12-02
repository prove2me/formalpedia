-- Prove2me | Definitions.hex_b5.hex_59.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Prep
-- name    : HodgeComputerFormal_CechDeRham_PurityLocal_Prep
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:26:37.062764+00:00
-- url     : https://prove2.me/theorems/b5591c16-2e87-5868-8a6c-ee0197967d3d
-- title:
--   HodgeComputer definitions: CechDeRham PurityLocal Prep
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityLocal_Prep` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityLocal.lean

import Definitions.hex_30.hex_2a.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Core
import Definitions.hex_ac.hex_27.Def_HodgeComputerFormal_CechDeRham_OperationsAPI
import Definitions.hex_ac.hex_a4.Def_HodgeComputerFormal_CechDeRham_PermRegularAPI
import Definitions.hex_02.hex_c1.Def_HodgeComputerFormal_CechDeRham_PurityCechAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

section HelpersExt

variable {K : Type u} [CommRing K]

lemma isLocalization_of_algebraMap_eq_local {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) (a₁ a₂ : Algebra R S)
    (h : ∀ r, @algebraMap R S _ _ a₁ r = @algebraMap R S _ _ a₂ r)
    (hL : @IsLocalization R _ M S _ a₁) : @IsLocalization R _ M S _ a₂ := by
  let _ := a₂
  refine ⟨fun y => by simpa [← h y.1] using @IsLocalization.map_units R _ M S _ a₁ hL y,
          fun z => by
            obtain ⟨⟨x, s⟩, hxs⟩ := @IsLocalization.surj R _ M S _ a₁ hL z
            exact ⟨⟨x, s⟩, by simpa [← h s.1, ← h x] using hxs⟩,
          fun {x y} hxy => by
            have hxy' : @algebraMap R S _ _ a₁ x = @algebraMap R S _ _ a₁ y := by
              simpa [h] using hxy
            exact @IsLocalization.exists_of_eq R _ M S _ a₁ hL x y hxy'⟩

/-- Pull back a `FinAffineCover Y` along a scheme isomorphism `e : X ≅ Y`. -/
def pullbackIsoCover {X Y : Scheme.{u}} (Cov : FinAffineCover Y) (e : X ≅ Y) :
    FinAffineCover X where
  m := Cov.m
  open_ i := e.hom ⁻¹ᵁ Cov.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact Cov.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ Cov.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, Cov.open_ i := by rw [Cov.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

/-- For an open immersion `U.ι : ↑U ⟶ X` and `W ≤ U`, `secPullback` along `U.ι` from `W` to
`U.ι ⁻¹ᵁ W` is a `K`-algebra isomorphism. -/
def openImmersionSecEquivLocal {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a; rw [Scheme.Opens.ι_appLE]; rfl
  have hinvL : X.presheaf.map (eqToHom hImg).op ≫ X.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  have hinvR : X.presheaf.map (eqToHom hImg.symm).op ≫ X.presheaf.map (eqToHom hImg).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  AlgEquiv.ofAlgHom
    (secPullback (f := U.ι) rfl (le_refl (U.ι ⁻¹ᵁ W)))
    { toRingHom := (X.presheaf.map (eqToHom hImg.symm).op).hom
      commutes' := fun k => by
        have hc := (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))).commutes k
        have h1 := congrArg (X.presheaf.map (eqToHom hImg.symm).op).hom hc
        have h2 : (X.presheaf.map (eqToHom hImg.symm).op).hom
            ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom (algebraMap K (Sec sX W) k)) =
            algebraMap K (Sec sX W) k := by
          rw [hcomp]
          change (X.presheaf.map (eqToHom hImg).op ≫
            X.presheaf.map (eqToHom hImg.symm).op).hom _ = _
          rw [hinvL]; rfl
        exact h1.symm.trans h2 }
    (by
      ext a
      let a' : Sec sX W := (X.presheaf.map (eqToHom hImg.symm).op).hom a
      change (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a' = a
      rw [hcomp a']
      change (X.presheaf.map (eqToHom hImg.symm).op ≫
        X.presheaf.map (eqToHom hImg).op).hom a = a
      rw [hinvR]; rfl)
    (by
      ext a
      change (X.presheaf.map (eqToHom hImg.symm).op).hom
          ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a) = a
      rw [hcomp]
      change (X.presheaf.map (eqToHom hImg).op ≫
        X.presheaf.map (eqToHom hImg.symm).op).hom a = a
      rw [hinvL]; rfl)

/-- Canonical scheme isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme` for `W ≤ V`. -/
def preimageOpensIsoLocal {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hrange : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun S : X.Opens => (S : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

lemma preimageOpensIsoLocal_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoLocal hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma preimageOpensIsoLocal_hom_homOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoLocal hWV).hom ≫ X.homOfLE hWV = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, preimageOpensIsoLocal_hom_fac]

lemma singleOpenCover_covers (X : Scheme.{u}) :
    (⨆ _ : Fin 1, (⊤ : X.Opens)) = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ ⨆ _ : Fin 1, (⊤ : X.Opens) ↔ True
  simp

/-- The 1-open cover `{⊤}` of an affine scheme `X` (tiny `abbrev` so `.m ≡ 1` with no proof bloat). -/
abbrev singleOpenCover {X : Scheme.{u}} (hTop : IsAffineOpen (⊤ : X.Opens)) : FinAffineCover X :=
  ⟨1, fun _ => ⊤, fun _ => hTop, singleOpenCover_covers X⟩

/-- The union of principal basic opens `⨆ i, X.basicOpen (t i)` on an affine scheme `X`. -/
abbrev basicOpenSup {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) : X.Opens :=
  ⨆ i : Fin c, X.basicOpen (secToΓ sX ⊤ (t i))

/-- Family of preimage basic opens inside `basicOpenSup sX t`. -/
def basicOpenSubFam {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) : Fin c → (basicOpenSup sX t).toScheme.Opens :=
  fun i => (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i))

lemma basicOpenSubFam_isAffine {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin c → Sec sX ⊤) (i : Fin c) :
    IsAffineOpen (basicOpenSubFam sX t i) := by
  rw [basicOpenSubFam, ← (basicOpenSup sX t).ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) i)]
  exact hTop.basicOpen (secToΓ sX ⊤ (t i))

lemma basicOpenSubFam_covers {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) :
    ⨆ i : Fin c, basicOpenSubFam sX t i = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ ⨆ i : Fin c, (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i)) ↔ True
  simp only [Opens.mem_iSup, iff_true]
  have hx : (basicOpenSup sX t).ι x ∈ basicOpenSup sX t := x.2
  rw [Opens.mem_iSup] at hx
  exact hx

/-- Finite basic-open cover `{X.basicOpen (t i)}` of `basicOpenSup sX t` (tiny `abbrev` so `.m ≡ c`). -/
abbrev basicOpenCover {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin c → Sec sX ⊤) :
    FinAffineCover (basicOpenSup sX t).toScheme :=
  ⟨c, basicOpenSubFam sX t, basicOpenSubFam_isAffine sX hTop t, basicOpenSubFam_covers sX t⟩

/-- Membership in a finite `Finset.inf` of `X.Opens`. -/
lemma mem_finset_inf_opens {X : Scheme.{u}} {α : Type*} (F : Finset α)
    (f : α → X.Opens) (x : X) :
    x ∈ F.inf f ↔ ∀ i ∈ F, x ∈ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.inf_insert]
    have hinf : x ∈ f a ⊓ s.inf f ↔ x ∈ f a ∧ x ∈ s.inf f := Iff.rfl
    rw [hinf, ih]
    simp [Finset.mem_insert]

/-- For nonempty `S : Finset (Fin c)`, `X.basicOpen (prodSub t S) = S.inf (X.basicOpen ∘ t)`. -/
lemma basicOpen_prodSub {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {V : X.Opens} {c : ℕ} (t : Fin c → Sec sX V) (S : Finset (Fin c)) (hS : S.Nonempty) :
    X.basicOpen (secToΓ sX V (prodSub t S)) = S.inf (fun i => X.basicOpen (secToΓ sX V (t i))) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s has ih =>
    by_cases hs : s.Nonempty
    · have hprod : prodSub t (insert a s) = t a * prodSub t s := by
        rw [prodSub_eq, prodSub_eq, Finset.prod_insert has]
      rw [hprod, map_mul, Scheme.basicOpen_mul, Finset.inf_insert, ih hs]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      have hprod : prodSub t (insert a ∅) = t a := by
        rw [prodSub_eq, Finset.prod_insert has, Finset.prod_empty, mul_one]
      rw [hprod, Finset.inf_insert, Finset.inf_empty, inf_top_eq]

/-- For `α : Fin (q + 1) ↪o Fin c`, `X.basicOpen (prodSub t (ordFinset α)) = opensInter (basicOpen ∘ t) α`. -/
lemma basicOpen_prodSub_ordFinset {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c q : ℕ} (t : Fin c → Sec sX ⊤) (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) =
      opensInter (fun i : Fin c => X.basicOpen (secToΓ sX ⊤ (t i))) α := by
  have hne : (ordFinset α).Nonempty := ⟨α 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [basicOpen_prodSub sX t (ordFinset α) hne]
  apply Opens.ext; ext x
  change x ∈ (ordFinset α).inf (fun i => X.basicOpen (secToΓ sX ⊤ (t i))) ↔
    x ∈ opensInter (fun i : Fin c => X.basicOpen (secToΓ sX ⊤ (t i))) α
  rw [mem_finset_inf_opens, mem_opensInter]
  constructor
  · intro h k; exact h (α k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro h i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact h k

/-- For `α : Fin (q + 1) ↪o Fin c`, `opensInter (basicOpenSubFam sX t) α` equals
`(basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (prodSub t (ordFinset α))`. -/
lemma basicOpenSubFam_inter_eq {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c q : ℕ} (t : Fin c → Sec sX ⊤) (α : Fin (q + 1) ↪o Fin c) :
    opensInter (basicOpenSubFam sX t) α =
      (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) := by
  apply Opens.ext; ext x
  change x ∈ opensInter (basicOpenSubFam sX t) α ↔
    (basicOpenSup sX t).ι x ∈ X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  rw [mem_opensInter, basicOpen_prodSub_ordFinset sX t α, mem_opensInter]
  rfl

/-- `K`-algebra equivalence `A ≃ₐ[K] LocSub A t (ordFinset α)` for `α : Fin 0 ↪o Fin c`. -/
def locEmptyEquivK {A : Type u} [CommRing A] [Algebra K A] {c : ℕ} (t : Fin c → A)
    (α : Fin 0 ↪o Fin c) : A ≃ₐ[K] LocSub A t (ordFinset α) := by
  have h1 : prodSub t (ordFinset α) = 1 := by
    have hempty : ordFinset α = ∅ := by
      rw [ordEmpty_unique α]; exact ordFinset_ordEmpty c
    rw [hempty, prodSub_eq, Finset.prod_empty]
  refine AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A (LocSub A t (ordFinset α))) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (prodSub t (ordFinset α)) hab
    simpa [h1] using hm
  · intro z
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (prodSub t (ordFinset α)) z
    have h2 : algebraMap A (LocSub A t (ordFinset α)) (prodSub t (ordFinset α)) = 1 :=
      (congrArg (algebraMap A (LocSub A t (ordFinset α))) h1).trans (map_one _)
    rw [h2, one_pow, mul_one] at ha
    exact ⟨a, ha.symm⟩

lemma locEmptyEquivK_apply {A : Type u} [CommRing A] [Algebra K A] {c : ℕ} (t : Fin c → A)
    (α : Fin 0 ↪o Fin c) (a : A) :
    locEmptyEquivK (K := K) t α a = algebraMap A (LocSub A t (ordFinset α)) a := rfl

end HelpersExt

section AffinePurityPrep

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

/-- Canonical `K`-algebra isomorphism `LocSub (Sec sX ⊤) t S ≃ₐ[K] Sec sX (X.basicOpen (prodSub t S))`. -/
def locSubToBasicOpen (S : Finset (Fin c)) :
    LocSub (Sec sX ⊤) t S ≃ₐ[K] Sec sX (X.basicOpen (secToΓ sX ⊤ (prodSub t S))) := by
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t S))
  let algW : Algebra (Sec sX ⊤) (Sec sX W) := (secRes sX (X.basicOpen_le _)).toRingHom.toAlgebra
  let _ := algW
  have _ : IsLocalization.Away (prodSub t S) (Sec sX W) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S)))).op).hom.toAlgebra
      algW (fun _ => rfl) (hTop.isLocalization_basicOpen (secToΓ sX ⊤ (prodSub t S)))
  let eLocA : LocSub (Sec sX ⊤) t S ≃ₐ[Sec sX ⊤] Sec sX W :=
    IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
      (LocSub (Sec sX ⊤) t S) (Sec sX W)
  exact
    { toRingEquiv := eLocA.toRingEquiv
      commutes' := fun k => by
        have h1 : algebraMap K (LocSub (Sec sX ⊤) t S) k =
            algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t S) (algebraMap K (Sec sX ⊤) k) :=
          IsScalarTower.algebraMap_apply K (Sec sX ⊤) _ k
        rw [h1]
        change eLocA (algebraMap (Sec sX ⊤) _ (algebraMap K (Sec sX ⊤) k)) = _
        rw [eLocA.commutes]
        exact (secRes sX (X.basicOpen_le _)).commutes k }

lemma locSubToBasicOpen_algebraMap (S : Finset (Fin c)) (a : Sec sX ⊤) :
    locSubToBasicOpen sX hTop t S (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t S) a) =
      secRes sX (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S))) a := by
  dsimp only [locSubToBasicOpen]
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t S))
  let algW : Algebra (Sec sX ⊤) (Sec sX W) := (secRes sX (X.basicOpen_le _)).toRingHom.toAlgebra
  let _ := algW
  have _ : IsLocalization.Away (prodSub t S) (Sec sX W) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S)))).op).hom.toAlgebra
      algW (fun _ => rfl) (hTop.isLocalization_basicOpen (secToΓ sX ⊤ (prodSub t S)))
  exact (IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
    (LocSub (Sec sX ⊤) t S) (Sec sX W)).commutes a

/-- Transport sections along an equality of open subsets as a `K`-algebra equivalence. -/
def secEqEquiv {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U = V) :
    Sec sX U ≃ₐ[K] Sec sX V := by
  subst h; exact AlgEquiv.refl

lemma locSubToCovU_hWU {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) ≤ basicOpenSup sX t := by
  have hle : X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) ≤
      X.basicOpen (secToΓ sX ⊤ (t (α 0))) := by
    rw [basicOpen_prodSub_ordFinset sX t α]
    exact opensInter_le (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) α 0
  exact hle.trans (le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) (α 0))

/-- Canonical `K`-algebra isomorphism `LocSub (Sec sX ⊤) t (ordFinset α) ≃ₐ[K] Sec (U.ι ≫ sX) (opensInter (basicOpenSubFam sX t) α)`. -/
def locSubToCovU {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    LocSub (Sec sX ⊤) t (ordFinset α) ≃ₐ[K]
      Sec ((basicOpenSup sX t).ι ≫ sX) (opensInter (basicOpenSubFam sX t) α) :=
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  (locSubToBasicOpen sX hTop t (ordFinset α)).trans
    ((openImmersionSecEquivLocal sX (basicOpenSup sX t) W (locSubToCovU_hWU sX t α)).trans
      (secEqEquiv ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam_inter_eq sX t α).symm))

lemma locSubToCovU_algebraMap {q : ℕ} (α : Fin (q + 1) ↪o Fin c) (a : Sec sX ⊤) :
    locSubToCovU sX hTop t α (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t (ordFinset α)) a) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) a := by
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  have hInt : opensInter (basicOpenSubFam sX t) α = (basicOpenSup sX t).ι ⁻¹ᵁ W :=
    basicOpenSubFam_inter_eq sX t α
  change secEqEquiv ((basicOpenSup sX t).ι ≫ sX) hInt.symm
      (openImmersionSecEquivLocal sX (basicOpenSup sX t) W (locSubToCovU_hWU sX t α)
        (locSubToBasicOpen sX hTop t (ordFinset α)
          (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t (ordFinset α)) a))) = _
  rw [locSubToBasicOpen_algebraMap]
  have haux : ∀ (O : (basicOpenSup sX t).toScheme.Opens) (hO : (basicOpenSup sX t).ι ⁻¹ᵁ W = O)
      (hle : O ≤ (basicOpenSup sX t).ι ⁻¹ᵁ (⊤ : X.Opens)),
      secEqEquiv ((basicOpenSup sX t).ι ≫ sX) hO
        (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl (le_refl ((basicOpenSup sX t).ι ⁻¹ᵁ W))
          (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (prodSub t (ordFinset α)))) a)) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl hle a := by
    intro O hO hle; subst hO
    change (X.presheaf.map (homOfLE (X.basicOpen_le _)).op ≫
        (basicOpenSup sX t).ι.appLE W ((basicOpenSup sX t).ι ⁻¹ᵁ W) (le_refl _)).hom a =
      ((basicOpenSup sX t).ι.appLE ⊤ ((basicOpenSup sX t).ι ⁻¹ᵁ W) hle).hom a
    rw [Scheme.Hom.map_appLE]
  exact haux _ hInt.symm _

lemma locSubToCovU_face {q : ℕ} (α : Fin (q + 2) ↪o Fin c) (k : Fin (q + 2)) :
    (secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)).comp
        (locSubToCovU sX hTop t (ordFace k α)).toAlgHom =
      (locSubToCovU sX hTop t α).toAlgHom.comp
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) := by
  apply AlgHom.ext; intro z
  have hhom : ((secRes ((basicOpenSup sX t).ι ≫ sX)
        (opensInter_le_face (basicOpenSubFam sX t) α k)).toRingHom.comp
      (locSubToCovU sX hTop t (ordFace k α)).toAlgHom.toRingHom) =
    ((locSubToCovU sX hTop t α).toAlgHom.toRingHom.comp
      (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (ordFace k α))))
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom]
    change secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)
        (locSubToCovU sX hTop t (ordFace k α) (algebraMap (Sec sX ⊤) _ a)) =
      locSubToCovU sX hTop t α (locSubMap t (ordFinset_ordFace_subset k α) (algebraMap (Sec sX ⊤) _ a))
    rw [locSubToCovU_algebraMap, locSubMap_algebraMap, locSubToCovU_algebraMap]
    have hle1 : opensInter (basicOpenSubFam sX t) (ordFace k α) ≤ (basicOpenSup sX t).ι ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    have hle2 : opensInter (basicOpenSubFam sX t) α ≤ (basicOpenSup sX t).ι ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    have happ := Scheme.Hom.appLE_map (basicOpenSup sX t).ι hle1
      (homOfLE (opensInter_le_face (basicOpenSubFam sX t) α k)).op
    exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ((basicOpenSup sX t).toScheme,
        opensInter (basicOpenSubFam sX t) α) => f.hom a) happ
  exact congrArg (fun f : LocSub (Sec sX ⊤) t (ordFinset (ordFace k α)) →+* _ => f z) hhom

lemma locSubToCovU_zero (α : Fin 1 ↪o Fin c) :
    ((locSubToCovU sX hTop t α).toAlgHom.comp
      (locSubMapK (K := K) t (ordFinset_ordFace_subset 0 α))).comp
        (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) := by
  ext a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, locEmptyEquivK_apply]
  change locSubToCovU sX hTop t α (locSubMap t (ordFinset_ordFace_subset 0 α) (algebraMap (Sec sX ⊤) _ a)) = _
  rw [locSubMap_algebraMap, locSubToCovU_algebraMap]

/-- Helper: given an injective `γ : Fin (q + 1) → Fin c`, extract its canonical sorted order
embedding `α : Fin (q + 1) ↪o Fin c` and unique permutation `σ` with `α ∘ σ = γ`. -/
def sortedEmbOfInj {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ↪o Fin c :=
  (Finset.univ.image γ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ hγ, Finset.card_fin])

def sortedInjEquiv {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ≃ (Finset.univ.image γ) :=
  Equiv.ofBijective (fun k => ⟨γ k, Finset.mem_image_of_mem γ (Finset.mem_univ k)⟩)
    ⟨fun _ _ hij => hγ (congrArg Subtype.val hij),
     fun ⟨_, hy⟩ => let ⟨k, _, hk⟩ := Finset.mem_image.mp hy; ⟨k, Subtype.ext hk⟩⟩

def sortedEmbEquiv {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ≃ (Finset.univ.image γ) :=
  Equiv.ofBijective
    (fun k => ⟨sortedEmbOfInj γ hγ k, Finset.orderEmbOfFin_mem (Finset.univ.image γ) _ k⟩)
    ⟨fun _ _ hij => (sortedEmbOfInj γ hγ).injective (congrArg Subtype.val hij),
     fun ⟨y, hy⟩ => by
       have hy' : y ∈ Finset.univ.image (sortedEmbOfInj γ hγ) := by
         rwa [sortedEmbOfInj, Finset.image_orderEmbOfFin_univ]
       obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy'
       exact ⟨k, Subtype.ext hk⟩⟩

def sortedPermOfInj {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Equiv.Perm (Fin (q + 1)) :=
  (sortedInjEquiv γ hγ).trans (sortedEmbEquiv γ hγ).symm

lemma sortedEmbOfInj_comp_perm {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    (sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ = γ := by
  funext k
  exact congrArg Subtype.val ((sortedEmbEquiv γ hγ).apply_symm_apply (sortedInjEquiv γ hγ k))

lemma sortedEmbOfInj_of_ordEmb {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    sortedEmbOfInj (α : Fin (q + 1) → Fin c) α.injective = α := by
  dsimp only [sortedEmbOfInj]
  have hcard : (Finset.univ.image (α : Fin (q + 1) → Fin c)).card = q + 1 := by
    rw [Finset.card_image_of_injective _ α.injective, Finset.card_fin]
  exact (Finset.orderEmbOfFin_unique' hcard
    (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))).symm

lemma sortedPermOfInj_of_ordEmb {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    sortedPermOfInj (α : Fin (q + 1) → Fin c) α.injective = 1 :=
  Equiv.ext fun k => α.injective (by
    have h := congrFun (sortedEmbOfInj_comp_perm (α : Fin (q + 1) → Fin c) α.injective) k
    rw [Function.comp_apply, sortedEmbOfInj_of_ordEmb] at h
    exact h)

lemma sortedEmbOfInj_comp_right {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) (τ : Equiv.Perm (Fin (q + 1))) :
    sortedEmbOfInj (γ ∘ τ) (hγ.comp τ.injective) = sortedEmbOfInj γ hγ := by
  have hS : Finset.univ.image (γ ∘ τ) = Finset.univ.image γ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ => ⟨τ k, hk⟩, fun ⟨k, hk⟩ => ⟨τ.symm k, by simpa using hk⟩⟩
  apply ordEmb_eq_of_ordFinset_eq
  dsimp only [ordFinset, sortedEmbOfInj]
  rw [Finset.image_orderEmbOfFin_univ, Finset.image_orderEmbOfFin_univ, hS]

lemma sortedPermOfInj_comp_right {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) (τ : Equiv.Perm (Fin (q + 1))) :
    sortedPermOfInj (γ ∘ τ) (hγ.comp τ.injective) = sortedPermOfInj γ hγ * τ :=
  Equiv.ext fun k => (sortedEmbOfInj γ hγ).injective (by
    have h1 := congrFun (sortedEmbOfInj_comp_perm (γ ∘ τ) (hγ.comp τ.injective)) k
    rw [Function.comp_apply, sortedEmbOfInj_comp_right] at h1
    have h2 := congrFun (sortedEmbOfInj_comp_perm γ hγ) (τ k)
    exact h1.trans h2.symm)

lemma opensInter_eq_sortedEmb {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    opensInter (basicOpenSubFam sX t) γ =
      opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) := by
  have hcomp := sortedEmbOfInj_comp_perm γ hγ
  have h1 : opensInter (basicOpenSubFam sX t)
      ((sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ) =
      opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) :=
    opensInter_comp_perm (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
  rwa [hcomp] at h1

/-- Extend an ordered-embedding cochain `g : algCechDeRhamObj K t p (q + 1)` to an alternating
Čech cochain on `basicOpenSubFam sX t`. -/
def cechAltOfOrd (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    cechObj ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q := fun γ =>
  if hγ : Function.Injective γ then
    (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
      deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) (le_of_eq (opensInter_eq_sortedEmb sX t γ hγ)) p
        (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).toAlgHom p (g (sortedEmbOfInj γ hγ)))
  else 0

private lemma zsmul_perm_eq {M : Type*} [AddCommGroup M]
    {s₁ s₂ s₃ : ℤˣ} (hs : s₁ = s₂ * s₃) {x y : M} (hxy : x = y) :
    (s₁ : ℤ) • x = (s₃ : ℤ) • ((s₂ : ℤ) • y) := by
  subst hxy; subst hs
  rw [Units.val_mul, mul_comm, mul_zsmul]

lemma cechAltOfOrd_isAlt (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    IsAltCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t)
      (cechAltOfOrd sX hTop t p q g) := by
  refine ⟨fun γ hni => ?_, fun γ τ => ?_⟩
  · dsimp only [cechAltOfOrd]; rw [dif_neg hni]
  · by_cases hγ : Function.Injective γ
    · have hγτ : Function.Injective (γ ∘ τ) := hγ.comp τ.injective
      dsimp only [cechAltOfOrd]
      have hα := sortedEmbOfInj_comp_right γ hγ τ
      have hσ := sortedPermOfInj_comp_right γ hγ τ
      have haux : ∀ (α₁ α₂ : Fin (q + 1) ↪o Fin c) (h : α₁ = α₂)
          (p1 : opensInter (basicOpenSubFam sX t) (γ ∘ τ) ≤ opensInter (basicOpenSubFam sX t) α₁)
          (p2 : opensInter (basicOpenSubFam sX t) (γ ∘ τ) ≤ opensInter (basicOpenSubFam sX t) α₂),
          deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) p1 p
            (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁)) =
          deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) p2 p
            (deRhamMap (locSubToCovU sX hTop t α₂).toAlgHom p (g α₂)) := by
        intro α₁ α₂ h p1 p2; subst h; rfl
      rw [dif_pos hγτ, dif_pos hγ, map_zsmul, deRhamSecRes_comp_apply]
      exact zsmul_perm_eq (by rw [hσ, map_mul]) (haux _ _ hα _ _)
    · have hγτ : ¬ Function.Injective (γ ∘ τ) := fun h => hγ (fun i j hij =>
        τ.symm.injective (h (a₁ := τ.symm i) (a₂ := τ.symm j) (by simpa using hij)))
      dsimp only [cechAltOfOrd]
      rw [dif_neg hγτ, dif_neg hγ, map_zero, smul_zero]

/-- Linear equivalence identifying alternating Čech cochains `cechAltSubmodule (U.ι ≫ sX) (basicOpenSubFam sX t) p q`
with ordered-embedding algebraic cochains `algCechDeRhamObj K t p (q + 1)`. -/
private abbrev cechAltToOrdLin (p q : ℕ) :
    cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q →ₗ[K]
      algCechDeRhamObj K t p (q + 1) where
  toFun := fun c α => deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (c.1 α)
  map_add' := fun c₁ c₂ => by funext α; exact map_add _ (c₁.1 α) (c₂.1 α)
  map_smul' := fun r c => by funext α; exact map_smul _ r (c.1 α)

private lemma cechAltToOrd_left_inv (p q : ℕ)
    (c : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q) :
    (⟨cechAltOfOrd sX hTop t p q (cechAltToOrdLin sX hTop t p q c),
      cechAltOfOrd_isAlt sX hTop t p q _⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q) = c := by
  apply Subtype.ext; funext γ
  change cechAltOfOrd sX hTop t p q (cechAltToOrdLin sX hTop t p q c) γ = c.1 γ
  by_cases hγ : Function.Injective γ
  · dsimp only [cechAltOfOrd, cechAltToOrdLin]
    rw [dif_pos hγ]
    let ω : deRhamSec ((basicOpenSup sX t).ι ≫ sX)
        (opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ)) p := c.1 (sortedEmbOfInj γ hγ)
    change (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
        deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) _ p
          (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).toAlgHom p
            (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).symm.toAlgHom p ω)) =
      c.1 γ
    rw [deRhamMap_algEquiv_apply_symm]
    have hcomp := sortedEmbOfInj_comp_perm γ hγ
    have hc := c.2.2 (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
    have hcongr := deRhamSecRes_cech_congr ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenSubFam sX t) c.1 hcomp (le_refl _) (le_of_eq (by rw [hcomp]))
    rw [deRhamSecRes_id, LinearMap.id_apply] at hcongr
    have hstep := congrArg
      (deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) (le_of_eq (by rw [hcomp])) p)
      (hc.symm.trans hcongr)
    rw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply, map_zsmul,
        deRhamSecRes_comp_apply] at hstep
    exact hstep
  · dsimp only [cechAltOfOrd]; rw [dif_neg hγ, c.2.1 γ hγ]

private lemma cechAltToOrd_right_inv (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    cechAltToOrdLin sX hTop t p q
      ⟨cechAltOfOrd sX hTop t p q g, cechAltOfOrd_isAlt sX hTop t p q g⟩ = g := by
  funext α
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
    (cechAltOfOrd sX hTop t p q g α) = g α
  dsimp only [cechAltOfOrd]
  rw [dif_pos α.injective, sortedPermOfInj_of_ordEmb, map_one, Units.val_one, one_zsmul]
  have haux : ∀ (α₁ : Fin (q + 1) ↪o Fin c) (h : α₁ = α)
      (hle : opensInter (basicOpenSubFam sX t) α ≤ opensInter (basicOpenSubFam sX t) α₁),
      deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
        (deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) hle p
          (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁))) = g α := by
    intro α₁ h hle; subst h
    have hstep : deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) hle p
        (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁)) =
        deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁) :=
      LinearMap.congr_fun (deRhamSecRes_id ((basicOpenSup sX t).ι ≫ sX) _ p) _
    exact (congrArg (deRhamMap (locSubToCovU sX hTop t α₁).symm.toAlgHom p) hstep).trans
      (deRhamMap_algEquiv_symm_apply (locSubToCovU sX hTop t α₁) p (g α₁))
  exact haux _ (sortedEmbOfInj_of_ordEmb α) _

def cechAltToOrd (p q : ℕ) :
    cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q ≃ₗ[K]
      algCechDeRhamObj K t p (q + 1) :=
  LinearEquiv.ofBijective (cechAltToOrdLin sX hTop t p q)
    ⟨fun c₁ c₂ h => by
       have h1 := cechAltToOrd_left_inv sX hTop t p q c₁
       have h2 := cechAltToOrd_left_inv sX hTop t p q c₂
       rw [← h1, ← h2]
       exact Subtype.ext (by dsimp only; rw [h]),
     fun g => ⟨⟨cechAltOfOrd sX hTop t p q g, cechAltOfOrd_isAlt sX hTop t p q g⟩,
       cechAltToOrd_right_inv sX hTop t p q g⟩⟩

private lemma locSubToCovU_symm_face (q : ℕ) (α : Fin (q + 2) ↪o Fin c) (k : Fin (q + 2)) :
    (locSubToCovU sX hTop t α).symm.toAlgHom.comp
        (secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)) =
      (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).comp
        (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom := by
  have hface := locSubToCovU_face sX hTop t α k
  ext z
  let z' : Sec ((basicOpenSup sX t).ι ≫ sX) (opensInter (basicOpenSubFam sX t) (ordFace k α)) := z
  have h1 := congrArg (fun φ => (locSubToCovU sX hTop t α).symm
    (φ ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) hface
  change (locSubToCovU sX hTop t α).symm
      (secRes _ (opensInter_le_face (basicOpenSubFam sX t) α k)
        (locSubToCovU sX hTop t (ordFace k α) ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) =
    (locSubToCovU sX hTop t α).symm
      (locSubToCovU sX hTop t α
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)
          ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) at h1
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] at h1
  exact h1

lemma cechAltToOrd_dV_raw (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q)
    (α : Fin (q + 2) ↪o Fin c) :
    deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
        (cechDiff ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q x.1 α) =
      algCechDeRhamDV (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) α := by
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes _ (opensInter_le_face (basicOpenSubFam sX t) α k) p
          (x.1 (α ∘ k.succAbove))) =
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (deRhamMap (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom p (x.1 (ordFace k α)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  refine congrArg (fun u => (-1 : ℤ) ^ k.1 • u) ?_
  let ω : deRhamModule K (Sec ((basicOpenSup sX t).ι ≫ sX)
      (opensInter (basicOpenSubFam sX t) (⇑α ∘ k.succAbove))) p := x.1 (ordFace k α)
  have h1 := (deRhamMap_comp_apply
    (locSubToCovU sX hTop t α).symm.toAlgHom
    (secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)) p ω).symm
  have h2 := deRhamMap_comp_apply
    (locSubMapK (K := K) t (ordFinset_ordFace_subset k α))
    (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom p ω
  exact h1.trans ((congrArg (fun φ => deRhamMap φ p ω) (locSubToCovU_symm_face sX hTop t q α k)).trans h2)

/-- Top open equality for the 1-open cover `singleOpenCover hTop`. -/
lemma singleOpenCover_inter_eq :
    opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1)) = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1)) ↔ True
  rw [mem_opensInter]
  exact ⟨fun _ => trivial, fun _ _ => trivial⟩

end AffinePurityPrep

end HodgeComputer.CechDeRham


