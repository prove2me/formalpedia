-- Prove2me | Definitions.hex_55.hex_fe.Def_HodgeComputerFPT_CurveDvrTrace_TwoOpen
-- name    : HodgeComputerFPT_CurveDvrTrace_TwoOpen
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:06:57.42747+00:00
-- url     : https://prove2.me/theorems/55fe1b13-3f95-59cc-9b85-6c521cc832d6
-- title:
--   HodgeComputer definitions: CurveDvrTrace TwoOpen
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CurveDvrTrace_TwoOpen` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCurveDvrTrace.lean

import Definitions.hex_64.hex_45.Def_HodgeComputerFPT_CurveDvrTrace_Laurent

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section TwoOpenAffineBridge

variable {K : Type u} [CommRing K]

private lemma opensInter_mono {X : Scheme.{u}} {m : ℕ} {V V' : Fin m → X.Opens}
    (h : ∀ i, V i ≤ V' i) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ opensInter V' α :=
  iInf_mono fun k => h (α k)

/-- Componentwise restriction of Čech cochains along `V i ≤ V' i`. -/
def cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} (h : ∀ i, V i ≤ V' i) (p q : ℕ) :
    cechObj sX V' p q →ₗ[K] cechObj sX V p q where
  toFun c α := deRhamSecRes sX (opensInter_mono h α) p (c α)
  map_add' _ _ := by funext α; exact (deRhamSecRes sX _ p).map_add _ _
  map_smul' _ _ := by funext α; exact (deRhamSecRes sX _ p).map_smul _ _

lemma cechRes_comp_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V₁ V₂ V₃ : Fin m → X.Opens} (h₁₂ : ∀ i, V₁ i ≤ V₂ i) (h₂₃ : ∀ i, V₂ i ≤ V₃ i)
    (p q : ℕ) (c : cechObj sX V₃ p q) :
    cechRes sX h₁₂ p q (cechRes sX h₂₃ p q c) =
      cechRes sX (fun i => (h₁₂ i).trans (h₂₃ i)) p q c := by
  funext α
  exact deRhamSecRes_comp_apply sX _ _ p (c α)

lemma cechDiff_cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} (h : ∀ i, V i ≤ V' i) (p q : ℕ) (c : cechObj sX V' p q) :
    cechDiff sX V p q (cechRes sX h p q c) =
      cechRes sX h p (q + 1) (cechDiff sX V' p q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p
        (deRhamSecRes sX (opensInter_mono h (α ∘ k.succAbove)) p (c (α ∘ k.succAbove))) =
    deRhamMap (secRes sX (opensInter_mono h α)) p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V' α k) p (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

lemma cechRes_cechAug {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} {U U' : X.Opens}
    (hV : ∀ i, V i ≤ V' i) (hU : U ≤ U') (hVU : ∀ i, V i ≤ U) (hV'U' : ∀ i, V' i ≤ U')
    (p : ℕ) (ω : deRhamSec sX U' p) :
    cechRes sX hV p 0 (cechAug sX V' U' hV'U' p ω) =
      cechAug sX V U hVU p (deRhamSecRes sX hU p ω) := by
  funext α
  exact (deRhamSecRes_comp_apply sX _ _ p ω).trans (deRhamSecRes_comp_apply sX _ _ p ω).symm

lemma secRes_comp_secPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) :
    (secRes sX' hV).comp (secPullback hf h₂) = (secPullback hf h₁).comp (secRes sX hU) := by
  ext x
  change (f.appLE U₂ V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x =
    (X.presheaf.map (homOfLE hU).op ≫ f.appLE U₁ V₁ h₁).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

lemma deRhamSecRes_secPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (p : ℕ) (ω : deRhamSec sX U₂ p) :
    deRhamSecRes sX' hV p (deRhamMap (secPullback hf h₂) p ω) =
      deRhamMap (secPullback hf h₁) p (deRhamSecRes sX hU p ω) := by
  rw [deRhamSecRes, deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp,
    ← LinearMap.comp_apply, ← deRhamMap_comp, secRes_comp_secPullback hf hU hV h₁ h₂]

private lemma opensInter_preimage_le {X' X : Scheme.{u}} (f : X' ⟶ X)
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ f ⁻¹ᵁ opensInter W α := by
  intro x hx
  have h1 : ∀ k, f.base x ∈ W (α k) := fun k => hVW (α k) ((opensInter_le V α k) hx)
  exact (mem_opensInter W α (f.base x)).mpr h1

/-- Pullback of Čech cochains along a `K`-morphism `f : X' ⟶ X` (`f ≫ sX = sX'`) and any
componentwise inclusion `V i ≤ f ⁻¹ᵁ W i`. -/
def cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    (p q : ℕ) :
    cechObj sX W p q →ₗ[K] cechObj sX' V p q where
  toFun c α := deRhamMap (secPullback hf (opensInter_preimage_le f hVW α)) p (c α)
  map_add' _ _ := by funext α; exact (deRhamMap _ p).map_add _ _
  map_smul' _ _ := by funext α; exact (deRhamMap _ p).map_smul _ _

lemma cechDiff_cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    (p q : ℕ) (c : cechObj sX W p q) :
    cechDiff sX' V p q (cechPullback hf hVW p q c) =
      cechPullback hf hVW p (q + 1) (cechDiff sX W p q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX' (opensInter_le_face V α k) p
        (deRhamMap (secPullback hf (opensInter_preimage_le f hVW (α ∘ k.succAbove))) p
          (c (α ∘ k.succAbove))) =
    deRhamMap (secPullback hf (opensInter_preimage_le f hVW α)) p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face W α k) p (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, deRhamSecRes_secPullback hf]

lemma cechRes_cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V₁ V₂ : Fin m → X'.Opens} {W₁ W₂ : Fin m → X.Opens}
    (hV : ∀ i, V₁ i ≤ V₂ i) (hW : ∀ i, W₁ i ≤ W₂ i)
    (h₁ : ∀ i, V₁ i ≤ f ⁻¹ᵁ W₁ i) (h₂ : ∀ i, V₂ i ≤ f ⁻¹ᵁ W₂ i)
    (p q : ℕ) (c : cechObj sX W₂ p q) :
    cechRes sX' hV p q (cechPullback hf h₂ p q c) =
      cechPullback hf h₁ p q (cechRes sX hW p q c) := by
  funext α
  exact deRhamSecRes_secPullback hf _ _ _ _ p (c α)

lemma cechPullback_cechAug {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    {U' : X'.Opens} {U : X.Opens} (hVU' : ∀ i, V i ≤ U') (hWU : ∀ i, W i ≤ U)
    (hUU : U' ≤ f ⁻¹ᵁ U) (p : ℕ) (ω : deRhamSec sX U p) :
    cechPullback hf hVW p 0 (cechAug sX W U hWU p ω) =
      cechAug sX' V U' hVU' p (deRhamMap (secPullback hf hUU) p ω) := by
  funext α
  exact (deRhamSecRes_secPullback hf _ _ _ _ p ω).symm

/-- A 2-open affine trivialization of a Čech 1-cocycle `c ∈ Z¹(W, Ω^p)` across affine opens
`U₀, Uinf`, producing a regular `p`-form `θ₀inf ∈ Ω^p(U₀ ⊓ Uinf)` whose Čech augmentation equals
`b₀|_{0∞} - binf|_{0∞}`. -/
structure TwoOpenLift {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) {m : ℕ} (W : Fin m → X.Opens) (p : ℕ)
    (c : cechObj sX W p 1) where
  b₀ : cechObj sX (fun i => W i ⊓ U₀) p 0
  binf : cechObj sX (fun i => W i ⊓ Uinf) p 0
  θ₀inf : deRhamSec sX (U₀ ⊓ Uinf) p
  hb₀ : cechDiff sX (fun i => W i ⊓ U₀) p 0 b₀ = cechRes sX (fun _ => inf_le_left) p 1 c
  hbinf : cechDiff sX (fun i => W i ⊓ Uinf) p 0 binf = cechRes sX (fun _ => inf_le_left) p 1 c
  hθ : cechAug sX (fun i => W i ⊓ (U₀ ⊓ Uinf)) (U₀ ⊓ Uinf) (fun _ => inf_le_right) p θ₀inf =
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_left) p 0 b₀ -
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_right) p 0 binf

private lemma iSup_inf_eq {X : Scheme.{u}} {m : ℕ} (W : Fin m → X.Opens) (U : X.Opens)
    (hWcov : ⨆ i : Fin m, W i = ⊤) :
    ⨆ i : Fin m, W i ⊓ U = U := by
  apply Opens.ext; ext x
  change x ∈ (⨆ i : Fin m, W i ⊓ U) ↔ x ∈ U
  simp only [Opens.mem_iSup, Opens.mem_inf]
  constructor
  · rintro ⟨_, _, hxU⟩; exact hxU
  · intro hxU
    have hxTop : x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
    exact ⟨i, hxi, hxU⟩

/-- **Existence of 2-Open Overlap Form:** On a separated `K`-scheme `X`, any Čech 1-cocycle
`c ∈ Z¹(W, Ω^p)` on any finite affine open cover `W` of `X` admits a 2-open trivialization
`(b₀, binf, θ₀inf)` across any two affine opens `U₀, Uinf`. -/
theorem exists_twoOpen_overlap_form {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤) (p : ℕ)
    (c : cechObj sX W p 1) (hc : cechDiff sX W p 1 c = 0) :
    Nonempty (TwoOpenLift sX U₀ Uinf W p c) := by
  have hEx₀ := cechAugExact_of_affine sX hU₀ (fun i => W i ⊓ U₀)
    (fun i => IsAffineOpen.inf (hWaff i) hU₀) (iSup_inf_eq W U₀ hWcov) p
  have hExInf := cechAugExact_of_affine sX hUinf (fun i => W i ⊓ Uinf)
    (fun i => IsAffineOpen.inf (hWaff i) hUinf) (iSup_inf_eq W Uinf hWcov) p
  have hEx0Inf := cechAugExact_of_affine sX (IsAffineOpen.inf hU₀ hUinf)
    (fun i => W i ⊓ (U₀ ⊓ Uinf)) (fun i => IsAffineOpen.inf (hWaff i) (IsAffineOpen.inf hU₀ hUinf))
    (iSup_inf_eq W (U₀ ⊓ Uinf) hWcov) p
  have hc₀ : cechDiff sX (fun i => W i ⊓ U₀) p 1 (cechRes sX (fun _ => inf_le_left) p 1 c) = 0 := by
    rw [cechDiff_cechRes, hc, map_zero]
  have hcInf : cechDiff sX (fun i => W i ⊓ Uinf) p 1 (cechRes sX (fun _ => inf_le_left) p 1 c) = 0 := by
    rw [cechDiff_cechRes, hc, map_zero]
  obtain ⟨b₀, hb₀⟩ := hEx₀.exactSucc 0 _ hc₀
  obtain ⟨binf, hbinf⟩ := hExInf.exactSucc 0 _ hcInf
  let d : cechObj sX (fun i => W i ⊓ (U₀ ⊓ Uinf)) p 0 :=
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_left) p 0 b₀ -
    cechRes sX (fun _ => inf_le_inf_left _ inf_le_right) p 0 binf
  have hd : cechDiff sX (fun i => W i ⊓ (U₀ ⊓ Uinf)) p 0 d = 0 := by
    dsimp only [d]
    rw [map_sub, cechDiff_cechRes, cechDiff_cechRes, hb₀, hbinf,
      cechRes_comp_apply, cechRes_comp_apply, sub_self]
  obtain ⟨θ₀inf, hθ⟩ := hEx0Inf.exact0 d hd
  exact ⟨⟨b₀, binf, θ₀inf, hb₀, hbinf, hθ⟩⟩

/-- **Uniqueness Modulo `Ω^p(U₀) + Ω^p(Uinf)` & Coboundary Invariance:** If `c₂ - c₁ = δ e` is a
Čech 1-coboundary on `W`, then ANY two 2-open lifts `L₁` of `c₁` and `L₂` of `c₂` satisfy
`L₂.θ₀inf - L₁.θ₀inf = η₀|_{U₀ ⊓ Uinf} - ηinf|_{U₀ ⊓ Uinf}` for some `η₀ ∈ Ω^p(U₀)` and
`ηinf ∈ Ω^p(Uinf)`. -/
theorem twoOpen_overlap_form_unique_mod {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤) (p : ℕ)
    {c₁ c₂ : cechObj sX W p 1} (e : cechObj sX W p 0)
    (hdiff : c₂ - c₁ = cechDiff sX W p 0 e)
    (L₁ : TwoOpenLift sX U₀ Uinf W p c₁) (L₂ : TwoOpenLift sX U₀ Uinf W p c₂) :
    ∃ (η₀ : deRhamSec sX U₀ p) (ηinf : deRhamSec sX Uinf p),
      L₂.θ₀inf - L₁.θ₀inf =
        deRhamSecRes sX inf_le_left p η₀ - deRhamSecRes sX inf_le_right p ηinf := by
  have hEx₀ := cechAugExact_of_affine sX hU₀ (fun i => W i ⊓ U₀)
    (fun i => IsAffineOpen.inf (hWaff i) hU₀) (iSup_inf_eq W U₀ hWcov) p
  have hExInf := cechAugExact_of_affine sX hUinf (fun i => W i ⊓ Uinf)
    (fun i => IsAffineOpen.inf (hWaff i) hUinf) (iSup_inf_eq W Uinf hWcov) p
  have hEx0Inf := cechAugExact_of_affine sX (IsAffineOpen.inf hU₀ hUinf)
    (fun i => W i ⊓ (U₀ ⊓ Uinf)) (fun i => IsAffineOpen.inf (hWaff i) (IsAffineOpen.inf hU₀ hUinf))
    (iSup_inf_eq W (U₀ ⊓ Uinf) hWcov) p
  let d₀ := L₂.b₀ - L₁.b₀ - cechRes sX (fun _ => inf_le_left) p 0 e
  have hd₀ : cechDiff sX (fun i => W i ⊓ U₀) p 0 d₀ = 0 := by
    dsimp only [d₀]
    rw [map_sub, map_sub, L₂.hb₀, L₁.hb₀, cechDiff_cechRes, ← map_sub, hdiff, sub_self]
  obtain ⟨η₀, hη₀⟩ := hEx₀.exact0 d₀ hd₀
  let dInf := L₂.binf - L₁.binf - cechRes sX (fun _ => inf_le_left) p 0 e
  have hdInf : cechDiff sX (fun i => W i ⊓ Uinf) p 0 dInf = 0 := by
    dsimp only [dInf]
    rw [map_sub, map_sub, L₂.hbinf, L₁.hbinf, cechDiff_cechRes, ← map_sub, hdiff, sub_self]
  obtain ⟨ηinf, hηinf⟩ := hExInf.exact0 dInf hdInf
  refine ⟨η₀, ηinf, ?_⟩
  apply hEx0Inf.inj
  rw [map_sub, map_sub, L₂.hθ, L₁.hθ]
  rw [← cechRes_cechAug sX (fun _ => inf_le_inf_left _ inf_le_left) inf_le_left
      (fun _ => inf_le_right) (fun _ => inf_le_right) p η₀]
  rw [← cechRes_cechAug sX (fun _ => inf_le_inf_left _ inf_le_right) inf_le_right
      (fun _ => inf_le_right) (fun _ => inf_le_right) p ηinf]
  rw [hη₀, hηinf]
  dsimp only [d₀, dInf]
  rw [map_sub, map_sub, map_sub, map_sub, cechRes_comp_apply, cechRes_comp_apply]
  abel

/-- Functorial pullback of a `TwoOpenLift` along a `K`-morphism `f : X' ⟶ X` (`f ≫ sX = sX'`). -/
def TwoOpenLift.pullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₀ Uinf : X.Opens} {m : ℕ} {W : Fin m → X.Opens} {p : ℕ} {c : cechObj sX W p 1}
    (L : TwoOpenLift sX U₀ Uinf W p c) :
    TwoOpenLift sX' (f ⁻¹ᵁ U₀) (f ⁻¹ᵁ Uinf) (fun i => f ⁻¹ᵁ W i) p
      (cechPullback hf (fun i => le_refl (f ⁻¹ᵁ W i)) p 1 c) where
  b₀ := cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ U₀) (W := fun i => W i ⊓ U₀)
    (fun _ _ hx => hx) p 0 L.b₀
  binf := cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ Uinf) (W := fun i => W i ⊓ Uinf)
    (fun _ _ hx => hx) p 0 L.binf
  θ₀inf := deRhamMap (secPullback hf (fun _ hx => hx : f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf ≤ f ⁻¹ᵁ (U₀ ⊓ Uinf))) p L.θ₀inf
  hb₀ := by
    have h1 := cechDiff_cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ U₀)
      (W := fun i => W i ⊓ U₀) (fun _ _ hx => hx) p 0 L.b₀
    rw [L.hb₀, ← cechRes_cechPullback hf (fun _ => inf_le_left) (fun _ => inf_le_left)
      (fun _ _ hx => hx) (fun _ => le_refl _) p 1 c] at h1
    exact h1
  hbinf := by
    have h1 := cechDiff_cechPullback hf (V := fun i => f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ Uinf)
      (W := fun i => W i ⊓ Uinf) (fun _ _ hx => hx) p 0 L.binf
    rw [L.hbinf, ← cechRes_cechPullback hf (fun _ => inf_le_left) (fun _ => inf_le_left)
      (fun _ _ hx => hx) (fun _ => le_refl _) p 1 c] at h1
    exact h1
  hθ := by
    have h1 := cechPullback_cechAug hf (V := fun i => f ⁻¹ᵁ W i ⊓ (f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf))
      (W := fun i => W i ⊓ (U₀ ⊓ Uinf)) (fun _ _ hx => hx)
      (fun _ => inf_le_right) (fun _ => inf_le_right) (fun _ hx => hx) p L.θ₀inf
    rw [L.hθ, map_sub,
      ← cechRes_cechPullback hf (fun _ => inf_le_inf_left _ inf_le_left)
        (fun _ => inf_le_inf_left _ inf_le_left) (fun _ _ hx => hx) (fun _ _ hx => hx) p 0 L.b₀,
      ← cechRes_cechPullback hf (fun _ => inf_le_inf_left _ inf_le_right)
        (fun _ => inf_le_inf_left _ inf_le_right) (fun _ _ hx => hx) (fun _ _ hx => hx) p 0 L.binf] at h1
    exact h1.symm

private lemma ofTwoCover_cdiag {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0) (j0 : Fin 2) :
    c ![j0, j0] = 0 := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have h := congrFun hc ![j0, j0, j0]
  change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
    deRhamSecRes sX (opensInter_le_face W ![j0, j0, j0] k) p (c (![j0, j0, j0] ∘ k.succAbove)) = 0 at h
  have hEq : opensInter W ![j0, j0, j0] = opensInter W ![j0, j0] := by
    apply le_antisymm
    · exact le_iInf fun k => by fin_cases k <;> exact opensInter_le W ![j0, j0, j0] 0
    · exact le_iInf fun k => by fin_cases k <;> exact opensInter_le W ![j0, j0] 0
  have hcongr : ∀ k : Fin 3, (![j0, j0, j0] ∘ k.succAbove) = (![j0, j0] : Fin 2 → Fin 2) := by
    intro k; funext j; fin_cases k <;> fin_cases j <;> rfl
  rw [Fin.sum_univ_three] at h
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow] at h
  have h0 := deRhamSecRes_cech_congr sX W c (hcongr 0)
    (opensInter_le_face W ![j0, j0, j0] 0) (le_of_eq hEq)
  have h1 := deRhamSecRes_cech_congr sX W c (hcongr 1)
    (opensInter_le_face W ![j0, j0, j0] 1) (le_of_eq hEq)
  have h2 := deRhamSecRes_cech_congr sX W c (hcongr 2)
    (opensInter_le_face W ![j0, j0, j0] 2) (le_of_eq hEq)
  rw [h0, h1, h2, add_neg_cancel, zero_add] at h
  have hback := congrArg (deRhamSecRes sX (le_of_eq hEq.symm) p) h
  rw [deRhamSecRes_comp_apply, map_zero, deRhamSecRes_id] at hback
  exact hback

private lemma ofTwoCover_c10 {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1])
    (hle10 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![1, 0]) :
    deRhamSecRes sX hle10 p (c ![1, 0]) = -deRhamSecRes sX hle01 p (c ![0, 1]) := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have hc00 : c ![0, 0] = 0 := ofTwoCover_cdiag sX U₀ Uinf p c hc 0
  have h := congrFun hc ![0, 1, 0]
  change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
    deRhamSecRes sX (opensInter_le_face W ![0, 1, 0] k) p (c (![0, 1, 0] ∘ k.succAbove)) = 0 at h
  rw [Fin.sum_univ_three] at h
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow] at h
  have h010 : U₀ ⊓ Uinf ≤ opensInter W ![0, 1, 0] :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_left; exact inf_le_right; exact inf_le_left]
  have hres := congrArg (deRhamSecRes sX h010 p) h
  simp only [map_zero, map_add, map_neg, deRhamSecRes_comp_apply] at hres
  have hf0 : (![0, 1, 0] ∘ (0 : Fin 3).succAbove) = (![1, 0] : Fin 2 → Fin 2) := by
    funext j; fin_cases j <;> rfl
  have hf1 : (![0, 1, 0] ∘ (1 : Fin 3).succAbove) = (![0, 0] : Fin 2 → Fin 2) := by
    funext j; fin_cases j <;> rfl
  have hf2 : (![0, 1, 0] ∘ (2 : Fin 3).succAbove) = (![0, 1] : Fin 2 → Fin 2) := by
    funext j; fin_cases j <;> rfl
  have h0 := deRhamSecRes_cech_congr sX W c hf0 (h010.trans (opensInter_le_face W ![0, 1, 0] 0)) hle10
  have h1 := deRhamSecRes_cech_congr sX W c hf1 (h010.trans (opensInter_le_face W ![0, 1, 0] 1))
    (le_iInf fun k => by fin_cases k <;> exact inf_le_left)
  have h2 := deRhamSecRes_cech_congr sX W c hf2 (h010.trans (opensInter_le_face W ![0, 1, 0] 2)) hle01
  rw [h0, h1, h2, hc00, map_zero, neg_zero, add_zero] at hres
  exact eq_neg_of_add_eq_zero_left hres

private def ofTwoCover_b₀ {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (θ : deRhamSec sX (U₀ ⊓ Uinf) p) :
    cechObj sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) p 0 := fun α =>
  if h : α 0 = 0 then 0
  else
    have h1 : α 0 = 1 := match hx : α 0 with
      | ⟨0, _⟩ => (h hx).elim
      | ⟨1, _⟩ => rfl
    have hle : opensInter (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) α ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ α 0).trans inf_le_right)
        ((opensInter_le _ α 0).trans (by rw [h1]; exact inf_le_left))
    deRhamSecRes sX hle p θ

private def ofTwoCover_binf {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (θ : deRhamSec sX (U₀ ⊓ Uinf) p) :
    cechObj sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) p 0 := fun α =>
  if h : α 0 = 0 then
    have hle : opensInter (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) α ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ α 0).trans (by rw [h]; exact inf_le_left))
        ((opensInter_le _ α 0).trans inf_le_right)
    Neg.neg (deRhamSecRes sX hle p θ)
  else 0

private lemma ofTwoCover_b₀_zero {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (θ : deRhamSec sX (U₀ ⊓ Uinf) p)
    (α : Fin 1 → Fin 2) (h : α 0 = 0) :
    ofTwoCover_b₀ sX U₀ Uinf p θ α = 0 := dif_pos h

private lemma ofTwoCover_b₀_one {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (θ : deRhamSec sX (U₀ ⊓ Uinf) p)
    (α : Fin 1 → Fin 2) (h : α 0 = 1)
    (hle : opensInter (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) α ≤ U₀ ⊓ Uinf) :
    ofTwoCover_b₀ sX U₀ Uinf p θ α = deRhamSecRes sX hle p θ := by
  unfold ofTwoCover_b₀
  rw [dif_neg (by rw [h]; decide)]

private lemma ofTwoCover_binf_zero {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (θ : deRhamSec sX (U₀ ⊓ Uinf) p)
    (α : Fin 1 → Fin 2) (h : α 0 = 0)
    (hle : opensInter (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) α ≤ U₀ ⊓ Uinf) :
    ofTwoCover_binf sX U₀ Uinf p θ α = -deRhamSecRes sX hle p θ := by
  unfold ofTwoCover_binf
  rw [dif_pos h]

private lemma ofTwoCover_binf_one {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (θ : deRhamSec sX (U₀ ⊓ Uinf) p)
    (α : Fin 1 → Fin 2) (h : α 0 = 1) :
    ofTwoCover_binf sX U₀ Uinf p θ α = 0 :=
  dif_neg (by rw [h]; decide)

private lemma ofTwoCover_hb₀_zero {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1])
    (β : Fin 2 → Fin 2) (h0 : β 0 = 0) :
    cechDiff sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) p 0
      (ofTwoCover_b₀ sX U₀ Uinf p (deRhamSecRes sX hle01 p (c ![0, 1]))) β =
      cechRes sX (V := fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) (fun _ => inf_le_left) p 1 c β := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have hc00 : c ![0, 0] = 0 := ofTwoCover_cdiag sX U₀ Uinf p c hc 0
  let θ : deRhamSec sX (U₀ ⊓ Uinf) p := deRhamSecRes sX hle01 p (c ![0, 1])
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face (fun i => W i ⊓ U₀) β k) p (ofTwoCover_b₀ sX U₀ Uinf p θ (β ∘ k.succAbove)) =
    deRhamSecRes sX (opensInter_mono (fun _ => inf_le_left) β) p (c β)
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
  have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 0 := by simp [h0]
  rw [ofTwoCover_b₀_zero sX U₀ Uinf p θ _ he0, map_zero, neg_zero, add_zero]
  have h1cases : β 1 = 0 ∨ β 1 = 1 := match hx : β 1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases h1cases with h1 | h1
  · have hβ : β = ![0, 0] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
    rw [ofTwoCover_b₀_zero sX U₀ Uinf p θ _ he1, map_zero]
    have hres := deRhamSecRes_cech_congr sX W c hβ
      (opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
      (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
    rw [hres, hc00, map_zero]
  · have hβ : β = ![0, 1] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 1 := by simp [h1]
    have hle1 : opensInter (fun i => W i ⊓ U₀) (β ∘ (0 : Fin 2).succAbove) ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ _ 0).trans inf_le_right)
        ((opensInter_le _ _ 0).trans (by rw [he1]; exact inf_le_left))
    rw [ofTwoCover_b₀_one sX U₀ Uinf p θ _ he1 hle1, deRhamSecRes_comp_apply]
    dsimp only [θ]
    rw [deRhamSecRes_comp_apply]
    exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm

private lemma ofTwoCover_hb₀_one {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1])
    (β : Fin 2 → Fin 2) (h0 : β 0 = 1) :
    cechDiff sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) p 0
      (ofTwoCover_b₀ sX U₀ Uinf p (deRhamSecRes sX hle01 p (c ![0, 1]))) β =
      cechRes sX (V := fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) (fun _ => inf_le_left) p 1 c β := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have hle10 : U₀ ⊓ Uinf ≤ opensInter W ![1, 0] :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_right; exact inf_le_left]
  have hc11 : c ![1, 1] = 0 := ofTwoCover_cdiag sX U₀ Uinf p c hc 1
  have hc10 := ofTwoCover_c10 sX U₀ Uinf p c hc hle01 hle10
  let θ : deRhamSec sX (U₀ ⊓ Uinf) p := deRhamSecRes sX hle01 p (c ![0, 1])
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face (fun i => W i ⊓ U₀) β k) p (ofTwoCover_b₀ sX U₀ Uinf p θ (β ∘ k.succAbove)) =
    deRhamSecRes sX (opensInter_mono (fun _ => inf_le_left) β) p (c β)
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
  have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 1 := by simp [h0]
  have hle0 : opensInter (fun i => W i ⊓ U₀) (β ∘ (1 : Fin 2).succAbove) ≤ U₀ ⊓ Uinf :=
    le_inf ((opensInter_le _ _ 0).trans inf_le_right)
      ((opensInter_le _ _ 0).trans (by rw [he0]; exact inf_le_left))
  rw [ofTwoCover_b₀_one sX U₀ Uinf p θ _ he0 hle0, deRhamSecRes_comp_apply]
  have h1cases : β 1 = 0 ∨ β 1 = 1 := match hx : β 1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases h1cases with h1 | h1
  · have hβ : β = ![1, 0] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
    rw [ofTwoCover_b₀_zero sX U₀ Uinf p θ _ he1, map_zero, zero_add (-_)]
    have hU : opensInter (fun i => W i ⊓ U₀) β ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ β 0).trans inf_le_right)
        ((opensInter_le _ β 0).trans (by rw [h0]; exact inf_le_left))
    have hneg : -deRhamSecRes sX hU p θ =
        deRhamSecRes sX hU p (deRhamSecRes sX hle10 p (c ![1, 0])) := by
      rw [hc10, map_neg]
    rw [hneg, deRhamSecRes_comp_apply]
    exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm
  · have hβ : β = ![1, 1] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 1 := by simp [h1]
    have hle1 : opensInter (fun i => W i ⊓ U₀) (β ∘ (0 : Fin 2).succAbove) ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ _ 0).trans inf_le_right)
        ((opensInter_le _ _ 0).trans (by rw [he1]; exact inf_le_left))
    rw [ofTwoCover_b₀_one sX U₀ Uinf p θ _ he1 hle1, deRhamSecRes_comp_apply, add_neg_cancel]
    have hres := deRhamSecRes_cech_congr sX W c hβ
      (opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
      (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ U₀) (fun _ => inf_le_left) β)
    rw [hres, hc11, map_zero]

private lemma ofTwoCover_hb₀ {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1]) :
    cechDiff sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) p 0
      (ofTwoCover_b₀ sX U₀ Uinf p (deRhamSecRes sX hle01 p (c ![0, 1]))) =
      cechRes sX (V := fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ U₀) (fun _ => inf_le_left) p 1 c := by
  funext β
  match h0 : β 0 with
  | ⟨0, _⟩ => exact ofTwoCover_hb₀_zero sX U₀ Uinf p c hc hle01 β h0
  | ⟨1, _⟩ => exact ofTwoCover_hb₀_one sX U₀ Uinf p c hc hle01 β h0

private lemma ofTwoCover_hbinf_zero {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1])
    (β : Fin 2 → Fin 2) (h0 : β 0 = 0) :
    cechDiff sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) p 0
      (ofTwoCover_binf sX U₀ Uinf p (deRhamSecRes sX hle01 p (c ![0, 1]))) β =
      cechRes sX (V := fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) (fun _ => inf_le_left) p 1 c β := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have hc00 : c ![0, 0] = 0 := ofTwoCover_cdiag sX U₀ Uinf p c hc 0
  let θ : deRhamSec sX (U₀ ⊓ Uinf) p := deRhamSecRes sX hle01 p (c ![0, 1])
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face (fun i => W i ⊓ Uinf) β k) p (ofTwoCover_binf sX U₀ Uinf p θ (β ∘ k.succAbove)) =
    deRhamSecRes sX (opensInter_mono (fun _ => inf_le_left) β) p (c β)
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
  have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 0 := by simp [h0]
  have hle0 : opensInter (fun i => W i ⊓ Uinf) (β ∘ (1 : Fin 2).succAbove) ≤ U₀ ⊓ Uinf :=
    le_inf ((opensInter_le _ _ 0).trans (by rw [he0]; exact inf_le_left))
      ((opensInter_le _ _ 0).trans inf_le_right)
  rw [ofTwoCover_binf_zero sX U₀ Uinf p θ _ he0 hle0, map_neg, neg_neg, deRhamSecRes_comp_apply]
  have h1cases : β 1 = 0 ∨ β 1 = 1 := match hx : β 1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases h1cases with h1 | h1
  · have hβ : β = ![0, 0] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
    have hle1 : opensInter (fun i => W i ⊓ Uinf) (β ∘ (0 : Fin 2).succAbove) ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ _ 0).trans (by rw [he1]; exact inf_le_left))
        ((opensInter_le _ _ 0).trans inf_le_right)
    rw [ofTwoCover_binf_zero sX U₀ Uinf p θ _ he1 hle1, map_neg, deRhamSecRes_comp_apply, neg_add_cancel]
    have hres := deRhamSecRes_cech_congr sX W c hβ
      (opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
      (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
    rw [hres, hc00, map_zero]
  · have hβ : β = ![0, 1] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 1 := by simp [h1]
    rw [ofTwoCover_binf_one sX U₀ Uinf p θ _ he1, map_zero]
    rw [zero_add (deRhamSecRes sX _ p θ)]
    dsimp only [θ]
    rw [deRhamSecRes_comp_apply]
    exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm

private lemma ofTwoCover_hbinf_one {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1])
    (β : Fin 2 → Fin 2) (h0 : β 0 = 1) :
    cechDiff sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) p 0
      (ofTwoCover_binf sX U₀ Uinf p (deRhamSecRes sX hle01 p (c ![0, 1]))) β =
      cechRes sX (V := fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) (fun _ => inf_le_left) p 1 c β := by
  let W : Fin 2 → X.Opens := ![U₀, Uinf]
  have hle10 : U₀ ⊓ Uinf ≤ opensInter W ![1, 0] :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_right; exact inf_le_left]
  have hc11 : c ![1, 1] = 0 := ofTwoCover_cdiag sX U₀ Uinf p c hc 1
  have hc10 := ofTwoCover_c10 sX U₀ Uinf p c hc hle01 hle10
  let θ : deRhamSec sX (U₀ ⊓ Uinf) p := deRhamSecRes sX hle01 p (c ![0, 1])
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face (fun i => W i ⊓ Uinf) β k) p (ofTwoCover_binf sX U₀ Uinf p θ (β ∘ k.succAbove)) =
    deRhamSecRes sX (opensInter_mono (fun _ => inf_le_left) β) p (c β)
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
  have he0 : (β ∘ (1 : Fin 2).succAbove) 0 = 1 := by simp [h0]
  rw [ofTwoCover_binf_one sX U₀ Uinf p θ _ he0, map_zero, neg_zero, add_zero]
  have h1cases : β 1 = 0 ∨ β 1 = 1 := match hx : β 1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases h1cases with h1 | h1
  · have hβ : β = ![1, 0] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 0 := by simp [h1]
    have hle1 : opensInter (fun i => W i ⊓ Uinf) (β ∘ (0 : Fin 2).succAbove) ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ _ 0).trans (by rw [he1]; exact inf_le_left))
        ((opensInter_le _ _ 0).trans inf_le_right)
    rw [ofTwoCover_binf_zero sX U₀ Uinf p θ _ he1 hle1, map_neg, deRhamSecRes_comp_apply]
    have hU : opensInter (fun i => W i ⊓ Uinf) β ≤ U₀ ⊓ Uinf :=
      le_inf ((opensInter_le _ β 1).trans (by rw [h1]; exact inf_le_left))
        ((opensInter_le _ β 1).trans inf_le_right)
    have hneg : -deRhamSecRes sX hU p θ =
        deRhamSecRes sX hU p (deRhamSecRes sX hle10 p (c ![1, 0])) := by
      rw [hc10, map_neg]
    rw [hneg, deRhamSecRes_comp_apply]
    exact (deRhamSecRes_cech_congr sX W c hβ _ _).symm
  · have hβ : β = ![1, 1] := by funext j; fin_cases j <;> assumption
    have he1 : (β ∘ (0 : Fin 2).succAbove) 0 = 1 := by simp [h1]
    rw [ofTwoCover_binf_one sX U₀ Uinf p θ _ he1, map_zero]
    have hres := deRhamSecRes_cech_congr sX W c hβ
      (opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
      (by rw [← hβ]; exact opensInter_mono (V := fun i => W i ⊓ Uinf) (fun _ => inf_le_left) β)
    rw [hres, hc11, map_zero]

private lemma ofTwoCover_hbinf {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0)
    (hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1]) :
    cechDiff sX (fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) p 0
      (ofTwoCover_binf sX U₀ Uinf p (deRhamSecRes sX hle01 p (c ![0, 1]))) =
      cechRes sX (V := fun i => (![U₀, Uinf] : Fin 2 → X.Opens) i ⊓ Uinf) (fun _ => inf_le_left) p 1 c := by
  funext β
  match h0 : β 0 with
  | ⟨0, _⟩ => exact ofTwoCover_hbinf_zero sX U₀ Uinf p c hc hle01 β h0
  | ⟨1, _⟩ => exact ofTwoCover_hbinf_one sX U₀ Uinf p c hc hle01 β h0

/-- Canonical 2-open lift when the cover `W` IS the 2-open cover `![U₀, Uinf]`, with overlap form
`θ₀inf = c ![0, 1]|_{U₀ ⊓ Uinf}` (exact sign `+1`). -/
def TwoOpenLift.ofTwoCover {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ)
    (c : cechObj sX ![U₀, Uinf] p 1) (hc : cechDiff sX ![U₀, Uinf] p 1 c = 0) :
    TwoOpenLift sX U₀ Uinf ![U₀, Uinf] p c := by
  have hle01 : U₀ ⊓ Uinf ≤ opensInter ![U₀, Uinf] ![0, 1] :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_left; exact inf_le_right]
  let θ : deRhamSec sX (U₀ ⊓ Uinf) p := deRhamSecRes sX hle01 p (c ![0, 1])
  refine ⟨ofTwoCover_b₀ sX U₀ Uinf p θ, ofTwoCover_binf sX U₀ Uinf p θ, θ,
    ofTwoCover_hb₀ sX U₀ Uinf p c hc hle01, ofTwoCover_hbinf sX U₀ Uinf p c hc hle01, ?_⟩
  funext α
  change deRhamSecRes sX _ p θ =
    deRhamSecRes sX _ p (ofTwoCover_b₀ sX U₀ Uinf p θ α) -
      deRhamSecRes sX _ p (ofTwoCover_binf sX U₀ Uinf p θ α)
  by_cases h0 : α 0 = 0
  · dsimp only [ofTwoCover_b₀, ofTwoCover_binf]
    rw [dif_pos h0, dif_pos h0, map_zero, zero_sub]
    change deRhamSecRes sX _ p θ = -(deRhamSecRes sX _ p (-(deRhamSecRes sX _ p θ)))
    rw [map_neg, neg_neg]
    conv_rhs => rw [deRhamSecRes_comp_apply]
  · dsimp only [ofTwoCover_b₀, ofTwoCover_binf]
    rw [dif_neg h0, dif_neg h0, map_zero, sub_zero]
    conv_rhs => rw [deRhamSecRes_comp_apply]

/-- Canonical regular residue in `Ω^1_{D/K}` of ANY Čech 1-cocycle `c ∈ Z¹(W, Ω²)` on a separated
`K`-scheme `(X, sX)` equipped with a 2-open affine chart `(U₀, Uinf)` finite over `ℙ¹_D`. -/
def twoOpenCechTraceRes
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : cechObj sX W 2 1) (hc : cechDiff sX W 2 1 c = 0) :
    deRhamModule K D 1 :=
  laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf))
    (Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c hc)).θ₀inf

end TwoOpenAffineBridge

end FptCech


