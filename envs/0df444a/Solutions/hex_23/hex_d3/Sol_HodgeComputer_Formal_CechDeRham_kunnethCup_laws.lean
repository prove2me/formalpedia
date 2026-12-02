-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethCup_laws
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:17:37.160256+00:00
-- url     : https://prove2.me/submissions/8c8f783e-4d93-49a5-94b1-6d9db0b29faa

import Definitions.hex_19.hex_5b.Def_HodgeComputerFormal_CechDeRham_KunnethCup

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section CupChainMap

variable {K : Type u} [CommRing K]
variable {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)

private def pullbackTotMap {Z' : Scheme.{u}}
    {sZ' : Z' ⟶ Spec (CommRingCat.of K)} {f : Z' ⟶ Z} (hf : f ≫ sZ = sZ')
    (W' : FinAffineCover Z') (ρ : Fin W'.m → Fin W.m)
    (hρ : ∀ i, W'.open_ i ≤ f ⁻¹ᵁ W.open_ (ρ i)) (n : ℕ) :
    (cechDeRhamBicomplex sZ W).totObj n →ₗ[K] (cechDeRhamBicomplex sZ' W').totObj n :=
  (pullbackChainMap hf W' W ρ hρ).f (Int.ofNat n)

/-- Degree-cast compatibility of `pullbackChainMap`. -/
private lemma pullbackTotMap_cechTotCast {Z' : Scheme.{u}}
    {sZ' : Z' ⟶ Spec (CommRingCat.of K)} {f : Z' ⟶ Z} (hf : f ≫ sZ = sZ')
    (W' : FinAffineCover Z') (ρ : Fin W'.m → Fin W.m)
    (hρ : ∀ i, W'.open_ i ≤ f ⁻¹ᵁ W.open_ (ρ i)) {a b : ℕ} (hab : a = b)
    (x : (cechDeRhamBicomplex sZ W).totObj a) :
    pullbackTotMap sZ W hf W' ρ hρ b (cechTotCast (cechDeRhamBicomplex sZ W) hab x) =
      cechTotCast (cechDeRhamBicomplex sZ' W') hab (pullbackTotMap sZ W hf W' ρ hρ a x) := by
  subst hab; rfl

private lemma pullbackTotMap_cechCupPair {Z' : Scheme.{u}}
    {sZ' : Z' ⟶ Spec (CommRingCat.of K)} {f : Z' ⟶ Z} (hf : f ≫ sZ = sZ')
    (W' : FinAffineCover Z') (ρ : Fin W'.m → Fin W.m)
    (hρ : ∀ i, W'.open_ i ≤ f ⁻¹ᵁ W.open_ (ρ i)) (a b : ℕ)
    (v : (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).obj a b) :
    pullbackTotMap sZ W hf W' ρ hρ (a + b) (cechCupPair sZ W a b v) =
      cechCupPair sZ' W' a b
        (TensorProduct.map ((pullbackChainMap hf W' W ρ hρ).f (Int.ofNat a))
          ((pullbackChainMap hf W' W ρ hρ).f (Int.ofNat b)) v) := by
  have hlin :
      (pullbackTotMap sZ W hf W' ρ hρ (a + b)).comp (cechCupPair sZ W a b) =
        (cechCupPair sZ' W' a b).comp
          (TensorProduct.map ((pullbackChainMap hf W' W ρ hρ).f (Int.ofNat a))
            ((pullbackChainMap hf W' W ρ hρ).f (Int.ofNat b))) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    exact cechCup_pullback sZ' hf W' W ρ hρ a b x y
  exact LinearMap.congr_fun hlin v

end CupChainMap

/-- **Naturality of the cup chain map** under `pullbackChainMap`. -/
lemma cechCupChainMap_pullback {K : Type u} [CommRing K] {Z Z' : Scheme.{u}}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sZ' : Z' ⟶ Spec (CommRingCat.of K)} {f : Z' ⟶ Z}
    (hf : f ≫ sZ = sZ') (W' : FinAffineCover Z') (W : FinAffineCover Z)
    (ρ : Fin W'.m → Fin W.m) (hρ : ∀ i, W'.open_ i ≤ f ⁻¹ᵁ W.open_ (ρ i)) :
    (pullbackChainMap hf W' W ρ hρ).comp (cechCupChainMap sZ W) =
      (cechCupChainMap sZ' W').comp
        (tensorChainMap (pullbackChainMap hf W' W ρ hρ) (pullbackChainMap hf W' W ρ hρ)) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun
      (z : (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).totObj m) => ?_
    change pullbackTotMap sZ W hf W' ρ hρ m (∑ a : Fin (m + 1), _) = ∑ a : Fin (m + 1), _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullbackTotMap_cechTotCast]
    exact congrArg _ (pullbackTotMap_cechCupPair sZ W hf W' ρ hρ a.1 (m - a.1) _)

/-! ## Compatibility with the augmentation -/

section Aug

variable {K : Type u} [CommRing K] {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K))
  (W : FinAffineCover Z)

private lemma opensInter_finCongr' {m q₁ q₂ : ℕ} (V : Fin m → Z.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

/-- Transport a `p₁`-form to a `p₂`-form along `h : p₁ = p₂`. -/
private def castForm' {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

private lemma castForm'_rfl {A : Type u} [CommRing A] [Algebra K A] {p : ℕ}
    (ω : deRhamModule K A p) : castForm' (K := K) (rfl : p = p) ω = ω := rfl

/-- Single summand of `cechCup` (a public-file copy of the Alexander–Whitney piece). -/
private def cupPiece' {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ W.open_ p₁ q₁) (y : cechObj sZ W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) : deRhamSec sZ (W.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin W.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm' (K := K) hp
      (deRhamSecRes sZ (le_of_eq (opensInter_finCongr' W.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sZ (W.inter γ)) p₁ p₂
          (deRhamSecRes sZ (opensInter_le_awFront W.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sZ (opensInter_le_awBack W.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCup_apply' (a b : ℕ) (x : (cechDeRhamBicomplex sZ W).totObj a)
    (y : (cechDeRhamBicomplex sZ W).totObj b) (p q : ℕ) (h : PLift (p + q = a + b))
    (α : Fin (q + 1) → Fin W.m) :
    cechCup sZ W a b x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ a ∧ a - p₁.1 ≤ q then
          cupPiece' sZ W (p₁ := p₁.1) (q₁ := a - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (a - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (a - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (a - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma cupPiece'_zero_left {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (y : cechObj sZ W.open_ p₂ q₂) (α : Fin (q + 1) → Fin W.m) :
    cupPiece' sZ W hp hq 0 y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin W.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm' (K := K) hp
        (deRhamSecRes sZ (le_of_eq (opensInter_finCongr' W.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sZ (W.inter γ)) p₁ p₂
            (deRhamSecRes sZ (opensInter_le_awFront W.open_ γ) p₁ 0)
            (deRhamSecRes sZ (opensInter_le_awBack W.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))))) = 0
  simp only [map_zero, LinearMap.zero_apply, smul_zero]

private lemma cupPiece'_zero_right {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ W.open_ p₁ q₁) (α : Fin (q + 1) → Fin W.m) :
    cupPiece' sZ W hp hq x 0 α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin W.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm' (K := K) hp
        (deRhamSecRes sZ (le_of_eq (opensInter_finCongr' W.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sZ (W.inter γ)) p₁ p₂
            (deRhamSecRes sZ (opensInter_le_awFront W.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sZ (opensInter_le_awBack W.open_ γ) p₂ 0))) = 0
  simp only [map_zero, smul_zero]

/-- The augmentation `Ω^a(Z) → Tot^a` as a total cochain. -/
private def cechAugTot (a : ℕ) (α : deRhamSec sZ ⊤ a) : (cechDeRhamBicomplex sZ W).totObj a :=
  (cechDeRhamAug sZ W).f (Int.ofNat a) α

private lemma cechAugTot_zero_apply (a : ℕ) (α : deRhamSec sZ ⊤ a) (h : PLift (a + 0 = a))
    (γ : Fin (0 + 1) → Fin W.m) :
    cechAugTot sZ W a α a 0 h γ =
      deRhamSecRes sZ (opensInter_le_of_le (V := W.open_) (W := ⊤) (fun _ => le_top) γ) a α :=
  rfl

private lemma deRhamAlgMap_secRes_comp {U V V' : Z.Opens} (h1 : U ≤ V) (h2 : V ≤ V')
    (x : DeRhamAlg K (Sec sZ V')) :
    deRhamAlgMap (secRes sZ h1) (deRhamAlgMap (secRes sZ h2) x) =
      deRhamAlgMap (secRes sZ (h1.trans h2)) x := by
  have := congrArg (fun φ => deRhamAlgMap φ x) (secRes_comp sZ h1 h2)
  simp only [deRhamAlgMap_comp, AlgHom.comp_apply] at this
  exact this

private lemma cupPiece'_aug_succ (a b : ℕ) (α : deRhamSec sZ ⊤ a) (β : deRhamSec sZ ⊤ b)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q + 1)
    (h1 : PLift (p₁ + q₁ = a)) (h2 : PLift (p₂ + q₂ = b)) (γ : Fin (q + 1 + 1) → Fin W.m) :
    cupPiece' sZ W hp hq (cechAugTot sZ W a α p₁ q₁ h1) (cechAugTot sZ W b β p₂ q₂ h2) γ = 0 := by
  cases q₁ with
  | succ k => exact cupPiece'_zero_left sZ W hp hq _ γ
  | zero =>
    cases q₂ with
    | zero => omega
    | succ k => exact cupPiece'_zero_right sZ W hp hq _ γ

private lemma cechCup_aug_succ (a b : ℕ) (α : deRhamSec sZ ⊤ a) (β : deRhamSec sZ ⊤ b) (p q : ℕ)
    (h : PLift (p + (q + 1) = a + b)) (γ : Fin (q + 1 + 1) → Fin W.m) :
    cechCup sZ W a b (cechAugTot sZ W a α) (cechAugTot sZ W b β) p (q + 1) h γ = 0 := by
  rw [cechCup_apply']
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hq₁
  · exact cupPiece'_aug_succ sZ W a b α β _ _ _ _ γ
  · rfl

private lemma cupPiece'_aug_zero (a b : ℕ) (α : deRhamSec sZ ⊤ a) (β : deRhamSec sZ ⊤ b)
    {q₁ p₂ q₂ p : ℕ} (hq₁ : q₁ = 0) (hq₂ : q₂ = 0) (hp₂ : p₂ = b)
    (hp : a + p₂ = p) (hq : q₁ + q₂ = 0) (h1 : PLift (a + q₁ = a)) (h2 : PLift (p₂ + q₂ = b))
    (γ : Fin (0 + 1) → Fin W.m) :
    (cupPiece' sZ W hp hq (cechAugTot sZ W a α a q₁ h1) (cechAugTot sZ W b β p₂ q₂ h2) γ).1 =
      deRhamAlgMap (secRes sZ (opensInter_le_of_le (V := W.open_) (W := ⊤) (fun _ => le_top) γ))
        (α.1 * β.1) := by
  subst hq₁ hq₂ hp₂ hp
  simp only [cupPiece', Nat.zero_mul, pow_zero, one_smul, castForm'_rfl, cechAugTot_zero_apply,
    deRhamMap_coe, deRhamWedge_coe, map_mul, deRhamAlgMap_secRes_comp]

private lemma cechCup_aug_zero (a b : ℕ) (α : deRhamSec sZ ⊤ a) (β : deRhamSec sZ ⊤ b)
    (h : PLift (a + b + 0 = a + b)) (γ : Fin (0 + 1) → Fin W.m) :
    (cechCup sZ W a b (cechAugTot sZ W a α) (cechAugTot sZ W b β) (a + b) 0 h γ).1 =
      deRhamAlgMap (secRes sZ (opensInter_le_of_le (V := W.open_) (W := ⊤) (fun _ => le_top) γ))
        (α.1 * β.1) := by
  rw [cechCup_apply', Finset.sum_eq_single_of_mem (⟨a, by omega⟩ : Fin (a + b + 1))
    (Finset.mem_univ _) (fun p₁ _ hne => by
      split_ifs with hq₁
      · exact absurd (Fin.ext (by have := hq₁.1; have := hq₁.2; show p₁.1 = a; omega)) hne
      · rfl)]
  split_ifs with hc
  · exact cupPiece'_aug_zero sZ W a b α β (by simp) (by simp) (by simp) _ _ _ _ γ
  · exact absurd ⟨le_refl a, by simp⟩ hc

private lemma cechCup_aug_eq (a b m : ℕ) (hab : a + b = m) (α : deRhamSec sZ ⊤ a)
    (β : deRhamSec sZ ⊤ b) (ω : deRhamSec sZ ⊤ m) (hω : ω.1 = α.1 * β.1) :
    cechTotCast (cechDeRhamBicomplex sZ W) hab
        (cechCup sZ W a b (cechAugTot sZ W a α) (cechAugTot sZ W b β)) =
      cechAugTot sZ W m ω := by
  subst hab
  funext p q h γ
  cases q with
  | succ q' => exact cechCup_aug_succ sZ W a b α β p q' h γ
  | zero =>
    have hp : p = a + b := h.down
    subst hp
    apply Subtype.ext
    refine (cechCup_aug_zero sZ W a b α β h γ).trans ?_
    rw [← hω]
    rfl

private def cechAugMap (a : ℕ) :
    deRhamModule K (Sec sZ ⊤) a →ₗ[K] (cechDeRhamComplex sZ W).obj (Int.ofNat a) :=
  (cechDeRhamAug sZ W).f (Int.ofNat a)

private def cechAugTotMap (m : ℕ) :
    deRhamModule K (Sec sZ ⊤) m →ₗ[K] (cechDeRhamBicomplex sZ W).totObj m :=
  (cechDeRhamAug sZ W).f (Int.ofNat m)

private lemma cechCupPair_aug (a b m : ℕ) (hab : a + b = m)
    (g : deRhamModule K (Sec sZ ⊤) a →ₗ[K] deRhamModule K (Sec sZ ⊤) b →ₗ[K]
      deRhamModule K (Sec sZ ⊤) m)
    (hg : ∀ α β, (g α β).1 = α.1 * β.1)
    (v : deRhamModule K (Sec sZ ⊤) a ⊗[K] deRhamModule K (Sec sZ ⊤) b) :
    cechTotCast (cechDeRhamBicomplex sZ W) hab
        (cechCupPair sZ W a b
          (TensorProduct.map (cechAugMap sZ W a) (cechAugMap sZ W b) v)) =
      cechAugTotMap sZ W m (TensorProduct.lift g v) := by
  have hlin :
      (cechTotCast (cechDeRhamBicomplex sZ W) hab).toLinearMap.comp
          ((cechCupPair sZ W a b).comp
            (TensorProduct.map (cechAugMap sZ W a) (cechAugMap sZ W b))) =
        (cechAugTotMap sZ W m).comp (TensorProduct.lift g) := by
    apply TensorProduct.ext'
    intro α β
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      TensorProduct.lift.tmul]
    exact cechCup_aug_eq sZ W a b m hab α β (g α β) (hg α β)
  exact LinearMap.congr_fun hlin v

end Aug

/-- **Augmentation compatibility:** the Čech cup of two augmented forms is the augmentation of
their wedge product. -/
lemma cechCupChainMap_aug {K : Type u} [CommRing K] {Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z) :
    (cechCupChainMap sZ W).comp (tensorChainMap (cechDeRhamAug sZ W) (cechDeRhamAug sZ W)) =
      (cechDeRhamAug sZ W).comp
        (deRhamTensorMap K (AlgHom.id K (Sec sZ ⊤)) (AlgHom.id K (Sec sZ ⊤))) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (z : (tensorBicomplex (deRhamComplex K (Sec sZ ⊤))
      (deRhamComplex K (Sec sZ ⊤))).totObj m) => ?_
    change (∑ a : Fin (m + 1), _) = cechAugTotMap sZ W m (∑ a : Fin (m + 1), _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact cechCupPair_aug sZ W a.1 (m - a.1) m (by omega) _
      (fun α β => by
        change deRhamAlgMap (AlgHom.id K (Sec sZ ⊤)) α.1 *
            deRhamAlgMap (AlgHom.id K (Sec sZ ⊤)) β.1 = α.1 * β.1
        rw [deRhamAlgMap_id]
        rfl)
      (z a.1 (m - a.1) ⟨by omega⟩)

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethCupBundle.{u} where
  cechCupChainMap_pullback := @HodgeComputer.CechDeRham.cechCupChainMap_pullback.{u}
  cechCupChainMap_aug := @HodgeComputer.CechDeRham.cechCupChainMap_aug.{u}
