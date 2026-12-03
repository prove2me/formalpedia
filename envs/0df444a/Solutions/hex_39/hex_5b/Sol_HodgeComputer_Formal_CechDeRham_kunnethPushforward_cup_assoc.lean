-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethPushforward_cup_assoc
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:38:52.722472+00:00
-- url     : https://prove2.me/submissions/00fe0f79-ab4f-4472-95f3-e68637facc82

import Definitions.hex_82.hex_9b.Def_HodgeComputerFormal_CechDeRham_KunnethPushforward1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section CupAssoc

variable {K : Type u} [CommRing K]

private lemma sum_fin_extend {M : Type*} [AddCommMonoid M] {a p : ℕ} (ha : a ≤ p)
    (f : ∀ k : ℕ, k ≤ a → M) :
    (∑ i : Fin (a + 1), f i.1 (by omega)) =
      ∑ i : Fin (p + 1), if hi : i.1 ≤ a then f i.1 hi else 0 := by
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + 1) => i.1 ≤ a)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => ¬ i.1 ≤ a),
      (if hi : i.1 ≤ a then f i.1 hi else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hni : ¬ i.1 ≤ a := (Finset.mem_filter.mp hi).2
      simp only [hni, ↓reduceDIte]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi => (⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (a + 1)))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro j _
    exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
  · intro i hi
    have hle : i.1 ≤ a := (Finset.mem_filter.mp hi).2
    simp only [hle, ↓reduceDIte]

private lemma sum_fin_shift {M : Type*} [AddCommMonoid M] {p p₁ : ℕ} (hp₁ : p₁ ≤ p) (f : ℕ → M) :
    (∑ p₁₂ : Fin (p + 1), if p₁ ≤ p₁₂.1 then f (p₁₂.1 - p₁) else 0) =
      ∑ p₂ : Fin (p + 1), if p₁ + p₂.1 ≤ p then f p₂.1 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p₁₂ h => (⟨p₁₂.1 - p₁, by omega⟩ : Fin (p + 1))) ?_ ?_ ?_ ?_
  · intro p₁₂ h
    have hle : p₁ ≤ p₁₂.1 := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro a ha b hb h
    have ha' : p₁ ≤ a.1 := (Finset.mem_filter.mp ha).2
    have hb' : p₁ ≤ b.1 := (Finset.mem_filter.mp hb).2
    have hv : a.1 - p₁ = b.1 - p₁ := by simpa [Fin.ext_iff] using h
    exact Fin.ext (by omega)
  · intro p₂ hp₂
    have hle : p₁ + p₂.1 ≤ p := (Finset.mem_filter.mp hp₂).2
    refine ⟨⟨p₁ + p₂.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)
  · intro _ _; rfl

private lemma opensInter_finCongr_assoc {X : Scheme.{u}} {m q₁ q₂ : ℕ} (V : Fin m → X.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

private def castForm_assoc {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

private lemma castForm_assoc_coe {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ}
    (h : p₁ = p₂) (ω : deRhamModule K A p₁) : (castForm_assoc (K := K) h ω).1 = ω.1 := by
  subst h; rfl

private def cupPiece_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sX (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm_assoc (K := K) hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_assoc U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCup_apply_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (y : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sX U m n x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cupPiece_assoc sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
            (q₂ := q - (m - p₁.1)) (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma deRhamAlgMap_secRes_comp_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (h1 : U ≤ V) (h2 : V ≤ W) (x : DeRhamAlg K (Sec sX W)) :
    deRhamAlgMap (secRes sX h1) (deRhamAlgMap (secRes sX h2) x) =
      deRhamAlgMap (secRes sX (h1.trans h2)) x := by
  have := congrArg (fun φ => deRhamAlgMap φ x) (secRes_comp sX h1 h2)
  simp only [deRhamAlgMap_comp, AlgHom.comp_apply] at this
  exact this

private lemma deRhamAlgMap_secRes_cech_congr {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m p q : ℕ} (V : Fin m → X.Opens) (c : cechObj sX V p q)
    {O : X.Opens} {α₁ α₂ : Fin (q + 1) → Fin m} (hα : α₁ = α₂)
    (h₁ : O ≤ opensInter V α₁) (h₂ : O ≤ opensInter V α₂) :
    deRhamAlgMap (secRes sX h₁) (c α₁).1 = deRhamAlgMap (secRes sX h₂) (c α₂).1 := by
  subst hα; rfl

private lemma cupPiece_assoc_coe {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    (cupPiece_assoc sX U hp hq x y α).1 =
      (-1 : ℤ) ^ (q₁ * p₂) •
        (deRhamAlgMap (secRes sX
            ((le_of_eq (opensInter_finCongr_assoc U.open_ α (by omega))).trans
              (opensInter_le_awFront U.open_ (α ∘ finCongr (by omega)))))
            (x ((α ∘ finCongr (by omega)) ∘ awFront q₁ q₂)).1 *
          deRhamAlgMap (secRes sX
            ((le_of_eq (opensInter_finCongr_assoc U.open_ α (by omega))).trans
              (opensInter_le_awBack U.open_ (α ∘ finCongr (by omega)))))
            (y ((α ∘ finCongr (by omega)) ∘ awBack q₁ q₂)).1) := by
  change (⋀[Sec sX (U.inter α)]^p (KaehlerDifferential K (Sec sX (U.inter α)))).subtype
    ((-1 : ℤ) ^ (q₁ * p₂) • castForm_assoc (K := K) hp _) = _
  rw [map_zsmul]
  change (-1 : ℤ) ^ (q₁ * p₂) • (castForm_assoc (K := K) hp _).1 = _
  rw [castForm_assoc_coe, deRhamMap_coe, deRhamWedge_coe, map_mul,
    deRhamMap_coe, deRhamMap_coe, deRhamAlgMap_secRes_comp_assoc, deRhamAlgMap_secRes_comp_assoc]

private lemma coe_sum_deRham {A : Type u} [CommRing A] [Algebra K A] {ι : Type*}
    (s : Finset ι) {p : ℕ} (f : ι → deRhamModule K A p) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (⋀[A]^p (KaehlerDifferential K A)).subtype f s

private lemma deRhamAlgMap_secRes_totObj_congr {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) {m : ℕ}
    (w : (cechDeRhamBicomplex sX U).totObj m)
    {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h1 : PLift (p₁ + q₁ = m)) (h2 : PLift (p₂ + q₂ = m))
    {V : X.Opens} {g₁ : Fin (q₁ + 1) → Fin U.m} {g₂ : Fin (q₂ + 1) → Fin U.m}
    (hg : ∀ (k₁ : Fin (q₁ + 1)) (k₂ : Fin (q₂ + 1)), k₁.1 = k₂.1 → g₁ k₁ = g₂ k₂)
    (hle₁ : V ≤ U.inter g₁) (hle₂ : V ≤ U.inter g₂) :
    deRhamAlgMap (secRes sX hle₁) (w p₁ q₁ h1 g₁).1 =
      deRhamAlgMap (secRes sX hle₂) (w p₂ q₂ h2 g₂).1 := by
  subst hp hq
  cases h1; cases h2
  exact deRhamAlgMap_secRes_cech_congr sX U.open_ _
    (funext fun k => hg k k rfl) hle₁ hle₂

/-- Common triple summand in `DeRhamAlg K (Sec sX (U.inter α))` for associativity of `cechCup`. -/
private def cechCupTriple {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m) (p₁ p₂ : ℕ) :
    DeRhamAlg K (Sec sX (U.inter α)) :=
  if hc : p₁ + p₂ ≤ p ∧ p₁ ≤ l ∧ p₂ ≤ m ∧ (l - p₁) + (m - p₂) ≤ q then
    let q₁ := l - p₁
    let q₂ := m - p₂
    let p₃ := p - (p₁ + p₂)
    let q₃ := q - (q₁ + q₂)
    let f₁ : Fin (q₁ + 1) → Fin U.m := fun k => α ⟨k.1, by omega⟩
    let f₂ : Fin (q₂ + 1) → Fin U.m := fun k => α ⟨q₁ + k.1, by omega⟩
    let f₃ : Fin (q₃ + 1) → Fin U.m := fun k => α ⟨q₁ + q₂ + k.1, by omega⟩
    have hf₁ : U.inter α ≤ U.inter f₁ := le_iInf fun k => opensInter_le U.open_ α ⟨k.1, by omega⟩
    have hf₂ : U.inter α ≤ U.inter f₂ :=
      le_iInf fun k => opensInter_le U.open_ α ⟨q₁ + k.1, by omega⟩
    have hf₃ : U.inter α ≤ U.inter f₃ :=
      le_iInf fun k => opensInter_le U.open_ α ⟨q₁ + q₂ + k.1, by omega⟩
    (-1 : ℤ) ^ (q₁ * p₂ + (q₁ + q₂) * p₃) •
      (deRhamAlgMap (secRes sX hf₁) (x p₁ q₁ ⟨by omega⟩ f₁).1 *
        deRhamAlgMap (secRes sX hf₂) (y p₂ q₂ ⟨by omega⟩ f₂).1 *
        deRhamAlgMap (secRes sX hf₃) (z p₃ q₃ ⟨by omega⟩ f₃).1)
  else 0

private lemma algHom_zsmul_mul_left {R S : Type*} [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (c₁ c₂ c₃ : ℤ)
    (a b : R) (e a' b' e' : S)
    (hc : c₁ * c₂ = c₃) (ha : φ a = a') (hb : φ b = b') (he : e = e') :
    c₁ • (φ (c₂ • (a * b)) * e) = c₃ • (a' * b' * e') := by
  rw [map_zsmul, map_mul, ha, hb, he, smul_mul_assoc, ← mul_zsmul, hc]

private lemma algHom_zsmul_mul_right {R S : Type*} [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (c₁ c₂ c₃ : ℤ)
    (b d : R) (a a' b' d' : S)
    (hc : c₁ * c₂ = c₃) (ha : a = a') (hb : φ b = b') (hd : φ d = d') :
    c₁ • (a * φ (c₂ • (b * d))) = c₃ • (a' * b' * d') := by
  rw [map_zsmul, map_mul, ha, hb, hd, mul_smul_comm, ← mul_zsmul, ← mul_assoc, hc]

private lemma cechCup_assoc_lhs_inner {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁₂ p₁ : Fin (p + 1)) (hq₁₂ : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q)
    (hle : p₁.1 ≤ p₁₂.1) (hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ l + m - p₁₂.1)
    {hle1 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
        awFront (l + m - p₁₂.1) (q - (l + m - p₁₂.1)))}
    {hle2 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
        awBack (l + m - p₁₂.1) (q - (l + m - p₁₂.1)))} :
    let γ := (α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
      awFront (l + m - p₁₂.1) (q - (l + m - p₁₂.1))
    (-1 : ℤ) ^ ((l + m - p₁₂.1) * (p - p₁₂.1)) •
      (deRhamAlgMap (secRes sX hle1)
          (cupPiece_assoc sX U (p₁ := p₁.1) (q₁ := l - p₁.1) (p₂ := p₁₂.1 - p₁.1)
            (q₂ := (l + m - p₁₂.1) - (l - p₁.1)) (p := p₁₂.1) (q := l + m - p₁₂.1)
            (by omega) (by omega)
            (x p₁.1 (l - p₁.1) ⟨by omega⟩)
            (y (p₁₂.1 - p₁.1) ((l + m - p₁₂.1) - (l - p₁.1)) ⟨by omega⟩) γ).1 *
        deRhamAlgMap (secRes sX hle2)
          (z (p - p₁₂.1) (q - (l + m - p₁₂.1)) ⟨by omega⟩
            ((α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
              awBack (l + m - p₁₂.1) (q - (l + m - p₁₂.1)))).1) =
      cechCupTriple sX U l m n x y z p q hd α p₁.1 (p₁₂.1 - p₁.1) := by
  intro γ
  unfold cechCupTriple
  have hc : p₁.1 + (p₁₂.1 - p₁.1) ≤ p ∧ p₁.1 ≤ l ∧ p₁₂.1 - p₁.1 ≤ m ∧
      (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) ≤ q := by omega
  simp only [hc]
  have hpiece := cupPiece_assoc_coe sX U
    (p₁ := p₁.1) (q₁ := l - p₁.1) (p₂ := p₁₂.1 - p₁.1)
    (q₂ := (l + m - p₁₂.1) - (l - p₁.1)) (p := p₁₂.1) (q := l + m - p₁₂.1)
    (by omega) (by omega)
    (x p₁.1 (l - p₁.1) ⟨by omega⟩)
    (y (p₁₂.1 - p₁.1) ((l + m - p₁₂.1) - (l - p₁.1)) ⟨by omega⟩) γ
  refine (congrArg ((-1 : ℤ) ^ ((l + m - p₁₂.1) * (p - p₁₂.1)) • ·)
    (congrArg (· * _) (congrArg (deRhamAlgMap (secRes sX hle1)) hpiece))).trans ?_
  refine algHom_zsmul_mul_left (deRhamAlgMap (secRes sX hle1)) _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← pow_add]
    congr 1
    have h1 : l + m - p₁₂.1 = (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) := by omega
    have h2 : p - p₁₂.1 = p - (p₁.1 + (p₁₂.1 - p₁.1)) := by omega
    rw [h1, h2]; ring
  · rw [deRhamAlgMap_secRes_comp_assoc]
    refine deRhamAlgMap_secRes_totObj_congr sX U x rfl rfl _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change k₁.1 = k₂.1; exact hk))
  · rw [deRhamAlgMap_secRes_comp_assoc]
    refine deRhamAlgMap_secRes_totObj_congr sX U y rfl (by omega) _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change (l - p₁.1) + k₁.1 = (l - p₁.1) + k₂.1; omega))
  · refine deRhamAlgMap_secRes_totObj_congr sX U z (by omega) (by omega) _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by
      change (l + m - p₁₂.1) + k₁.1 = (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) + k₂.1
      omega))

private lemma sum_fin_reidx {M : Type*} [AddCommMonoid M] {p : ℕ} (F : ℕ → ℕ → M)
    (hF : ∀ a b, ¬ (a + b ≤ p) → F a b = 0) :
    (∑ p₁₂ : Fin (p + 1), ∑ p₁ : Fin (p + 1), if p₁.1 ≤ p₁₂.1 then F p₁.1 (p₁₂.1 - p₁.1) else 0) =
      ∑ p₁ : Fin (p + 1), ∑ p₂ : Fin (p + 1), F p₁.1 p₂.1 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [sum_fin_shift (show p₁.1 ≤ p by omega) (fun p₂ => F p₁.1 p₂)]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs with hle
  · rfl
  · exact (hF p₁.1 p₂.1 hle).symm

private lemma zsmul_algHom_zero_mul {R S : Type*} [Ring R] [Ring S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (c : ℤ) (e : S) :
    c • (φ 0 * e) = 0 := by
  rw [map_zero, zero_mul, smul_zero]

private lemma zsmul_mul_algHom_zero {R S : Type*} [Ring R] [Ring S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (c : ℤ) (e : S) :
    c • (e * φ 0) = 0 := by
  rw [map_zero, mul_zero, smul_zero]

private lemma deRhamModule_coe_zero {A : Type u} [CommRing A] [Algebra K A] {p : ℕ} :
    ((0 : deRhamModule K A p) : DeRhamAlg K A) = 0 := rfl

private lemma zsmul_algHom_sum_mul_extend {R S : Type*} [Ring R] [Ring S] [Algebra K R] [Algebra K S]
    {a p : ℕ} (ha : a ≤ p) (φ : R →ₐ[K] S) (c : ℤ) (e : S)
    (f : ∀ k : ℕ, k ≤ a → R) (g : Fin (p + 1) → S)
    (hg : ∀ i : Fin (p + 1),
      (if hi : i.1 ≤ a then c • (φ (f i.1 hi) * e) else 0) = g i) :
    c • (φ (∑ i : Fin (a + 1), f i.1 (by omega)) * e) = ∑ i : Fin (p + 1), g i := by
  rw [map_sum, Finset.sum_mul, Finset.smul_sum, sum_fin_extend ha (fun k hk => c • (φ (f k hk) * e))]
  exact Finset.sum_congr rfl fun i _ => hg i

private lemma cechCup_assoc_lhs_summand_pos {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁₂ : Fin (p + 1)) (hq₁₂ : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q) :
    (cupPiece_assoc sX U (p₁ := p₁₂.1) (q₁ := l + m - p₁₂.1) (p₂ := p - p₁₂.1)
        (q₂ := q - (l + m - p₁₂.1)) (p := p) (q := q) (by omega) (by omega)
        (cechCup sX U l m x y p₁₂.1 (l + m - p₁₂.1) ⟨by omega⟩)
        (z (p - p₁₂.1) (q - (l + m - p₁₂.1)) ⟨by omega⟩) α).1 =
      ∑ p₁ : Fin (p + 1),
        if p₁.1 ≤ p₁₂.1 then cechCupTriple sX U l m n x y z p q hd α p₁.1 (p₁₂.1 - p₁.1) else 0 := by
  refine (cupPiece_assoc_coe sX U _ _ _ _ α).trans ?_
  let γ := (α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
    awFront (l + m - p₁₂.1) (q - (l + m - p₁₂.1))
  rw [cechCup_apply_assoc sX U l m x y p₁₂.1 (l + m - p₁₂.1) ⟨by omega⟩ γ, coe_sum_deRham]
  refine zsmul_algHom_sum_mul_extend (K := K) (show p₁₂.1 ≤ p by omega) _ _ _
    (fun k hk =>
      (if hq₁ : k ≤ l ∧ l - k ≤ l + m - p₁₂.1 then
        cupPiece_assoc sX U (p₁ := k) (q₁ := l - k) (p₂ := p₁₂.1 - k)
          (q₂ := (l + m - p₁₂.1) - (l - k)) (p := p₁₂.1) (q := l + m - p₁₂.1)
          (by omega) (by omega)
          (x k (l - k) ⟨by omega⟩) (y (p₁₂.1 - k) ((l + m - p₁₂.1) - (l - k)) ⟨by omega⟩) γ
      else 0).1) _ fun p₁ => ?_
  by_cases hle : p₁.1 ≤ p₁₂.1
  · simp only [hle, ↓reduceDIte, ↓reduceIte]
    by_cases hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ l + m - p₁₂.1
    · simp only [hq₁]
      exact cechCup_assoc_lhs_inner sX U l m n x y z p q hd α p₁₂ p₁ hq₁₂ hle hq₁
    · have hnc : ¬ (p₁.1 + (p₁₂.1 - p₁.1) ≤ p ∧ p₁.1 ≤ l ∧ p₁₂.1 - p₁.1 ≤ m ∧
          (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) ≤ q) := by omega
      unfold cechCupTriple
      rw [dite_eq_right_iff.mpr fun h => absurd h hq₁,
        dite_eq_right_iff.mpr fun h => absurd h hnc, deRhamModule_coe_zero]
      exact zsmul_algHom_zero_mul (K := K) _ _ _
  · simp only [hle, ↓reduceDIte, ↓reduceIte]

private lemma cechCup_assoc_lhs_summand_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁₂ : Fin (p + 1)) (hq₁₂ : ¬ (p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q)) :
    (0 : DeRhamAlg K (Sec sX (U.inter α))) =
      ∑ p₁ : Fin (p + 1),
        if p₁.1 ≤ p₁₂.1 then cechCupTriple sX U l m n x y z p q hd α p₁.1 (p₁₂.1 - p₁.1) else 0 := by
  symm
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hle
  · unfold cechCupTriple
    exact dite_eq_right_iff.mpr fun hc => absurd (by omega : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q) hq₁₂
  · rfl

private lemma cechCup_assoc_lhs {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (h : PLift (p + q = l + (m + n))) (α : Fin (q + 1) → Fin U.m) :
    (cechTotCast (cechDeRhamBicomplex sX U) (Nat.add_assoc l m n)
        (cechCup sX U (l + m) n (cechCup sX U l m x y) z) p q h α).1 =
      ∑ p₁ : Fin (p + 1), ∑ p₂ : Fin (p + 1), cechCupTriple sX U l m n x y z p q h.down α p₁.1 p₂.1 := by
  have hd : p + q = l + (m + n) := h.down
  change (cechCup sX U (l + m) n (cechCup sX U l m x y) z p q ⟨by omega⟩ α).1 = _
  rw [cechCup_apply_assoc, coe_sum_deRham]
  have hstep1 : (∑ p₁₂ : Fin (p + 1),
      (if hq₁₂ : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q then
          cupPiece_assoc sX U (p₁ := p₁₂.1) (q₁ := l + m - p₁₂.1) (p₂ := p - p₁₂.1)
            (q₂ := q - (l + m - p₁₂.1)) (p := p) (q := q) (by omega) (by omega)
            (cechCup sX U l m x y p₁₂.1 (l + m - p₁₂.1) ⟨by omega⟩)
            (z (p - p₁₂.1) (q - (l + m - p₁₂.1)) ⟨by omega⟩) α
        else 0).1) =
      ∑ p₁₂ : Fin (p + 1), ∑ p₁ : Fin (p + 1),
        if p₁.1 ≤ p₁₂.1 then cechCupTriple sX U l m n x y z p q hd α p₁.1 (p₁₂.1 - p₁.1) else 0 := by
    refine Finset.sum_congr rfl fun p₁₂ _ => ?_
    split_ifs with hq₁₂
    · exact cechCup_assoc_lhs_summand_pos sX U l m n x y z p q hd α p₁₂ hq₁₂
    · exact cechCup_assoc_lhs_summand_neg sX U l m n x y z p q hd α p₁₂ hq₁₂
  rw [hstep1]
  exact sum_fin_reidx (fun a b => cechCupTriple sX U l m n x y z p q hd α a b) fun a b hle => by
    unfold cechCupTriple
    exact dite_eq_right_iff.mpr fun hc => absurd hc.1 hle

private lemma cechCup_assoc_rhs_inner {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁ p₂ : Fin (p + 1)) (hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ q)
    (hle : p₂.1 ≤ p - p₁.1) (hq₂ : p₂.1 ≤ m ∧ m - p₂.1 ≤ q - (l - p₁.1))
    {hle1 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
        awFront (l - p₁.1) (q - (l - p₁.1)))}
    {hle2 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
        awBack (l - p₁.1) (q - (l - p₁.1)))} :
    let γ := (α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
      awBack (l - p₁.1) (q - (l - p₁.1))
    (-1 : ℤ) ^ ((l - p₁.1) * (p - p₁.1)) •
      (deRhamAlgMap (secRes sX hle1)
          (x p₁.1 (l - p₁.1) ⟨by omega⟩
            ((α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
              awFront (l - p₁.1) (q - (l - p₁.1)))).1 *
        deRhamAlgMap (secRes sX hle2)
          (cupPiece_assoc sX U (p₁ := p₂.1) (q₁ := m - p₂.1) (p₂ := (p - p₁.1) - p₂.1)
            (q₂ := (q - (l - p₁.1)) - (m - p₂.1)) (p := p - p₁.1) (q := q - (l - p₁.1))
            (by omega) (by omega)
            (y p₂.1 (m - p₂.1) ⟨by omega⟩)
            (z ((p - p₁.1) - p₂.1) ((q - (l - p₁.1)) - (m - p₂.1)) ⟨by omega⟩) γ).1) =
      cechCupTriple sX U l m n x y z p q hd α p₁.1 p₂.1 := by
  intro γ
  unfold cechCupTriple
  have hc : p₁.1 + p₂.1 ≤ p ∧ p₁.1 ≤ l ∧ p₂.1 ≤ m ∧ (l - p₁.1) + (m - p₂.1) ≤ q := by omega
  simp only [hc]
  have hpiece := cupPiece_assoc_coe sX U
    (p₁ := p₂.1) (q₁ := m - p₂.1) (p₂ := (p - p₁.1) - p₂.1)
    (q₂ := (q - (l - p₁.1)) - (m - p₂.1)) (p := p - p₁.1) (q := q - (l - p₁.1))
    (by omega) (by omega)
    (y p₂.1 (m - p₂.1) ⟨by omega⟩)
    (z ((p - p₁.1) - p₂.1) ((q - (l - p₁.1)) - (m - p₂.1)) ⟨by omega⟩) γ
  refine (congrArg ((-1 : ℤ) ^ ((l - p₁.1) * (p - p₁.1)) • ·)
    (congrArg (_ * ·) (congrArg (deRhamAlgMap (secRes sX hle2)) hpiece))).trans ?_
  refine algHom_zsmul_mul_right (deRhamAlgMap (secRes sX hle2)) _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← pow_add]
    congr 1
    have hsub : p - p₁.1 = p₂.1 + (p - (p₁.1 + p₂.1)) := by omega
    have hsub2 : p - p₁.1 - p₂.1 = p - (p₁.1 + p₂.1) := by omega
    rw [hsub2, hsub]; ring
  · refine deRhamAlgMap_secRes_totObj_congr sX U x rfl rfl _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change k₁.1 = k₂.1; exact hk))
  · rw [deRhamAlgMap_secRes_comp_assoc]
    refine deRhamAlgMap_secRes_totObj_congr sX U y rfl rfl _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change (l - p₁.1) + k₁.1 = (l - p₁.1) + k₂.1; omega))
  · rw [deRhamAlgMap_secRes_comp_assoc]
    refine deRhamAlgMap_secRes_totObj_congr sX U z (by omega) (by omega) _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by
      change (l - p₁.1) + ((m - p₂.1) + k₁.1) = (l - p₁.1) + (m - p₂.1) + k₂.1
      omega))

private lemma cechCup_assoc_rhs_summand_pos {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁ : Fin (p + 1)) (hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ q) :
    (cupPiece_assoc sX U (p₁ := p₁.1) (q₁ := l - p₁.1) (p₂ := p - p₁.1)
        (q₂ := q - (l - p₁.1)) (p := p) (q := q) (by omega) (by omega)
        (x p₁.1 (l - p₁.1) ⟨by omega⟩)
        (cechCup sX U m n y z (p - p₁.1) (q - (l - p₁.1)) ⟨by omega⟩) α).1 =
      ∑ p₂ : Fin (p + 1), cechCupTriple sX U l m n x y z p q hd α p₁.1 p₂.1 := by
  refine (cupPiece_assoc_coe sX U _ _ _ _ α).trans ?_
  let γ := (α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
    awBack (l - p₁.1) (q - (l - p₁.1))
  rw [cechCup_apply_assoc sX U m n y z (p - p₁.1) (q - (l - p₁.1)) ⟨by omega⟩ γ,
    coe_sum_deRham, map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [sum_fin_extend (Nat.sub_le p p₁.1) (fun k hk =>
    (-1 : ℤ) ^ ((l - p₁.1) * (p - p₁.1)) •
      (deRhamAlgMap (secRes sX _) (x p₁.1 (l - p₁.1) ⟨by omega⟩ _).1 *
        deRhamAlgMap (secRes sX _)
          (if hq₂ : k ≤ m ∧ m - k ≤ q - (l - p₁.1) then
            cupPiece_assoc sX U (p₁ := k) (q₁ := m - k) (p₂ := (p - p₁.1) - k)
              (q₂ := (q - (l - p₁.1)) - (m - k)) (p := p - p₁.1) (q := q - (l - p₁.1))
              (by omega) (by omega)
              (y k (m - k) ⟨by omega⟩)
              (z ((p - p₁.1) - k) ((q - (l - p₁.1)) - (m - k)) ⟨by omega⟩) γ
          else 0).1))]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  by_cases hle : p₂.1 ≤ p - p₁.1
  · simp only [hle, ↓reduceDIte]
    by_cases hq₂ : p₂.1 ≤ m ∧ m - p₂.1 ≤ q - (l - p₁.1)
    · simp only [hq₂]
      exact cechCup_assoc_rhs_inner sX U l m n x y z p q hd α p₁ p₂ hq₁ hle hq₂
    · have hnc : ¬ (p₁.1 + p₂.1 ≤ p ∧ p₁.1 ≤ l ∧ p₂.1 ≤ m ∧ (l - p₁.1) + (m - p₂.1) ≤ q) := by
        omega
      unfold cechCupTriple
      rw [dite_eq_right_iff.mpr fun h => absurd h hq₂,
        dite_eq_right_iff.mpr fun h => absurd h hnc, deRhamModule_coe_zero]
      exact zsmul_mul_algHom_zero (K := K) _ _ _
  · have hnc : ¬ (p₁.1 + p₂.1 ≤ p ∧ p₁.1 ≤ l ∧ p₂.1 ≤ m ∧ (l - p₁.1) + (m - p₂.1) ≤ q) := by
      omega
    unfold cechCupTriple
    rw [dite_eq_right_iff.mpr fun h => absurd h hle,
      dite_eq_right_iff.mpr fun h => absurd h hnc]

private lemma cechCup_assoc_rhs {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (h : PLift (p + q = l + (m + n))) (α : Fin (q + 1) → Fin U.m) :
    (cechCup sX U l (m + n) x (cechCup sX U m n y z) p q h α).1 =
      ∑ p₁ : Fin (p + 1), ∑ p₂ : Fin (p + 1), cechCupTriple sX U l m n x y z p q h.down α p₁.1 p₂.1 := by
  have hd : p + q = l + (m + n) := h.down
  rw [cechCup_apply_assoc, coe_sum_deRham]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  split_ifs with hq₁
  · exact cechCup_assoc_rhs_summand_pos sX U l m n x y z p q hd α p₁ hq₁
  · symm
    refine Finset.sum_eq_zero fun p₂ _ => ?_
    unfold cechCupTriple
    exact dite_eq_right_iff.mpr fun hc => absurd (by omega : p₁.1 ≤ l ∧ l - p₁.1 ≤ q) hq₁

/-- **Strict Cochain-Level Associativity of `cechCup`:**
`(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)` on total Čech–de Rham cochains (up to `Nat.add_assoc`). -/
theorem cechCup_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n) :
    cechTotCast (cechDeRhamBicomplex sX U) (Nat.add_assoc l m n)
        (cechCup sX U (l + m) n (cechCup sX U l m x y) z) =
      cechCup sX U l (m + n) x (cechCup sX U m n y z) := by
  funext p q h α
  apply Subtype.ext
  exact (cechCup_assoc_lhs sX U l m n x y z p q h α).trans
    (cechCup_assoc_rhs sX U l m n x y z p q h α).symm

theorem H_dR_cup_assoc {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (l m n : ℕ)
    (a : H_dR sX hX (Int.ofNat l)) (b : H_dR sX hX (Int.ofNat m)) (c : H_dR sX hX (Int.ofNat n)) :
    H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_assoc l m n))
        (H_dR_cup sX hX (l + m) n (H_dR_cup sX hX l m a b) c) =
      H_dR_cup sX hX l (m + n) a (H_dR_cup sX hX m n b c) := by
  let U := Classical.choice hX
  induction a using Submodule.Quotient.induction_on with | H a =>
  induction b using Submodule.Quotient.induction_on with | H b =>
  induction c using Submodule.Quotient.induction_on with | H c =>
  have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (x : (cechDeRhamBicomplex sX U).totObj d₁)
      (hx : (cechDeRhamComplex sX U).d (Int.ofNat d₁) x = 0),
      KComplex.H_equiv (cechDeRhamComplex sX U) (congrArg Int.ofNat hd)
        (KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat d₁) x hx) =
        KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat d₂)
          (cechTotCast (cechDeRhamBicomplex sX U) hd x)
          (by
            change (cechDeRhamBicomplex sX U).totD d₂ _ = 0
            rw [totD_cechTotCast]
            have hx' : (cechDeRhamBicomplex sX U).totD d₁ x = 0 := hx
            rw [hx', map_zero]) := by
    intro d₁ d₂ hd x hx; subst hd; rfl
  refine (hcast ((l + m) + n) (l + (m + n)) (Nat.add_assoc l m n) _ _).trans ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cechCup_assoc sX U l m n a.1 b.1 c.1

end CupAssoc

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethCupAssocBundle.{u} where
  cechCup_assoc := @HodgeComputer.CechDeRham.cechCup_assoc.{u}
  H_dR_cup_assoc := @HodgeComputer.CechDeRham.H_dR_cup_assoc.{u}
