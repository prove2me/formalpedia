-- Prove2me | Definitions.hex_50.hex_8f.Def_HodgeComputerFPT_GysinAlgAPI
-- name    : HodgeComputerFPT_GysinAlgAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:25:39.72495+00:00
-- url     : https://prove2.me/theorems/508f02ba-16b7-5aa9-a091-01fcf3e7b864
-- title:
--   HodgeComputer definitions: GysinAlgAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinAlgAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinAlg.lean

import Definitions.hex_77.hex_f4.Def_HodgeComputerFPT_GysinAlg_Alt
import Definitions.hex_e9.hex_ef.Def_HodgeComputerFormal_CechDeRham_SupportAPI
import Theorems.hex_05.hex_65.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinAlg_scale_cech
import Theorems.hex_e3.hex_eb.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinAlg_diff

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

lemma gysinA_scale {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
    (L : Aˣ) (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) (scaleF L f) i j k = gysinA (K := K) f i j k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_scale_cech.gysinA_scale L f i j k

lemma gysinB_scale {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
    (L : Aˣ) (f : Fin 6 → A) (i j : Fin 5) :
    gysinB (K := K) (scaleF L f) i j = gysinB (K := K) f i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_scale_cech.gysinB_scale L f i j

theorem gysinA_cech {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
    {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    {i₀ i₁ i₂ i₃ : Fin 5}
    (u₀ : IsUnit (f i₀.castSucc)) (u₁ : IsUnit (f i₁.castSucc))
    (u₂ : IsUnit (f i₂.castSucc)) (u₃ : IsUnit (f i₃.castSucc)) :
    gysinA (K := K) f i₁ i₂ i₃ - gysinA f i₀ i₂ i₃ + gysinA f i₀ i₁ i₃ - gysinA f i₀ i₁ i₂ = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_scale_cech.gysinA_cech hrel u₀ u₁ u₂ u₃

theorem gysinB_cech_eq_diff {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
    {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    {i₀ i₁ i₂ : Fin 5}
    (u₀ : IsUnit (f i₀.castSucc)) (u₁ : IsUnit (f i₁.castSucc)) (u₂ : IsUnit (f i₂.castSucc)) :
    gysinB (K := K) f i₁ i₂ - gysinB f i₀ i₂ + gysinB f i₀ i₁ =
      deRhamDiff K A 2 (gysinA (K := K) f i₀ i₁ i₂) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_diff.gysinB_cech_eq_diff hrel u₀ u₁ u₂

theorem gysinB_diff_eq_zero {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
    {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (i₀ i₁ : Fin 5) :
    deRhamDiff K A 3 (gysinB (K := K) f i₀ i₁) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_diff.gysinB_diff_eq_zero hrel i₀ i₁

section SchemeFiveOpenGysin

variable {K : Type u} [Field K] [CharZero K]

/-- Abstract scheme-level input for the weight-0 5-open Čech–de Rham 4-cocycle:
a finite affine cover `U` of `X` whose opens carry tags `tag : Fin U.m → Fin 5` and local
6-tuples `f a : Fin 6 → Sec sX (U.open_ a)` satisfying `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0`,
`IsUnit (f a (tag a))`, and weighted transition `f b = L^{w} * f a` on overlaps. -/
structure FiveOpenGysinData {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) where
  tag : Fin U.m → Fin 5
  f : ∀ a : Fin U.m, Fin 6 → Sec sX (U.open_ a)
  rel : ∀ a : Fin U.m, f a 2 * f a 3 + f a 0 * f a 4 + f a 1 * f a 5 = 0
  unit_tag : ∀ a : Fin U.m, IsUnit (f a (tag a).castSucc)
  trans : ∀ (a b : Fin U.m) (W : X.Opens) (ha : W ≤ U.open_ a) (hb : W ≤ U.open_ b),
    ∃ L : (Sec sX W)ˣ, ∀ i : Fin 6, secRes sX hb (f b i) = L.1 ^ gysinWt i * secRes sX ha (f a i)

namespace FiveOpenGysinData

variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)} {U : FinAffineCover X}

/-- Restricted 6-tuple on an intersection `U.inter α`, read from the 0-th open `α 0`. -/
def interF (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    Fin 6 → Sec sX (U.inter α) :=
  fun i => secRes sX (opensInter_le U.open_ α 0) (D.f (α 0) i)

omit [CharZero K] in
lemma interF_rel (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    D.interF α 2 * D.interF α 3 + D.interF α 0 * D.interF α 4 + D.interF α 1 * D.interF α 5 = 0 := by
  simp only [interF, ← map_mul, ← map_add, D.rel (α 0), map_zero]

omit [CharZero K] in
lemma interF_unit (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 1) → Fin U.m)
    (k : Fin (q + 1)) :
    IsUnit (D.interF α (D.tag (α k)).castSucc) := by
  obtain ⟨L, hL⟩ := D.trans (α 0) (α k) (U.inter α)
    (opensInter_le U.open_ α 0) (opensInter_le U.open_ α k)
  have hu : IsUnit (secRes sX (opensInter_le U.open_ α k) (D.f (α k) (D.tag (α k)).castSucc)) :=
    (D.unit_tag (α k)).map (secRes sX (opensInter_le U.open_ α k)).toRingHom
  rw [hL (D.tag (α k)).castSucc] at hu
  exact isUnit_of_mul_isUnit_right hu

omit [CharZero K] in
lemma interF_res_face (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 2) → Fin U.m)
    (k : Fin (q + 2)) :
    ∃ L : (Sec sX (U.inter α))ˣ,
      (secRes sX (opensInter_le_face U.open_ α k) ∘ D.interF (α ∘ k.succAbove)) =
        scaleF L (D.interF α) := by
  obtain ⟨L, hL⟩ := D.trans (α 0) (α (k.succAbove 0)) (U.inter α)
    (opensInter_le U.open_ α 0) (opensInter_le U.open_ α (k.succAbove 0))
  refine ⟨L, funext fun i => ?_⟩
  change ((secRes sX (opensInter_le_face U.open_ α k)).comp
      (secRes sX (opensInter_le U.open_ (α ∘ k.succAbove) 0))) (D.f (α (k.succAbove 0)) i) = _
  rw [secRes_comp]
  exact hL i

/-- The `(2, 2)` component `a ∈ C²(U, Ω²)` of the 5-open Gysin 4-cocycle. -/
def compA (D : FiveOpenGysinData sX U) : cechObj sX U.open_ 2 2 :=
  fun α => gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 2))

/-- The `(3, 1)` component `b ∈ C¹(U, Ω³)` of the 5-open Gysin 4-cocycle. -/
def compB (D : FiveOpenGysinData sX U) : cechObj sX U.open_ 3 1 :=
  fun α => gysinB (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1))

/-- The explicit total degree-4 Čech–de Rham cochain `(a, b, 0)` on `U`. -/
def cocycle (D : FiveOpenGysinData sX U) : (cechDeRhamBicomplex sX U).totObj 4 :=
  fun p q _ =>
    if hp : p = 2 then
      if hq : q = 2 then hp ▸ hq ▸ D.compA else 0
    else if hp3 : p = 3 then
      if hq1 : q = 1 then hp3 ▸ hq1 ▸ D.compB else 0
    else 0

lemma cechDiff_compA (D : FiveOpenGysinData sX U) :
    cechDiff sX U.open_ 2 2 D.compA = 0 := by
  funext α
  change ∑ k : Fin 4, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 2 (D.compA (α ∘ k.succAbove)) = 0
  have hface : ∀ k : Fin 4,
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 2 (D.compA (α ∘ k.succAbove)) =
        gysinA (K := K) (D.interF α)
          (D.tag (α (k.succAbove 0))) (D.tag (α (k.succAbove 1))) (D.tag (α (k.succAbove 2))) := by
    intro k
    change deRhamMap (secRes sX (opensInter_le_face U.open_ α k)) 2
        (gysinA (K := K) (D.interF (α ∘ k.succAbove)) _ _ _) = _
    rw [gysinA_map _ _ (D.interF_unit (α ∘ k.succAbove) 0)
        (D.interF_unit (α ∘ k.succAbove) 1) (D.interF_unit (α ∘ k.succAbove) 2)]
    obtain ⟨L, hL⟩ := D.interF_res_face α k
    rw [hL, gysinA_scale]
    rfl
  simp only [hface, Fin.sum_univ_four]
  have hcech := gysinA_cech (K := K) (D.interF_rel α)
    (D.interF_unit α 0) (D.interF_unit α 1) (D.interF_unit α 2) (D.interF_unit α 3)
  have h0v : (0 : Fin 4).1 = 0 := rfl
  have h1v : (1 : Fin 4).1 = 1 := rfl
  have h2v : (2 : Fin 4).1 = 2 := rfl
  have h3v : (3 : Fin 4).1 = 3 := rfl
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hcu : (-1 : ℤ) ^ 3 = -1 := by norm_num
  simp only [h0v, h1v, h2v, h3v, pow_zero, pow_one, hsq, hcu, one_smul, neg_smul]
  change gysinA (K := K) (D.interF α) (D.tag (α 1)) (D.tag (α 2)) (D.tag (α 3)) +
      -(gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 2)) (D.tag (α 3))) +
      gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 3)) +
      -(gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 2))) = 0
  rw [← hcech]; abel

lemma cechDiff_compB_eq_diff_compA (D : FiveOpenGysinData sX U) :
    cechDiff sX U.open_ 3 1 D.compB = cechDeRhamDH sX U 2 2 D.compA := by
  funext α
  change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 3 (D.compB (α ∘ k.succAbove)) =
    deRhamDiff K (Sec sX (U.inter α)) 2 (D.compA α)
  have hface : ∀ k : Fin 3,
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 3 (D.compB (α ∘ k.succAbove)) =
        gysinB (K := K) (D.interF α)
          (D.tag (α (k.succAbove 0))) (D.tag (α (k.succAbove 1))) := by
    intro k
    change deRhamMap (secRes sX (opensInter_le_face U.open_ α k)) 3
        (gysinB (K := K) (D.interF (α ∘ k.succAbove)) _ _) = _
    rw [gysinB_map _ _ (D.interF_unit (α ∘ k.succAbove) 0) (D.interF_unit (α ∘ k.succAbove) 1)]
    obtain ⟨L, hL⟩ := D.interF_res_face α k
    rw [hL, gysinB_scale]
    rfl
  simp only [hface, Fin.sum_univ_three]
  have hmix := gysinB_cech_eq_diff (K := K) (D.interF_rel α)
    (D.interF_unit α 0) (D.interF_unit α 1) (D.interF_unit α 2)
  have h0v : (0 : Fin 3).1 = 0 := rfl
  have h1v : (1 : Fin 3).1 = 1 := rfl
  have h2v : (2 : Fin 3).1 = 2 := rfl
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  simp only [h0v, h1v, h2v, pow_zero, pow_one, hsq, one_smul, neg_smul]
  change gysinB (K := K) (D.interF α) (D.tag (α 1)) (D.tag (α 2)) +
      -(gysinB (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 2))) +
      gysinB (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) =
    deRhamDiff K (Sec sX (U.inter α)) 2
      (gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 2)))
  rw [← hmix]; abel

lemma diff_compB (D : FiveOpenGysinData sX U) :
    cechDeRhamDH sX U 3 1 D.compB = 0 := by
  funext α
  exact gysinB_diff_eq_zero (K := K) (D.interF_rel α) (D.tag (α 0)) (D.tag (α 1))

/-- **Main Cocycle Theorem:** `D.cocycle` is a closed total degree-4 Čech–de Rham cocycle! -/
theorem cocycle_closed (D : FiveOpenGysinData sX U) :
    (cechDeRhamComplex sX U).d 4 D.cocycle = 0 := by
  change (cechDeRhamBicomplex sX U).totD 4 D.cocycle = 0
  funext p q h
  have hpq : p + q = 5 := h.down
  have hcases : (p = 0 ∧ q = 5) ∨ (p = 1 ∧ q = 4) ∨ (p = 2 ∧ q = 3) ∨
      (p = 3 ∧ q = 2) ∨ (p = 4 ∧ q = 1) ∨ (p = 5 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [KBicomplex.totD_zero_succ]; simp [cocycle]
  · rw [KBicomplex.totD_succ_succ]; simp [cocycle]
  · rw [KBicomplex.totD_succ_succ]
    have h0 : D.cocycle 1 3 ⟨rfl⟩ = 0 := by simp [cocycle]
    have h2 : D.cocycle 2 2 ⟨rfl⟩ = D.compA := by simp [cocycle]; rfl
    rw [h0, h2, map_zero, zero_add]
    change (-1 : ℤ) ^ 2 • cechDiff sX U.open_ 2 2 D.compA = 0
    rw [D.cechDiff_compA, smul_zero]
  · rw [KBicomplex.totD_succ_succ]
    have h2 : D.cocycle 2 2 ⟨rfl⟩ = D.compA := by simp [cocycle]; rfl
    have h3 : D.cocycle 3 1 ⟨rfl⟩ = D.compB := by simp [cocycle]; rfl
    rw [h2, h3]
    change cechDeRhamDH sX U 2 2 D.compA + (-1 : ℤ) ^ 3 • cechDiff sX U.open_ 3 1 D.compB = 0
    rw [D.cechDiff_compB_eq_diff_compA]
    have hcu : (-1 : ℤ) ^ 3 = -1 := by norm_num
    rw [hcu, neg_smul, one_smul, add_neg_cancel]
  · rw [KBicomplex.totD_succ_succ]
    have h3 : D.cocycle 3 1 ⟨rfl⟩ = D.compB := by simp [cocycle]; rfl
    have h4 : D.cocycle 4 0 ⟨rfl⟩ = 0 := by simp [cocycle]
    rw [h3, h4, map_zero, smul_zero, add_zero]
    exact D.diff_compB
  · rw [KBicomplex.totD_succ_zero]; simp [cocycle]

omit [CharZero K] in
/-- **Strict Support Vanishing:** Pulling `D.cocycle` back to ANY cover `V` refining the opens
with `tag < 3` is strictly zero at the cochain level! -/
theorem cocycle_pullback_eq_zero (D : FiveOpenGysinData sX U)
    {W : Scheme.{u}} {sW : W ⟶ Spec (CommRingCat.of K)} {j : W ⟶ X} (hj : j ≫ sX = sW)
    (V : FinAffineCover W) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (htag : ∀ i : Fin V.m, (D.tag (ρ i)).1 < 3) :
    (pullbackChainMap hj V U ρ hρ).f 4 D.cocycle = 0 := by
  funext p q h α
  change deRhamMap _ p (D.cocycle p q h (ρ ∘ α)) = 0
  have hpq : p + q = 4 := h.down
  have hcases : (p = 0 ∧ q = 4) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 2) ∨
      (p = 3 ∧ q = 1) ∨ (p = 4 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 : D.cocycle 0 4 h (ρ ∘ α) = 0 := by simp [cocycle]; rfl
    rw [h0, map_zero]
  · have h1 : D.cocycle 1 3 h (ρ ∘ α) = 0 := by simp [cocycle]; rfl
    rw [h1, map_zero]
  · have h2 : D.cocycle 2 2 h (ρ ∘ α) = D.compA (ρ ∘ α) := by simp [cocycle]
    rw [h2, compA]
    dsimp only [Function.comp_apply]
    rw [gysinA_lt_three _ (htag (α 0)) (htag (α 1)) (htag (α 2)), map_zero]
  · have h3 : D.cocycle 3 1 h (ρ ∘ α) = D.compB (ρ ∘ α) := by simp [cocycle]
    rw [h3, compB]
    dsimp only [Function.comp_apply]
    rw [gysinB_lt_three _ (htag (α 0)) (htag (α 1)), map_zero]
  · have h4 : D.cocycle 4 0 h (ρ ∘ α) = 0 := by simp [cocycle]; rfl
    rw [h4, map_zero]

/-- **Supported Gysin Class:** Canonical supported class in `H⁴_{X \ W}(X / K)` built directly
from `D.cocycle` via `H_dR_support_of_ker_cocycle`! -/
def supportClass (D : FiveOpenGysinData sX U) [X.IsSeparated]
    {W : Scheme.{u}} [W.IsSeparated] {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : W ⟶ X} (hj : j ≫ sX = sW)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W))
    (V : FinAffineCover W) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (htag : ∀ i : Fin V.m, (D.tag (ρ i)).1 < 3) :
    H_dR_support hj hX hW 4 :=
  H_dR_support_of_ker_cocycle hj hX hW U V ρ hρ 4 D.cocycle D.cocycle_closed
    (D.cocycle_pullback_eq_zero hj V ρ hρ htag)

lemma supportClass_to_H_dR (D : FiveOpenGysinData sX U) [X.IsSeparated]
    {W : Scheme.{u}} [W.IsSeparated] {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : W ⟶ X} (hj : j ≫ sX = sW)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W))
    (V : FinAffineCover W) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (htag : ∀ i : Fin V.m, (D.tag (ρ i)).1 < 3) :
    H_dR_support_to_H_dR hj hX hW 4 (D.supportClass hj hX hW V ρ hρ htag) =
      H_dR_equiv sX hX U 4 ((cechDeRhamComplex sX U).mkH 4 D.cocycle D.cocycle_closed) :=
  H_dR_support_to_H_dR_of_ker_cocycle hj hX hW U V ρ hρ 4 D.cocycle D.cocycle_closed
    (D.cocycle_pullback_eq_zero hj V ρ hρ htag)

end FiveOpenGysinData

end SchemeFiveOpenGysin

end FptCech


