-- Prove2me | Definitions.hex_5f.hex_07.Def_HodgeComputerFPT_CechOmegaLift_Ext5
-- name    : HodgeComputerFPT_CechOmegaLift_Ext5
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:56:12.10942+00:00
-- url     : https://prove2.me/theorems/5f07d5f2-ac19-509f-9ea8-82016f7bc625
-- title:
--   HodgeComputer definitions: CechOmegaLift Ext5
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_Ext5` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section WeightedExt5

def wt5 : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

lemma sum_wt5 : ∑ s : Fin 5, wt5 s = 6 := by decide

lemma wt5_pos (s : Fin 5) : 0 < wt5 s := by fin_cases s <;> decide

lemma wt5_le_two (s : Fin 5) : wt5 s ≤ 2 := by fin_cases s <;> decide

/-- Totally antisymmetric 5-index Levi-Civita tensor `eps5 : (Fin 5 → Fin 5) → ℤ`. -/
def eps5 (y : Fin 5 → Fin 5) : ℤ :=
  if h : Function.Bijective y then (Equiv.Perm.sign (Equiv.ofBijective y h) : ℤ) else 0

lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) : eps5 y = 0 := by
  unfold eps5
  exact dite_eq_right_iff.mpr fun hb => (hy hb.1).elim

lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  eps5_of_not_injective fun hinj => hab (hinj hy)

lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y := by
  unfold eps5
  by_cases h : Function.Bijective y
  · have hσ : Function.Bijective (y ∘ σ) := h.comp σ.bijective
    simp only [hσ, h, ↓reduceDIte]
    have heq : Equiv.ofBijective (y ∘ σ) hσ = (Equiv.ofBijective y h) * σ := by
      ext i; rfl
    rw [heq, map_mul, Units.val_mul, mul_comm]
  · have hσ : ¬ Function.Bijective (y ∘ σ) := fun hb => by
      have : Function.Bijective ((y ∘ σ) ∘ σ.symm) := hb.comp σ.symm.bijective
      have heq : (y ∘ σ) ∘ σ.symm = y := by funext i; simp
      rw [heq] at this
      exact h this
    simp only [hσ, h, ↓reduceDIte, mul_zero]

lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y := by
  rw [eps5_comp_perm, Equiv.Perm.sign_swap hab]
  simp

section ExtForms

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private lemma ιA_sq (x : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A x = 0 :=
  ExteriorAlgebra.ι_sq_zero x

private lemma ιA_anticomm (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := A) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ιA_mul_mem2 (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  have hx : ExteriorAlgebra.ι A x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  have hy : ExteriorAlgebra.ι A y ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem hx hy

private lemma ιA_mul3_mem3 (x y z : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A z ∈
      ⋀[A]^3 (KaehlerDifferential K A) := by
  have hz : ExteriorAlgebra.ι A z ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem (ιA_mul_mem2 x y) hz

/-- Ordered 2-form `∑_{a < b} c a b • (ω a ∧ ω b)` in `Ω²_{A/K}`. -/
def sumPairs (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamModule K A 2 :=
  ⟨∑ a : Fin 5, ∑ b : Fin 5,
      if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0,
    Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => by
      split_ifs
      · exact Submodule.smul_mem _ _ (ιA_mul_mem2 (ω a) (ω b))
      · exact Submodule.zero_mem _⟩

lemma sumPairs_val (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (sumPairs c ω).1 = ∑ a : Fin 5, ∑ b : Fin 5,
      if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0 := rfl

/-- Ordered 3-form `∑_{p < q < r} c p q r • (ω p ∧ ω q ∧ ω r)` in `Ω³_{A/K}`. -/
def sumTriples (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamModule K A 3 :=
  ⟨∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
      if p < q ∧ q < r then
        c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
      else 0,
    Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact Submodule.smul_mem _ _ (ιA_mul3_mem3 (ω p) (ω q) (ω r))
      · exact Submodule.zero_mem _⟩

lemma sumTriples_val (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (sumTriples c ω).1 = ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
      if p < q ∧ q < r then
        c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
      else 0 := rfl

def PhiForm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    deRhamModule K A 3 :=
  sumTriples (fun p q r => ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) ω

/-- Horizontal weighted 2-form `Θ_{ij}(z, ω) = ι_{∂_j} ι_{∂_i} ι_E (ω₀ ∧ … ∧ ω₄)` in `Ω²_{A/K}`. -/
def ThetaForm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    deRhamModule K A 2 :=
  sumPairs (fun a b => ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) ω

/-- Contracted volume 3-form `vol3_{ij}(ω) = ι_{∂_j} ι_{∂_i} (ω₀ ∧ … ∧ ω₄)` in `Ω³_{A/K}`. -/
def vol3Form (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) : deRhamModule K A 3 :=
  sumTriples (fun p q r => (eps5 ![i, j, p, q, r] : A)) ω

/-- Contracted volume 2-form `vol2_{ijr}(ω) = ι_{∂_r} ι_{∂_j} ι_{∂_i} (ω₀ ∧ … ∧ ω₄)` in `Ω²_{A/K}`. -/
def vol2Form (ω : Fin 5 → KaehlerDifferential K A) (i j r : Fin 5) : deRhamModule K A 2 :=
  sumPairs (fun a b => (eps5 ![i, j, r, a, b] : A)) ω

/-- Horizontal 1-form `Ψ_{ijr}(z, ω)` used in the Čech 1-cocycle identity (L3). -/
def PsiForm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j r : Fin 5) :
    DeRhamAlg K A :=
  ∑ a : Fin 5, (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, r, a] : A)) •
    ExteriorAlgebra.ι A (ω a)

lemma deRhamMap_PhiForm {B : Type _} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    deRhamMap φ 3 (PhiForm z ω i) = PhiForm (φ ∘ z) (kaehlerMap φ ∘ ω) i := by
  apply Subtype.ext
  change deRhamAlgMap φ (PhiForm z ω i).1 = (PhiForm (φ ∘ z) (kaehlerMap φ ∘ ω) i).1
  rw [PhiForm, PhiForm, sumTriples_val, sumTriples_val]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · simp only [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
      map_sum, map_natCast, map_intCast, Function.comp_apply]
  · simp

/-- Functoriality of `ThetaForm` under any `K`-algebra hom `φ : A →ₐ[K] B`. -/
lemma deRhamMap_ThetaForm {B : Type _} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    deRhamMap φ 2 (ThetaForm z ω i j) = ThetaForm (φ ∘ z) (kaehlerMap φ ∘ ω) i j := by
  apply Subtype.ext
  change deRhamAlgMap φ (ThetaForm z ω i j).1 = (ThetaForm (φ ∘ z) (kaehlerMap φ ∘ ω) i j).1
  rw [ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
      map_sum, map_natCast, map_intCast, Function.comp_apply]
  · simp

end ExtForms

/-- Bundled Part 1A weighted 5-variable exterior algebra Plücker & scaling identities (L1). -/
structure Ext5ScaleBundle.{u, v} : Prop where
  eps5_plucker : ∀ {A : Type v} [CommRing A] (x : Fin 6 → Fin 5) (v : Fin 5 → A),
    ∑ k : Fin 6, ((-1 : ℤ) ^ k.1) • (v (x k) * (eps5 (x ∘ k.succAbove) : A)) = 0
  eps5_plucker6 : ∀ {A : Type v} [CommRing A] (v : Fin 5 → A) (m i j p q r : Fin 5),
    v j * (eps5 ![m, i, p, q, r] : A) - v i * (eps5 ![m, j, p, q, r] : A) +
      v m * (eps5 ![i, j, p, q, r] : A) =
    v p * (eps5 ![m, i, j, q, r] : A) - v q * (eps5 ![m, i, j, p, r] : A) +
      v r * (eps5 ![m, i, j, p, q] : A)
  sum_wt5_of_eps5_ne_zero : ∀ {y : Fin 5 → Fin 5}, eps5 y ≠ 0 → ∑ s : Fin 5, wt5 (y s) = 6
  prod_of_eps5_ne_zero : ∀ {R : Type v} [CommMonoid R] {y : Fin 5 → Fin 5}, eps5 y ≠ 0 →
    ∀ f : Fin 5 → R, ∏ s : Fin 5, f (y s) = ∏ s : Fin 5, f s
  eps5_shift_2 : ∀ (a b c d e : Fin 5), eps5 ![c, a, b, d, e] = eps5 ![a, b, c, d, e]
  eps5_shift_3 : ∀ (a b c d e : Fin 5), eps5 ![d, a, b, c, e] = -eps5 ![a, b, c, d, e]
  eps5_shift_4 : ∀ (a b c d e : Fin 5), eps5 ![e, a, b, c, d] = eps5 ![a, b, c, d, e]
  eps5_swap_01 : ∀ (a b c d e : Fin 5), eps5 ![b, a, c, d, e] = -eps5 ![a, b, c, d, e]
  eps5_swap_12 : ∀ (a b c d e : Fin 5), eps5 ![a, c, b, d, e] = -eps5 ![a, b, c, d, e]
  eps5_swap_23 : ∀ (a b c d e : Fin 5), eps5 ![a, b, d, c, e] = -eps5 ![a, b, c, d, e]
  eps5_swap_34 : ∀ (a b c d e : Fin 5), eps5 ![a, b, c, e, d] = -eps5 ![a, b, c, d, e]
  eps5_swap_02 : ∀ (a b c d e : Fin 5), eps5 ![c, b, a, d, e] = -eps5 ![a, b, c, d, e]
  eps5_swap_03 : ∀ (a b c d e : Fin 5), eps5 ![d, b, c, a, e] = -eps5 ![a, b, c, d, e]
  eps5_swap_04 : ∀ (a b c d e : Fin 5), eps5 ![e, b, c, d, a] = -eps5 ![a, b, c, d, e]
  sumPairs_congr : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    {c₁ c₂ : Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A),
    (∀ a b, a < b → c₁ a b = c₂ a b) → sumPairs c₁ ω = sumPairs c₂ ω
  sumTriples_congr : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    {c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A),
    (∀ p q r, p < q → q < r → c₁ p q r = c₂ p q r) → sumTriples c₁ ω = sumTriples c₂ ω
  sumPairs_add : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    sumPairs (fun a b => c₁ a b + c₂ a b) ω = sumPairs c₁ ω + sumPairs c₂ ω
  sumPairs_sub : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    sumPairs (fun a b => c₁ a b - c₂ a b) ω = sumPairs c₁ ω - sumPairs c₂ ω
  sumPairs_smul : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (r : A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    sumPairs (fun a b => r * c a b) ω = r • sumPairs c ω
  sumTriples_add : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    sumTriples (fun p q r => c₁ p q r + c₂ p q r) ω = sumTriples c₁ ω + sumTriples c₂ ω
  sumTriples_sub : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    sumTriples (fun p q r => c₁ p q r - c₂ p q r) ω = sumTriples c₁ ω - sumTriples c₂ ω
  sumTriples_smul : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (s : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    sumTriples (fun p q r => s * c p q r) ω = s • sumTriples c ω
  wedge1_mul_sumSingles : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (u c : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ b : Fin 5, c b • ExteriorAlgebra.ι A (ω b)) =
    (sumPairs (fun a b => u a * c b - u b * c a) ω).1
  wedge1_mul_sumPairs : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * (sumPairs c ω).1 =
    (sumTriples (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω).1
  ThetaForm_self : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5),
    ThetaForm z ω i i = 0
  ThetaForm_anticomm : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5),
    ThetaForm z ω j i = -ThetaForm z ω i j
  PhiForm_scale : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i : Fin 5),
    PhiForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i =
    (lam ^ (6 - wt5 i)) • PhiForm z ω i
  ThetaForm_scale : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i j : Fin 5),
    ThetaForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i j =
    (lam ^ (6 - wt5 i - wt5 j)) • ThetaForm z ω i j
  PhiForm_diag_scale : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (c : Fin 5 → A) (i : Fin 5),
    c i • PhiForm (fun s => c s * z s) (fun s => c s • ω s) i =
    (∏ s : Fin 5, c s) • PhiForm z ω i
  ThetaForm_diag_scale : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (c : Fin 5 → A) (i j : Fin 5),
    (c i * c j) • ThetaForm (fun s => c s * z s) (fun s => c s • ω s) i j =
    (∏ s : Fin 5, c s) • ThetaForm z ω i j

/-- Bundled Part 1B weighted exterior algebra gluing, cocycle, diff & vanishing identities (L2)–(L5). -/
structure Ext5DiffBundle.{u, v} : Prop where
  PhiForm_glue_identity : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5),
    (G j • PhiForm z ω i - G i • PhiForm z ω j).1 =
    (-(∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol3Form ω i j).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * (ThetaForm z ω i j).1
  PhiForm_glue : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
    (∑ m : Fin 5, (wt5 m : A) * z m * G m = 0) →
    (∑ s : Fin 5, G s • ω s = 0) → ∀ (i j : Fin 5),
    G j • PhiForm z ω i = G i • PhiForm z ω j
  ThetaForm_cocycle_identity : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j r : Fin 5),
    (G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j).1 =
    ((∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol2Form ω i j r).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * PsiForm z ω i j r
  ThetaForm_cocycle : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
    (∑ m : Fin 5, (wt5 m : A) * z m * G m = 0) →
    (∑ s : Fin 5, G s • ω s = 0) → ∀ (i j r : Fin 5),
    G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j = 0
  deRhamDiff_smul_ThetaForm : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (i j : Fin 5) (f : A) (fs : Fin 5 → A),
    KaehlerDifferential.D K A f = ∑ s : Fin 5, fs s • KaehlerDifferential.D K A (z s) →
    ((6 - wt5 i - wt5 j : ℕ) : A) * f + ∑ s : Fin 5, (wt5 s : A) * z s * fs s = 0 →
    deRhamDiff K A 2 (f • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
    fs j • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i -
      fs i • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j
  deRhamModule_four_eq_zero_of_three_gens : ∀ {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (e : Fin 3 → KaehlerDifferential K A),
    Submodule.span A (Set.range e) = ⊤ → ∀ (α : deRhamModule K A 4), α = 0

end WeightedExt5

end FptCechOmegaLift


