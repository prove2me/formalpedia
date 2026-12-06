-- Prove2me | solution 1 for MaskedLinx.proposition_3_1_diagonal_optimal_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:22:42.672178+00:00
-- url     : https://prove2.me/submissions/f4f40c12-b3e0-499a-851e-50a655bd267d

import Mathlib
import Definitions.hex_9e.hex_24.Def_MaskedLinx_linx
import Definitions.hex_e2.hex_39.Def_MaskedLinx_IsOptimalSolution
import Theorems.hex_4b.hex_f8.Thm_MaskedLinx_proposition_1_1_binary_optimal_scaling
namespace MaskedLinx

/-- **Proposition 3.1 (optimal scaling `γ̂ = 1/d_s²` for diagonal positive-definite `C`).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Proposition 3.1, p.8:
"For diagonal positive-definite matrix C := Diag{d₁,...,dₙ}, where d₁ ≥ ... ≥ dₙ > 0 and
0 < s < n, the scaling parameter γ̂ = 1/d_s² forces an optimal solution of (2) to lie in
{0,1}ⁿ. Therefore γ̂ is an optimal scaling parameter."

Two clauses: (a) some optimal solution of (2) at `γ = γ̂` lies in `{0,1}ⁿ`; (b) `γ̂` is an
optimal scaling parameter: `linx(C,s;γ̂) ≤ linx(C,s;γ)` for every `γ > 0`.

**Formalization Note.** Indices are `Fin n` (0-based), so the paper's `d_s` (the `s`-th largest
entry, 1-based) is `d ⟨s - 1, _⟩`; `d₁ ≥ ⋯ ≥ dₙ` is `Antitone d`. "An optimal solution" is read
existentially: when `d_s = d_{s+1}` non-binary optimal solutions also exist at `γ̂`. -/

theorem _root_.solution (n : ℕ) (d : Fin n → ℝ) (hd : Antitone d)
    (hpos : ∀ i, 0 < d i) (s : ℕ) (hs0 : 0 < s) (hsn : s < n) :
    (∃ xhat : Fin n → ℝ, (∀ i, xhat i = 0 ∨ xhat i = 1) ∧
      IsOptimalSolution (Matrix.diagonal d) s (1 / d ⟨s - 1, by omega⟩ ^ 2) xhat) ∧
    ∀ γ : ℝ, 0 < γ →
      linx (Matrix.diagonal d) s (1 / d ⟨s - 1, by omega⟩ ^ 2) ≤ linx (Matrix.diagonal d) s γ := by
  classical
  let j : Fin n := ⟨s-1, by omega⟩
  let g := 1 / d j ^ 2
  let x := fun i : Fin n => if i.val < s then (1:ℝ) else 0
  have xbin (i) : x i = 0 ∨ x i = 1 := by by_cases h : i.val<s <;> simp [x,h]
  have xf : x ∈ feasibleSet (Fin n) s := by
    refine ⟨?_,?_⟩
    · simp [x,Fin.card_filter_val_lt,min_eq_right hsn.le]
    · intro i; rcases xbin i with h|h <;> simp [h]
  have gpos : 0 < g := by dsimp [g]; positivity [hpos j]
  let a := fun i => d i ^ 2 / d j ^ 2
  let f := fun (y : Fin n → ℝ) i => a i * y i + (1 - y i)
  have apos (i) : 0 < a i := div_pos (sq_pos_of_pos (hpos i)) (sq_pos_of_pos (hpos j))
  have fp (y) (hy : y ∈ feasibleSet (Fin n) s) (i) : 0 < f y i := by
    have hyi := hy.2 i; dsimp only [f]; by_cases h : y i = 0
    · simp [h]
    · exact add_pos_of_pos_of_nonneg (mul_pos (apos i) (lt_of_le_of_ne hyi.1 (Ne.symm h))) (sub_nonneg.mpr hyi.2)
  have mat (y) : linxMatrix (Matrix.diagonal d) g y = Matrix.diagonal (f y) := by
    simp only [linxMatrix,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_smul,Matrix.diagonal_add]; congr 1; funext i; dsimp [a,g,f]; ring
  have value (y) (hy : y ∈ feasibleSet (Fin n) s) : linxObjective (Matrix.diagonal d) s g y = (((1/2:ℝ)*(Real.log (∏ i, f y i) - s * Real.log g):ℝ):EReal) := by
    have pd := Matrix.PosDef.diagonal (fp y hy); simp [linxObjective,mat,pd,Matrix.det_diagonal]
  have optimal : IsOptimalSolution (Matrix.diagonal d) s g x := by
    refine ⟨xf,?_⟩; intro y hy
    have bound (i) : f y i ≤ f x i := by
      obtain ⟨lo,hi⟩ := hy.2 i
      by_cases h : i.val < s
      · have dij := hd (show i ≤ j by change i.val ≤ s-1; omega)
        have h1 : 1 ≤ a i := (one_le_div (sq_pos_of_pos (hpos j))).mpr (pow_le_pow_left₀ (hpos j).le dij 2)
        simp [f,x,h]; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hi)]
      · have dij := hd (show j ≤ i by change s-1 ≤ i.val; omega)
        have h1 : a i ≤ 1 := (div_le_one (sq_pos_of_pos (hpos j))).mpr (pow_le_pow_left₀ (hpos i).le dij 2)
        simp [f,x,h]; nlinarith [mul_nonneg (sub_nonneg.mpr h1) lo]
    rw [value y hy,value x xf,EReal.coe_le_coe_iff]
    have hprod := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => (fp y hy i).le) (fun i _ => bound i)
    have hlog := Real.log_le_log (Finset.prod_pos (fun i _ => fp y hy i)) hprod
    linarith
  exact ⟨⟨x,xbin,optimal⟩,proposition_1_1_binary_optimal_scaling n _ (Matrix.posSemidef_diagonal_iff.mpr fun i => (hpos i).le) s g gpos x xbin optimal⟩

end MaskedLinx
