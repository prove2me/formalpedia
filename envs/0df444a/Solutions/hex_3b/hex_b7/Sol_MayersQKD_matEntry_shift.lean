-- Prove2me | solution 1 for MayersQKD.matEntry_shift
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:38:36.019171+00:00
-- url     : https://prove2.me/submissions/94c4af9e-89fd-492c-9f99-24ff925ec4c5

import Mathlib
import Definitions.hex_ad.hex_32.Def_MayersQKD_rhoX

open MayersQKD MayersBC InnerProductSpace
open scoped ComplexConjugate

private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma twice (a b : Bits N) : a + (a + b) = b := by
  funext i
  simp only [Pi.add_apply, ← add_assoc]
  have h (x : ZMod 2) : x + x = 0 := by revert x; decide
  rw [h,zero_add]

private abbrev Bit := ZMod 2
private noncomputable def χ (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

private lemma chiAdd (x y : Bit) : χ (x + y) = χ x * χ y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [χ, CharTwo.add_eq_zero]

private lemma chiStar (x : Bit) : star (χ x) = χ x := by unfold χ; split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chiDot (x y : ι → Bit) : χ (x ⬝ᵥ y) = ∏ i, χ (x i * y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chiAdd, ih]

private lemma changeBit (x y : Bit) (a t : Bool) (h : a ≠ t) :
    bb84Amp a x y = ∑ b : Bit,
      χ (b*x) * ((Real.sqrt 2 : ℂ)⁻¹ * bb84Amp t b y) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [h0,h1]
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    cases a <;> cases t <;> first | contradiction | (simp [bb84Amp, χ, show (1:Bit).val = 1 by rfl] <;> field_simp <;> ring_nf <;> norm_num [hs])

private lemma expandState (θ φ : Bases N) (h : ∀ i, φ i ≠ θ i) (a : Bits N) :
    bb84State φ a = ∑ b : Bits N, χ (b ⬝ᵥ a) •
      ((∏ _i : Fin N, (Real.sqrt 2 : ℂ)⁻¹) • bb84State θ b) := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, bb84State, WithLp.ofLp_toLp]
  conv_lhs =>
    enter [2,i]
    rw [changeBit _ _ _ _ (h i)]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, chiDot]

private lemma shiftState (θ : Bases N) (β b : Bits N) :
    shiftU θ β (bb84State θ b) = bb84State θ (β+b) := by
  rw [shiftU, _root_.sum_apply, Fintype.sum_eq_single b]
  · rw [rankOne_apply, orthoState, if_pos rfl, one_smul]
  · intro c hc
    rw [rankOne_apply, orthoState, if_neg hc, zero_smul]

private lemma eigen (θ φ : Bases N) (h : ∀ i, φ i ≠ θ i) (β a : Bits N) :
    shiftU θ β (bb84State φ a) = χ (β ⬝ᵥ a) • bb84State φ a := by
  rw [expandState θ φ h a, map_sum, Finset.smul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft β)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Equiv.coe_addLeft, map_smul, shiftState, twice, add_dotProduct, chiAdd, mul_smul]

private lemma selfAdj (θ : Bases N) (β : Bits N) :
    ContinuousLinearMap.adjoint (shiftU θ β) = shiftU θ β := by
  rw [shiftU, map_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft β)]
  apply Finset.sum_congr rfl
  intro b _
  rw [adjoint_rankOne]
  simp only [Equiv.coe_addLeft, twice]

theorem solution {N : ℕ} (θ θhat : Bases N) (hθ : ∀ i, θhat i ≠ θ i) (β : Bits N)
    (ρ : Photons N →L[ℂ] Photons N) (α α' : Bits N) :
    matEntry θhat (shiftU θ β * ρ * shiftU θ β) α α' =
      (-1 : ℂ) ^ ((α + α') ⬝ᵥ β).val * matEntry θhat ρ α α' := by
  have phase (x : Bit) : (-1:ℂ)^x.val = χ x := by
    rcases bitCases x with rfl | rfl <;> simp [χ,show (1:Bit).val = 1 by rfl]
  unfold matEntry
  change inner ℂ (bb84State θhat α) (shiftU θ β (ρ (shiftU θ β (bb84State θhat α')))) = _
  rw [
    ← ContinuousLinearMap.adjoint_inner_left, selfAdj, eigen θ θhat hθ, eigen θ θhat hθ,
    map_smul, inner_smul_left, inner_smul_right, phase, add_dotProduct, chiAdd,
    dotProduct_comm β α, dotProduct_comm β α']
  have realχ (x : Bit) : conj (χ x) = χ x := chiStar x
  rw [realχ, mul_assoc]
