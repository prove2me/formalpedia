-- Prove2me | solution 2 for HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_X2_cubed
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-17T02:51:19.185271+00:00
-- url     : https://prove2.me/submissions/5bd16b6a-ec2e-4ece-9929-1b38c2ed4998

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter
import Definitions.hex_53.hex_b8.Def_HodgeComputerCycleQ2DenomX2Cubed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module


-- Adapted from pageman, Prove2Me submission 1cd2ec4f-2bc7-4f9e-85e5-6676aee3530c (Apache 2.0).
-- Apply the separator directly to the character-constrained system.
set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
set_option allowUnsafeReducibility true in
attribute [reducible] HodgeComputer.CycleQ2.n
noncomputable section

/-- Exponent finsupp from a 6-list. -/
def expOf : List ℕ → Fin (n + 1) →₀ ℕ
  | [a, b, c, d, e, f] => Finsupp.equivFunOnFinite.symm ![a, b, c, d, e, f]
  | _ => 0

/-- Witness data: (support monomial exponent, integer weight Z). -/
def witnessData : List (List ℕ × ℤ) :=
  [([0, 1, 2, 4, 15, 0], 407682662400),
    ([0, 1, 10, 4, 5, 2], -137592898560),
    ([0, 2, 7, 2, 0, 11], -238876560),
    ([0, 2, 7, 2, 6, 5], -79625520),
    ([0, 2, 9, 2, 2, 7], 7644049920),
    ([0, 2, 9, 2, 8, 1], -22932149760),
    ([0, 2, 13, 2, 0, 5], 557378640),
    ([0, 2, 15, 2, 2, 1], 38220249600),
    ([0, 4, 11, 4, 0, 3], 1651114782720),
    ([0, 5, 2, 2, 1, 12], 127400832000),
    ([0, 5, 6, 2, 5, 4], 19906380),
    ([0, 8, 3, 2, 8, 1], -3822024960),
    ([0, 8, 7, 2, 0, 5], -238876560),
    ([1, 1, 11, 5, 3, 1], -550371594240),
    ([1, 2, 4, 3, 12, 0], 11466074880),
    ([1, 2, 4, 9, 6, 0], 3822024960),
    ([1, 2, 6, 3, 2, 8], -91728599040),
    ([1, 2, 6, 3, 8, 2], -91728599040),
    ([1, 2, 10, 3, 0, 6], -955506240),
    ([1, 2, 10, 3, 6, 0], -7644049920),
    ([1, 2, 12, 3, 2, 2], -91728599040),
    ([1, 5, 3, 3, 5, 5], -318502080),
    ([1, 5, 7, 3, 3, 3], 1100743188480),
    ([1, 5, 11, 3, 1, 1], 11466074880),
    ([1, 8, 4, 3, 6, 0], 3822024960),
    ([1, 8, 6, 3, 2, 2], -275185797120),
    ([1, 8, 10, 3, 0, 0], 23887656000),
    ([2, 1, 4, 6, 5, 4], 15482740),
    ([2, 2, 5, 4, 4, 5], -30576199680),
    ([2, 9, 0, 2, 3, 6], -7644049920),
    ([2, 9, 6, 2, 3, 0], 7644049920),
    ([3, 0, 2, 3, 2, 12], -57585176064),
    ([3, 0, 4, 3, 4, 8], 1320892379131),
    ([3, 1, 1, 1, 5, 11], 15482740),
    ([3, 3, 5, 3, 5, 3], -1105910),
    ([3, 4, 2, 1, 0, 12], 2261364768),
    ([4, 0, 7, 4, 4, 3], -5283567304704),
    ([4, 0, 11, 4, 2, 1], 55037159424),
    ([4, 1, 2, 2, 3, 10], -1751761440),
    ([4, 2, 1, 0, 0, 15], 45673978),
    ([4, 2, 3, 0, 2, 11], -53083536),
    ([4, 2, 3, 0, 8, 5], -31850064),
    ([4, 2, 5, 0, 4, 7], 6912),
    ([4, 2, 5, 0, 10, 1], 6912),
    ([4, 2, 7, 0, 0, 9], -1216498),
    ([4, 2, 7, 0, 6, 3], 331776),
    ([4, 2, 9, 0, 2, 5], 53083824),
    ([4, 2, 11, 0, 4, 1], 6912),
    ([4, 2, 13, 0, 0, 3], 1880050),
    ([4, 3, 0, 4, 3, 8], -91728599040),
    ([4, 3, 2, 4, 5, 4], 10121288320),
    ([4, 4, 5, 8, 0, 1], -4586429952),
    ([4, 4, 11, 2, 0, 1], 8026252416),
    ([4, 5, 4, 0, 3, 6], -1728),
    ([4, 5, 4, 0, 9, 0], -1728),
    ([4, 5, 6, 0, 5, 2], -82944),
    ([4, 5, 8, 0, 1, 4], -13270956),
    ([4, 5, 10, 0, 3, 0], -1728),
    ([4, 8, 3, 0, 2, 5], -31849776),
    ([4, 8, 5, 0, 4, 1], 20736),
    ([4, 8, 7, 0, 0, 3], 995328),
    ([4, 10, 5, 2, 0, 1], -4586429952),
    ([4, 11, 4, 0, 3, 0], -5184),
    ([6, 0, 7, 0, 4, 5], -7741370),
    ([6, 2, 1, 2, 0, 11], -62943973560),
    ([6, 3, 2, 0, 11, 0], -489358539540),
    ([6, 3, 2, 6, 5, 0], 489219194880),
    ([6, 3, 8, 0, 5, 0], 92896440),
    ([6, 7, 2, 4, 3, 0], 10192066560),
    ([8, 0, 5, 2, 2, 5], 1911012480),
    ([8, 1, 4, 0, 5, 4], -23224110),
    ([8, 4, 5, 0, 0, 5], 278689320),
    ([10, 5, 2, 0, 1, 4], -26541840),
    ([11, 4, 2, 3, 0, 2], -45864299520),
    ([12, 3, 2, 0, 5, 0], 92896440),
    ([13, 0, 2, 1, 2, 4], -159251040),
    ([15, 0, 2, 3, 2, 0], -7644049920),
    ([15, 4, 2, 1, 0, 0], -1114757280)]

/-- Separating functional Ψ(p) = Σ Z_i coeff(e_i, p). -/
def Psi (p : AmbientPoly n) : ℂ :=
  (witnessData.map (fun ez => (ez.2 : ℂ) * coeff (expOf ez.1) p)).sum

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

theorem expOf_inj {l l' : List ℕ} (hl : l.length = 6) (hl' : l'.length = 6)
    (h : expOf l = expOf l') : l = l' := by
  obtain ⟨a,b,c,d,e,f, rfl⟩ : ∃ a b c d e f, l = [a,b,c,d,e,f] := by
    match l, hl with
    | [a,b,c,d,e,f], _ => exact ⟨a,b,c,d,e,f, rfl⟩
  obtain ⟨a',b',c',d',e',f', rfl⟩ : ∃ a b c d e f, l' = [a,b,c,d,e,f] := by
    match l', hl' with
    | [a,b,c,d,e,f], _ => exact ⟨a,b,c,d,e,f, rfl⟩
  simp only [expOf] at h
  have h' : ![a,b,c,d,e,f] = ![a',b',c',d',e',f'] :=
    Finsupp.equivFunOnFinite.symm.injective h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  have h3 := congrFun h' 3
  have h4 := congrFun h' 4
  have h5 := congrFun h' 5
  simp at h0 h1 h2 h3 h4 h5
  simp [h0, h1, h2, h3, h4, h5]

theorem coeff_expOf_monomial (l l' : List ℕ) (hl : l.length = 6)
    (hl' : l'.length = 6) (c : ℂ) :
    coeff (expOf l) (monomial (expOf l') c) = if l = l' then c else 0 := by
  rw [coeff_monomial]
  by_cases h : l = l'
  · subst h; simp
  · have : expOf l ≠ expOf l' := fun he => h (expOf_inj hl hl' he)
    rw [if_neg (Ne.symm this), if_neg h]

theorem Psi_monomial (l : List ℕ) (hl : l.length = 6) (c : ℂ) :
    Psi (monomial (expOf l) c) =
      (witnessData.map (fun ez => if ez.1 = l then (ez.2 : ℂ) * c else 0)).sum := by
  unfold Psi
  congr 1
  apply List.map_congr_left
  intro ez hez
  have hlen : ez.1.length = 6 := by
    have hall : ∀ ez ∈ witnessData, ez.1.length = 6 := by decide
    exact hall ez hez
  rw [coeff_expOf_monomial ez.1 l hlen hl]
  by_cases h : ez.1 = l <;> simp [h]

theorem monomial_expOf (a b c d e f : ℕ) (k : ℂ) :
    monomial (expOf [a,b,c,d,e,f]) k =
      C k * (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d * X 4 ^ e * X 5 ^ f) := by
  show (monomial (Finsupp.equivFunOnFinite.symm ![a, b, c, d, e, f] :
        Fin 6 →₀ ℕ) k : AmbientPoly 5) =
    ((C k * (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d * X 4 ^ e * X 5 ^ f)) :
      AmbientPoly 5)
  simp [monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_six]

theorem Psi_add (p q : AmbientPoly n) : Psi (p + q) = Psi p + Psi q := by
  simp [Psi, coeff_add, mul_add, List.sum_map_add]

theorem sum_map_neg' {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

theorem Psi_neg (p : AmbientPoly n) : Psi (-p) = -Psi p := by
  simp only [Psi, coeff_neg, mul_neg]
  exact sum_map_neg' witnessData _

theorem Psi_sub (p q : AmbientPoly n) : Psi (p - q) = Psi p - Psi q := by
  rw [sub_eq_add_neg, Psi_add, Psi_neg, sub_eq_add_neg]

theorem Psi_smul (c : ℂ) (p : AmbientPoly n) : Psi (c • p) = c * Psi p := by
  simp only [Psi, coeff_smul, smul_eq_mul]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ez _
  ring

theorem Psi_gradedInhomogeneous :
    Psi (gradedInhomogeneous denomX2Cubed) = 45864299520 := by
  have h : gradedInhomogeneous denomX2Cubed =
      monomial (expOf [6,2,9,2,2,1]) 9 +
      monomial (expOf [1,2,12,3,2,2]) (-(1/2 : ℂ)) := by
    rw [monomial_expOf, monomial_expOf]
    show (((-1) * ((X 2 ^ 3) ^ 2 *
          (C (-9 : ℂ) * X 0 ^ 6 * X 1 ^ 2 * X 2 ^ 3 * X 3 ^ 2 * X 4 ^ 2 * X 5 +
            C (2⁻¹ : ℂ) * X 0 * X 1 ^ 2 * X 2 ^ 6 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2))) :
        AmbientPoly n) =
      ((C 9 * (X 0 ^ 6 * X 1 ^ 2 * X 2 ^ 9 * X 3 ^ 2 * X 4 ^ 2 * X 5 ^ 1) +
      C (-(1/2 : ℂ)) * (X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 12 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2)) :
        AmbientPoly n)
    simp only [C_neg, one_div]
    ring
  rw [h, Psi_add, Psi_monomial _ (by norm_num), Psi_monomial _ (by norm_num)]
  norm_num [witnessData]

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

theorem expOf_add (a b c d e f a' b' c' d' e' f' : ℕ) :
    expOf [a,b,c,d,e,f] + expOf [a',b',c',d',e',f'] =
      expOf [a+a', b+b', c+c', d+d', e+e', f+f'] := by
  ext i
  fin_cases i <;> simp [expOf]

theorem monomial_expOf_mul (l l' : List ℕ) (hl : l.length = 6)
    (hl' : l'.length = 6) (x y : ℂ) :
    monomial (expOf l) x * monomial (expOf l') y =
      monomial (expOf (List.zipWith (· + ·) l l')) (x * y) := by
  rw [monomial_mul]
  congr 1
  · obtain ⟨a,b,c,d,e,f, rfl⟩ : ∃ a b c d e f, l = [a,b,c,d,e,f] := by
      match l, hl with
      | [a,b,c,d,e,f], _ => exact ⟨a,b,c,d,e,f, rfl⟩
    obtain ⟨a',b',c',d',e',f', rfl⟩ : ∃ a b c d e f, l' = [a,b,c,d,e,f] := by
      match l', hl' with
      | [a,b,c,d,e,f], _ => exact ⟨a,b,c,d,e,f, rfl⟩
    simp [expOf_add]
theorem monomial_expOf6 (a b c d e f : ℕ) (k : ℂ) :
    monomial (expOf [a,b,c,d,e,f]) k =
      C k * ((X (0 : Fin 6)) ^ a * (X (1 : Fin 6)) ^ b * (X (2 : Fin 6)) ^ c *
        (X (3 : Fin 6)) ^ d * (X (4 : Fin 6)) ^ e * (X (5 : Fin 6)) ^ f) := by
  show (monomial (Finsupp.equivFunOnFinite.symm ![a, b, c, d, e, f] :
        Fin 6 →₀ ℕ) k : AmbientPoly 5) =
    ((C k * ((X (0 : Fin 6)) ^ a * (X (1 : Fin 6)) ^ b * (X (2 : Fin 6)) ^ c *
        (X (3 : Fin 6)) ^ d * (X (4 : Fin 6)) ^ e * (X (5 : Fin 6)) ^ f)) :
      AmbientPoly 5)
  simp [monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_six]

set_option maxHeartbeats 3200000 in
theorem F_monomial_sum :
    (F : AmbientPoly n) =
      monomial (expOf [0, 0, 0, 0, 0, 6]) 1 +
      monomial (expOf [0, 0, 0, 0, 6, 0]) 1 +
      monomial (expOf [0, 0, 0, 6, 0, 0]) 1 +
      monomial (expOf [0, 0, 6, 0, 0, 0]) 1 +
      monomial (expOf [0, 3, 1, 0, 1, 1]) (1/2 : ℂ) +
      monomial (expOf [0, 6, 0, 0, 0, 0]) 1 +
      monomial (expOf [1, 0, 3, 1, 0, 1]) (1/2 : ℂ) +
      monomial (expOf [3, 1, 0, 1, 1, 0]) (1/2 : ℂ) +
      monomial (expOf [6, 0, 0, 0, 0, 0]) 1 := by
  rw [monomial_expOf6, monomial_expOf6, monomial_expOf6, monomial_expOf6,
    monomial_expOf6, monomial_expOf6, monomial_expOf6, monomial_expOf6,
    monomial_expOf6]
  unfold HodgeComputer.CycleQ2.F
  simp only [map_one, mul_one, one_div]
  ring

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
theorem expOf_sub_single_0 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] - Finsupp.single 0 1 =
      expOf [a-1,b,c,d,e,f] := by
  show (expOf [a,b,c,d,e,f] - Finsupp.single 0 1 : Fin 6 →₀ ℕ) =
    expOf [a-1,b,c,d,e,f]
  ext i
  fin_cases i <;> simp [expOf]

theorem expOf_sub_single_1 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] - Finsupp.single 1 1 =
      expOf [a,b-1,c,d,e,f] := by
  show (expOf [a,b,c,d,e,f] - Finsupp.single 1 1 : Fin 6 →₀ ℕ) =
    expOf [a,b-1,c,d,e,f]
  ext i
  fin_cases i <;> simp [expOf]

theorem expOf_sub_single_2 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] - Finsupp.single 2 1 =
      expOf [a,b,c-1,d,e,f] := by
  show (expOf [a,b,c,d,e,f] - Finsupp.single 2 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c-1,d,e,f]
  ext i
  fin_cases i <;> simp [expOf]

theorem expOf_sub_single_3 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] - Finsupp.single 3 1 =
      expOf [a,b,c,d-1,e,f] := by
  show (expOf [a,b,c,d,e,f] - Finsupp.single 3 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c,d-1,e,f]
  ext i
  fin_cases i <;> simp [expOf]

theorem expOf_sub_single_4 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] - Finsupp.single 4 1 =
      expOf [a,b,c,d,e-1,f] := by
  show (expOf [a,b,c,d,e,f] - Finsupp.single 4 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c,d,e-1,f]
  ext i
  fin_cases i <;> simp [expOf]

theorem expOf_sub_single_5 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] - Finsupp.single 5 1 =
      expOf [a,b,c,d,e,f-1] := by
  show (expOf [a,b,c,d,e,f] - Finsupp.single 5 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c,d,e,f-1]
  ext i
  fin_cases i <;> simp [expOf]


theorem monomial_eq_smul (e : Fin (n+1) →₀ ℕ) (c : ℂ) (_hc : c ≠ 1) :
    monomial e c = c • monomial e 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem denomX2Cubed_monomial :
    denomX2Cubed = monomial (expOf [0,0,3,0,0,0]) 1 := by
  rw [monomial_expOf6]
  simp [denomX2Cubed]

theorem expOf_apply_0 (a b c d e f : ℕ) :
    (expOf [a,b,c,d,e,f]) 0 = a := by simp [expOf]
theorem expOf_apply_1 (a b c d e f : ℕ) :
    (expOf [a,b,c,d,e,f]) 1 = b := by simp [expOf]
theorem expOf_apply_2 (a b c d e f : ℕ) :
    (expOf [a,b,c,d,e,f]) 2 = c := by simp [expOf]
theorem expOf_apply_3 (a b c d e f : ℕ) :
    (expOf [a,b,c,d,e,f]) 3 = d := by simp [expOf]
theorem expOf_apply_4 (a b c d e f : ℕ) :
    (expOf [a,b,c,d,e,f]) 4 = e := by simp [expOf]
theorem expOf_apply_5 (a b c d e f : ℕ) :
    (expOf [a,b,c,d,e,f]) 5 = f := by simp [expOf]

set_option maxHeartbeats 3200000 in
theorem pderiv_F_0_sum :
    pderiv 0 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 3, 1, 0, 1]) (1/2 : ℂ) +
      monomial (expOf [2, 1, 0, 1, 1, 0]) (3/2 : ℂ) +
      monomial (expOf [5, 0, 0, 0, 0, 0]) 6 := by
  rw [F_monomial_sum]
  simp [map_add, pderiv_monomial, expOf_sub_single_0, expOf_sub_single_1,
    expOf_sub_single_2, expOf_sub_single_3, expOf_sub_single_4,
    expOf_sub_single_5, expOf_apply_0, expOf_apply_1, expOf_apply_2,
    expOf_apply_3, expOf_apply_4, expOf_apply_5]
  norm_num

set_option maxHeartbeats 3200000 in
theorem pderiv_F_1_sum :
    pderiv 1 (F : AmbientPoly n) =
      monomial (expOf [0, 2, 1, 0, 1, 1]) (3/2 : ℂ) +
      monomial (expOf [0, 5, 0, 0, 0, 0]) 6 +
      monomial (expOf [3, 0, 0, 1, 1, 0]) (1/2 : ℂ) := by
  rw [F_monomial_sum]
  simp [map_add, pderiv_monomial, expOf_sub_single_0, expOf_sub_single_1,
    expOf_sub_single_2, expOf_sub_single_3, expOf_sub_single_4,
    expOf_sub_single_5, expOf_apply_0, expOf_apply_1, expOf_apply_2,
    expOf_apply_3, expOf_apply_4, expOf_apply_5]
  norm_num

set_option maxHeartbeats 3200000 in
theorem pderiv_F_2_sum :
    pderiv 2 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 5, 0, 0, 0]) 6 +
      monomial (expOf [0, 3, 0, 0, 1, 1]) (1/2 : ℂ) +
      monomial (expOf [1, 0, 2, 1, 0, 1]) (3/2 : ℂ) := by
  rw [F_monomial_sum]
  simp [map_add, pderiv_monomial, expOf_sub_single_0, expOf_sub_single_1,
    expOf_sub_single_2, expOf_sub_single_3, expOf_sub_single_4,
    expOf_sub_single_5, expOf_apply_0, expOf_apply_1, expOf_apply_2,
    expOf_apply_3, expOf_apply_4, expOf_apply_5]
  norm_num

set_option maxHeartbeats 3200000 in
theorem pderiv_F_3_sum :
    pderiv 3 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 0, 5, 0, 0]) 6 +
      monomial (expOf [1, 0, 3, 0, 0, 1]) (1/2 : ℂ) +
      monomial (expOf [3, 1, 0, 0, 1, 0]) (1/2 : ℂ) := by
  rw [F_monomial_sum]
  simp [map_add, pderiv_monomial, expOf_sub_single_0, expOf_sub_single_1,
    expOf_sub_single_2, expOf_sub_single_3, expOf_sub_single_4,
    expOf_sub_single_5, expOf_apply_0, expOf_apply_1, expOf_apply_2,
    expOf_apply_3, expOf_apply_4, expOf_apply_5]

set_option maxHeartbeats 3200000 in
theorem pderiv_F_4_sum :
    pderiv 4 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 0, 0, 5, 0]) 6 +
      monomial (expOf [0, 3, 1, 0, 0, 1]) (1/2 : ℂ) +
      monomial (expOf [3, 1, 0, 1, 0, 0]) (1/2 : ℂ) := by
  rw [F_monomial_sum]
  simp [map_add, pderiv_monomial, expOf_sub_single_0, expOf_sub_single_1,
    expOf_sub_single_2, expOf_sub_single_3, expOf_sub_single_4,
    expOf_sub_single_5, expOf_apply_0, expOf_apply_1, expOf_apply_2,
    expOf_apply_3, expOf_apply_4, expOf_apply_5]

set_option maxHeartbeats 3200000 in
theorem pderiv_F_5_sum :
    pderiv 5 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 0, 0, 0, 5]) 6 +
      monomial (expOf [0, 3, 1, 0, 1, 0]) (1/2 : ℂ) +
      monomial (expOf [1, 0, 3, 1, 0, 0]) (1/2 : ℂ) := by
  rw [F_monomial_sum]
  simp [map_add, pderiv_monomial, expOf_sub_single_0, expOf_sub_single_1,
    expOf_sub_single_2, expOf_sub_single_3, expOf_sub_single_4,
    expOf_sub_single_5, expOf_apply_0, expOf_apply_1, expOf_apply_2,
    expOf_apply_3, expOf_apply_4, expOf_apply_5]

set_option maxHeartbeats 3200000 in
theorem H_sum :
    (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed =
      monomial (expOf [0, 0, 9, 2, 0, 2]) (1/4 : ℂ) +
      monomial (expOf [2, 1, 6, 2, 1, 1]) (3/2 : ℂ) +
      monomial (expOf [4, 2, 3, 2, 2, 0]) (9/4 : ℂ) +
      monomial (expOf [5, 0, 6, 1, 0, 1]) 6 +
      monomial (expOf [7, 1, 3, 1, 1, 0]) 18 +
      monomial (expOf [10, 0, 3, 0, 0, 0]) 36 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) = pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_0_sum]
  rw [denomX2Cubed_monomial]
  norm_num [pow_two, add_mul, mul_add, monomial_mul, expOf_add]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem H2_0_sum :
    NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
        pderiv 1 (F : AmbientPoly n) =
      monomial (expOf [0, 2, 7, 1, 1, 2]) (3/4 : ℂ) +
      monomial (expOf [0, 5, 6, 1, 0, 1]) 3 +
      monomial (expOf [2, 3, 4, 1, 2, 1]) (9/4 : ℂ) +
      monomial (expOf [2, 6, 3, 1, 1, 0]) 9 +
      monomial (expOf [3, 0, 6, 2, 1, 1]) (1/4 : ℂ) +
      monomial (expOf [5, 1, 3, 2, 2, 0]) (3/4 : ℂ) +
      monomial (expOf [5, 2, 4, 0, 1, 1]) 9 +
      monomial (expOf [5, 5, 3, 0, 0, 0]) 36 +
      monomial (expOf [8, 0, 3, 1, 1, 0]) 3 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) = pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_0_sum, pderiv_F_1_sum]
  rw [denomX2Cubed_monomial]
  norm_num [pow_two, add_mul, mul_add, monomial_mul, expOf_add]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem C_0_sum :
    pderiv 1 (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
      NormalChart.normal (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 1 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 1 denomX2Cubed) =
      monomial (expOf [1, 3, 4, 1, 2, 1]) (9/2 : ℂ) +
      monomial (expOf [1, 6, 3, 1, 1, 0]) 18 +
      monomial (expOf [2, 0, 6, 2, 1, 1]) (-3/4 : ℂ) +
      monomial (expOf [4, 1, 3, 2, 2, 0]) (-3/4 : ℂ) +
      monomial (expOf [4, 2, 4, 0, 1, 1]) 45 +
      monomial (expOf [4, 5, 3, 0, 0, 0]) 180 +
      monomial (expOf [7, 0, 3, 1, 1, 0]) 6 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) =
      pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_1_sum, pderiv_F_0_sum, denomX2Cubed_monomial]
  simp [map_add, pderiv_monomial, expOf_sub_single_0,
    expOf_sub_single_1, expOf_sub_single_2, expOf_sub_single_3,
    expOf_sub_single_4, expOf_sub_single_5, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5, add_mul,
    mul_add, sub_mul, monomial_mul, expOf_add]
  norm_num
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem H2_1_sum :
    NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
        pderiv 2 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 11, 1, 0, 1]) 3 +
      monomial (expOf [0, 3, 6, 1, 1, 2]) (1/4 : ℂ) +
      monomial (expOf [1, 0, 8, 2, 0, 2]) (3/4 : ℂ) +
      monomial (expOf [2, 1, 8, 1, 1, 0]) 9 +
      monomial (expOf [2, 4, 3, 1, 2, 1]) (3/4 : ℂ) +
      monomial (expOf [3, 1, 5, 2, 1, 1]) (9/4 : ℂ) +
      monomial (expOf [5, 0, 8, 0, 0, 0]) 36 +
      monomial (expOf [5, 3, 3, 0, 1, 1]) 3 +
      monomial (expOf [6, 0, 5, 1, 0, 1]) 9 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) = pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_0_sum, pderiv_F_2_sum]
  rw [denomX2Cubed_monomial]
  norm_num [pow_two, add_mul, mul_add, monomial_mul, expOf_add]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem C_1_sum :
    pderiv 2 (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
      NormalChart.normal (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 2 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 2 denomX2Cubed) =
      monomial (expOf [0, 0, 8, 2, 0, 2]) (-3/2 : ℂ) +
      monomial (expOf [1, 1, 8, 1, 1, 0]) 18 +
      monomial (expOf [1, 4, 3, 1, 2, 1]) (3/2 : ℂ) +
      monomial (expOf [2, 1, 5, 2, 1, 1]) (-9/4 : ℂ) +
      monomial (expOf [4, 0, 8, 0, 0, 0]) 180 +
      monomial (expOf [4, 2, 2, 2, 2, 0]) (-27/4 : ℂ) +
      monomial (expOf [4, 3, 3, 0, 1, 1]) 15 +
      monomial (expOf [5, 0, 5, 1, 0, 1]) 18 +
      monomial (expOf [7, 1, 2, 1, 1, 0]) (-54 : ℂ) +
      monomial (expOf [10, 0, 2, 0, 0, 0]) (-108 : ℂ) := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) =
      pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_2_sum, pderiv_F_0_sum, denomX2Cubed_monomial]
  simp [map_add, pderiv_monomial, expOf_sub_single_0,
    expOf_sub_single_1, expOf_sub_single_2, expOf_sub_single_3,
    expOf_sub_single_4, expOf_sub_single_5, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5, add_mul,
    mul_add, sub_mul, monomial_mul, expOf_add]
  norm_num
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem H2_2_sum :
    NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
        pderiv 3 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 6, 6, 0, 1]) 3 +
      monomial (expOf [1, 0, 9, 1, 0, 2]) (1/4 : ℂ) +
      monomial (expOf [2, 1, 3, 6, 1, 0]) 9 +
      monomial (expOf [3, 1, 6, 1, 1, 1]) 1 +
      monomial (expOf [5, 0, 3, 5, 0, 0]) 36 +
      monomial (expOf [5, 2, 3, 1, 2, 0]) (3/4 : ℂ) +
      monomial (expOf [6, 0, 6, 0, 0, 1]) 3 +
      monomial (expOf [8, 1, 3, 0, 1, 0]) 3 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) = pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_0_sum, pderiv_F_3_sum]
  rw [denomX2Cubed_monomial]
  norm_num [pow_two, add_mul, mul_add, monomial_mul, expOf_add]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem C_2_sum :
    pderiv 3 (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
      NormalChart.normal (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 3 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 3 denomX2Cubed) =
      monomial (expOf [0, 0, 9, 1, 0, 2]) (-1/4 : ℂ) +
      monomial (expOf [1, 1, 3, 6, 1, 0]) 18 +
      monomial (expOf [4, 0, 3, 5, 0, 0]) 180 +
      monomial (expOf [4, 2, 3, 1, 2, 0]) (-3/4 : ℂ) +
      monomial (expOf [5, 0, 6, 0, 0, 1]) 12 +
      monomial (expOf [7, 1, 3, 0, 1, 0]) 6 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) =
      pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_3_sum, pderiv_F_0_sum, denomX2Cubed_monomial]
  simp [map_add, pderiv_monomial, expOf_sub_single_0,
    expOf_sub_single_1, expOf_sub_single_2, expOf_sub_single_3,
    expOf_sub_single_4, expOf_sub_single_5, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5, add_mul,
    mul_add, sub_mul, monomial_mul, expOf_add]
  norm_num
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem H2_3_sum :
    NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
        pderiv 4 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 6, 1, 5, 1]) 3 +
      monomial (expOf [0, 3, 7, 1, 0, 2]) (1/4 : ℂ) +
      monomial (expOf [2, 1, 3, 1, 6, 0]) 9 +
      monomial (expOf [2, 4, 4, 1, 1, 1]) (3/4 : ℂ) +
      monomial (expOf [3, 1, 6, 2, 0, 1]) (1/4 : ℂ) +
      monomial (expOf [5, 0, 3, 0, 5, 0]) 36 +
      monomial (expOf [5, 2, 3, 2, 1, 0]) (3/4 : ℂ) +
      monomial (expOf [5, 3, 4, 0, 0, 1]) 3 +
      monomial (expOf [8, 1, 3, 1, 0, 0]) 3 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) = pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_0_sum, pderiv_F_4_sum]
  rw [denomX2Cubed_monomial]
  norm_num [pow_two, add_mul, mul_add, monomial_mul, expOf_add]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem C_3_sum :
    pderiv 4 (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
      NormalChart.normal (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 4 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 4 denomX2Cubed) =
      monomial (expOf [1, 1, 3, 1, 6, 0]) 18 +
      monomial (expOf [1, 4, 4, 1, 1, 1]) (3/2 : ℂ) +
      monomial (expOf [2, 1, 6, 2, 0, 1]) (-3/4 : ℂ) +
      monomial (expOf [4, 0, 3, 0, 5, 0]) 180 +
      monomial (expOf [4, 2, 3, 2, 1, 0]) (-3/4 : ℂ) +
      monomial (expOf [4, 3, 4, 0, 0, 1]) 15 +
      monomial (expOf [7, 1, 3, 1, 0, 0]) 6 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) =
      pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_4_sum, pderiv_F_0_sum, denomX2Cubed_monomial]
  simp [map_add, pderiv_monomial, expOf_sub_single_0,
    expOf_sub_single_1, expOf_sub_single_2, expOf_sub_single_3,
    expOf_sub_single_4, expOf_sub_single_5, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5, add_mul,
    mul_add, sub_mul, monomial_mul, expOf_add]
  norm_num
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem H2_4_sum :
    NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
        pderiv 5 (F : AmbientPoly n) =
      monomial (expOf [0, 0, 6, 1, 0, 6]) 3 +
      monomial (expOf [0, 3, 7, 1, 1, 1]) (1/4 : ℂ) +
      monomial (expOf [1, 0, 9, 2, 0, 1]) (1/4 : ℂ) +
      monomial (expOf [2, 1, 3, 1, 1, 5]) 9 +
      monomial (expOf [2, 4, 4, 1, 2, 0]) (3/4 : ℂ) +
      monomial (expOf [3, 1, 6, 2, 1, 0]) (3/4 : ℂ) +
      monomial (expOf [5, 0, 3, 0, 0, 5]) 36 +
      monomial (expOf [5, 3, 4, 0, 1, 0]) 3 +
      monomial (expOf [6, 0, 6, 1, 0, 0]) 3 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) = pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_0_sum, pderiv_F_5_sum]
  rw [denomX2Cubed_monomial]
  norm_num [pow_two, add_mul, mul_add, monomial_mul, expOf_add]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem C_4_sum :
    pderiv 5 (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
      NormalChart.normal (F : AmbientPoly n) *
        (denomX2Cubed * pderiv 5 (NormalChart.normal (F : AmbientPoly n)) +
          NormalChart.normal (F : AmbientPoly n) * pderiv 5 denomX2Cubed) =
      monomial (expOf [0, 0, 9, 2, 0, 1]) (-1/4 : ℂ) +
      monomial (expOf [1, 1, 3, 1, 1, 5]) 18 +
      monomial (expOf [1, 4, 4, 1, 2, 0]) (3/2 : ℂ) +
      monomial (expOf [2, 1, 6, 2, 1, 0]) (3/4 : ℂ) +
      monomial (expOf [4, 0, 3, 0, 0, 5]) 180 +
      monomial (expOf [4, 3, 4, 0, 1, 0]) 15 +
      monomial (expOf [5, 0, 6, 1, 0, 0]) 12 := by
  have hnorm : NormalChart.normal (F : AmbientPoly n) =
      pderiv 0 (F : AmbientPoly n) := rfl
  rw [hnorm, pderiv_F_5_sum, pderiv_F_0_sum, denomX2Cubed_monomial]
  simp [map_add, pderiv_monomial, expOf_sub_single_0,
    expOf_sub_single_1, expOf_sub_single_2, expOf_sub_single_3,
    expOf_sub_single_4, expOf_sub_single_5, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5, add_mul,
    mul_add, sub_mul, monomial_mul, expOf_add]
  norm_num
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option maxHeartbeats 3200000 in
theorem F2_sum :
    (F : AmbientPoly n) ^ 2 =
      monomial (expOf [0, 0, 0, 0, 0, 12]) 1 +
      monomial (expOf [0, 0, 0, 0, 6, 6]) 2 +
      monomial (expOf [0, 0, 0, 0, 12, 0]) 1 +
      monomial (expOf [0, 0, 0, 6, 0, 6]) 2 +
      monomial (expOf [0, 0, 0, 6, 6, 0]) 2 +
      monomial (expOf [0, 0, 0, 12, 0, 0]) 1 +
      monomial (expOf [0, 0, 6, 0, 0, 6]) 2 +
      monomial (expOf [0, 0, 6, 0, 6, 0]) 2 +
      monomial (expOf [0, 0, 6, 6, 0, 0]) 2 +
      monomial (expOf [0, 0, 12, 0, 0, 0]) 1 +
      monomial (expOf [0, 3, 1, 0, 1, 7]) 1 +
      monomial (expOf [0, 3, 1, 0, 7, 1]) 1 +
      monomial (expOf [0, 3, 1, 6, 1, 1]) 1 +
      monomial (expOf [0, 3, 7, 0, 1, 1]) 1 +
      monomial (expOf [0, 6, 0, 0, 0, 6]) 2 +
      monomial (expOf [0, 6, 0, 0, 6, 0]) 2 +
      monomial (expOf [0, 6, 0, 6, 0, 0]) 2 +
      monomial (expOf [0, 6, 2, 0, 2, 2]) (1/4 : ℂ) +
      monomial (expOf [0, 6, 6, 0, 0, 0]) 2 +
      monomial (expOf [0, 9, 1, 0, 1, 1]) 1 +
      monomial (expOf [0, 12, 0, 0, 0, 0]) 1 +
      monomial (expOf [1, 0, 3, 1, 0, 7]) 1 +
      monomial (expOf [1, 0, 3, 1, 6, 1]) 1 +
      monomial (expOf [1, 0, 3, 7, 0, 1]) 1 +
      monomial (expOf [1, 0, 9, 1, 0, 1]) 1 +
      monomial (expOf [1, 3, 4, 1, 1, 2]) (1/2 : ℂ) +
      monomial (expOf [1, 6, 3, 1, 0, 1]) 1 +
      monomial (expOf [2, 0, 6, 2, 0, 2]) (1/4 : ℂ) +
      monomial (expOf [3, 1, 0, 1, 1, 6]) 1 +
      monomial (expOf [3, 1, 0, 1, 7, 0]) 1 +
      monomial (expOf [3, 1, 0, 7, 1, 0]) 1 +
      monomial (expOf [3, 1, 6, 1, 1, 0]) 1 +
      monomial (expOf [3, 4, 1, 1, 2, 1]) (1/2 : ℂ) +
      monomial (expOf [3, 7, 0, 1, 1, 0]) 1 +
      monomial (expOf [4, 1, 3, 2, 1, 1]) (1/2 : ℂ) +
      monomial (expOf [6, 0, 0, 0, 0, 6]) 2 +
      monomial (expOf [6, 0, 0, 0, 6, 0]) 2 +
      monomial (expOf [6, 0, 0, 6, 0, 0]) 2 +
      monomial (expOf [6, 0, 6, 0, 0, 0]) 2 +
      monomial (expOf [6, 2, 0, 2, 2, 0]) (1/4 : ℂ) +
      monomial (expOf [6, 3, 1, 0, 1, 1]) 1 +
      monomial (expOf [6, 6, 0, 0, 0, 0]) 2 +
      monomial (expOf [7, 0, 3, 1, 0, 1]) 1 +
      monomial (expOf [9, 1, 0, 1, 1, 0]) 1 +
      monomial (expOf [12, 0, 0, 0, 0, 0]) 1 := by
  rw [F_monomial_sum]
  norm_num [add_mul, mul_add, monomial_mul, expOf_add, pow_two]
  simp (disch := norm_num) only [monomial_eq_smul]
  module

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

theorem expOf_sub (a b c d e f a' b' c' d' e' f' : ℕ) :
    expOf [a,b,c,d,e,f] - expOf [a',b',c',d',e',f'] =
      expOf [a-a', b-b', c-c', d-d', e-e', f-f'] := by
  ext i
  fin_cases i <;> simp [expOf, Finsupp.sub_apply]

theorem expOf_le_iff (a b c d e f a' b' c' d' e' f' : ℕ) :
    expOf [a,b,c,d,e,f] ≤ expOf [a',b',c',d',e',f'] ↔
      a ≤ a' ∧ b ≤ b' ∧ c ≤ c' ∧ d ≤ d' ∧ e ≤ e' ∧ f ≤ f' := by
  constructor
  · intro h
    refine ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩ <;> simp [expOf] at h ⊢ <;> exact h
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩ i
    fin_cases i <;> simp [expOf] <;> assumption

set_option maxHeartbeats 3200000 in
theorem chartDivergence_single (j : Fin 5) (p : AmbientPoly n) :
    chartDivergence denomX2Cubed (Pi.single j p) =
      (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed *
          pderiv j.succ p -
        NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
          pderiv j.succ (F : AmbientPoly n) * pderiv 0 p +
        (pderiv j.succ (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
          NormalChart.normal (F : AmbientPoly n) *
            (denomX2Cubed * pderiv j.succ (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) *
                pderiv j.succ denomX2Cubed)) * p := by
  unfold chartDivergence
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_apply]
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

theorem expOf_add_single_0 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] + Finsupp.single 0 1 =
      expOf [a+1,b,c,d,e,f] := by
  show (expOf [a,b,c,d,e,f] + Finsupp.single 0 1 : Fin 6 →₀ ℕ) =
    expOf [a+1,b,c,d,e,f]
  ext i
  fin_cases i <;> simp [expOf]
theorem expOf_add_single_1 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] + Finsupp.single 1 1 =
      expOf [a,b+1,c,d,e,f] := by
  show (expOf [a,b,c,d,e,f] + Finsupp.single 1 1 : Fin 6 →₀ ℕ) =
    expOf [a,b+1,c,d,e,f]
  ext i
  fin_cases i <;> simp [expOf]
theorem expOf_add_single_2 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] + Finsupp.single 2 1 =
      expOf [a,b,c+1,d,e,f] := by
  show (expOf [a,b,c,d,e,f] + Finsupp.single 2 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c+1,d,e,f]
  ext i
  fin_cases i <;> simp [expOf]
theorem expOf_add_single_3 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] + Finsupp.single 3 1 =
      expOf [a,b,c,d+1,e,f] := by
  show (expOf [a,b,c,d,e,f] + Finsupp.single 3 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c,d+1,e,f]
  ext i
  fin_cases i <;> simp [expOf]
theorem expOf_add_single_4 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] + Finsupp.single 4 1 =
      expOf [a,b,c,d,e+1,f] := by
  show (expOf [a,b,c,d,e,f] + Finsupp.single 4 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c,d,e+1,f]
  ext i
  fin_cases i <;> simp [expOf]
theorem expOf_add_single_5 (a b c d e f : ℕ) :
    expOf [a,b,c,d,e,f] + Finsupp.single 5 1 =
      expOf [a,b,c,d,e,f+1] := by
  show (expOf [a,b,c,d,e,f] + Finsupp.single 5 1 : Fin 6 →₀ ℕ) =
    expOf [a,b,c,d,e,f+1]
  ext i
  fin_cases i <;> simp [expOf]

theorem chartDivergence_single_0 (p : AmbientPoly n) :
    chartDivergence denomX2Cubed (Pi.single 0 p) =
      (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed *
          pderiv 1 p -
        NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
          pderiv 1 (F : AmbientPoly n) * pderiv 0 p +
        (pderiv 1 (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
          NormalChart.normal (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 1 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) *
                pderiv 1 denomX2Cubed)) * p :=
  chartDivergence_single 0 p

theorem chartDivergence_single_1 (p : AmbientPoly n) :
    chartDivergence denomX2Cubed (Pi.single 1 p) =
      (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed *
          pderiv 2 p -
        NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
          pderiv 2 (F : AmbientPoly n) * pderiv 0 p +
        (pderiv 2 (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
          NormalChart.normal (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 2 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) *
                pderiv 2 denomX2Cubed)) * p :=
  chartDivergence_single 1 p

theorem chartDivergence_single_2 (p : AmbientPoly n) :
    chartDivergence denomX2Cubed (Pi.single 2 p) =
      (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed *
          pderiv 3 p -
        NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
          pderiv 3 (F : AmbientPoly n) * pderiv 0 p +
        (pderiv 3 (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
          NormalChart.normal (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 3 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) *
                pderiv 3 denomX2Cubed)) * p :=
  chartDivergence_single 2 p

theorem chartDivergence_single_3 (p : AmbientPoly n) :
    chartDivergence denomX2Cubed (Pi.single 3 p) =
      (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed *
          pderiv 4 p -
        NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
          pderiv 4 (F : AmbientPoly n) * pderiv 0 p +
        (pderiv 4 (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
          NormalChart.normal (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 4 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) *
                pderiv 4 denomX2Cubed)) * p :=
  chartDivergence_single 3 p

theorem chartDivergence_single_4 (p : AmbientPoly n) :
    chartDivergence denomX2Cubed (Pi.single 4 p) =
      (NormalChart.normal (F : AmbientPoly n)) ^ 2 * denomX2Cubed *
          pderiv 5 p -
        NormalChart.normal (F : AmbientPoly n) * denomX2Cubed *
          pderiv 5 (F : AmbientPoly n) * pderiv 0 p +
        (pderiv 5 (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 0 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) * pderiv 0 denomX2Cubed) -
          NormalChart.normal (F : AmbientPoly n) *
            (denomX2Cubed * pderiv 5 (NormalChart.normal (F : AmbientPoly n)) +
              NormalChart.normal (F : AmbientPoly n) *
                pderiv 5 denomX2Cubed)) * p :=
  chartDivergence_single 4 p

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem Psi_chartDivergence_single_0 (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 0 p)) =
      -68796449280 * coeff (expOf [0, 2, 1, 2, 5, 0]) p +
      59719140 * coeff (expOf [1, 0, 0, 1, 5, 3]) p +
      5733037440 * coeff (expOf [0, 3, 0, 0, 2, 5]) p +
      -5733037440 * coeff (expOf [1, 0, 2, 1, 1, 5]) p +
      418033980 * coeff (expOf [0, 3, 4, 0, 0, 3]) p +
      2063893478400 * coeff (expOf [0, 5, 2, 2, 0, 1]) p +
      -59719140 * coeff (expOf [1, 0, 0, 1, 5, 3]) p +
      716629680 * coeff (expOf [1, 3, 1, 1, 0, 4]) p +
      -716629680 * coeff (expOf [1, 3, 1, 1, 0, 4]) p +
      -68796449280 * coeff (expOf [1, 3, 3, 1, 2, 0]) p +
      137592898560 * coeff (expOf [2, 0, 5, 2, 1, 0]) p +
      -6604459130880 * coeff (expOf [2, 0, 1, 2, 3, 2]) p +
      -1651114782720 * coeff (expOf [2, 3, 0, 2, 2, 1]) p +
      4953344348160 * coeff (expOf [0, 2, 3, 2, 1, 2]) p +
      -68796449280 * coeff (expOf [2, 0, 5, 2, 1, 0]) p +
      68796449280 * coeff (expOf [0, 2, 1, 2, 5, 0]) p +
      1651114782720 * coeff (expOf [2, 3, 0, 2, 2, 1]) p +
      -4953344348160 * coeff (expOf [0, 2, 3, 2, 1, 2]) p +
      -1238336087040 * coeff (expOf [0, 5, 2, 2, 0, 1]) p +
      -68796449280 * coeff (expOf [1, 3, 3, 1, 2, 0]) p +
      137592898560 * coeff (expOf [1, 3, 3, 1, 2, 0]) p +
      4976595 * coeff (expOf [2, 0, 1, 2, 3, 2]) p +
      -4976595 * coeff (expOf [2, 0, 1, 2, 3, 2]) p +
      2641783652352 * coeff (expOf [2, 0, 1, 2, 3, 2]) p +
      3962675478528 * coeff (expOf [2, 0, 1, 2, 3, 2]) p +
      -27518579712 * coeff (expOf [2, 0, 5, 2, 1, 0]) p +
      -41277869568 * coeff (expOf [2, 0, 5, 2, 1, 0]) p +
      311040 * coeff (expOf [0, 0, 1, 0, 3, 6]) p +
      311040 * coeff (expOf [0, 0, 1, 0, 9, 0]) p +
      14929920 * coeff (expOf [0, 0, 3, 0, 5, 2]) p +
      2388772080 * coeff (expOf [0, 0, 5, 0, 1, 4]) p +
      311040 * coeff (expOf [0, 0, 7, 0, 3, 0]) p +
      -311040 * coeff (expOf [0, 0, 1, 0, 3, 6]) p +
      -77760 * coeff (expOf [0, 3, 0, 0, 2, 5]) p +
      -311040 * coeff (expOf [0, 0, 1, 0, 9, 0]) p +
      -14929920 * coeff (expOf [0, 0, 3, 0, 5, 2]) p +
      -3732480 * coeff (expOf [0, 3, 2, 0, 4, 1]) p +
      -2388772080 * coeff (expOf [0, 0, 5, 0, 1, 4]) p +
      -597193020 * coeff (expOf [0, 3, 4, 0, 0, 3]) p +
      -311040 * coeff (expOf [0, 0, 7, 0, 3, 0]) p +
      -5732959680 * coeff (expOf [0, 3, 0, 0, 2, 5]) p +
      3732480 * coeff (expOf [0, 3, 2, 0, 4, 1]) p +
      933120 * coeff (expOf [0, 6, 1, 0, 3, 0]) p +
      179159040 * coeff (expOf [0, 3, 4, 0, 0, 3]) p +
      -825557391360 * coeff (expOf [0, 5, 2, 2, 0, 1]) p +
      -933120 * coeff (expOf [0, 6, 1, 0, 3, 0]) p +
      -5733037440 * coeff (expOf [1, 0, 2, 1, 1, 5]) p +
      11466074880 * coeff (expOf [1, 0, 2, 1, 1, 5]) p := by
  rw [chartDivergence_single_0, H_sum, H2_0_sum, C_0_sum]
  simp [Psi, witnessData, coeff_add, coeff_sub, add_mul, sub_mul,
    coeff_monomial_mul',
    coeff_pderiv, expOf_sub, expOf_le_iff, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5,
    expOf_add_single_0, expOf_add_single_1, expOf_add_single_2,
    expOf_add_single_3, expOf_add_single_4, expOf_add_single_5]
  norm_num
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem Psi_chartDivergence_single_1 (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 1 p)) =
      -68796449280 * coeff (expOf [0, 1, 2, 2, 5, 0]) p +
      206389347840 * coeff (expOf [0, 1, 2, 2, 5, 0]) p +
      1911012480 * coeff (expOf [0, 2, 1, 0, 2, 5]) p +
      -11466074880 * coeff (expOf [0, 2, 1, 0, 2, 5]) p +
      696723300 * coeff (expOf [0, 2, 5, 0, 0, 3]) p +
      -1672135920 * coeff (expOf [1, 2, 2, 1, 0, 4]) p +
      -836067960 * coeff (expOf [0, 2, 5, 0, 0, 3]) p +
      -114660748800 * coeff (expOf [1, 2, 4, 1, 2, 0]) p +
      1238336087040 * coeff (expOf [0, 4, 3, 2, 0, 1]) p +
      -4953344348160 * coeff (expOf [1, 4, 0, 3, 0, 2]) p +
      -2476672174080 * coeff (expOf [0, 4, 3, 2, 0, 1]) p +
      -4976595 * coeff (expOf [1, 2, 0, 1, 4, 2]) p +
      3302229565440 * coeff (expOf [2, 1, 0, 4, 3, 0]) p +
      -9906688696320 * coeff (expOf [0, 0, 3, 4, 2, 1]) p +
      -477753120 * coeff (expOf [1, 2, 2, 1, 0, 4]) p +
      716629680 * coeff (expOf [1, 2, 2, 1, 0, 4]) p +
      1433259360 * coeff (expOf [1, 2, 2, 1, 0, 4]) p +
      -137592898560 * coeff (expOf [0, 1, 2, 2, 5, 0]) p +
      -91728599040 * coeff (expOf [1, 2, 4, 1, 2, 0]) p +
      550371594240 * coeff (expOf [2, 2, 1, 2, 2, 1]) p +
      68796449280 * coeff (expOf [1, 2, 4, 1, 2, 0]) p +
      -1651114782720 * coeff (expOf [0, 1, 4, 2, 1, 2]) p +
      137592898560 * coeff (expOf [1, 2, 4, 1, 2, 0]) p +
      -477753120 * coeff (expOf [0, 1, 0, 2, 3, 4]) p +
      -550371594240 * coeff (expOf [2, 2, 1, 2, 2, 1]) p +
      1651114782720 * coeff (expOf [0, 1, 4, 2, 1, 2]) p +
      -68796449280 * coeff (expOf [2, 5, 0, 2, 1, 0]) p +
      206389347840 * coeff (expOf [0, 4, 3, 2, 0, 1]) p +
      137592898560 * coeff (expOf [2, 5, 0, 2, 1, 0]) p +
      -412778695680 * coeff (expOf [0, 4, 3, 2, 0, 1]) p +
      68796449280 * coeff (expOf [0, 1, 0, 2, 3, 4]) p +
      (4976595/2 : ℂ) * coeff (expOf [1, 2, 0, 1, 4, 2]) p +
      (4976595/2 : ℂ) * coeff (expOf [1, 2, 0, 1, 4, 2]) p +
      -825557391360 * coeff (expOf [5, 0, 0, 3, 2, 0]) p +
      9906688696320 * coeff (expOf [0, 0, 3, 4, 2, 1]) p +
      9555088320 * coeff (expOf [0, 2, 1, 0, 2, 5]) p +
      1244160 * coeff (expOf [0, 2, 3, 0, 4, 1]) p +
      338409000 * coeff (expOf [0, 2, 5, 0, 0, 3]) p +
      -68318696160 * coeff (expOf [0, 1, 0, 2, 3, 4]) p +
      -120393786240 * coeff (expOf [5, 4, 0, 1, 0, 0]) p +
      1444725434880 * coeff (expOf [0, 4, 3, 2, 0, 1]) p +
      -25920 * coeff (expOf [0, 2, 1, 0, 2, 5]) p +
      -1244160 * coeff (expOf [0, 2, 3, 0, 4, 1]) p +
      -2388772080 * coeff (expOf [0, 5, 0, 0, 1, 4]) p +
      -199064340 * coeff (expOf [0, 2, 5, 0, 0, 3]) p +
      -311040 * coeff (expOf [0, 5, 2, 0, 3, 0]) p +
      -477746640 * coeff (expOf [0, 5, 0, 0, 1, 4]) p +
      311040 * coeff (expOf [0, 5, 2, 0, 3, 0]) p +
      -3302229565440 * coeff (expOf [2, 1, 0, 4, 3, 0]) p +
      -6688543680 * coeff (expOf [2, 3, 0, 0, 5, 0]) p +
      16721359200 * coeff (expOf [2, 3, 0, 0, 5, 0]) p +
      -68796449280 * coeff (expOf [2, 5, 0, 2, 1, 0]) p +
      -51597336960 * coeff (expOf [3, 0, 0, 1, 2, 4]) p +
      34398224640 * coeff (expOf [3, 0, 0, 1, 2, 4]) p +
      2866518720 * coeff (expOf [0, 5, 0, 0, 1, 4]) p +
      4953344348160 * coeff (expOf [1, 4, 0, 3, 0, 2]) p +
      -10032815520 * coeff (expOf [2, 3, 0, 0, 5, 0]) p +
      17199112320 * coeff (expOf [3, 0, 0, 1, 2, 4]) p +
      825557391360 * coeff (expOf [5, 0, 0, 3, 2, 0]) p +
      120393786240 * coeff (expOf [5, 4, 0, 1, 0, 0]) p := by
  rw [chartDivergence_single_1, H_sum, H2_1_sum, C_1_sum]
  simp [Psi, witnessData, coeff_add, coeff_sub, add_mul, sub_mul,
    coeff_monomial_mul',
    coeff_pderiv, expOf_sub, expOf_le_iff, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5,
    expOf_add_single_0, expOf_add_single_1, expOf_add_single_2,
    expOf_add_single_3, expOf_add_single_4, expOf_add_single_5]
  norm_num
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem Psi_chartDivergence_single_2 (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 2 p)) =
      -103194673920 * coeff (expOf [0, 1, 1, 3, 5, 0]) p +
      34398224640 * coeff (expOf [0, 1, 1, 3, 5, 0]) p +
      1911012480 * coeff (expOf [0, 2, 0, 1, 2, 5]) p +
      -1911012480 * coeff (expOf [0, 2, 0, 1, 2, 5]) p +
      139344660 * coeff (expOf [0, 2, 4, 1, 0, 3]) p +
      -139344660 * coeff (expOf [0, 2, 4, 1, 0, 3]) p +
      1238336087040 * coeff (expOf [0, 4, 2, 3, 0, 1]) p +
      -412778695680 * coeff (expOf [0, 4, 2, 3, 0, 1]) p +
      68796449280 * coeff (expOf [0, 1, 1, 3, 5, 0]) p +
      -477753120 * coeff (expOf [1, 2, 1, 2, 0, 4]) p +
      238876560 * coeff (expOf [1, 2, 1, 2, 0, 4]) p +
      238876560 * coeff (expOf [1, 2, 1, 2, 0, 4]) p +
      -45864299520 * coeff (expOf [1, 2, 3, 2, 2, 0]) p +
      22932149760 * coeff (expOf [1, 2, 3, 2, 2, 0]) p +
      22932149760 * coeff (expOf [1, 2, 3, 2, 2, 0]) p +
      -139344660 * coeff (expOf [1, 0, 1, 0, 4, 4]) p +
      278689320 * coeff (expOf [1, 0, 1, 0, 4, 4]) p +
      -825557391360 * coeff (expOf [0, 4, 2, 3, 0, 1]) p +
      23224110 * coeff (expOf [1, 0, 1, 0, 4, 4]) p +
      -92896440 * coeff (expOf [1, 0, 1, 0, 4, 4]) p +
      69672330 * coeff (expOf [1, 0, 1, 0, 4, 4]) p +
      -139344660 * coeff (expOf [1, 0, 1, 0, 4, 4]) p := by
  rw [chartDivergence_single_2, H_sum, H2_2_sum, C_2_sum]
  simp [Psi, witnessData, coeff_add, coeff_sub, add_mul, sub_mul,
    coeff_monomial_mul',
    coeff_pderiv, expOf_sub, expOf_le_iff, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5,
    expOf_add_single_0, expOf_add_single_1, expOf_add_single_2,
    expOf_add_single_3, expOf_add_single_4, expOf_add_single_5]
  norm_num
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem Psi_chartDivergence_single_3 (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 3 p)) =
      -206389347840 * coeff (expOf [0, 1, 1, 2, 6, 0]) p +
      412778695680 * coeff (expOf [1, 1, 4, 3, 0, 1]) p +
      238876560 * coeff (expOf [1, 2, 1, 1, 1, 4]) p +
      5733037440 * coeff (expOf [0, 2, 0, 0, 3, 5]) p +
      68796449280 * coeff (expOf [1, 2, 3, 1, 3, 0]) p +
      139344660 * coeff (expOf [0, 2, 4, 0, 1, 3]) p +
      412778695680 * coeff (expOf [0, 4, 2, 2, 1, 1]) p +
      -412778695680 * coeff (expOf [1, 1, 4, 3, 0, 1]) p +
      -59719140 * coeff (expOf [1, 5, 0, 1, 0, 3]) p +
      59719140 * coeff (expOf [1, 5, 0, 1, 0, 3]) p +
      206389347840 * coeff (expOf [0, 1, 1, 2, 6, 0]) p +
      68796449280 * coeff (expOf [0, 1, 1, 8, 0, 0]) p +
      550371594240 * coeff (expOf [2, 2, 0, 2, 3, 1]) p +
      -1651114782720 * coeff (expOf [0, 1, 3, 2, 2, 2]) p +
      -238876560 * coeff (expOf [1, 2, 1, 1, 1, 4]) p +
      -137592898560 * coeff (expOf [0, 1, 7, 2, 0, 0]) p +
      -68796449280 * coeff (expOf [1, 2, 3, 1, 3, 0]) p +
      -550371594240 * coeff (expOf [2, 2, 0, 2, 3, 1]) p +
      1651114782720 * coeff (expOf [0, 1, 3, 2, 2, 2]) p +
      17199112320 * coeff (expOf [0, 1, 7, 2, 0, 0]) p +
      68796449280 * coeff (expOf [0, 7, 1, 2, 0, 0]) p +
      -412778695680 * coeff (expOf [0, 4, 2, 2, 1, 1]) p +
      -5733011520 * coeff (expOf [0, 2, 0, 0, 3, 5]) p +
      1244160 * coeff (expOf [0, 2, 2, 0, 5, 1]) p +
      59719680 * coeff (expOf [0, 2, 4, 0, 1, 3]) p +
      -68796449280 * coeff (expOf [0, 1, 1, 8, 0, 0]) p +
      -4013126208 * coeff (expOf [2, 3, 5, 0, 0, 0]) p +
      120393786240 * coeff (expOf [0, 1, 7, 2, 0, 0]) p +
      -6019689312 * coeff (expOf [2, 3, 5, 0, 0, 0]) p +
      -25920 * coeff (expOf [0, 2, 0, 0, 3, 5]) p +
      -311040 * coeff (expOf [0, 5, 1, 0, 4, 0]) p +
      -14929920 * coeff (expOf [0, 5, 3, 0, 0, 2]) p +
      -1244160 * coeff (expOf [0, 2, 2, 0, 5, 1]) p +
      -199064340 * coeff (expOf [0, 2, 4, 0, 1, 3]) p +
      311040 * coeff (expOf [0, 5, 1, 0, 4, 0]) p +
      14929920 * coeff (expOf [0, 5, 3, 0, 0, 2]) p +
      -68796449280 * coeff (expOf [0, 7, 1, 2, 0, 0]) p +
      -6688543680 * coeff (expOf [2, 3, 5, 0, 0, 0]) p +
      16721359200 * coeff (expOf [2, 3, 5, 0, 0, 0]) p +
      3344271840 * coeff (expOf [4, 1, 1, 0, 0, 4]) p +
      -4180339800 * coeff (expOf [4, 1, 1, 0, 0, 4]) p +
      -3344271840 * coeff (expOf [4, 1, 1, 0, 0, 4]) p +
      4180339800 * coeff (expOf [4, 1, 1, 0, 0, 4]) p := by
  rw [chartDivergence_single_3, H_sum, H2_3_sum, C_3_sum]
  simp [Psi, witnessData, coeff_add, coeff_sub, add_mul, sub_mul,
    coeff_monomial_mul',
    coeff_pderiv, expOf_sub, expOf_le_iff, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5,
    expOf_add_single_0, expOf_add_single_1, expOf_add_single_2,
    expOf_add_single_3, expOf_add_single_4, expOf_add_single_5]
  norm_num
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem Psi_chartDivergence_single_4 (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 4 p)) =
      -34398224640 * coeff (expOf [0, 1, 1, 2, 5, 1]) p +
      34398224640 * coeff (expOf [0, 1, 1, 2, 5, 1]) p +
      716629680 * coeff (expOf [1, 2, 1, 1, 0, 5]) p +
      11466074880 * coeff (expOf [0, 2, 0, 0, 2, 6]) p +
      -22932149760 * coeff (expOf [1, 2, 3, 1, 2, 1]) p +
      -1911012480 * coeff (expOf [0, 2, 0, 0, 2, 6]) p +
      5733037440 * coeff (expOf [0, 2, 0, 0, 8, 0]) p +
      557378640 * coeff (expOf [0, 2, 4, 0, 0, 4]) p +
      -139344660 * coeff (expOf [0, 2, 4, 0, 0, 4]) p +
      -9555062400 * coeff (expOf [0, 2, 6, 0, 2, 0]) p +
      825557391360 * coeff (expOf [0, 4, 2, 2, 0, 2]) p +
      -412778695680 * coeff (expOf [0, 4, 2, 2, 0, 2]) p +
      137592898560 * coeff (expOf [1, 1, 2, 3, 3, 0]) p +
      137592898560 * coeff (expOf [1, 1, 2, 3, 3, 0]) p +
      550371594240 * coeff (expOf [2, 2, 0, 2, 2, 2]) p +
      -1651114782720 * coeff (expOf [0, 1, 3, 2, 1, 3]) p +
      -1194382800 * coeff (expOf [1, 2, 1, 1, 0, 5]) p +
      5733037440 * coeff (expOf [2, 2, 4, 2, 0, 0]) p +
      238876560 * coeff (expOf [1, 2, 1, 1, 0, 5]) p +
      238876560 * coeff (expOf [1, 2, 1, 1, 0, 5]) p +
      -22932149760 * coeff (expOf [1, 2, 3, 1, 2, 1]) p +
      22932149760 * coeff (expOf [1, 2, 3, 1, 2, 1]) p +
      22932149760 * coeff (expOf [1, 2, 3, 1, 2, 1]) p +
      -5733037440 * coeff (expOf [0, 4, 0, 2, 4, 0]) p +
      -550371594240 * coeff (expOf [2, 2, 0, 2, 2, 2]) p +
      1651114782720 * coeff (expOf [0, 1, 3, 2, 1, 3]) p +
      -2866518720 * coeff (expOf [1, 5, 2, 1, 1, 0]) p +
      -5733037440 * coeff (expOf [2, 2, 4, 2, 0, 0]) p +
      -2866518720 * coeff (expOf [1, 5, 2, 1, 1, 0]) p +
      5733037440 * coeff (expOf [0, 4, 0, 2, 4, 0]) p +
      -412778695680 * coeff (expOf [0, 4, 2, 2, 0, 2]) p +
      275185797120 * coeff (expOf [1, 1, 2, 3, 3, 0]) p +
      -550371594240 * coeff (expOf [1, 1, 2, 3, 3, 0]) p +
      -5733037440 * coeff (expOf [1, 5, 2, 1, 1, 0]) p +
      5733037440 * coeff (expOf [0, 8, 0, 0, 2, 0]) p +
      11466074880 * coeff (expOf [1, 5, 2, 1, 1, 0]) p +
      -55037159424 * coeff (expOf [4, 0, 2, 2, 2, 0]) p +
      -13759289856 * coeff (expOf [4, 0, 2, 2, 2, 0]) p +
      -9555036480 * coeff (expOf [0, 2, 0, 0, 2, 6]) p +
      -5733011520 * coeff (expOf [0, 2, 0, 0, 8, 0]) p +
      1244160 * coeff (expOf [0, 2, 2, 0, 4, 2]) p +
      -218969640 * coeff (expOf [0, 2, 4, 0, 0, 4]) p +
      9555088320 * coeff (expOf [0, 2, 6, 0, 2, 0]) p +
      -8026252416 * coeff (expOf [4, 4, 2, 0, 0, 0]) p +
      -2006563104 * coeff (expOf [4, 4, 2, 0, 0, 0]) p +
      -311040 * coeff (expOf [0, 5, 1, 0, 3, 1]) p +
      -25920 * coeff (expOf [0, 2, 0, 0, 2, 6]) p +
      -25920 * coeff (expOf [0, 2, 0, 0, 8, 0]) p +
      -1244160 * coeff (expOf [0, 2, 2, 0, 4, 2]) p +
      -199064340 * coeff (expOf [0, 2, 4, 0, 0, 4]) p +
      -25920 * coeff (expOf [0, 2, 6, 0, 2, 0]) p +
      -5732959680 * coeff (expOf [0, 8, 0, 0, 2, 0]) p +
      311040 * coeff (expOf [0, 5, 1, 0, 3, 1]) p +
      -77760 * coeff (expOf [0, 8, 0, 0, 2, 0]) p +
      557378640 * coeff (expOf [2, 0, 4, 0, 4, 0]) p +
      -1393446600 * coeff (expOf [2, 0, 4, 0, 4, 0]) p +
      -557378640 * coeff (expOf [2, 0, 4, 0, 4, 0]) p +
      1393446600 * coeff (expOf [2, 0, 4, 0, 4, 0]) p +
      -275185797120 * coeff (expOf [4, 0, 2, 2, 2, 0]) p +
      343982246400 * coeff (expOf [4, 0, 2, 2, 2, 0]) p +
      -40131262080 * coeff (expOf [4, 4, 2, 0, 0, 0]) p +
      50164077600 * coeff (expOf [4, 4, 2, 0, 0, 0]) p := by
  rw [chartDivergence_single_4, H_sum, H2_4_sum, C_4_sum]
  simp [Psi, witnessData, coeff_add, coeff_sub, add_mul, sub_mul,
    coeff_monomial_mul',
    coeff_pderiv, expOf_sub, expOf_le_iff, expOf_apply_0, expOf_apply_1,
    expOf_apply_2, expOf_apply_3, expOf_apply_4, expOf_apply_5,
    expOf_add_single_0, expOf_add_single_1, expOf_add_single_2,
    expOf_add_single_3, expOf_add_single_4, expOf_add_single_5]
  norm_num
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem Psi_F2_mul (p : AmbientPoly n) :
    Psi ((F : AmbientPoly n) ^ 2 * p) =
      407682662400 * coeff (expOf [0, 1, 2, 4, 3, 0]) p +
      -477753120 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      -159251040 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      15288099840 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      -45864299520 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      557378640 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      38220249600 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      127400832000 * coeff (expOf [0, 5, 2, 2, 1, 0]) p +
      127400832000 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      -7644049920 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      -3822024960 * coeff (expOf [0, 5, 2, 2, 1, 0]) p +
      -477753120 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      -550371594240 * coeff (expOf [0, 1, 2, 4, 3, 0]) p +
      11466074880 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      7644049920 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      -183457198080 * coeff (expOf [1, 2, 0, 3, 2, 2]) p +
      -91728599040 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      -183457198080 * coeff (expOf [1, 2, 0, 3, 2, 2]) p +
      -91728599040 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      -1911012480 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      -955506240 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      -15288099840 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      -91728599040 * coeff (expOf [1, 2, 0, 3, 2, 2]) p +
      -91728599040 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      1100743188480 * coeff (expOf [1, 2, 0, 3, 2, 2]) p +
      550371594240 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      11466074880 * coeff (expOf [0, 5, 2, 2, 1, 0]) p +
      11466074880 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      7644049920 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      -550371594240 * coeff (expOf [1, 2, 0, 3, 2, 2]) p +
      -275185797120 * coeff (expOf [0, 2, 3, 2, 2, 1]) p +
      -137592898560 * coeff (expOf [0, 5, 2, 2, 1, 0]) p +
      -68796449280 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      47775312000 * coeff (expOf [1, 2, 4, 3, 0, 0]) p +
      -15288099840 * coeff (expOf [2, 3, 0, 2, 3, 0]) p +
      15288099840 * coeff (expOf [2, 3, 0, 2, 3, 0]) p +
      -57585176064 * coeff (expOf [3, 0, 2, 3, 2, 0]) p +
      1320892379131 * coeff (expOf [2, 0, 1, 2, 4, 1]) p +
      15482740 * coeff (expOf [0, 0, 1, 0, 4, 5]) p +
      -552955 * coeff (expOf [2, 0, 1, 2, 4, 1]) p +
      2261364768 * coeff (expOf [3, 4, 2, 1, 0, 0]) p +
      -1320891826176 * coeff (expOf [2, 0, 1, 2, 4, 1]) p +
      55037159424 * coeff (expOf [3, 0, 2, 3, 2, 0]) p +
      -1751761440 * coeff (expOf [1, 0, 2, 1, 2, 4]) p +
      45673978 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      -2432996 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      663552 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      1880050 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      -91728599040 * coeff (expOf [1, 2, 0, 3, 2, 2]) p +
      -4586429952 * coeff (expOf [3, 4, 2, 1, 0, 0]) p +
      8026252416 * coeff (expOf [3, 4, 2, 1, 0, 0]) p +
      -13270956 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      -7962444 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      1990656 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      -4586429952 * coeff (expOf [3, 4, 2, 1, 0, 0]) p +
      -15482740 * coeff (expOf [0, 0, 1, 0, 4, 5]) p +
      -125887947120 * coeff (expOf [0, 2, 1, 2, 0, 5]) p +
      -978717079080 * coeff (expOf [0, 3, 2, 0, 5, 0]) p +
      978438389760 * coeff (expOf [0, 3, 2, 0, 5, 0]) p +
      122304798720 * coeff (expOf [0, 1, 2, 4, 3, 0]) p +
      185792880 * coeff (expOf [0, 3, 2, 0, 5, 0]) p +
      20384133120 * coeff (expOf [0, 1, 2, 4, 3, 0]) p +
      10192066560 * coeff (expOf [3, 0, 2, 3, 2, 0]) p +
      2548016640 * coeff (expOf [0, 5, 2, 2, 1, 0]) p +
      1911012480 * coeff (expOf [1, 0, 2, 1, 2, 4]) p +
      -26541840 * coeff (expOf [4, 2, 1, 0, 0, 3]) p +
      92896440 * coeff (expOf [0, 3, 2, 0, 5, 0]) p +
      -159251040 * coeff (expOf [1, 0, 2, 1, 2, 4]) p +
      -7644049920 * coeff (expOf [3, 0, 2, 3, 2, 0]) p +
      -1114757280 * coeff (expOf [3, 4, 2, 1, 0, 0]) p := by
  rw [F2_sum]
  simp [Psi, witnessData, coeff_add, add_mul, coeff_monomial_mul', expOf_sub,
    expOf_le_iff]
  norm_num
  ring

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

set_option maxHeartbeats 3200000 in
theorem Psi_chartDivergence_single_0_eq_zero (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 0 p)) = 0 := by
  rw [Psi_chartDivergence_single_0]
  ring

set_option maxHeartbeats 3200000 in
theorem Psi_chartDivergence_single_1_eq_zero (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 1 p)) = 0 := by
  rw [Psi_chartDivergence_single_1]
  ring

set_option maxHeartbeats 3200000 in
theorem Psi_chartDivergence_single_2_eq_zero (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 2 p)) = 0 := by
  rw [Psi_chartDivergence_single_2]
  ring

set_option maxHeartbeats 3200000 in
theorem Psi_chartDivergence_single_3_eq_zero (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 3 p)) = 0 := by
  rw [Psi_chartDivergence_single_3]
  ring

set_option maxHeartbeats 3200000 in
theorem Psi_chartDivergence_single_4_eq_zero (p : AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed (Pi.single 4 p)) = 0 := by
  rw [Psi_chartDivergence_single_4]
  ring

set_option maxHeartbeats 3200000 in
theorem Psi_F2_mul_eq_zero (p : AmbientPoly n) :
    Psi ((F : AmbientPoly n) ^ 2 * p) = 0 := by
  rw [Psi_F2_mul]
  ring

theorem chartDivergence_add_W (W W' : Fin 5 → AmbientPoly n) :
    chartDivergence denomX2Cubed (W + W') =
      chartDivergence denomX2Cubed W + chartDivergence denomX2Cubed W' := by
  unfold chartDivergence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.add_apply, map_add]
  ring

theorem chartDivergence_zero_W :
    chartDivergence denomX2Cubed 0 = 0 := by
  unfold chartDivergence
  simp

set_option maxHeartbeats 3200000 in
theorem Psi_chartDivergence_eq_zero (W : Fin 5 → AmbientPoly n) :
    Psi (chartDivergence denomX2Cubed W) = 0 := by
  have hW : W = Pi.single 0 (W 0) + Pi.single 1 (W 1) + Pi.single 2 (W 2) +
      Pi.single 3 (W 3) + Pi.single 4 (W 4) := by
    ext j
    fin_cases j <;> simp [Pi.single_apply, Pi.add_apply]
  rw [hW, chartDivergence_add_W, chartDivergence_add_W, chartDivergence_add_W,
    chartDivergence_add_W, Psi_add, Psi_add, Psi_add, Psi_add,
    Psi_chartDivergence_single_0_eq_zero, Psi_chartDivergence_single_1_eq_zero,
    Psi_chartDivergence_single_2_eq_zero, Psi_chartDivergence_single_3_eq_zero,
    Psi_chartDivergence_single_4_eq_zero]
  norm_num

theorem Psi_gradedLinear_eq_zero (W : Fin 5 → AmbientPoly n)
    (Q : AmbientPoly n) :
    Psi (gradedLinear denomX2Cubed W Q) = 0 := by
  unfold gradedLinear
  rw [Psi_sub, Psi_chartDivergence_eq_zero, Psi_F2_mul_eq_zero, sub_zero]

-- Direct graded-system specialization of pageman's accepted proof 038d8886-fb91-424f-9765-32219a0bb176.
theorem solution :
    ¬ (∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S) := by
  rintro ⟨S, W, Q, hS, _, _, _, _, _, _, _, _, _, heq⟩
  subst S
  change gradedLinear denomX2Cubed W Q = gradedInhomogeneous denomX2Cubed at heq
  have h := congrArg Psi heq
  rw [Psi_gradedLinear_eq_zero, Psi_gradedInhomogeneous] at h
  norm_num at h
#print axioms solution
