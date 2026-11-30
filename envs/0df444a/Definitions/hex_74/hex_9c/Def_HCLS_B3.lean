-- Prove2me | Definitions.hex_74.hex_9c.Def_HCLS_B3
-- name    : HCLS_B3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:30:03.862226+00:00
-- url     : https://prove2.me/theorems/749c8894-bf6b-408e-9e90-b2435abf96d7
-- title:
--   HCLS library B3: oracle-level glue
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): the oracle-level residual neighbors and rounded unfolding agree with the graph-level ordered neighbors and unfolding of the instance; the machine's natural-number local quantities encode the sign coefficient, the tail mass and the Bernoulli parameters of the factory.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_58.hex_f0.Def_HCLS_A4
import Definitions.hex_54.hex_df.Def_HCLS_B1

section
namespace HCLS
open HardCoreLocalSampling.Local

theorem GL_pow_le_prod (K : ℕ) (rs : List ℕ) : K ^ rs.length ≤ (rs.map (K + ·)).prod := by
  induction rs with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    rw [mul_comm]; exact Nat.mul_le_mul (by omega) ih

theorem roundNode_le (lam : ℚ) (k : ℕ) (rs : List ℕ) :
    roundNode lam k rs ≤ lam.num.toNat * 2 ^ k := by
  unfold roundNode
  apply Nat.div_le_of_le_mul
  have h1 := GL_pow_le_prod (2 ^ k) rs
  have hb := lam.den_pos
  have e : lam.num.toNat * 2 ^ (k * (rs.length + 1)) = (2 ^ k) ^ rs.length * (lam.num.toNat * 2 ^ k) := by
    rw [mul_add, mul_one, pow_add, ← pow_mul]; ring
  rw [e]
  calc (2 ^ k) ^ rs.length * (lam.num.toNat * 2 ^ k)
      ≤ (rs.map (2 ^ k + ·)).prod * (lam.num.toNat * 2 ^ k) := Nat.mul_le_mul_right _ h1
    _ ≤ lam.den * (rs.map (2 ^ k + ·)).prod * (lam.num.toNat * 2 ^ k) := by
        apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_left _ hb

theorem unfoldO_le (O : Oracle) (Δ : ℕ) (lam : ℚ) (k H : ℕ) (L : List ℕ) (x : ℕ) :
    unfoldO O Δ lam k H L x ≤ lam.num.toNat * 2 ^ k := by
  cases H with
  | zero => simp [unfoldO]
  | succ H => rw [unfoldO]; exact roundNode_le _ _ _

theorem GL_crit (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    lam.num.toNat * (Δ - 2) ^ Δ < lam.den * (Δ - 1) ^ (Δ - 1) := by
  obtain ⟨hΔ, hl0, hlc⟩ := hs
  unfold criticalFugacity at hlc
  have hQ : (0 : ℚ) < ((Δ - 2 : ℕ) : ℚ) ^ Δ := by
    have : 1 ≤ Δ - 2 := by omega
    positivity
  have hb : (0 : ℚ) < lam.den := by exact_mod_cast lam.den_pos
  have hlam : (lam.num.toNat : ℚ) / lam.den = lam := by
    have h : ((lam.num.toNat : ℕ) : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hl0.le)
    have h' : ((lam.num.toNat : ℕ) : ℚ) = ((lam.num : ℤ) : ℚ) := by rw [← h]; norm_cast
    rw [h']; exact Rat.num_div_den lam
  rw [← hlam, div_lt_div_iff₀ hb hQ] at hlc
  rw [mul_comm lam.den]; exact_mod_cast hlc

theorem etaND_pos (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    0 < etaN Δ lam.num.toNat lam.den ∧ 0 < etaD Δ lam.num.toNat lam.den := by
  have hc := GL_crit Δ lam hs
  have ha : 0 < lam.num.toNat := by
    have := Rat.num_pos.2 hs.2.1; omega
  have hb := lam.den_pos
  have hΔ := hs.1
  unfold etaN etaD
  constructor
  · apply Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos ha (by positivity))) hb
  · have : 0 < (Δ - 1) ^ (Δ - 1) := by apply Nat.pow_pos; omega
    positivity

theorem GL_lam (lam : ℚ) (hl0 : 0 < lam) : (lam.num.toNat : ℚ) / lam.den = lam := by
  have h : ((lam.num.toNat : ℕ) : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hl0.le)
  have h' : ((lam.num.toNat : ℕ) : ℚ) = ((lam.num : ℤ) : ℚ) := by rw [← h]; norm_cast
  rw [h']; exact Rat.num_div_den lam

theorem etaND_eq (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    (etaN Δ lam.num.toNat lam.den : ℚ) / etaD Δ lam.num.toNat lam.den = etaQ Δ lam := by
  have hc := GL_crit Δ lam hs
  have hl := GL_lam lam hs.2.1
  have hb : (0 : ℚ) < lam.den := by exact_mod_cast lam.den_pos
  have ha : (0 : ℚ) < lam.num.toNat := by
    have := Rat.num_pos.2 hs.2.1; exact_mod_cast (by omega : 0 < lam.num.toNat)
  obtain ⟨m, rfl⟩ : ∃ m, Δ = m + 3 := ⟨Δ - 3, by have := hs.1; omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  rw [e1, e2] at hc
  unfold etaN etaD etaQ gQ rhobQ rho2Q lcQ RloQ criticalFugacity
  rw [e1, e2]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc.le]
  push_cast
  generalize (lam.num.toNat : ℚ) = a at *
  generalize (lam.den : ℚ) = b at *
  clear hc hs e1 e2
  subst hl
  have h1 : 1 + a / b = (a + b) / b := by field_simp; ring
  have hab : 0 < a + b := by linarith
  rw [h1, div_pow]
  have hP : (0 : ℚ) < ((m : ℚ) + 2) ^ (m + 2) := by positivity
  have hQ : (0 : ℚ) < ((m : ℚ) + 1) ^ (m + 3) := by positivity
  field_simp
  ring

theorem center_nums (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (r : ℕ)
    (hr : (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam) :
    let k := kP Δ lam
    let EN := etaN Δ lam.num.toNat lam.den
    let ED := etaD Δ lam.num.toNat lam.den
    let S := scaleS k r
    0 < S ∧ 0 < r ∧ EN * S ≤ ED * r ∧ 2 * (EN * S) ≤ ED * (2 ^ k + r) ∧
      ((EN * S : ℕ) : ℚ) / ((ED * (2 ^ k + r) : ℕ) : ℚ) = xQ (etaQ Δ lam) k r ∧
      ((EN * S : ℕ) : ℚ) / ((ED * 2 ^ k : ℕ) : ℚ) = etaDQ (etaQ Δ lam) k r := by
  intro k EN ED S
  obtain ⟨hSpos, -, hetaD, -, hx1⟩ := center_scale Δ lam hs r hr
  obtain ⟨-, -, hR0, -⟩ := mc_params Δ lam hs
  have heq := etaND_eq Δ lam hs
  obtain ⟨hEN, hED⟩ := etaND_pos Δ lam hs
  have hEDq : (0 : ℚ) < ED := by exact_mod_cast hED
  have hK : (0 : ℚ) < 2 ^ k := by positivity
  have hrq : (0 : ℚ) < r := by
    have := hr.1
    have : 0 < (r : ℚ) / 2 ^ k := lt_of_lt_of_le (by positivity) this
    exact (div_pos_iff_of_pos_right hK).1 this
  rw [← heq] at hetaD hx1
  unfold etaDQ at hetaD
  unfold xQ at hx1
  refine ⟨hSpos, by exact_mod_cast hrq, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right hK, div_mul_eq_mul_div, div_le_iff₀ hEDq] at hetaD
    have : (EN : ℚ) * S ≤ ED * r := by linarith
    exact_mod_cast this
  · rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)] at hx1
    have : 2 * ((EN : ℚ) * S) ≤ ED * (2 ^ k + r) := by linarith
    exact_mod_cast this
  · unfold xQ; rw [← heq]; push_cast; field_simp; simp only [EN, ED, S, k]; ring
  · unfold etaDQ; rw [← heq]; push_cast; field_simp; simp only [EN, ED, S, k]; ring

theorem GL_prod_fin (rs : List ℕ) (f : ℕ → ℚ) : (rs.map f).prod = ∏ i : Fin rs.length, f rs[i] := by
  conv_lhs => rw [← List.ofFn_getElem (xs := rs)]
  rw [List.map_ofFn, List.prod_ofFn]; rfl

theorem GL_prod_cast (rs : List ℕ) (g : ℕ → ℕ) :
    (((rs.map g).prod : ℕ) : ℚ) = ∏ i : Fin rs.length, ((g rs[i] : ℕ) : ℚ) := by
  rw [Nat.cast_list_prod, List.map_map]; exact GL_prod_fin rs _

theorem GL_prod_le (rs : List ℕ) (f g : ℕ → ℕ) (h : ∀ r ∈ rs, f r ≤ g r) :
    (rs.map f).prod ≤ (rs.map g).prod := by
  induction rs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun r hr => h r (by simp [hr]))

theorem GL_absdiff (x y : ℕ) : (((x - y) + (y - x) : ℕ) : ℚ) = |(x : ℚ) - y| := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (x : ℚ) ≤ y := by exact_mod_cast h
      linarith)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (y : ℚ) ≤ x := by exact_mod_cast h
      linarith)]

theorem locQ_facts (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (r0 : ℕ) (rs : List ℕ)
    (hd : rs.length ≤ Δ - 1)
    (hr : (RloQ Δ lam / 2 : ℚ) ≤ (r0 : ℚ) / 2 ^ kP Δ lam ∧ (r0 : ℚ) / 2 ^ kP Δ lam ≤ lam)
    (hrs : ∀ r ∈ rs, (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam)
    (hstar : |RstarQ lam (kP Δ lam) (fun i : Fin rs.length => rs[i]) -
      (r0 : ℚ) / 2 ^ kP Δ lam| ≤ deltaQ Δ lam) :
    let k := kP Δ lam
    let rsF : Fin rs.length → ℕ := fun i => rs[i]
    let q := locQ lam.num.toNat lam.den k (etaN Δ lam.num.toNat lam.den)
      (etaD Δ lam.num.toNat lam.den) r0 (scaleS k r0) rs (rs.map (scaleS k))
    0 < q.2.2.2 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧ q.1 ≤ 1 ∧
      (q.2.1 : ℚ) / q.2.2.2 = |c0Q (etaQ Δ lam) lam k r0 rsF| ∧
      ((q.2.2.1 - q.2.1 : ℕ) : ℚ) / q.2.2.2 = PtQ (etaQ Δ lam) lam k r0 rsF ∧
      (q.1 = 1 ↔ 0 ≤ c0Q (etaQ Δ lam) lam k r0 rsF) := by
  intro k rsF q
  obtain ⟨hENp, hEDp⟩ := etaND_pos Δ lam hs
  have heq := etaND_eq Δ lam hs
  have hc0 := center_nums Δ lam hs r0 hr
  have hci := fun r hr' => center_nums Δ lam hs r (hrs r hr')
  simp only [] at hc0 hci
  set a := lam.num.toNat with ha_def
  set b := lam.den with hb_def
  set EN := etaN Δ a b with hEN_def
  set ED := etaD Δ a b with hED_def
  set K := 2 ^ k with hK_def
  set S0 := scaleS k r0 with hS0_def
  set P1 := (rs.map (K + ·)).prod with hP1_def
  set N1 := a * K ^ (rs.length + 1) * ED with hN1_def
  set N2 := b * P1 * r0 * ED with hN2_def
  set Den := b * P1 * EN * S0 with hDen_def
  set Pd := (rs.map fun r => ED * (K + r)).prod with hPd_def
  set Pm := (rs.map fun r => ED * (K + r) - EN * scaleS k r).prod with hPm_def
  set T1 := ((N1 - N2) + (N2 - N1)) * Pm with hT1_def
  have hq : q = (if N2 ≤ N1 then 1 else 0, T1, T1 + N1 * (Pd - Pm), Den * Pm) := by
    simp only [q, locQ, List.zipWith_map_right, List.zipWith_self]; rfl

  have hbpos : 0 < b := lam.den_pos
  have hapos : 0 < a := by have := Rat.num_pos.2 hs.2.1; omega
  have hS0pos : 0 < S0 := hc0.1
  have hP1pos : 0 < P1 := List.prod_pos (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨r, -, rfl⟩ := hx; positivity)
  have hfac : ∀ r ∈ rs, EN * scaleS k r ≤ ED * (K + r) ∧ 0 < ED * (K + r) - EN * scaleS k r := by
    intro r hr'
    obtain ⟨-, hrp, -, h2, -⟩ := hci r hr'
    have h2' : 2 * (EN * scaleS k r) ≤ ED * (K + r) := h2
    have : 0 < ED * (K + r) := Nat.mul_pos hEDp (by positivity)
    constructor <;> omega
  have hPmpos : 0 < Pm := List.prod_pos (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨r, hr', rfl⟩ := hx; exact (hfac r hr').2)
  have hPmd : Pm ≤ Pd := GL_prod_le rs _ _ (fun r hr' => Nat.sub_le _ _)
  have hDenpos : 0 < Den := by positivity

  have hKq : ((K : ℕ) : ℚ) = (2 : ℚ) ^ k := by simp [K]
  have hKpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hP1q : ((P1 : ℕ) : ℚ) = ∏ i : Fin rs.length, ((2 : ℚ) ^ k + rs[i]) := by
    rw [hP1_def, GL_prod_cast]; push_cast; simp only [hKq]
  have hPdq : ((Pd : ℕ) : ℚ) = ∏ i : Fin rs.length, ((ED : ℚ) * ((2 : ℚ) ^ k + rs[i])) := by
    rw [hPd_def, GL_prod_cast]; push_cast; simp only [hKq]
  have hPmq : ((Pm : ℕ) : ℚ) = ∏ i : Fin rs.length, ((ED : ℚ) * ((2 : ℚ) ^ k + rs[i]) -
      EN * scaleS k rs[i]) := by
    rw [hPm_def, GL_prod_cast]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (hfac rs[i] (by simp)).1]; push_cast; simp only [hKq]
  have hlam : (a : ℚ) / b = lam := GL_lam lam hs.2.1
  have hbq : (0 : ℚ) < b := by exact_mod_cast hbpos
  have hEDq : (0 : ℚ) < ED := by exact_mod_cast hEDp
  have hENq : (0 : ℚ) < EN := by exact_mod_cast hENp
  have hS0q : (0 : ℚ) < S0 := by exact_mod_cast hS0pos
  have hP1qpos : (0 : ℚ) < P1 := by exact_mod_cast hP1pos
  have hPmqpos : (0 : ℚ) < Pm := by exact_mod_cast hPmpos
  have hDenq : (0 : ℚ) < Den := by exact_mod_cast hDenpos

  have hRstar : RstarQ lam k rsF = (a : ℚ) * ((2 : ℚ) ^ k) ^ rs.length / (b * P1) := by
    unfold RstarQ
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hP1q, ← hlam]
    simp only [rsF]
    field_simp
  have hc0 : c0Q (etaQ Δ lam) lam k r0 rsF = ((N1 : ℚ) - N2) / Den := by
    unfold c0Q etaDQ
    rw [hRstar, ← heq]
    simp only [hN1_def, hN2_def, hDen_def, hK_def]
    push_cast
    simp only [← hS0_def]
    field_simp
    ring
  have hc1 : c1Q (etaQ Δ lam) lam k r0 rsF = (N1 : ℚ) / Den := by
    unfold c1Q etaDQ
    rw [hRstar, ← heq]
    simp only [hN1_def, hDen_def, hK_def]
    push_cast
    simp only [← hS0_def]
    field_simp
    ring
  have hinv : ∏ i : Fin rs.length, (1 - xQ (etaQ Δ lam) k (rsF i))⁻¹ = (Pd : ℚ) / Pm := by
    rw [hPdq, hPmq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm : (0 : ℚ) < ED * ((2 : ℚ) ^ k + rs[i]) - EN * scaleS k rs[i] := by
      have := (hfac _ (List.getElem_mem (l := rs) i.isLt)).2
      have h2 : ((ED * (K + rs[i]) - EN * scaleS k rs[i] : ℕ) : ℚ) =
          ED * ((2 : ℚ) ^ k + rs[i]) - EN * scaleS k rs[i] := by
        rw [Nat.cast_sub (hfac rs[i] (by simp)).1]; push_cast; simp only [hKq]
      rw [← h2]; exact_mod_cast this
    unfold xQ
    simp only [rsF]
    rw [← heq]
    have hr0 : (0 : ℚ) < (2 : ℚ) ^ k + rs[i] := by positivity
    field_simp
  have hPt : PtQ (etaQ Δ lam) lam k r0 rsF = (N1 : ℚ) * (Pd - Pm) / (Den * Pm) := by
    unfold PtQ
    rw [hc1, hinv]
    field_simp

  have hT1q : (T1 : ℚ) = |(N1 : ℚ) - N2| * Pm := by
    rw [hT1_def, Nat.cast_mul, GL_absdiff]
  have hT1Q : (T1 : ℚ) / (Den * Pm : ℕ) = |c0Q (etaQ Δ lam) lam k r0 rsF| := by
    rw [hc0, abs_div, abs_of_pos hDenq, hT1q]; push_cast
    field_simp
  have hT2Q : ((T1 + N1 * (Pd - Pm) - T1 : ℕ) : ℚ) / (Den * Pm : ℕ) =
      PtQ (etaQ Δ lam) lam k r0 rsF := by
    rw [Nat.add_sub_cancel_left, hPt]; push_cast [Nat.cast_sub hPmd]; rfl
  have hbud := local_budget Δ lam hs rs.length hd r0 rsF hr
    (fun i => hrs _ (List.getElem_mem (l := rs) i.isLt)) hstar
  rw [hq]
  refine ⟨Nat.mul_pos hDenpos hPmpos, Nat.le_add_right _ _, ?_, by split_ifs <;> omega,
    hT1Q, hT2Q, ?_⟩
  · have hsum : ((T1 + N1 * (Pd - Pm) : ℕ) : ℚ) / (Den * Pm : ℕ) =
        |c0Q (etaQ Δ lam) lam k r0 rsF| + PtQ (etaQ Δ lam) lam k r0 rsF := by
      rw [← hT1Q, ← hT2Q, ← add_div, Nat.add_sub_cancel_left]; push_cast; ring
    have hQ : (0 : ℚ) < ((Den * Pm : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hDenpos hPmpos
    have : ((T1 + N1 * (Pd - Pm) : ℕ) : ℚ) / (Den * Pm : ℕ) ≤ 1 := by rw [hsum]; exact hbud.2.1
    rw [div_le_one hQ] at this
    exact_mod_cast this
  · rw [hc0]
    constructor
    · intro h
      split_ifs at h with h1
      · apply div_nonneg _ hDenq.le
        have : (N2 : ℚ) ≤ N1 := by exact_mod_cast h1
        linarith
    · intro h
      have := (div_nonneg_iff.1 h)
      have h1 : (N2 : ℚ) ≤ N1 := by
        rcases this with ⟨h, -⟩ | ⟨-, h⟩
        · linarith
        · linarith
      rw [if_pos (by exact_mod_cast h1)]

section Graph
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem child_not_mem (G : SimpleGraph V) (D : Finset V) (v : V) (hv : v ∉ D)
    (i : Fin (orderedNeighbors G D v).length) :
    (orderedNeighbors G D v)[i.val] ∉ childDeleted G D v i :=
  MBAux.child_not_mem G D v i

end Graph

theorem GL_take (l : List ℕ) (B : ℕ) :
    (((List.range B).map (fun i => l[i]?)).takeWhile Option.isSome).filterMap id = l.take B := by
  induction B generalizing l with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ_eq_map]
    cases l with
    | nil => simp
    | cons a l' =>
      simp only [List.map_cons, List.getElem?_cons_zero, List.map_map]
      rw [List.takeWhile_cons_of_pos (by simp), List.filterMap_cons_some (by rfl), List.take_succ_cons]
      congr 1
      have : ((fun i => (a :: l')[i]?) ∘ Nat.succ) = fun i => l'[i]? := by
        funext i; simp
      rw [this]; exact ih l'

section Instance
variable (I : LocalInstance) (Δ : ℕ)

theorem GL_neighbor (x : I.vertices) (i : ℕ) :
    I.oracle.neighbor x.val i = ((I.adj x).map Subtype.val)[i]? := by
  simp [LocalInstance.oracle, List.getElem?_map]

theorem GL_adj_len (hG : MaxDegreeLE I.graph Δ) (x : I.vertices) : (I.adj x).length ≤ Δ := by
  classical
  have h := hG x
  unfold residualDegree at h
  rw [← List.toFinset_card_of_nodup (I.adj_nodup x)]
  refine le_trans (Finset.card_le_card ?_) h
  intro u hu
  simp only [List.mem_toFinset, I.mem_adj] at hu
  simp [hu]

theorem GL_adjO (hG : MaxDegreeLE I.graph Δ) (x : I.vertices) :
    adjO I.oracle (Δ + 1) x.val = (I.adj x).map Subtype.val := by
  unfold adjO
  have hn : I.oracle.neighbor x.val = fun i => ((I.adj x).map Subtype.val)[i]? :=
    funext (GL_neighbor I x)
  rw [hn, GL_take, List.take_of_length_le]
  have := GL_adj_len I Δ hG x
  simp; omega

theorem oracleOK_instance (κ : ℕ) (hI : ValidInput I Δ) (hL : I.LabelsBounded κ) :
    OracleOK I.oracle Δ (κ * Nat.clog 2 (I.n + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i h
    by_cases hx : x ∈ I.vertices
    · rw [show x = (⟨x, hx⟩ : I.vertices).val from rfl, GL_neighbor] at h ⊢
      rw [List.getElem?_eq_none_iff] at h ⊢; omega
    · simp [LocalInstance.oracle, hx]
  · intro x
    by_cases hx : x ∈ I.vertices
    · rw [show x = (⟨x, hx⟩ : I.vertices).val from rfl, GL_neighbor, List.getElem?_eq_none_iff]
      simpa using GL_adj_len I Δ hI.1 ⟨x, hx⟩
    · simp [LocalInstance.oracle, hx]
  · intro x i w h
    by_cases hx : x ∈ I.vertices
    · rw [show x = (⟨x, hx⟩ : I.vertices).val from rfl, GL_neighbor] at h
      have hw : w ∈ (I.adj ⟨x, hx⟩).map Subtype.val := List.mem_of_getElem? h
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hw
      exact hL y.val y.property
    · simp [LocalInstance.oracle, hx] at h
  · intro x
    by_cases hx : x ∈ I.vertices
    · simp only [LocalInstance.oracle, hx, dif_pos]
      cases I.pin ⟨x, hx⟩ <;> simp [LocalInstance.pinCode]
    · simp [LocalInstance.oracle, hx]

theorem GL_pin (x : I.vertices) : I.oracle.pin x.val = LocalInstance.pinCode (I.pin x) := by
  simp [LocalInstance.oracle]

theorem pinDelO_iff (hG : MaxDegreeLE I.graph Δ) (x : I.vertices) :
    pinDelO I.oracle Δ x.val = decide (x ∈ I.pinDeleted) := by
  classical
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff]
  unfold pinDelO
  rw [GL_adjO I Δ hG, GL_pin]
  simp only [LocalInstance.pinDeleted, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, List.any_map, List.any_eq_true, Function.comp, GL_pin, I.mem_adj,
    bne_iff_ne, ne_eq, beq_iff_eq]
  have hc : ∀ p : Pin, LocalInstance.pinCode p = 1 ↔ p = .occupied := by
    intro p; cases p <;> simp [LocalInstance.pinCode]
  have hc2 : ∀ p : Pin, ¬ LocalInstance.pinCode p = 2 ↔ (p = .unoccupied ∨ p = .occupied) := by
    intro p; cases p <;> simp [LocalInstance.pinCode]
  simp only [hc, hc2]
  constructor
  · rintro ((h | h) | ⟨u, hu, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u, h, hu⟩)
  · rintro (h | h | ⟨u, h, hu⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨u, hu, h⟩

theorem ctxD_nil : ctxD I [] = I.pinDeleted := by
  ext x; simp [ctxD]

theorem GL_mem_ctxD (L : List ℕ) (y : I.vertices) :
    y ∈ ctxD I L ↔ y ∈ I.pinDeleted ∨ y.val ∈ L := by
  simp [ctxD]

theorem residO_eq (hG : MaxDegreeLE I.graph Δ) (L : List ℕ) (x : I.vertices) :
    residO I.oracle Δ L x.val = (orderedNeighbors I.graph (ctxD I L) x).map Subtype.val := by
  classical
  unfold residO
  rw [GL_adjO I Δ hG]
  have h1 : List.Pairwise (· ≤ ·) ((((I.adj x).map Subtype.val).filter
      fun w => !deletedO I.oracle Δ L w).mergeSort (fun a b => decide (a ≤ b))) :=
    (List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; omega)
      (fun a b => by simp; omega) _).imp (by simp)
  have h2 : List.Pairwise (· ≤ ·) ((orderedNeighbors I.graph (ctxD I L) x).map Subtype.val) := by
    rw [List.pairwise_map]
    unfold orderedNeighbors
    exact (Finset.pairwise_sort _ _).imp (fun h => h)
  refine List.Perm.eq_of_pairwise' h1 h2 ((List.mergeSort_perm _ _).trans ?_)
  have nd1 : (((I.adj x).map Subtype.val).filter fun w => !deletedO I.oracle Δ L w).Nodup :=
    ((I.adj_nodup x).map Subtype.val_injective).filter _
  have nd2 : ((orderedNeighbors I.graph (ctxD I L) x).map Subtype.val).Nodup := by
    refine List.Nodup.map Subtype.val_injective ?_
    unfold orderedNeighbors; exact Finset.sort_nodup _ _
  rw [List.perm_ext_iff_of_nodup nd1 nd2]
  intro w
  simp only [List.mem_filter, List.mem_map, MBAux.mem_ordered, I.mem_adj, GL_mem_ctxD]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hd⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    unfold deletedO at hd
    rw [pinDelO_iff I Δ hG] at hd
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not] at hd
    tauto
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    unfold deletedO
    rw [pinDelO_iff I Δ hG]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
    tauto

theorem ctxD_child (hG : MaxDegreeLE I.graph Δ) (L : List ℕ) (x : I.vertices) (i : ℕ)
    (hi : i < (orderedNeighbors I.graph (ctxD I L) x).length) :
    ctxD I (L ++ x.val :: (residO I.oracle Δ L x.val).take i) =
      childDeleted I.graph (ctxD I L) x ⟨i, hi⟩ := by
  classical
  ext y
  rw [GL_mem_ctxD, residO_eq I Δ hG, ← List.map_take]
  unfold childDeleted
  simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, GL_mem_ctxD, List.mem_append,
    List.mem_cons, List.mem_map]
  constructor
  · rintro (h | h | h | ⟨z, hz, hzy⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Subtype.val_injective h))
    · exact Or.inr (Or.inr (Subtype.val_injective hzy ▸ hz))
  · rintro ((h | h) | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr ⟨y, h, rfl⟩))

theorem unfoldO_eq (hG : MaxDegreeLE I.graph Δ) (lam : ℚ) (k H : ℕ) (L : List ℕ)
    (x : I.vertices) :
    unfoldO I.oracle Δ lam k H L x.val = unfoldR I.graph lam k H (ctxD I L) x := by
  induction H generalizing L x with
  | zero => simp [unfoldO, unfoldR]
  | succ H ih =>
    rw [unfoldO, MBAux.unfold_succ]
    congr 1
    unfold childrenO
    simp only [List.map_map]
    have hlen : (residO I.oracle Δ L x.val).length = (orderedNeighbors I.graph (ctxD I L) x).length := by
      rw [residO_eq I Δ hG]; simp
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp]
      have hn : n < (orderedNeighbors I.graph (ctxD I L) x).length := by simpa using h2
      have hg : (residO I.oracle Δ L x.val).getD n 0 =
          ((orderedNeighbors I.graph (ctxD I L) x)[n]).val := by
        rw [residO_eq I Δ hG, List.getD_eq_getElem _ _ (by simpa using hn)]; simp
      rw [hg, ih, ctxD_child I Δ hG L x n hn]
      rfl

end Instance
end HCLS

end


