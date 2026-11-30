-- Prove2me | Definitions.hex_dd.hex_3e.Def_TFIMPhaseDiagram_Classical_M11L_MBND
-- name    : TFIMPhaseDiagram_Classical_M11L_MBND
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:07:15.850486+00:00
-- url     : https://prove2.me/theorems/dd3ef7b0-bc6a-58d7-9bf9-ca216f3633e1
-- title:
--   Theorem 11 program verification, module MBND
-- statement:
--   Library module `MBND` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_f2.hex_60.Def_TFIMPhaseDiagram_Classical_M11L_G_MXCH
import Definitions.hex_fc.hex_0a.Def_TFIMPhaseDiagram_Classical_traceSetup

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma rmax_nonneg (f : ℕ → ℝ) : ∀ n, 0 ≤ rmax f n
  | 0 => le_rfl
  | n + 1 => le_max_of_le_left (rmax_nonneg f n)

lemma le_rmax (f : ℕ → ℝ) : ∀ n i, i < n → f i ≤ rmax f n
  | 0, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact le_max_of_le_left (le_rmax f n i h)
    · subst h; exact le_max_right _ _

lemma rmax_le (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) : ∀ n, (∀ i < n, f i ≤ c) → rmax f n ≤ c
  | 0, _ => hc
  | n + 1, h => max_le (rmax_le f c hc n (fun i hi => h i (by omega))) (h n (by omega))

lemma rmax_eq_iSup (n : ℕ) (hn : 0 < n) (g : Fin n → ℝ) (f : ℕ → ℝ) (hfg : ∀ i : Fin n, f i = g i)
    (hg : ∀ i, 0 ≤ g i) : rmax f n = ⨆ i, g i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have bdd : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  apply le_antisymm
  · exact rmax_le f _ (le_trans (hg ⟨0, hn⟩) (le_ciSup bdd _)) n
      (fun i hi => by rw [hfg ⟨i, hi⟩]; exact le_ciSup bdd _)
  · exact ciSup_le fun i => by rw [← hfg]; exact le_rmax _ _ _ i.isLt

section Ident
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma Jf_eq (i j : ℕ) (hi : i < n) (hj : j < n) : Jf n (inp J h η ε δ q) i j = J ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold Jf; exact inp_J J h η ε δ q i j hi hj

lemma hf_eq (i : ℕ) (hi : i < n) : hf n (inp J h η ε δ q) i = h ⟨i, hi⟩ := by
  unfold hf; exact inp_h J h η ε δ q i hi

lemma ef_eq (i : ℕ) (hi : i < n) : ef n (inp J h η ε δ q) i = η ⟨i, hi⟩ := by
  unfold ef; exact inp_eta J h η ε δ q i hi

lemma eps_eq : inp J h η ε δ q 1 = ε := inp_eps J h η ε δ q

lemma rsv_eq (i : ℕ) (hi : i < n) : rsv n (inp J h η ε δ q) i n = ∑ j, |J ⟨i, hi⟩ j| := by
  unfold rsv; rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [Jf_eq J h η ε δ q i j hi j.isLt]

lemma rnv_eq (hn : 0 < n) : rnv n (inp J h η ε δ q) = rowNorm J := by
  unfold rnv rowNorm
  exact rmax_eq_iSup n hn (fun i => ∑ j, |J i j|) _ (fun i => rsv_eq J h η ε δ q i i.isLt)
    (fun i => Finset.sum_nonneg fun j _ => abs_nonneg _)

lemma mfhv_eq (hn : 0 < n) : mfhv n (inp J h η ε δ q) = maxField h := by
  unfold mfhv maxField
  exact rmax_eq_iSup n hn (fun i => |h i|) _ (fun i => by simp only [hf_eq J h η ε δ q i i.isLt])
    (fun i => abs_nonneg _)

lemma mfev_eq (hn : 0 < n) : mfev n (inp J h η ε δ q) = maxField η := by
  unfold mfev maxField
  exact rmax_eq_iSup n hn (fun i => |η i|) _ (fun i => by simp only [ef_eq J h η ε δ q i i.isLt])
    (fun i => abs_nonneg _)

lemma setav_eq : setav n (inp J h η ε δ q) = ∑ i, |η i| := by
  unfold setav; rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [ef_eq J h η ε δ q i i.isLt]

lemma tcv_eq (i : Fin n) :
    tcv n (inp J h η ε δ q) i = (∑ j ∈ Finset.univ.erase i, |J i j|) + |h i| := by
  unfold tcv
  rw [rsv_eq J h η ε δ q i i.isLt, Jf_eq J h η ε δ q i i i.isLt i.isLt, hf_eq J h η ε δ q i i.isLt,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

lemma tcmv_eq (hn : 0 < n) : tcmv n (inp J h η ε δ q) + tcmv n (inp J h η ε δ q) = trotterConstant J h := by
  unfold tcmv trotterConstant
  rw [rmax_eq_iSup n hn (fun i => (∑ j ∈ Finset.univ.erase i, |J i j|) + |h i|) _
    (fun i => tcv_eq J h η ε δ q i)
    (fun i => add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (abs_nonneg _))]
  ring

lemma ncv_eq (hn : 0 < n) :
    ncv n (inp J h η ε δ q) = (n : ℝ) * (rowNorm J + maxField h + maxField η) := by
  unfold ncv; rw [rnv_eq J h η ε δ q hn, mfhv_eq J h η ε δ q hn, mfev_eq J h η ε δ q hn]

end Ident

lemma sqrt_le_add_one (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sqrt_nonneg x
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

theorem M_bounds (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (q : Query n) :
    let M := Mv n (inp J h η ε δ q)
    3 ≤ M ∧ (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4) ∧
      (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
        (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))) := by
  intro M
  set inpf := inp J h η ε δ q with hinpf
  have hMB : Bm n inpf ≤ (M : ℝ) := by
    show Bm n inpf ≤ ((⌊Bm n inpf⌋₊ + 3 : ℕ) : ℝ)
    push_cast
    have := Nat.lt_floor_add_one (Bm n inpf)
    linarith
  have he : inpf 1 = ε := eps_eq J h η ε δ q
  have htc := tcmv_eq J h η ε δ q hn
  have hset := setav_eq J h η ε δ q
  have hnc := ncv_eq J h η ε δ q hn
  have tc0 : 0 ≤ tcmv n inpf := rmax_nonneg _ _
  have st0 : 0 ≤ setav n inpf := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nc0 : 0 ≤ ncv n inpf := by
    unfold ncv
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (rmax_nonneg _ _) (rmax_nonneg _ _))
      (rmax_nonneg _ _))
  have L0 : 0 ≤ Lr n inpf := Nat.cast_nonneg _
  have me0 : 0 ≤ mfev n inpf := rmax_nonneg _ _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold Bm at hMB
  rw [he] at hMB
  set tc := tcmv n inpf
  set st := setav n inpf
  set nc := ncv n inpf
  have T1 : 0 ≤ (tc + tc) * ((tc + tc + 1) * n + (st + st)) * 4 / ε := by positivity
  have T2 : 0 ≤ nc * 30 / ε := by positivity
  have T3 : 0 ≤ (nc * nc * nc * 2 / ε + 1) * 15 := by positivity
  have T4 : 0 ≤ (Lr n inpf + Lr n inpf) * mfev n inpf := by positivity
  refine ⟨by show 3 ≤ ⌊Bm n inpf⌋₊ + 3; omega, ?_, ?_⟩
  · rw [← htc, ← hset, ge_iff_le]
    have : (tc + tc) * ((tc + tc + 1) * n + 2 * st) / (ε / 4) =
        (tc + tc) * ((tc + tc + 1) * n + (st + st)) * 4 / ε := by
      field_simp; try ring
    rw [this]; linarith
  · rw [← hnc, ge_iff_le]
    have hs := sqrt_le_add_one (nc ^ 3 / (ε / 2)) (by positivity)
    have e1 : nc / (ε / 2) * 15 = nc * 30 / ε := by field_simp; try ring
    have e2 : (nc ^ 3 / (ε / 2) + 1) * 15 = (nc * nc * nc * 2 / ε + 1) * 15 := by field_simp; try ring
    have hm : max (nc / (ε / 2)) (Real.sqrt (nc ^ 3 / (ε / 2))) ≤
        nc / (ε / 2) + (nc ^ 3 / (ε / 2) + 1) := by
      have a0 : 0 ≤ nc / (ε / 2) := by positivity
      have b0 : 0 ≤ nc ^ 3 / (ε / 2) + 1 := by positivity
      exact max_le (by linarith) (by linarith)
    nlinarith
end TFIMPhaseDiagram.Classical.M11


