-- Prove2me | Definitions.hex_af.hex_6b.Def_CB_198
-- name    : CB_198
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:19:43.538974+00:00
-- url     : https://prove2.me/theorems/af6ba2da-1e4c-5f37-b6bc-193d39b1f240
-- title:
--   Coordinating Boundaries library, part 198
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ASM2.Defs`, `Solutions.ASM2.Inner`, `Solutions.ASM2.Bounds`, `Solutions.ASM2.Main` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_212`, `Definitions.Def_CB_147`, `Definitions.Def_CB_214`, `Definitions.Def_CB_22`, `Definitions.Def_CB_23`, `Definitions.Def_CB_32`, `Definitions.Def_CB_60`, `Definitions.Def_CB_66`, `Definitions.Def_CB_68`, `Definitions.Def_CB_83`, `Definitions.Def_CB_87`, `Definitions.Def_CB_90`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Theorems.hex_67.hex_aa.Thm_CoordBoundaries_Throughput_global_job_rounding
import Definitions.hex_f4.hex_cb.Def_CB_212
import Definitions.hex_90.hex_56.Def_CB_147
import Definitions.hex_b8.hex_44.Def_CB_214
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_01.hex_3d.Def_CB_23
import Definitions.hex_7e.hex_dc.Def_CB_32
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_b7.hex_08.Def_CB_66
import Definitions.hex_3c.hex_48.Def_CB_68
import Definitions.hex_53.hex_25.Def_CB_83
import Definitions.hex_7d.hex_8a.Def_CB_87
import Definitions.hex_83.hex_34.Def_CB_90

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.ASM2
open Alg Smp M1 M2
noncomputable def CANDS := Classical.choose exists_cands1
noncomputable def CC := Classical.choose exists_cc
noncomputable def COL := Classical.choose exists_col
noncomputable def WIT := Classical.choose exists_wit
noncomputable def STG := Classical.choose exists_stage
theorem WIT_pt : ComputableInPolyTime WIT encWitIn encS := (Classical.choose_spec exists_wit).1
noncomputable def A2 := Classical.choose (exists_alg2 WIT WIT_pt)
noncomputable def GLB := Classical.choose (exists_glob WIT WIT_pt)
def DeltaL (q : ℕ) (L : LInst) : ℕ := 4 * q ^ 4 * (Nat.log 2 (MRG.tP L) + 1)
def kmaxL (l : List (PartL × ℕ)) : ℕ :=
  ((l.map Prod.snd).filter (fun k => (l.map Prod.snd).all (fun k' => decide (k' ≤ k)))).headD 0
noncomputable def cands (x : ℕ × ℕ × LInst × List Bool) : List (PartL × ℕ) :=
  CANDS (x.1, DeltaL x.1 x.2.2.1, x.2.1, x.2.2.1)
noncomputable def rhos (x : ℕ × ℕ × LInst × List Bool) : List (List ℕ) :=
  COL (x.1, kmaxL (cands x), x.2.2.1.2.length, x.2.1 / 2, x.2.2.2)
noncomputable def body (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ) (d : OutL) : LSched :=
  better x.2.2.1 (A2 ((cd.1, d), x.2.2.1, (x.2.1, Nat.log 2 x.2.1), x.2.2.2.drop (x.2.1 / 2)))
    (GLB ((cd.1, d), x.2.2.1, (x.1, x.2.1, Nat.log 2 x.2.1), x.2.2.2.drop (x.2.1 / 2)))
noncomputable def run (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ) : LSched :=
  (STG ((x.1, DeltaL x.1 x.2.2.1, cd.2, x.2.1), cd.1, rhos x, x.2.2.1)).elim [] (body x cd)
noncomputable def ccOut (x : ℕ × ℕ × LInst × List Bool) : LSched :=
  CC (x.1, Nat.log 2 x.2.1 / 8, x.2.1, x.2.2.1, x.2.2.2)
noncomputable def mn (x : ℕ × ℕ × LInst × List Bool) : LSched :=
  ((cands x).map (run x)).foldl (better x.2.2.1) (ccOut x)
theorem clean_of_feasB {L : LInst} {s : LSched} (h : feasB L s = true) : clean L s = s := by
  simp [clean, h]
theorem fold_better (L : LInst) : ∀ (l : List LSched) (acc : LSched), feasB L acc = true →
    feasB L (l.foldl (better L) acc) = true ∧ acc.length ≤ (l.foldl (better L) acc).length ∧
      ∀ t ∈ l, (clean L t).length ≤ (l.foldl (better L) acc).length
  | [], acc, h => ⟨h, le_rfl, by simp⟩
  | t :: l, acc, h => by
    obtain ⟨h1, h2, h3⟩ := fold_better L l (better L acc t) (feasB_better' L acc t)
    have hl := better_ge_left' L acc t
    have hr := better_ge_right' L acc t
    rw [clean_of_feasB h] at hl
    refine ⟨h1, hl.trans h2, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hr.trans h2
    · exact h3 u hu
theorem cc_feas (x : ℕ × ℕ × LInst × List Bool) : feasB x.2.2.1 (ccOut x) = true :=
  (Classical.choose_spec exists_cc).2.1 _
theorem mn_feas (x : ℕ × ℕ × LInst × List Bool) : feasB x.2.2.1 (mn x) = true :=
  (fold_better _ _ _ (cc_feas x)).1
theorem mn_ge_cc (x : ℕ × ℕ × LInst × List Bool) : (ccOut x).length ≤ (clean x.2.2.1 (mn x)).length := by
  rw [clean_of_feasB (mn_feas x)]
  exact (fold_better _ _ _ (cc_feas x)).2.1
theorem mn_ge_run (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ) (hcd : cd ∈ cands x) :
    (clean x.2.2.1 (run x cd)).length ≤ (clean x.2.2.1 (mn x)).length := by
  rw [clean_of_feasB (mn_feas x)]
  exact (fold_better _ _ _ (cc_feas x)).2.2 _ (List.mem_map.mpr ⟨cd, hcd, rfl⟩)
theorem run_some (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ) (d : OutL)
    (h : STG ((x.1, DeltaL x.1 x.2.2.1, cd.2, x.2.1), cd.1, rhos x, x.2.2.1) = some d) :
    run x cd = body x cd d := by
  unfold run; rw [h]; rfl
theorem body_ge (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ) (d : OutL) :
    (clean x.2.2.1 (A2 ((cd.1, d), x.2.2.1, (x.2.1, Nat.log 2 x.2.1), x.2.2.2.drop (x.2.1 / 2)))).length
        ≤ (clean x.2.2.1 (body x cd d)).length ∧
    (clean x.2.2.1 (GLB ((cd.1, d), x.2.2.1, (x.1, x.2.1, Nat.log 2 x.2.1),
        x.2.2.2.drop (x.2.1 / 2)))).length ≤ (clean x.2.2.1 (body x cd d)).length := by
  unfold body
  rw [clean_of_feasB (feasB_better' _ _ _)]
  exact ⟨better_ge_left' _ _ _, better_ge_right' _ _ _⟩
theorem kmaxL_spec (l : List (PartL × ℕ)) (cd : PartL × ℕ) (hcd : cd ∈ l) :
    cd.2 ≤ kmaxL l ∧ ∃ cd' ∈ l, cd'.2 = kmaxL l := by
  set M := l.map Prod.snd with hM
  have hne : M ≠ [] := by
    intro h; rw [hM, List.map_eq_nil_iff] at h; subst h; simp at hcd
  obtain ⟨a, haM, hmax⟩ : ∃ a ∈ M, ∀ b ∈ M, b ≤ a :=
    ⟨M.maximum_of_length_pos (List.length_pos_iff.mpr hne),
     List.maximum_of_length_pos_mem _, fun b hb => List.le_maximum_of_length_pos_of_mem hb _⟩
  have hfne : M.filter (fun k => M.all (fun k' => decide (k' ≤ k))) ≠ [] := by
    intro h
    have : a ∈ M.filter (fun k => M.all (fun k' => decide (k' ≤ k))) := by
      rw [List.mem_filter]; refine ⟨haM, ?_⟩
      rw [List.all_eq_true]; intro b hb; simpa using hmax b hb
    rw [h] at this; simp at this
  obtain ⟨h0, t, hht⟩ := List.exists_cons_of_ne_nil hfne
  have hk : kmaxL l = h0 := by
    show (M.filter _).headD 0 = h0
    rw [hht]; rfl
  have hmem : h0 ∈ M.filter (fun k => M.all (fun k' => decide (k' ≤ k))) := by
    rw [hht]; exact List.mem_cons_self
  rw [List.mem_filter, List.all_eq_true] at hmem
  refine ⟨?_, ?_⟩
  · rw [hk]; simpa using hmem.2 cd.2 (List.mem_map.mpr ⟨cd, hcd, rfl⟩)
  · obtain ⟨cd', hcd', he⟩ := List.mem_map.mp hmem.1
    exact ⟨cd', hcd', by rw [hk]; exact he⟩
end CoordBoundaries.Throughput.ASM2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.ASM2
open Alg Smp M1 M2
theorem avgC_mono' (R : ℕ) (f g : List Bool → ℝ) (h : ∀ l, f l ≤ g l) : avgC R f ≤ avgC R g := by
  unfold avgC
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => h _) (by positivity)
theorem avgC_nonneg (R : ℕ) (f : List Bool → ℝ) (h : ∀ l, 0 ≤ f l) : 0 ≤ avgC R f := by
  unfold avgC
  exact div_nonneg (Finset.sum_nonneg fun d _ => h _) (by positivity)
theorem avgC_const_mul (R : ℕ) (a : ℝ) (f : List Bool → ℝ) :
    avgC R (fun l => a * f l) = a * avgC R f := by
  unfold avgC; rw [← Finset.mul_sum, mul_div_assoc]
theorem avg_split (R fc : ℕ) (h : fc ≤ R) (F : List Bool → ℝ) :
    avgC R F = avgC fc (fun c1 => avgC (R - fc) (fun c2 => F (c1 ++ c2))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact avgC_add _ _ _
theorem col_take (q K n f : ℕ) (c1 c2 : List Bool) (h : c1.length = f) :
    COL (q, K, n, f, c1 ++ c2) = COL (q, K, n, f, c1) := by
  have h1 := (Classical.choose_spec exists_col).2.2.1 q K n f (c1 ++ c2)
  have h2 := (Classical.choose_spec exists_col).2.2.1 q K n f c1
  have e1 : (c1 ++ c2).take f = c1 := by rw [← h]; simp
  have e2 : c1.take f = c1 := by rw [← h]; simp
  change COL _ = COL _ at h1 h2
  rw [h1, h2, e1, e2]
theorem T_ofInst (I : Instance) : MRG.tP (ofInst I) = I.T := by
  rw [MRG.tP_eq, MRG.tL_ofInst]
theorem DeltaL_ofInst (q : ℕ) (I : Instance) :
    DeltaL q (ofInst I) = 4 * q ^ 4 * (Nat.log 2 I.T + 1) := by
  unfold DeltaL; rw [T_ofInst]
variable {I : Instance} {P : Partition I.T}
theorem inner {q : ℕ} (hq : 100 ≤ q) (hI : I.Valid) (hOPT : 1 ≤ OPT I)
    {fuel R : ℕ} {cd : PartL × ℕ} (hcd : cd ∈ cands (q, fuel, ofInst I, []))
    (hP : PartOf cd.1 P) (hK : 1 ≤ cd.2) {d : OutL} {c1 : List Bool} (hc1 : c1.length = fuel / 2)
    (hd : STG ((q, DeltaL q (ofInst I), cd.2, fuel), cd.1,
      COL (q, kmaxL (cands (q, fuel, ofInst I, [])), I.n, fuel / 2, c1), ofInst I) = some d)
    (hF : (1 - 3 * eta q) * (OPT I : ℝ) ≤ P.margF (yOf d))
    (hblk : BlkOK I P cd.2 d) (hcopy : P.IsCopy cd.2 (yOf d) (xOf d))
    (hbase : P.BaseOK cd.2 (DeltaL q (ofInst I)) q (yOf d))
    (hs : ∀ s : ConfigSol I P cd.2, s.x = xOf d →
      s.ProjConsistent (HOf d) (piOf d) ∧ ((s.JmissOf (HOf d)).card : ℝ) ≤ eta q * s.F ∧
      s.DenseBlocks (DeltaL q (ofInst I)) q ∧ s.DenseSuper q ∧ s.F = P.margF (yOf d))
    (hwit : ∀ k C, C ∈ P.configs cd.2 k →
      P.WitnessIn k C (schedOf I (WIT (fuel, P.lo k, P.hi k, jl C, ofInst I))))
    (hcoins : 4 * (I.n + 1) * (szOut d + 1) * Nat.log 2 fuel ≤ R - fuel / 2)
    (herr : 4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ Nat.log 2 fuel ≤ eta q) :
    ((17 / 21 - 8 * eta q) * (1 - 3 * eta q) - eta q) * (OPT I : ℝ) ≤
      avgC (R - fuel / 2) (fun c2 => ((clean (ofInst I) (mn (q, fuel, ofInst I, c1 ++ c2))).length : ℝ)) := by
  set L := ofInst I with hL
  set K := cd.2 with hKdef
  set Δ := DeltaL q L with hΔdef
  have hjob : ∀ j, ∑ k, ∑ C ∈ (P.configs K k).filter (fun C => j ∈ C), xOf (P := P) d k C ≤ 1 := by
    intro j
    rw [Finset.sum_congr rfl fun k _ => hcopy.2.2.2 j k]
    exact hbase.1 j
  let s : ConfigSol I P K :=
    { x := xOf d, x_nonneg := hcopy.1, x_supp := hcopy.2.1, x_sum := hcopy.2.2.1,
      store := fun k C => schedOf I (WIT (fuel, P.lo k, P.hi k, jl C, L)),
      store_ok := hwit, job_le := hjob }
  obtain ⟨hPC, hJ, hD1, hD2, hFeq⟩ := hs s rfl
  have hΔ1 : 1 ≤ Δ := by
    rw [hΔdef, DeltaL_ofInst]
    have : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h35 := (theorem_3_5 hI hq hK hΔ1 s hD1 hD2).2 (HOf d) (piOf d) hPC hJ
  obtain ⟨X, side, μ, hX, hside, hlaw, hmarg, hsep, hb⟩ :=
    (Classical.choose_spec (exists_alg2 WIT WIT_pt)).2 I hI P K cd.1 d s fuel hP hblk rfl hcopy
      (fun _ _ _ => rfl) hPC
  have hG35 := (h35 X hX side hside).2.2.2 μ hlaw hmarg hsep _ (R4.coupling s μ hlaw)
  have hA2 := hb (Nat.log 2 fuel) (R - fuel / 2) hcoins
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hΔ' : 4 * ((Nat.log 2 I.T : ℝ) + 1) / eta q ^ 4 ≤ (Δ : ℝ) := by
    rw [hΔdef, DeltaL_ofInst, R4.eta_eq]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    field_simp
    exact le_refl _
  obtain ⟨hgf, hgr⟩ := global_job_rounding hI hq s hΔ' hD1
  have hGL := (Classical.choose_spec (exists_glob WIT WIT_pt)).2 q hq I hI P K cd.1 d s fuel hP hblk
    rfl hcopy (fun _ _ _ => rfl) (hgf (fun j => (j : ℕ)) Fin.val_injective) (Nat.log 2 fuel)
    (R - fuel / 2) hcoins
  have hpt : ∀ c2 : List Bool,
      ((clean L (A2 ((cd.1, d), L, (fuel, Nat.log 2 fuel), c2))).length : ℝ) ≤
        ((clean L (mn (q, fuel, L, c1 ++ c2))).length : ℝ) ∧
      ((clean L (GLB ((cd.1, d), L, (q, fuel, Nat.log 2 fuel), c2))).length : ℝ) ≤
        ((clean L (mn (q, fuel, L, c1 ++ c2))).length : ℝ) := by
    intro c2
    have hrh : rhos (q, fuel, L, c1 ++ c2) =
        COL (q, kmaxL (cands (q, fuel, ofInst I, [])), I.n, fuel / 2, c1) := by
      unfold rhos
      rw [show (L.2.length) = I.n by simp [hL, ofInst]]
      exact col_take _ _ _ _ c1 c2 hc1
    have hrun : run (q, fuel, L, c1 ++ c2) cd = body (q, fuel, L, c1 ++ c2) cd d := by
      apply run_some
      rw [hrh]; exact hd
    have hdrop : (c1 ++ c2).drop (fuel / 2) = c2 := by rw [← hc1]; simp
    have hmn := mn_ge_run (q, fuel, L, c1 ++ c2) cd hcd
    rw [hrun] at hmn
    have hbg := body_ge (q, fuel, L, c1 ++ c2) cd d
    simp only [hdrop] at hbg
    exact ⟨by exact_mod_cast hbg.1.trans hmn, by exact_mod_cast hbg.2.trans hmn⟩
  have ha := avgC_mono' (R - fuel / 2) _ _ fun c2 => (hpt c2).1
  have hg := avgC_mono' (R - fuel / 2) _ _ fun c2 => (hpt c2).2
  change _ ≤ avgC (R - fuel / 2) (fun cs => ((clean L (A2 ((cd.1, d), L, (fuel, Nat.log 2 fuel), cs))).length : ℝ)) at hA2
  change _ ≤ avgC (R - fuel / 2) (fun cs => ((clean L (GLB ((cd.1, d), L, (q, fuel, Nat.log 2 fuel), cs))).length : ℝ)) at hGL
  have hFLG := R4.F_eq s
  have hF0 : 0 ≤ s.F := Finset.sum_nonneg fun j _ => R4.yj_nonneg s j
  have hG0 : 0 ≤ s.G := Finset.sum_nonneg fun j _ => R4.yj_nonneg s j
  set e := eta q with he
  have he0 : 0 < e := by rw [he, R4.eta_eq]; positivity
  have he1 : e ≤ 1 / 100 := by
    rw [he, R4.eta_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hq)
  have hOPT1 : (1 : ℝ) ≤ OPT I := by exact_mod_cast hOPT
  set err := 4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ Nat.log 2 fuel
  set M := avgC (R - fuel / 2) (fun c2 => ((clean L (mn (q, fuel, L, c1 ++ c2))).length : ℝ))
  have hM : 17 / 21 * s.F - 8 * e * s.F - err ≤ M := by nlinarith
  have hFm : (1 - 3 * e) * (OPT I : ℝ) ≤ s.F := by rw [hFeq]; exact hF
  have hc : 0 ≤ 17 / 21 - 8 * e := by linarith
  have := mul_le_mul_of_nonneg_left hFm hc
  nlinarith
end CoordBoundaries.Throughput.ASM2
end
section
open Classical
namespace CoordBoundaries.Throughput.ASM2
open Alg Smp M1 M2
theorem avgC_mono_len (R : ℕ) (f g : List Bool → ℝ) (h : ∀ l : List Bool, l.length = R → f l ≤ g l) :
    avgC R f ≤ avgC R g := by
  unfold avgC
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => h _ (List.length_ofFn)) (by positivity)
theorem extract_avg {R : ℕ} {a : ℝ} {F : List Bool → ℝ} (h : a ≤ avgC R F) :
    ∃ F', F' = F ∧ a ≤ avgC R F' := ⟨F, rfl, h⟩
theorem two_pow_lg_le (n T : ℕ) : 2 ^ (Nat.log 2 T + 1) ≤ (n + 2) * (T + 2) := by
  have h1 : 2 ^ Nat.log 2 T ≤ T + 1 := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · exact (Nat.pow_log_le_self 2 hT.ne').trans (by omega)
  calc 2 ^ (Nat.log 2 T + 1) = 2 * 2 ^ Nat.log 2 T := by ring
    _ ≤ 2 * (T + 2) := by omega
    _ ≤ (n + 2) * (T + 2) := Nat.mul_le_mul_right _ (by omega)
theorem N_ge (n T : ℕ) : 4 ≤ (n + 2) * (T + 2) := by nlinarith
theorem self_le_pow (N a : ℕ) (hN : 2 ≤ N) : a ≤ N ^ a :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN a)
theorem two_pow_le_N (n T a K : ℕ) (h : K ≤ a * (Nat.log 2 T + 1)) :
    2 ^ K ≤ ((n + 2) * (T + 2)) ^ a := by
  calc 2 ^ K ≤ 2 ^ (a * (Nat.log 2 T + 1)) := Nat.pow_le_pow_right (by norm_num) h
    _ = (2 ^ (Nat.log 2 T + 1)) ^ a := by rw [← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_lg_le n T) a
theorem delta_le (q n T : ℕ) :
    (n + 2) * (4 * q ^ 4 * (Nat.log 2 T + 1) + 2) ≤ ((n + 2) * (T + 2)) ^ (4 * q ^ 4 + 4) := by
  set N := (n + 2) * (T + 2)
  have hN : 2 ≤ N := by have := N_ge n T; omega
  have hn : n + 2 ≤ N := Nat.le_mul_of_pos_right _ (by omega)
  have hl : Nat.log 2 T + 1 ≤ N := (Nat.lt_two_pow_self).le.trans (two_pow_lg_le n T)
  have hq : 4 * q ^ 4 + 2 ≤ N ^ (4 * q ^ 4 + 2) := self_le_pow N _ hN
  calc (n + 2) * (4 * q ^ 4 * (Nat.log 2 T + 1) + 2)
      ≤ N * ((4 * q ^ 4 + 2) * (Nat.log 2 T + 1)) := by
        apply Nat.mul_le_mul hn; nlinarith
    _ ≤ N * (N ^ (4 * q ^ 4 + 2) * N) := by gcongr
    _ = N ^ (4 * q ^ 4 + 4) := by ring
theorem coins_err (n sz q fuel R : ℕ) (hq : 1 ≤ q) (h256 : 256 ≤ fuel)
    (hbig : 128 * q * (n + 1) ^ 2 * (sz + 1) ^ 2 ≤ fuel) (hR : fuel ≤ R) :
    4 * (n + 1) * (sz + 1) * Nat.log 2 fuel ≤ R - fuel / 2 ∧
      4 * ((n : ℝ) + 1) ^ 2 * ((sz : ℝ) + 1) ^ 2 / 2 ^ Nat.log 2 fuel ≤ 1 / (q : ℝ) := by
  set b := Nat.log 2 fuel
  have hf0 : fuel ≠ 0 := by omega
  have h1 : 2 ^ b ≤ fuel := Nat.pow_log_le_self 2 hf0
  have h2 : fuel < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) fuel
  have hb8 : 8 ≤ b := by
    by_contra hcon
    have : 2 ^ (b + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hX : 64 * (q * (n + 1) ^ 2 * (sz + 1) ^ 2) < 2 ^ b := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    nlinarith
  have hq' : 1 ≤ q * (n + 1) ^ 2 * (sz + 1) ^ 2 := by
    have : 1 ≤ (n + 1) ^ 2 * (sz + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  refine ⟨?_, ?_⟩
  · set A := 8 * (n + 1) * (sz + 1)
    have hA : A ^ 2 ≤ 2 ^ b := by
      have : A ^ 2 = 64 * ((n + 1) ^ 2 * (sz + 1) ^ 2) := by ring
      rw [this]; nlinarith
    have hbb : b ^ 2 ≤ 2 ^ b := (R4.sq_le_two_pow b (by omega)).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hAb : A * b ≤ 2 ^ b := by
      have : (A * b) ^ 2 ≤ (2 ^ b) ^ 2 := by rw [mul_pow, sq (2 ^ b)]; exact Nat.mul_le_mul hA hbb
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    have : 2 * (4 * (n + 1) * (sz + 1) * b) = A * b := by ring
    omega
  · have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [div_le_div_iff₀ (by positivity) hqr]
    have : ((4 * (n + 1) ^ 2 * (sz + 1) ^ 2 * q : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * (n + 1) ^ 2 * (sz + 1) ^ 2 * q ≤ 2 ^ b by nlinarith)
    push_cast at this
    linarith
theorem len_le_n_cert {I : Instance} {P : Partition I.T} {q Δ K : ℕ} (hm : 1 ≤ I.m) (hq : 1 ≤ q)
    (hΔ : 1 ≤ Δ) {O : Sched I} (hO : P.Certifies q Δ K O) : P.len ≤ I.n := by
  have hD := hO.2.2.2.2.2.1
  have hc : ((scheduled O).card : ℝ) ≤ I.n := by
    have := Finset.card_le_univ (scheduled O); simp only [Fintype.card_fin] at this
    exact_mod_cast this
  rw [R4.eta_eq] at hD
  have hm' : (1 : ℝ) ≤ I.m := by exact_mod_cast hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h0 : (0 : ℝ) ≤ P.len := by positivity
  have e : (I.m : ℝ) * Δ * P.len / (1 / (q : ℝ)) = I.m * Δ * P.len * q := by field_simp
  rw [e] at hD
  have h1 : (P.len : ℝ) ≤ I.m * Δ * P.len * q := by
    have a1 : (P.len : ℝ) ≤ I.m * P.len := by nlinarith
    have a2 : (I.m : ℝ) * P.len ≤ I.m * Δ * P.len := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ I.m) h0]
    have a3 : (I.m : ℝ) * Δ * P.len ≤ I.m * Δ * P.len * q := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ I.m) (by linarith : (0:ℝ) ≤ Δ)) h0]
    linarith
  exact_mod_cast (h1.trans hD).trans hc
theorem coef_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 100) :
    0 ≤ (17 / 21 - 8 * t) * (1 - 3 * t) - t := by
  have h1 : (0.72 : ℝ) ≤ 17 / 21 - 8 * t := by linarith
  have h2 : (0.97 : ℝ) ≤ 1 - 3 * t := by linarith
  have h3 : (0.72 : ℝ) * 0.97 ≤ (17 / 21 - 8 * t) * (1 - 3 * t) :=
    mul_le_mul h1 h2 (by norm_num) (by linarith)
  linarith
theorem final_arith (t O : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 100) (hO : 0 ≤ O) :
    (17 / 21 - 100 * t) * O ≤ (((17 / 21 - 8 * t) * (1 - 3 * t) - t) * O) * (1 - t) := by
  have hc : 17 / 21 - 100 * t ≤ ((17 / 21 - 8 * t) * (1 - 3 * t) - t) * (1 - t) := by
    nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]
  have := mul_le_mul_of_nonneg_right hc hO
  calc (17 / 21 - 100 * t) * O ≤ ((17 / 21 - 8 * t) * (1 - 3 * t) - t) * (1 - t) * O := this
    _ = _ := by ring
end CoordBoundaries.Throughput.ASM2
end
section
open Classical
namespace CoordBoundaries.Throughput.ASM2
open Alg Smp M1 M2
theorem mn_spec : ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m →
    I.m ≤ mb → H ≤ OPT I → ∀ fuel R : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel → fuel ≤ R →
    (17 / 21 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
      avgC R (fun cs => ((clean (ofInst I) (mn (q, fuel, ofInst I, cs))).length : ℝ)) := by
  intro q hq mb
  have hq1 : 1 ≤ q := by omega
  obtain ⟨H0, ec, Kc, hc⟩ := (Classical.choose_spec exists_cands1).2 q hq mb
  obtain ⟨ecc, hcc⟩ := (Classical.choose_spec exists_cc).2.2 q hq1
  obtain ⟨ecol, hcol⟩ := (Classical.choose_spec exists_col).2.2.2 q hq1
  set c1 := 4 * Kc * q ^ 4 with hc1def
  set c2 := 8 * Kc * q ^ 4 with hc2def
  obtain ⟨ewit, hwit⟩ := (Classical.choose_spec exists_wit).2 c2
  obtain ⟨estg, hstg⟩ := (Classical.choose_spec exists_stage).2 q hq c2
  set a1 := (c1 + 1) * ecol with ha1
  set a2 := (a1 + 2) * estg with ha2
  set E := ec * (4 * q ^ 4 + 4) + (a1 + 1) + a2 + ewit + (q + 2 * a2 + 8) + (2 * ecc + 2) +
    (32 * H0 * q ^ 4 + 4) + 4 with hE
  clear_value E a2 a1 c2 c1
  refine ⟨0, E, ?_⟩
  intro I hI hm1 hmb _ fuel R hf hR
  set N := (I.n + 2) * (I.T + 2) with hN
  clear_value N
  have hN4 : 4 ≤ N := by rw [hN]; exact N_ge _ _
  have hN2 : 2 ≤ N := by omega
  have hfe : ∀ a, a ≤ E → N ^ a ≤ fuel := fun a ha =>
    le_trans (Nat.pow_le_pow_right (by omega) ha) hf
  have hnN : I.n + 2 ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega)
  set L := ofInst I with hL
  have hnL : L.2.length = I.n := by simp [hL, ofInst]
  have hqr : (100 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  set t := 1 / (q : ℝ) with ht
  clear_value t
  have htpos : 0 < t := by rw [ht]; positivity
  have ht100 : t ≤ 1 / 100 := by
    rw [ht]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqr
  have e100 : 100 / (q : ℝ) = 100 * t := by rw [ht]; ring
  rw [e100]
  have havg0 : 0 ≤ avgC R (fun cs => ((clean L (mn (q, fuel, L, cs))).length : ℝ)) :=
    avgC_nonneg _ _ fun _ => Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (OPT I) with hO0 | hOpos
  · rw [hO0]; simpa using havg0
  have hOPT1 : (1 : ℝ) ≤ OPT I := by exact_mod_cast hOpos
  set lg := Nat.log 2 I.T with hlg
  set Δ := DeltaL q L with hΔdef
  have hΔ : Δ = 4 * q ^ 4 * (lg + 1) := DeltaL_ofInst q I
  have hΔ1 : 1 ≤ Δ := by
    rw [hΔ]; have : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  by_cases hsmall : OPT I < H0 * Δ
  · 
    set k := Nat.log 2 fuel / 8 with hk
    have hpow : 2 ^ (8 * (H0 * Δ) + 8) ≤ fuel := by
      have h1 : 2 ^ (8 * (H0 * Δ)) ≤ N ^ (32 * H0 * q ^ 4) := by
        rw [hN]; exact two_pow_le_N _ _ _ _ (by rw [hΔ]; nlinarith)
      have h2 : 2 ^ 8 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hN4 4)
      calc 2 ^ (8 * (H0 * Δ) + 8) = 2 ^ (8 * (H0 * Δ)) * 2 ^ 8 := by rw [pow_add]
        _ ≤ N ^ (32 * H0 * q ^ 4) * N ^ 4 := Nat.mul_le_mul h1 h2
        _ = N ^ (32 * H0 * q ^ 4 + 4) := by rw [← pow_add]
        _ ≤ fuel := hfe _ (by omega)
    have hlog : 8 * (H0 * Δ) + 8 ≤ Nat.log 2 fuel :=
      Nat.le_log_of_pow_le (by norm_num) hpow
    have hkO : OPT I ≤ k := by rw [hk]; omega
    have hA0 : (I.n + 2) ^ ecc * (I.T + 2) ≤ N ^ (ecc + 1) := by
      calc (I.n + 2) ^ ecc * (I.T + 2) ≤ N ^ ecc * N :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hnN _) (by rw [hN]; exact Nat.le_mul_of_pos_left _ (by omega))
        _ = N ^ (ecc + 1) := by ring
    have hA : ((I.n + 2) ^ ecc * (I.T + 2)) ^ 2 ≤ fuel := by
      calc ((I.n + 2) ^ ecc * (I.T + 2)) ^ 2 ≤ (N ^ (ecc + 1)) ^ 2 := Nat.pow_le_pow_left hA0 2
        _ = N ^ (2 * ecc + 2) := by ring
        _ ≤ fuel := hfe _ (by omega)
    have hf0 : fuel ≠ 0 := by have := hfe 0 (by omega); simp at this; omega
    have hcf : (I.n + 2) ^ ecc * (I.T + 2) * 16 ^ k ≤ fuel := by
      have h8 : 8 * k ≤ Nat.log 2 fuel := by rw [hk]; exact Nat.mul_div_le _ _
      have h16 : (16 ^ k) ^ 2 ≤ fuel := by
        calc (16 ^ k) ^ 2 = 2 ^ (8 * k) := by rw [← pow_mul, show 16 = 2 ^ 4 by rfl, ← pow_mul]; ring_nf
          _ ≤ 2 ^ Nat.log 2 fuel := Nat.pow_le_pow_right (by norm_num) h8
          _ ≤ fuel := Nat.pow_log_le_self 2 hf0
      have : ((I.n + 2) ^ ecc * (I.T + 2) * 16 ^ k) ^ 2 ≤ fuel ^ 2 := by
        rw [mul_pow, sq fuel]; exact Nat.mul_le_mul hA h16
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    have h := hcc I hI k fuel R hkO hcf hR
    have hmono : avgC R (fun cs => ((CC (q, k, fuel, L, cs)).length : ℝ)) ≤
        avgC R (fun cs => ((clean L (mn (q, fuel, L, cs))).length : ℝ)) :=
      avgC_mono' _ _ _ fun cs => by exact_mod_cast mn_ge_cc (q, fuel, L, cs)
    change _ ≤ avgC R (fun cs => ((CC (q, k, fuel, L, cs)).length : ℝ)) at h
    have hO0 : (0 : ℝ) ≤ OPT I := by positivity
    have key : (17 / 21 - 100 * t) * (OPT I : ℝ) ≤ (1 - t) * OPT I :=
      mul_le_mul_of_nonneg_right (by linarith) hO0
    exact key.trans (h.trans hmono)
  · 
    push Not at hsmall
    have hcf : ((I.n + 2) * (Δ + 2)) ^ ec ≤ fuel := by
      refine le_trans ?_ (hfe (ec * (4 * q ^ 4 + 4)) (by omega))
      rw [mul_comm ec, pow_mul]
      apply Nat.pow_le_pow_left
      rw [hΔ, hN]; exact delta_le q I.n I.T
    obtain ⟨hKle, cd, hcd, P, hP, hK1, O, hO⟩ := hc Δ hΔ1 I hI hm1 hmb hsmall fuel hcf
    have hcd' : cd ∈ cands (q, fuel, L, []) := hcd
    set Kmax := kmaxL (cands (q, fuel, L, [])) with hKmaxdef
    obtain ⟨hKK, cd', hcd'm, hcd'e⟩ := kmaxL_spec _ cd hcd'
    have hKmaxle : Kmax ≤ c1 * (lg + 1) := by
      have := hKle cd' hcd'm; rw [hcd'e, hΔ] at this
      calc Kmax ≤ _ := this
        _ = c1 * (lg + 1) := by rw [hc1def]; ring
    have hc12 : c2 * (lg + 1) = 2 * (c1 * (lg + 1)) := by rw [hc1def, hc2def]; ring
    have hK2 : cd.2 ≤ c2 * (lg + 1) := by omega
    have h2K : 2 ^ Kmax ≤ N ^ c1 := by rw [hN]; exact two_pow_le_N _ _ _ _ hKmaxle
    have hlen : P.len ≤ I.n := len_le_n_cert hm1 hq1 hΔ1 hO
    set Ss : List (Finset ℕ) := List.ofFn (fun k : Fin P.len => (cfgO P O k).image Fin.val) with hSs
    have hSslen : Ss.length ≤ I.n := by rw [hSs, List.length_ofFn]; exact hlen
    have hSsp : ∀ S ∈ Ss, S.card ≤ Kmax ∧ ∀ a ∈ S, a < I.n := by
      intro S hS
      rw [hSs, List.mem_ofFn] at hS
      obtain ⟨k, rfl⟩ := hS
      refine ⟨?_, ?_⟩
      · exact (Finset.card_image_le).trans ((hO.2.2.2.2.1 k).trans hKK)
      · intro a ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha; exact j.isLt
    obtain ⟨hcl, hcp⟩ := hcol I.n Kmax (fuel / 2)
    have hfc : ((I.n + 2) * 2 ^ Kmax) ^ ecol ≤ fuel / 2 := by
      have h1 : ((I.n + 2) * 2 ^ Kmax) ^ ecol ≤ N ^ a1 := by
        rw [ha1, pow_mul]
        apply Nat.pow_le_pow_left
        calc (I.n + 2) * 2 ^ Kmax ≤ N * N ^ c1 := Nat.mul_le_mul hnN h2K
          _ = N ^ (c1 + 1) := by ring
      have h2 : 2 * N ^ a1 ≤ fuel := by
        calc 2 * N ^ a1 ≤ N * N ^ a1 := Nat.mul_le_mul_right _ hN2
          _ = N ^ (a1 + 1) := by ring
          _ ≤ fuel := hfe _ (by omega)
      omega
    have hgood0 := hcp (hK1.trans hKK) hfc (fuel / 2) le_rfl Ss hSslen hSsp
    obtain ⟨F, hFe, hgood⟩ := extract_avg hgood0
    have hF01 : ∀ c, F c = 0 ∨ (F c = 1 ∧ ∀ S ∈ Ss, ∃ ρ ∈ COL (q, Kmax, I.n, fuel / 2, c), ∀ a ∈ S,
        ∀ b ∈ S, ρ.getD a 0 = ρ.getD b 0 → a = b) := by
      intro c; rw [hFe]; dsimp only
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl rfl
    set V := ((17 / 21 - 8 * eta q) * (1 - 3 * eta q) - eta q) * (OPT I : ℝ) with hV
    have heta : eta q = t := by rw [R4.eta_eq, ht]
    have hV0 : 0 ≤ V := by
      rw [hV, heta]
      exact mul_nonneg (coef_pos t htpos ht100) (by positivity)
    have hclaim : ∀ c1l : List Bool, c1l.length = fuel / 2 →
        F c1l * V ≤
          avgC (R - fuel / 2) (fun c2l => ((clean L (mn (q, fuel, L, c1l ++ c2l))).length : ℝ)) := by
      intro c1l hc1l
      rcases hF01 c1l with h0 | ⟨h1, hg⟩
      · rw [h0, zero_mul]; exact avgC_nonneg _ _ fun _ => Nat.cast_nonneg _
      rw [h1, one_mul]
      generalize hρsdef : COL (q, Kmax, I.n, fuel / 2, c1l) = ρs at hg
      have hρs : ∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c2 * (lg + 1) := by
        intro ρ hρ
        rw [← hρsdef] at hρ
        obtain ⟨h1, h2⟩ := (Classical.choose_spec exists_col).2.1 (q, Kmax, I.n, fuel / 2, c1l) ρ hρ
        refine ⟨h1, fun x hx => ?_⟩
        have := h2 x hx
        simp only at this
        omega
      have hcolf : ∀ k, Colorful ρs (cfgO P O k) := by
        intro k
        have hS : (cfgO P O k).image Fin.val ∈ Ss := by
          rw [hSs, List.mem_ofFn]; exact ⟨k, rfl⟩
        obtain ⟨ρ, hρ, hinj⟩ := hg _ hS
        refine ⟨ρ, hρ, fun a ha b hb hab => Fin.ext ?_⟩
        exact hinj _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hab
      have hρl : ρs.length ≤ N ^ a1 := by
        rw [← hρsdef]
        refine (hcl c1l).trans ?_
        rw [ha1, pow_mul]
        apply Nat.pow_le_pow_left
        calc (I.n + 2) * 2 ^ Kmax ≤ N * N ^ c1 := Nat.mul_le_mul hnN h2K
          _ = N ^ (c1 + 1) := by ring
      have hB : (ρs.length + 1) * (I.n + 2) * (I.T + 2) ≤ N ^ (a1 + 2) := by
        calc (ρs.length + 1) * (I.n + 2) * (I.T + 2) = (ρs.length + 1) * N := by rw [hN]; ring
          _ ≤ (N ^ a1 + N ^ a1) * N := by
              apply Nat.mul_le_mul_right; have := Nat.one_le_pow a1 N (by omega); omega
          _ ≤ (N * N ^ a1) * N := by
              apply Nat.mul_le_mul_right
              have : 2 * N ^ a1 ≤ N * N ^ a1 := Nat.mul_le_mul_right _ hN2
              omega
          _ = N ^ (a1 + 2) := by ring
      have hBe : ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ estg ≤ N ^ a2 := by
        rw [ha2, pow_mul]; exact Nat.pow_le_pow_left hB _
      obtain ⟨hall, hex⟩ := hstg I hI P cd.1 cd.2 Δ ρs hP hK1 hK2 hΔ1 hρs fuel
        (hBe.trans (hfe _ (by omega)))
      obtain ⟨d, hd, hFd⟩ := hex ⟨O, hO, hcolf⟩
      obtain ⟨hblk, hcopy, hbase, hsz, hs⟩ := hall d hd
      have hsz' : szOut d ≤ N ^ a2 := hsz.trans hBe
      have hwit' : ∀ k C, C ∈ P.configs cd.2 k →
          P.WitnessIn k C (schedOf I (WIT (fuel, P.lo k, P.hi k, jl C, ofInst I))) := by
        intro k C hC
        simp only [Partition.configs, Finset.mem_filter, Finset.mem_univ, true_and] at hC
        exact hwit I hI P k C hC.2.2 (hC.1.trans hK2) fuel
          (by rw [← hN]; exact hfe ewit (by omega))
      have hbig : 128 * q * (I.n + 1) ^ 2 * (szOut d + 1) ^ 2 ≤ fuel := by
        refine le_trans ?_ (hfe (q + 2 * a2 + 8) (by omega))
        have h128 : 128 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hN4 4)
        have hqN : q ≤ N ^ q := self_le_pow N q hN2
        have hn1 : (I.n + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hs1 : (szOut d + 1) ^ 2 ≤ N ^ (2 * a2 + 2) := by
          rw [show 2 * a2 + 2 = (a2 + 1) * 2 by ring, pow_mul]
          apply Nat.pow_le_pow_left
          have := Nat.one_le_pow a2 N (by omega)
          calc szOut d + 1 ≤ N ^ a2 + N ^ a2 := by omega
            _ ≤ N * N ^ a2 := by
                have : 2 * N ^ a2 ≤ N * N ^ a2 := Nat.mul_le_mul_right _ hN2
                omega
            _ = N ^ (a2 + 1) := by ring
        calc 128 * q * (I.n + 1) ^ 2 * (szOut d + 1) ^ 2
            ≤ N ^ 4 * N ^ q * N ^ 2 * N ^ (2 * a2 + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h128 hqN) hn1) hs1
          _ = N ^ (q + 2 * a2 + 8) := by ring
      have h256 : 256 ≤ fuel := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hN4 4))
        (hfe 4 (by omega))
      obtain ⟨hcoins, herr⟩ := coins_err I.n (szOut d) q fuel R hq1 h256 hbig hR
      have herr' : 4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ Nat.log 2 fuel ≤ eta q := by
        rw [R4.eta_eq]; exact herr
      rw [← hρsdef] at hd
      exact inner hq hI hOpos hcd' hP hK1 hc1l hd hFd hblk hcopy hbase hs hwit' hcoins herr'
    have hsplit := avg_split R (fuel / 2) (by omega)
      (fun cs => ((clean L (mn (q, fuel, L, cs))).length : ℝ))
    refine le_trans ?_ (le_of_eq hsplit.symm)
    have hlow := avgC_mono_len (fuel / 2) _ _ hclaim
    have hcomm : avgC (fuel / 2) (fun c1l => F c1l * V) = V * avgC (fuel / 2) F := by
      rw [← avgC_const_mul]; congr 1; funext l; ring
    rw [hcomm] at hlow
    have h1 := mul_le_mul_of_nonneg_left hgood hV0
    refine le_trans ?_ (h1.trans hlow)
    rw [hV, heta]
    exact final_arith t (OPT I : ℝ) htpos ht100 (by positivity)
end CoordBoundaries.Throughput.ASM2
end


