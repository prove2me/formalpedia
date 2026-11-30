-- Prove2me | Definitions.hex_fe.hex_0f.Def_CB_200
-- name    : CB_200
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:16.418306+00:00
-- url     : https://prove2.me/theorems/fe0fb307-7767-59a5-b1db-4b54c2da9592
-- title:
--   Coordinating Boundaries library, part 200
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.Top.G`, `Solutions.Top.GSpec` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_187`, `Definitions.Def_CB_199`, `Definitions.Def_CB_17`, `Definitions.Def_CB_22`, `Definitions.Def_CB_35`, `Definitions.Def_CB_60`, `Definitions.Def_CB_62`, `Definitions.Def_CB_65`, `Definitions.Def_CB_92`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_7c.hex_21.Def_CB_187
import Definitions.hex_ca.hex_06.Def_CB_199
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_3f.hex_a6.Def_CB_35
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_a3.hex_d8.Def_CB_62
import Definitions.hex_3a.hex_d9.Def_CB_65
import Definitions.hex_9f.hex_ae.Def_CB_92

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Top
open Alg Smp Wrap
def tz (k : ℕ) : ℕ := Nat.log 2 (k ^^^ (k - 1))
def kMode (k : ℕ) : Bool := decide (tz k % 2 = 1)
def kQ (k : ℕ) : ℕ := tz k / 2
def kH (k : ℕ) : ℕ := k >>> (tz k + 1)
def mkK (mode : Bool) (q H : ℕ) : ℕ := 2 ^ (2 * q + if mode then 1 else 0) * (2 * H + 1)
theorem tz_mkK (mode : Bool) (q H : ℕ) : tz (mkK mode q H) = 2 * q + if mode then 1 else 0 := by
  unfold tz mkK; exact TopTz.tz_formula _ _
theorem kMode_mkK (mode : Bool) (q H : ℕ) : kMode (mkK mode q H) = mode := by
  unfold kMode; rw [tz_mkK]; cases mode <;> simp [Nat.add_mod]
theorem kQ_mkK (mode : Bool) (q H : ℕ) : kQ (mkK mode q H) = q := by
  unfold kQ; rw [tz_mkK]; cases mode <;> simp <;> omega
theorem kH_mkK (mode : Bool) (q H : ℕ) : kH (mkK mode q H) = H := by
  unfold kH; rw [tz_mkK, Nat.shiftRight_eq_div_pow]; unfold mkK
  rw [show 2 * q + (if mode = true then 1 else 0) + 1 = (2 * q + (if mode = true then 1 else 0)) + 1 from rfl,
    pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)]
  omega
noncomputable def EX := Classical.choose exists_exact
noncomputable def eEX := Classical.choose (Classical.choose_spec exists_exact)
theorem EX_spec : ComputableInPolyTime EX (encPair encNat (encPair encUnary encL)) encS ∧
    (∀ x, feasB x.2.2 (EX x) = true) ∧
    ∀ I : Instance, I.Valid → ∀ H fuel : ℕ, OPT I < H → (I.n + 2) ^ eEX H ≤ fuel →
      OPT I ≤ (EX (H, fuel, ofInst I)).length :=
  Classical.choose_spec (Classical.choose_spec exists_exact)
noncomputable def LM := Classical.choose exists_lm
noncomputable def M0 := Classical.choose (Classical.choose_spec exists_lm)
noncomputable def H0 := Classical.choose (Classical.choose_spec (Classical.choose_spec exists_lm))
noncomputable def eLM :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_lm)))
theorem LM_spec : ComputableInPolyTime LM (encPair encUnary (encPair encL encBits)) encS ∧
    ∀ I : Instance, I.Valid → M0 ≤ I.m → H0 ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ eLM ≤ fuel →
      fuel ≤ R →
      5 / 6 * (OPT I : ℝ) ≤ avgC R (fun cs => ((clean (ofInst I) (LM (fuel, ofInst I, cs))).length : ℝ)) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_lm)))
noncomputable def MN1 := Classical.choose exists_main1
theorem MN1_spec : ComputableInPolyTime MN1 (encPair encNat (encPair encUnary (encPair encL encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ mb →
      H ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ e ≤ fuel → fuel ≤ R →
      (13 / 17 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I) (MN1 (q, fuel, ofInst I, cs))).length : ℝ)) :=
  Classical.choose_spec exists_main1
noncomputable def MN2 := Classical.choose exists_main2
theorem MN2_spec : ComputableInPolyTime MN2 (encPair encNat (encPair encUnary (encPair encL encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ mb →
      H ≤ OPT I → ∀ fuel R : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel → fuel ≤ R →
      (17 / 21 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I) (MN2 (q, fuel, ofInst I, cs))).length : ℝ)) :=
  Classical.choose_spec exists_main2
noncomputable def Gpad (k fuel : ℕ) (L : LInst) (cs : List Bool) : LSched :=
  better L (better L (EX (kH k, fuel, L)) (LM (fuel, L, cs)))
    (if kMode k then MN2 (kQ k, fuel, L, cs) else MN1 (kQ k, fuel, L, cs))
noncomputable def Gcore (L : LInst) (o : Option (ℕ × ℕ)) (cs : List Bool) : LSched :=
  match o with
  | none => EX (2, 3 ^ eEX 2, L)
  | some kf => Gpad kf.1 kf.2 L cs
noncomputable def G (x : List ℤ × List Bool) : List ℤ :=
  toOut (Gcore (parseIn x.1).1 (parseIn x.1).2 x.2)
end CoordBoundaries.Throughput.Top
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Top
open Alg Smp Wrap
theorem OPT_le_n (I : Instance) : OPT I ≤ I.n := by
  unfold OPT
  refine Finset.sup_le fun A _ => ?_
  simpa using A.card_le_univ
theorem m_pos_of_OPT (I : Instance) (h : 0 < OPT I) : 1 ≤ I.m := by
  by_contra hm
  have hm0 : I.m = 0 := by omega
  unfold OPT at h
  have hne : ((Finset.univ : Finset (Finset (Fin I.n))).filter
      fun A => ∃ σ : Sched I, Feasible I σ ∧ scheduled σ = A).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => none, ⟨?_, ?_⟩, ?_⟩⟩
    · intro j i S h; simp at h
    · intro j k i S S' _ h; simp at h
    · ext j; simp [scheduled]
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [hcard] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨σ, -, hσ⟩ := hA
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h
  rw [← hσ] at hj
  simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨⟨i, _⟩, _⟩ := Option.isSome_iff_exists.mp hj
  exact absurd i.2 (by omega)
theorem bitSize_ge_length (l : List ℤ) : l.length ≤ bitSize l := by
  unfold bitSize
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem bitSize_append (a b : List ℤ) : bitSize (a ++ b) = bitSize a + bitSize b := by
  unfold bitSize; simp
theorem avgC_mono (R : ℕ) (f g : List Bool → ℝ) (h : ∀ l, f l ≤ g l) : avgC R f ≤ avgC R g := by
  unfold avgC
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun d _ => h _
theorem avgC_const (R : ℕ) (a : ℝ) : avgC R (fun _ => a) = a := by
  unfold avgC
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
theorem feasB_Gcore (L : LInst) (o : Option (ℕ × ℕ)) (cs : List Bool) :
    feasB L (Gcore L o cs) = true := by
  cases o with
  | none => exact EX_spec.2.1 _
  | some kf => exact feasB_better' _ _ _
theorem clean_of_feasB {L : LInst} {s : LSched} (h : feasB L s = true) : clean L s = s := by
  simp [clean, h]
theorem Gpad_ge (k fuel : ℕ) (L : LInst) (cs : List Bool) :
    (EX (kH k, fuel, L)).length ≤ (Gpad k fuel L cs).length ∧
    (clean L (LM (fuel, L, cs))).length ≤ (Gpad k fuel L cs).length ∧
    (clean L (if kMode k then MN2 (kQ k, fuel, L, cs) else MN1 (kQ k, fuel, L, cs))).length ≤
      (Gpad k fuel L cs).length := by
  unfold Gpad
  have h1 := better_ge_left' L (better L (EX (kH k, fuel, L)) (LM (fuel, L, cs)))
    (if kMode k then MN2 (kQ k, fuel, L, cs) else MN1 (kQ k, fuel, L, cs))
  have h2 := better_ge_right' L (better L (EX (kH k, fuel, L)) (LM (fuel, L, cs)))
    (if kMode k then MN2 (kQ k, fuel, L, cs) else MN1 (kQ k, fuel, L, cs))
  rw [clean_of_feasB (feasB_better' _ _ _)] at h1
  have h3 := better_ge_left' L (EX (kH k, fuel, L)) (LM (fuel, L, cs))
  have h4 := better_ge_right' L (EX (kH k, fuel, L)) (LM (fuel, L, cs))
  rw [clean_of_feasB (L := L) (EX_spec.2.1 (kH k, fuel, L))] at h3
  exact ⟨h3.trans h1, h4.trans h1, h2⟩
theorem G_padIn (mode : Bool) (k c : ℕ) (I : Instance) (cs : List Bool) :
    G (padIn mode k c I, cs) =
      toOut (Gcore (ofInst I) (if I.n ≤ 1 then none else some (k, vOf mode I ^ c)) cs) := by
  unfold G; rw [parseIn_padIn']
theorem thr_G (mode : Bool) (k c : ℕ) (I : Instance) (cs : List Bool) :
    OutFeasible I (G (padIn mode k c I, cs)) ∧
    thr I (G (padIn mode k c I, cs)) =
      (Gcore (ofInst I) (if I.n ≤ 1 then none else some (k, vOf mode I ^ c)) cs).length := by
  rw [G_padIn]; exact feasB_sound' I _ (feasB_Gcore _ _ _)
theorem exists_q (mode : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 100 ≤ q ∧ 1 ≤ rho mode ε * ((if mode then 17 / 21 else 13 / 17) - 100 / (q : ℝ)) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1000 / ε + 1000)
  have hpos : 0 < 1000 / ε := by positivity
  have hqpos : (0 : ℝ) < q := by linarith
  refine ⟨q, by exact_mod_cast (show (100 : ℝ) ≤ q by linarith), ?_⟩
  set x := 100 / (q : ℝ) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < ε / 10 := by
    rw [hxdef, div_lt_iff₀ hqpos]
    have : 1000 / ε < q := by linarith
    rw [div_lt_iff₀ hε] at this; linarith
  have hx2 : x < 1 / 10 := by
    rw [hxdef, div_lt_iff₀ hqpos]; linarith
  have hex : ε * x ≤ ε / 10 := by nlinarith
  unfold rho
  cases mode
  · simp only [Bool.false_eq_true, if_false]; nlinarith
  · simp only [if_true]; nlinarith
theorem one_le_rho (mode : Bool) (ε : ℝ) (hε : 0 < ε) : 6 / 5 ≤ rho mode ε := by
  unfold rho; cases mode <;> simp <;> linarith
theorem GSpec_G : GSpec G := by
  intro mode ε hε
  obtain ⟨q, hq100, hqρ⟩ := exists_q mode ε hε
  obtain ⟨-, hLM⟩ := LM_spec
  obtain ⟨H1, e1, h1⟩ : ∃ H1 e1 : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ M0 →
      H1 ≤ OPT I → ∀ fuel R : ℕ,
      (if mode then ((I.n + 2) * (I.T + 2)) ^ e1 else (I.n + 2) ^ e1) ≤ fuel → fuel ≤ R →
      ((if mode then 17 / 21 else 13 / 17) - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I)
          (if mode then MN2 (q, fuel, ofInst I, cs) else MN1 (q, fuel, ofInst I, cs))).length : ℝ)) := by
    cases mode
    · obtain ⟨H1, e1, h⟩ := MN1_spec.2 q hq100 M0
      refine ⟨H1, e1, fun I hI hm1 hm2 hH fuel R hf hR => ?_⟩
      simp only [Bool.false_eq_true, if_false] at hf ⊢
      exact h I hI hm1 hm2 hH fuel R hf hR
    · obtain ⟨H1, e1, h⟩ := MN2_spec.2 q hq100 M0
      exact ⟨H1, e1, fun I hI hm1 hm2 hH fuel R hf hR => by simpa using h I hI hm1 hm2 hH fuel R hf hR⟩
  set Hx := max (max H0 H1) 1 with hHx
  set E := eEX Hx + eLM + e1 with hE
  refine ⟨mkK mode q Hx, 4 * E, fun I hI => ?_⟩
  refine ⟨fun d => (thr_G mode _ _ I _).1, ?_⟩
  have hρ1 := one_le_rho mode ε hε
  have hthr : ∀ cs, (thr I (G (padIn mode (mkK mode q Hx) (4 * E) I, cs)) : ℝ) =
      ((Gcore (ofInst I) (if I.n ≤ 1 then none else some (mkK mode q Hx, vOf mode I ^ (4 * E))) cs).length : ℝ) := by
    intro cs; rw [(thr_G mode _ _ I cs).2]
  have havg : avgG G mode (mkK mode q Hx) (4 * E) I = avgC (bitSize (padIn mode (mkK mode q Hx) (4 * E) I))
      (fun cs => ((Gcore (ofInst I) (if I.n ≤ 1 then none else some (mkK mode q Hx, vOf mode I ^ (4 * E))) cs).length : ℝ)) := by
    unfold avgG avgC; simp only [hthr]
  rw [havg]
  have hOPT0 : (0 : ℝ) ≤ OPT I := by positivity
  by_cases hn : I.n ≤ 1
  · simp only [hn, if_true]
    show (OPT I : ℝ) ≤ rho mode ε * avgC _ (fun cs => ((EX (2, 3 ^ eEX 2, ofInst I)).length : ℝ))
    rw [avgC_const]
    have hle := EX_spec.2.2 I hI 2 (3 ^ eEX 2) (by have := OPT_le_n I; omega)
      (Nat.pow_le_pow_left (by omega) _)
    have : (OPT I : ℝ) ≤ (EX (2, 3 ^ eEX 2, ofInst I)).length := by exact_mod_cast hle
    nlinarith
  · simp only [hn, if_false]
    push Not at hn
    set R := bitSize (padIn mode (mkK mode q Hx) (4 * E) I) with hRdef
    set fuel := vOf mode I ^ (4 * E) with hfuel
    have hv2 : 2 ≤ vOf mode I := by
      unfold vOf; cases mode
      · simp only [Bool.false_eq_true, if_false]; omega
      · simp only [if_true]
        have hT : 1 ≤ I.T := by
          have hj := hI ⟨0, by omega⟩
          unfold Instance.T
          exact le_trans (by omega) (Finset.le_sup (f := I.d) (Finset.mem_univ ⟨0, by omega⟩))
        nlinarith
    have hfR : fuel ≤ R := by
      rw [hRdef]; unfold padIn; simp only [show ¬ I.n ≤ 1 from by omega, if_false]
      rw [bitSize_append]
      have := bitSize_ge_length (List.replicate (vOf mode I ^ (4 * E)) (0 : ℤ))
      simp at this; omega
    have hn2 : I.n + 2 ≤ vOf mode I ^ 2 := by
      have : I.n ≤ vOf mode I := by
        unfold vOf; cases mode
        · simp
        · simp only [if_true]
          have hT : 1 ≤ I.T := by
            have hj := hI ⟨0, by omega⟩
            unfold Instance.T
            exact le_trans (by omega) (Finset.le_sup (f := I.d) (Finset.mem_univ ⟨0, by omega⟩))
          nlinarith
      nlinarith
    have hfuel_ge : ∀ e, e ≤ E → (I.n + 2) ^ e ≤ fuel := by
      intro e he
      calc (I.n + 2) ^ e ≤ (vOf mode I ^ 2) ^ e := Nat.pow_le_pow_left hn2 e
        _ = vOf mode I ^ (2 * e) := by rw [← pow_mul, mul_comm]
        _ ≤ fuel := Nat.pow_le_pow_right (by omega) (by omega)
    have hfuel_ge2 : (if mode then ((I.n + 2) * (I.T + 2)) ^ e1 else (I.n + 2) ^ e1) ≤ fuel := by
      cases mode
      · simp only [Bool.false_eq_true, if_false]; exact hfuel_ge _ (by omega)
      · simp only [if_true]
        have hT : 1 ≤ I.T := by
          have hj := hI ⟨0, by omega⟩
          unfold Instance.T
          exact le_trans (by omega) (Finset.le_sup (f := I.d) (Finset.mem_univ ⟨0, by omega⟩))
        have hb : (I.n + 2) * (I.T + 2) ≤ (I.n * I.T) ^ 4 := by
          have h1 : I.n + 2 ≤ I.n ^ 2 := by nlinarith
          have h2 : I.T + 2 ≤ I.n ^ 2 * I.T := by nlinarith
          calc (I.n + 2) * (I.T + 2) ≤ I.n ^ 2 * (I.n ^ 2 * I.T) := Nat.mul_le_mul h1 h2
            _ = I.n ^ 4 * I.T := by ring
            _ ≤ I.n ^ 4 * I.T ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
            _ = (I.n * I.T) ^ 4 := by ring
        calc ((I.n + 2) * (I.T + 2)) ^ e1 ≤ ((I.n * I.T) ^ 4) ^ e1 := Nat.pow_le_pow_left hb e1
          _ = (I.n * I.T) ^ (4 * e1) := by rw [← pow_mul]
          _ ≤ fuel := by
            rw [hfuel]; unfold vOf; simp only [if_true]
            exact Nat.pow_le_pow_right (by nlinarith) (by omega)
    have hlen := fun cs => Gpad_ge (mkK mode q Hx) fuel (ofInst I) cs
    rw [kH_mkK, kMode_mkK, kQ_mkK] at hlen
    by_cases hsmall : OPT I < Hx
    · have hle := EX_spec.2.2 I hI Hx fuel hsmall (hfuel_ge _ (by omega))
      have : (OPT I : ℝ) ≤ avgC R (fun cs => ((Gpad (mkK mode q Hx) fuel (ofInst I) cs).length : ℝ)) := by
        rw [← avgC_const R (OPT I : ℝ)]
        exact avgC_mono _ _ _ fun cs => by exact_mod_cast hle.trans (hlen cs).1
      show (OPT I : ℝ) ≤ rho mode ε * avgC R (fun cs => ((Gpad (mkK mode q Hx) fuel (ofInst I) cs).length : ℝ))
      nlinarith
    · push Not at hsmall
      show (OPT I : ℝ) ≤ rho mode ε * avgC R (fun cs => ((Gpad (mkK mode q Hx) fuel (ofInst I) cs).length : ℝ))
      by_cases hm : M0 ≤ I.m
      · have h := hLM I hI hm (le_trans (by omega) hsmall) fuel R (hfuel_ge _ (by omega)) hfR
        have h' : avgC R (fun cs => ((clean (ofInst I) (LM (fuel, ofInst I, cs))).length : ℝ)) ≤
            avgC R (fun cs => ((Gpad (mkK mode q Hx) fuel (ofInst I) cs).length : ℝ)) :=
          avgC_mono _ _ _ fun cs => by exact_mod_cast (hlen cs).2.1
        nlinarith
      · push Not at hm
        have hm1 := m_pos_of_OPT I (by omega)
        have h := h1 I hI hm1 hm.le (le_trans (by omega) hsmall) fuel R hfuel_ge2 hfR
        have h' : avgC R (fun cs => ((clean (ofInst I)
            (if mode then MN2 (q, fuel, ofInst I, cs) else MN1 (q, fuel, ofInst I, cs))).length : ℝ)) ≤
            avgC R (fun cs => ((Gpad (mkK mode q Hx) fuel (ofInst I) cs).length : ℝ)) :=
          avgC_mono _ _ _ fun cs => by exact_mod_cast (hlen cs).2.2
        nlinarith
end CoordBoundaries.Throughput.Top
end


