-- Prove2me | Definitions.hex_ce.hex_bf.Def_CB_213
-- name    : CB_213
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:17.011627+00:00
-- url     : https://prove2.me/theorems/cebf94eb-bfd4-5dd9-92dd-dbea54a8ba4d
-- title:
--   Coordinating Boundaries library, part 213
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DAG.Sound`, `Solutions.DAG.SoundB`, `Solutions.DAG.Compl`, `Solutions.DAG.Size`, `Solutions.DAG.Spec`, `Solutions.DAG.Main`, `Stub:CoordBoundaries.Throughput.M2.exists_dag` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_97`, `Definitions.Def_CB_28`, `Definitions.Def_CB_96`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ec.hex_bf.Def_CB_97
import Definitions.hex_2e.hex_e8.Def_CB_28
import Definitions.hex_d6.hex_45.Def_CB_96
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
section
variable (x : DIn)
theorem col_lt_kap (r j : ℕ) : col x r j < kap (rsx x) := by
  unfold col kap
  by_cases hr : r < (rsx x).length
  · rw [List.getD_eq_getElem _ _ hr]
    set ρ := (rsx x)[r]
    have hρ : ρ ∈ rsx x := List.getElem_mem hr
    by_cases hj : j < ρ.length
    · rw [List.getD_eq_getElem _ _ hj]
      have h1 : ρ[j] ≤ ρ.foldr max 0 := le_foldr_max (List.getElem_mem hj)
      have h2 : ρ.foldr max 0 ≤ ((rsx x).map fun ρ => ρ.foldr max 0).foldr max 0 :=
        le_foldr_max (List.mem_map.2 ⟨ρ, hρ, rfl⟩)
      omega
    · rw [List.getD_eq_default ρ 0 (by omega)]; omega
  · rw [List.getD_eq_default (rsx x) [] (by omega)]; simp
variable {x}
theorem cardU_add (hκ : kap (rsx x) ≤ fu x) {u c : ℕ} (hb : u.testBit c = false)
    (hc : c < kap (rsx x)) : cardU x (u + 2 ^ c) = cardU x u + 1 := by
  have hcK : cK x = kap (rsx x) := min_eq_left hκ
  unfold cardU
  rw [hcK]
  have hp : ((List.range (kap (rsx x))).filter fun c' => (u + 2 ^ c).testBit c').Perm
      (c :: (List.range (kap (rsx x))).filter fun c' => u.testBit c') := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _)]
    · intro y
      simp only [List.mem_filter, List.mem_range, List.mem_cons, testBit_add_two_pow c u hb y,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hy, h | h⟩
        · exact Or.inr ⟨hy, h⟩
        · exact Or.inl h.symm
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨hc, Or.inr rfl⟩
        · exact ⟨hy, Or.inl h⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_range.filter _⟩
      simp [hb]
  rw [hp.length_eq]; simp
def Good (x : DIn) (r i u t : ℕ) (l : List ℕ) (w : LSched) : Prop :=
  w.map (·.1) = l ∧
  (∀ e ∈ w, i ≤ e.2.1 ∧ e.2.1 < (Lx x).1 ∧ (e.2.1 = i → t ≤ e.2.2) ∧
     max (job (Lx x) e.1).2.1 (Lo x) ≤ e.2.2 ∧
     e.2.2 + (job (Lx x) e.1).1 ≤ min (job (Lx x) e.1).2.2 (Hh x) ∧
     eligB (plx x) (Lx x) e.1 (kx x) = true ∧ (e.1 ∈ hlx x → e.1 ∈ alx x) ∧
     e.1 < (Lx x).2.length) ∧
  (∀ e ∈ w, ∀ f ∈ w, e.1 ≠ f.1 → e.2.1 = f.2.1 →
     e.2.2 + (job (Lx x) e.1).1 ≤ f.2.2 ∨ f.2.2 + (job (Lx x) f.1).1 ≤ e.2.2) ∧
  (l.map (col x r)).Nodup ∧ (∀ y ∈ l, u.testBit (col x r y) = false) ∧
  (∀ y ∈ l, col x r y ∈ (alx x).map (col x r) → y ∈ alx x) ∧
  (∀ a ∈ alx x, u.testBit (col x r a) = true ∨ col x r a ∈ l.map (col x r)) ∧
  cardU x u + l.length ≤ Kx x
theorem raw_tail_ne_top {a : Arc} (h : a ∈ raw x) : a.1 ≠ nS x + 2 := by
  have := tail_raw x h; omega
theorem chain_top_nil {as : List Arc} (h : Chain (nS x + 2) as (nS x + 2))
    (hm : ∀ a ∈ as, a ∈ raw x) : as = [] := by
  cases as with
  | nil => rfl
  | cons a as => exact absurd h.1 (raw_tail_ne_top (hm a (by simp)))
theorem sound_chain (hκ : kap (rsx x) ≤ fu x) (hN : nS x ≤ fu x) (hLH : Lo x ≤ Hh x) :
    ∀ (as : List Arc) (r i u t : ℕ), Val x r i u t → Chain (idx x r i u t) as (nS x + 2) →
      (∀ a ∈ as, a ∈ raw x) → ∃ w, Good x r i u t (labs as) w := by
  have hcK : cK x = kap (rsx x) := min_eq_left hκ
  intro as
  induction as with
  | nil =>
    intro r i u t hv hch _
    have := idx_le x hv; simp only [Chain] at hch; omega
  | cons a as ih =>
    intro r i u t hv hch hm
    obtain ⟨hat, hch'⟩ := hch
    have haR := hm a (by simp)
    have hm' : ∀ b ∈ as, b ∈ raw x := fun b hb => hm b (by simp [hb])
    rcases (mem_raw x).1 haR with rfl | hroot | ⟨v, hvlt, hav⟩
    · have := idx_le x hv; simp only at hat; omega
    · obtain ⟨r', -, -, rfl⟩ := (mem_rootArcs x).1 hroot
      have := idx_pos x r i u t; simp only at hat; omega
    · have hv1 := tail_arcsAt x hav
      have hvv : v = idx x r i u t - 1 := by have := idx_pos x r i u t; omega
      obtain ⟨d1, d2, d3, d4⟩ := dec_idx x hv
      unfold arcsFrom at hav
      rw [hvv, d1, d2, d3, d4] at hav
      rcases (mem_arcsAt x).1 hav with ⟨j, hj, hc, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · 
        have hc0 := hc
        unfold cond at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
          decide_eq_false_iff_not] at hc
        obtain ⟨⟨⟨⟨⟨⟨hel, hH⟩, him⟩, hcK'⟩, hbit⟩, hRA⟩, hfin⟩ := hc
        rw [hcK] at hcK'
        set c := col x r j
        have hmin : min c (fu x) = c := min_eq_left (le_trans (le_of_lt hcK') hκ)
        have hbit' : u.testBit c = false := by unfold tb at hbit; rwa [hmin] at hbit
        set t' := stj x t j + (job (Lx x) j).1
        have hu' : u + 2 ^ c < P2 x := by
          unfold P2; rw [hcK]; exact add_two_pow_lt (by have := hv.2.2.1; unfold P2 at this; rwa [hcK] at this) hbit' hcK'
        have hval' : Val x r i (u + 2 ^ c) t' := ⟨hv.1, hv.2.1, hu', le_trans hfin (min_le_right _ _)⟩
        have hhead : (jArc x (idx x r i u t - 1) r i u t j).2.1 = idx x r i (u + 2 ^ c) t' := by
          unfold jArc; rw [hmin]
        rw [hhead] at hch'
        obtain ⟨w', hG⟩ := ih r i (u + 2 ^ c) t' hval' hch' hm'
        obtain ⟨hmap, hent, hpw, hcnd, hcu, hcRA, hcA, hcard⟩ := hG
        have hlab : labs (jArc x (idx x r i u t - 1) r i u t j :: as) = j :: labs as := by
          simp [labs, jArc]
        rw [hlab]
        have hnotin : ∀ y ∈ labs as, col x r y ≠ c := by
          intro y hy he
          have := hcu y hy
          rw [testBit_add_two_pow c u hbit' _, he] at this; simp at this
        refine ⟨(j, i, stj x t j) :: w', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hmap]
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · refine ⟨le_rfl, him, fun _ => le_max_left _ _, le_max_right _ _, hfin, hel, ?_, hj⟩
            intro h1; rcases hH with h | h
            · exact absurd h1 h
            · exact h
          · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hent e he
            refine ⟨h1, h2, fun h => ?_, h4, h5, h6, h7, h8⟩
            have := h3 h
            exact le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) this
        · intro e he f hf hne hm1
          have hfirst : ∀ g ∈ w', g.1 ≠ j → g.2.1 = i →
              stj x t j + (job (Lx x) j).1 ≤ g.2.2 := by
            intro g hg _ hgi; exact (hent g hg).2.2.1 hgi
          rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hf with rfl | hf
          · exact absurd rfl hne
          · exact Or.inl (hfirst f hf (Ne.symm hne) hm1.symm)
          · exact Or.inr (hfirst e he hne hm1)
          · exact hpw e he f hf hne hm1
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hcnd⟩
          simp only [List.mem_map, not_exists, not_and]
          intro y hy he; exact hnotin y hy he
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hbit'
          · have := hcu y hy
            rw [testBit_add_two_pow c u hbit' _] at this
            simp only [Bool.or_eq_false_iff] at this; exact this.1
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · intro h; rcases hRA with h' | h'
            · exact absurd h h'
            · exact h'
          · exact hcRA y hy
        · intro a ha
          rcases hcA a ha with h | h
          · rw [testBit_add_two_pow c u hbit' _] at h
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (by rw [← h]; simp [c])
          · exact Or.inr (by simp [h])
        · rw [cardU_add hκ hbit' hcK'] at hcard; simp only [List.length_cons]; omega
      · 
        have hval' : Val x r (i + 1) u (Lo x) := ⟨hv.1, h1, hv.2.2.1, hLH⟩
        obtain ⟨w, hG⟩ := ih r (i + 1) u (Lo x) hval' hch' hm'
        obtain ⟨hmap, hent, hpw, hcnd, hcu, hcRA, hcA, hcard⟩ := hG
        have hlab : labs ((idx x r i u t - 1 + 1, idx x r (i + 1) u (Lo x), none) :: as) =
            labs as := by simp [labs]
        rw [hlab]
        refine ⟨w, hmap, fun e he => ?_, hpw, hcnd, hcu, hcRA, hcA, hcard⟩
        obtain ⟨h1, h2, h3, h4⟩ := hent e he
        exact ⟨by omega, h2, fun h => by omega, h4⟩
      · 
        simp only at hch'
        have := chain_top_nil hch' hm'
        subst this
        unfold accB at h1
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
        obtain ⟨hA, hK⟩ := h1
        refine ⟨[], rfl, by simp, by simp, by simp [labs], by simp [labs], by simp [labs], ?_, ?_⟩
        · intro a ha
          left
          have := hA a ha
          unfold tb at this
          rwa [min_eq_left (le_trans (le_of_lt (col_lt_kap x r a)) hκ)] at this
        · simp [labs]; exact hK
end
end CoordBoundaries.Throughput.M2.DAG
end

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
theorem injB_iff (x : DIn) (r : ℕ) : injB x r = true ↔
    ∀ a ∈ alx x, ∀ b ∈ alx x, col x r a = col x r b → a = b := by
  unfold injB
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h a ha b hb he; rcases h a ha b hb with h | h
    · exact absurd he h
    · exact h
  · intro h a ha b hb; by_cases he : col x r a = col x r b
    · exact Or.inr (h a ha b hb he)
    · exact Or.inl he
theorem sound_root {x : DIn} (hκ : kap (rsx x) ≤ fu x) (hN : nS x ≤ fu x) (hLH : Lo x ≤ Hh x)
    {as : List Arc} (hch : Chain 0 as (nS x + 2)) (hm : ∀ a ∈ as, a ∈ raw x) :
    ∃ r < (rsx x).length, injB x r = true ∧ ∃ w, Good x r 0 0 (Lo x) (labs as) w := by
  cases as with
  | nil => simp [Chain] at hch
  | cons a as =>
    obtain ⟨hat, hch'⟩ := hch
    have haR := hm a (by simp)
    have hm' : ∀ b ∈ as, b ∈ raw x := fun b hb => hm b (by simp [hb])
    rcases (mem_raw x).1 haR with rfl | hroot | ⟨v, -, hav⟩
    · simp at hat
    · obtain ⟨r, hr, hinj, rfl⟩ := (mem_rootArcs x).1 hroot
      have hval : Val x r 0 0 (Lo x) := ⟨hr, Md_pos x, P2_pos x, hLH⟩
      obtain ⟨w, hw⟩ := sound_chain hκ hN hLH as r 0 0 (Lo x) hval hch' hm'
      have : labs ((0, idx x r 0 0 (Lo x), none) :: as) = labs as := by simp [labs]
      exact ⟨r, hr, hinj, w, this ▸ hw⟩
    · have := tail_arcsAt x hav; omega
theorem cardU_zero (x : DIn) : cardU x 0 = 0 := by
  unfold cardU; simp
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hP : PartOf pl P)
include hP
theorem good_root (hI : I.Valid) (K fuel : ℕ) (ρs : List (List ℕ)) (k : Fin P.len)
    (hl al : List ℕ) (hal : ∀ j ∈ al, j ∈ hl)
    {r : ℕ} (hr : r < ρs.length) {l : List ℕ} {w : LSched}
    (hinj : injB ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I) r = true)
    (hG : Good ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I) r 0 0
      (Lo ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I)) l w) :
    (l.Nodup ∧ ∀ y ∈ l, y < I.n) ∧ jobsF I.n l ∈ P.configs K k ∧
      jobsF I.n l ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs (jobsF I.n l) := by
  set x : DIn := ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I)
  obtain ⟨hmap, hent, hpw, hcnd, hcu, hcRA, hcA, hcard⟩ := hG
  have hlen : (Lx x).2.length = I.n := len_ofInst I
  have hm : (Lx x).1 = I.m := rfl
  have hmemw : ∀ y ∈ l, ∃ e ∈ w, e.1 = y := by
    intro y hy; rw [← hmap] at hy; simpa using hy
  have hlt : ∀ y ∈ l, y < I.n := by
    intro y hy; obtain ⟨e, he, rfl⟩ := hmemw y hy; have := (hent e he).2.2.2.2.2.2.2; omega
  have hnd : l.Nodup := List.Nodup.of_map _ hcnd
  refine ⟨⟨hnd, hlt⟩, ?_, ?_, ?_⟩
  · 
    have hfeas : feasB (clipL pl k (ofInst I)) w = true := by
      unfold feasB
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨by rw [hmap]; exact hnd, fun e he => ?_⟩, fun e he f hf => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hent e he
        rw [clip_len, job_clip pl k (ofInst I) e.1 h8]
        exact ⟨⟨⟨h8, h2⟩, h4⟩, h5⟩
      · by_cases hef : e.1 = f.1
        · exact Or.inl (Or.inl (Or.inl hef))
        · by_cases hmf : e.2.1 = f.2.1
          · have h8e := (hent e he).2.2.2.2.2.2.2
            have h8f := (hent f hf).2.2.2.2.2.2.2
            rw [job_clip pl k (ofInst I) e.1 h8e, job_clip pl k (ofInst I) f.1 h8f]
            rcases hpw e he f hf hef hmf with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · exact Or.inl (Or.inl (Or.inr hmf))
    have hacc : accept K pl (ofInst I) k w = true := by
      unfold accept
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hfeas, ?_⟩, fun e he => (hent e he).2.2.2.2.2.1⟩
      have : w.length = l.length := by rw [← hmap, List.length_map]
      rw [this]; rw [cardU_zero] at hcard; exact le_trans (by omega) hcard
    obtain ⟨-, -, -, -, hcfg⟩ := accept_sound hP hI K k w hacc
    have heq : jobsF I.n (keyOf I.n w) = jobsF I.n l := by
      ext j; rw [mem_jobsF', mem_jobsF', mem_keyOf, hmap]; simp
    rw [← heq]; simpa [Partition.configs] using hcfg
  · ext j
    simp only [Finset.mem_inter, mem_jobsF']
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨e, he, hej⟩ := hmemw _ h1
      have := (hent e he).2.2.2.2.2.2.1
      rw [hej] at this; exact this h2
    · intro ha
      refine ⟨?_, hal _ ha⟩
      rcases hcA _ ha with h | h
      · simp at h
      · obtain ⟨y, hy, hyc⟩ := List.mem_map.1 h
        have hyA := hcRA y hy (by rw [hyc]; exact List.mem_map.2 ⟨_, ha, rfl⟩)
        have := (injB_iff x r).1 hinj y hyA _ ha hyc
        rw [← this]; exact hy
  · refine ⟨ρs.getD r [], ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    · intro a ha b hb hab
      rw [mem_jobsF'] at ha hb
      have := List.inj_on_of_nodup_map hcnd ha hb hab
      exact Fin.ext this
end
end CoordBoundaries.Throughput.M2.DAG
end

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
def rk (M : Finset ℕ) (i : ℕ) : ℕ := (M.filter (· < i)).card
theorem rk_lt {M : Finset ℕ} {i : ℕ} (hi : i ∈ M) : rk M i < M.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hi; simp at this
theorem rk_inj {M : Finset ℕ} {i i' : ℕ} (hi : i ∈ M) (hi' : i' ∈ M) (h : rk M i = rk M i') :
    i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : rk M i < rk M i' := by
      apply Finset.card_lt_card
      refine ⟨fun y hy => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩
      · have := hsub (show i ∈ M.filter (· < i') by simp [hi, hlt]); simp at this
    omega
  · have : rk M i' < rk M i := by
      apply Finset.card_lt_card
      refine ⟨fun y hy => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩
      · have := hsub (show i' ∈ M.filter (· < i) by simp [hi', hlt]); simp at this
    omega
section
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hP : PartOf pl P)
include hP
theorem lo_lt_hi (k : Fin P.len) : P.lo k < P.hi k := by
  unfold Partition.lo Partition.hi
  exact P.pt_mono Fin.castSucc_lt_succ
theorem hi_le_T (k : Fin P.len) : P.hi k ≤ I.T := by
  unfold Partition.hi
  calc P.pt k.succ ≤ P.pt (Fin.last _) := P.pt_mono.monotone (Fin.le_last _)
    _ = I.T := P.pt_last
theorem compl_chain (hI : I.Valid) (K : ℕ) (ρs : List (List ℕ)) (k : Fin P.len)
    (hl al : List ℕ) (hhl : ∀ j ∈ hl, j < I.n) (hal : ∀ j ∈ al, j ∈ hl) (x : DIn)
    (hxK : Kx x = K) (hxpl : plx x = pl) (hxrs : rsx x = ρs) (hxk : kx x = k)
    (hxhl : hlx x = hl) (hxal : alx x = al) (hxL : Lx x = ofInst I)
    (hκ' : kap (rsx x) ≤ fu x) (hN : nS x ≤ fu x)
    (C : Finset (Fin I.n)) (hC : C ∈ P.configs K k) (hCA : C ∩ jobsF I.n hl = jobsF I.n al)
    (hcol : Colorful ρs C) :
    ∃ pa, Chain 0 pa (nS x + 2) ∧ (∀ a ∈ pa, a ∈ raw x) ∧ (labs pa).Nodup ∧
      jobsF I.n (labs pa) = C := by
  have hcK : cK x = kap (rsx x) := min_eq_left hκ'
  have hLo : Lo x = P.lo k := by unfold Lo; rw [hxpl, hxk]; exact loB_eq hP k
  have hHh : Hh x = P.hi k := by unfold Hh; rw [hxpl, hxk]; exact hiB_eq hP k
  have hLH : Lo x ≤ Hh x := by rw [hLo, hHh]; exact le_of_lt (lo_lt_hi hP k)
  have hNm : min (nS x) (fu x) = nS x := min_eq_left hN
  obtain ⟨ρ, hρ, hinj⟩ := hcol
  obtain ⟨r, hr, hρr⟩ := List.mem_iff_getElem.1 hρ
  have hcolρ : ∀ j : ℕ, col x r j = ρ.getD j 0 := by
    intro j; unfold col; rw [hxrs, List.getD_eq_getElem _ _ hr, hρr]
  have hinjC : ∀ a ∈ C, ∀ b ∈ C, col x r a = col x r b → a = b := by
    intro a ha b hb h; rw [hcolρ, hcolρ] at h; exact hinj a ha b hb h
  have hcfg : P.IsConfig K k C := by simpa [Partition.configs] using hC
  obtain ⟨hcard, hel, w0, ⟨hwin, hov⟩, hsch, hexec⟩ := hcfg
  have hAsub : ∀ a ∈ al, ∃ af : Fin I.n, (af : ℕ) = a ∧ af ∈ C := by
    intro a ha
    have han : a < I.n := hhl a (hal a ha)
    refine ⟨⟨a, han⟩, rfl, ?_⟩
    have : (⟨a, han⟩ : Fin I.n) ∈ jobsF I.n al := by rw [mem_jobsF']; exact ha
    rw [← hCA] at this; exact (Finset.mem_inter.1 this).1
  let mach : Fin I.n → ℕ := fun j => match w0 j with | some (i, _) => (i : ℕ) | none => 0
  let S : Fin I.n → ℝ := fun j => match w0 j with | some (_, s) => s | none => 0
  have hw0 : ∀ j ∈ C, ∃ i : Fin I.m, w0 j = some (i, S j) ∧ mach j = i := by
    intro j hj
    rw [← hsch] at hj
    simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨i, s⟩, hs⟩ := Option.isSome_iff_exists.1 hj
    exact ⟨i, by simp [S, hs], by simp [mach, hs]⟩
  set M : Finset ℕ := C.image mach
  have hMcard : M.card ≤ C.card := Finset.card_image_le
  have hMm : M.card ≤ I.m := by
    have : M ⊆ Finset.range I.m := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨i, -, hm⟩ := hw0 j hj
      simp [hm]
    simpa using Finset.card_le_card this
  let R : Fin I.n → ℕ := fun j => rk M (mach j)
  have hRlt : ∀ j ∈ C, R j < M.card := fun j hj => rk_lt (Finset.mem_image_of_mem _ hj)
  have hRm : ∀ j ∈ C, R j < I.m := fun j hj => lt_of_lt_of_le (hRlt j hj) hMm
  have hRMd : ∀ j ∈ C, R j < Md x := by
    intro j hj
    have := hRlt j hj
    unfold Md; rw [hxL, hxK]
    have h1 : M.card ≤ min (ofInst I).1 K := le_min hMm (le_trans hMcard hcard)
    exact lt_of_lt_of_le this (le_trans h1 (le_max_right _ _))
  have hRinj : ∀ j ∈ C, ∀ j' ∈ C, R j = R j' → mach j = mach j' := fun j hj j' hj' h =>
    rk_inj (Finset.mem_image_of_mem _ hj) (Finset.mem_image_of_mem _ hj') h
  have hW1 : ∀ j ∈ C, (I.r j : ℝ) ≤ S j ∧ S j + I.p j ≤ I.d j := by
    intro j hj; obtain ⟨i, hs, -⟩ := hw0 j hj; exact hwin j i (S j) hs
  have hW2 : ∀ j ∈ C, (P.lo k : ℝ) ≤ S j ∧ S j + I.p j ≤ P.hi k := by
    intro j hj; obtain ⟨i, hs, -⟩ := hw0 j hj; exact hexec j i (S j) hs
  have hW3 : ∀ j ∈ C, ∀ j' ∈ C, j ≠ j' → mach j = mach j' →
      S j + I.p j ≤ S j' ∨ S j' + I.p j' ≤ S j := by
    intro j hj j' hj' hne hm
    obtain ⟨i, hs, hmi⟩ := hw0 j hj
    obtain ⟨i', hs', hmi'⟩ := hw0 j' hj'
    have : i = i' := Fin.ext (by rw [← hmi, ← hmi', hm])
    subst this
    exact hov j j' i (S j) (S j') hne hs hs'
  have hjob : ∀ j : Fin I.n, job (Lx x) j = (I.p j, I.r j, I.d j) := by
    intro j; rw [hxL]; exact Alg.job_ofInst I j
  have hlenL : (Lx x).2.length = I.n := by rw [hxL]; exact len_ofInst I
  have main : ∀ N (D : Finset (Fin I.n)) (i u t : ℕ), N = D.card * (Md x + 1) + (Md x - i) →
      D ⊆ C → Val x r i u t →
      (∀ j ∈ D, i ≤ R j ∧ (R j = i → (t : ℝ) ≤ S j)) →
      (∀ j ∈ D, u.testBit (col x r j) = false) →
      (∀ a ∈ al, u.testBit (col x r a) = true ∨ ∃ af ∈ D, (af : ℕ) = a) →
      cardU x u + D.card ≤ Kx x →
      ∃ pa, Chain (idx x r i u t) pa (nS x + 2) ∧ (∀ a ∈ pa, a ∈ raw x) ∧ (labs pa).Nodup ∧
        jobsF I.n (labs pa) = D := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro D i u t hN' hDC hv hH1 hH2 hH3 hH4
    have hvn : idx x r i u t - 1 < nS x := by have := idx_le x hv; have := idx_pos x r i u t; omega
    obtain ⟨d1, d2, d3, d4⟩ := dec_idx x hv
    have hmemA : ∀ a, a ∈ arcsAt x (idx x r i u t - 1) r i u t → a ∈ raw x := by
      intro a ha
      refine (mem_raw x).2 (Or.inr (Or.inr ⟨idx x r i u t - 1, by rw [hNm]; exact hvn, ?_⟩))
      unfold arcsFrom; rw [d1, d2, d3, d4]; exact ha
    have htail : idx x r i u t - 1 + 1 = idx x r i u t := by have := idx_pos x r i u t; omega
    by_cases hD : D = ∅
    · 
      subst hD
      have hacc : accB x r u = true := by
        unfold accB
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun a ha => ?_, by simpa using hH4⟩
        rw [hxal] at ha
        unfold tb
        rw [min_eq_left (le_trans (le_of_lt (col_lt_kap x r a)) hκ')]
        rcases hH3 a ha with h | ⟨af, haf, -⟩
        · exact h
        · simp at haf
      refine ⟨[(idx x r i u t - 1 + 1, nS x + 2, none)], ⟨htail, rfl⟩, ?_, by simp [labs],
        by simp [labs, jobsF]⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact hmemA _ ((mem_arcsAt x).2 (Or.inr (Or.inr ⟨hacc, rfl⟩)))
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.2 hD
      by_cases hDi : ∃ j ∈ D, R j = i
      · 
        have hne : (D.filter fun j => R j = i).Nonempty := by
          obtain ⟨j, hj, hji⟩ := hDi; exact ⟨j, by simp [hj, hji]⟩
        obtain ⟨j, hjf, hjmin⟩ := Finset.exists_min_image _ S hne
        simp only [Finset.mem_filter] at hjf
        obtain ⟨hjD, hji⟩ := hjf
        have hjC := hDC hjD
        set c := col x r (j : ℕ)
        have hcκ : c < kap (rsx x) := col_lt_kap x r j
        have hmin : min c (fu x) = c := min_eq_left (le_trans (le_of_lt hcκ) hκ')
        have hbit : u.testBit c = false := hH2 j hjD
        have hst : (stj x t j : ℝ) ≤ S j := by
          unfold stj
          rw [hjob, hLo]
          push_cast
          exact max_le ((hH1 j hjD).2 hji) (max_le (hW1 j hjC).1 (hW2 j hjC).1)
        set t' := stj x t j + (job (Lx x) j).1
        have ht'R : (t' : ℝ) ≤ S j + I.p j := by
          simp only [t']; rw [hjob]; push_cast; linarith
        have hfin : t' ≤ min (job (Lx x) j).2.2 (Hh x) := by
          rw [hjob, hHh]; simp only
          have h1 : (t' : ℝ) ≤ I.d j := le_trans ht'R (hW1 j hjC).2
          have h2 : (t' : ℝ) ≤ P.hi k := le_trans ht'R (hW2 j hjC).2
          exact le_min (by exact_mod_cast h1) (by exact_mod_cast h2)
        have hcond : cond x r i u t j = true := by
          unfold cond
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
            decide_eq_false_iff_not]
          refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hfin⟩
          · rw [hxpl, hxL, hxk]; exact (eligB_iff hP j k).2 (hel j hjC)
          · rw [hxhl, hxal]
            by_cases h : (j : ℕ) ∈ hl
            · right
              have : j ∈ C ∩ jobsF I.n hl := Finset.mem_inter.2 ⟨hjC, by rw [mem_jobsF']; exact h⟩
              rw [hCA, mem_jobsF'] at this; exact this
            · exact Or.inl h
          · rw [hxL, ← hji]; exact hRm j hjC
          · rw [hcK]; exact hcκ
          · unfold tb; rw [hmin]; exact hbit
          · rw [hxal]
            by_cases h : c ∈ al.map (col x r)
            · right
              obtain ⟨a, ha, hac⟩ := List.mem_map.1 h
              obtain ⟨af, rfl, hafC⟩ := hAsub a ha
              have := hinjC af hafC j hjC hac
              rw [← this]; exact ha
            · exact Or.inl h
        have harc : jArc x (idx x r i u t - 1) r i u t j ∈ raw x :=
          hmemA _ ((mem_arcsAt x).2 (Or.inl ⟨j, by rw [hlenL]; exact j.2, hcond, rfl⟩))
        have hu' : u + 2 ^ c < P2 x := by
          unfold P2; rw [hcK]
          exact add_two_pow_lt (by have := hv.2.2.1; unfold P2 at this; rwa [hcK] at this) hbit hcκ
        have hval' : Val x r i (u + 2 ^ c) t' := ⟨hv.1, hv.2.1, hu', le_trans hfin (min_le_right _ _)⟩
        have hhead : (jArc x (idx x r i u t - 1) r i u t j).2.1 = idx x r i (u + 2 ^ c) t' := by
          unfold jArc; rw [hmin]
        set D' := D.erase j
        have hcardD : D'.card + 1 = D.card := Finset.card_erase_add_one hjD
        obtain ⟨pa, hch, hmem, hnd, hjobs⟩ := ih (D'.card * (Md x + 1) + (Md x - i))
          (by rw [hN', ← hcardD, add_mul, one_mul]; omega) D' i (u + 2 ^ c) t' rfl
          (fun y hy => hDC (Finset.mem_of_mem_erase hy)) hval'
          (by
            intro y hy
            have hyD := Finset.mem_of_mem_erase hy
            have hyj := Finset.ne_of_mem_erase hy
            refine ⟨(hH1 y hyD).1, fun hyi => ?_⟩
            have hmy : mach y = mach j := hRinj y (hDC hyD) j hjC (by rw [hyi, hji])
            have hSy : S j ≤ S y := hjmin y (by simp [hyD, hyi])
            have hpy : (0 : ℝ) < I.p y := by exact_mod_cast (hI y).1
            rcases hW3 j hjC y (hDC hyD) (Ne.symm hyj) hmy.symm with h | h
            · linarith
            · linarith)
          (by
            intro y hy
            have hyD := Finset.mem_of_mem_erase hy
            have hyj := Finset.ne_of_mem_erase hy
            rw [testBit_add_two_pow c u hbit _, hH2 y hyD]
            simp only [Bool.false_or, decide_eq_false_iff_not]
            intro h; exact hyj (hinjC y (hDC hyD) j hjC h.symm))
          (by
            intro a ha
            rcases hH3 a ha with h | ⟨af, hafD, hafa⟩
            · left; rw [testBit_add_two_pow c u hbit _, h]; rfl
            · by_cases hafj : af = j
              · left; rw [testBit_add_two_pow c u hbit _, ← hafa, hafj]; simp [c]
              · right; exact ⟨af, Finset.mem_erase.2 ⟨hafj, hafD⟩, hafa⟩)
          (by rw [cardU_add hκ' hbit hcκ]; omega)
        refine ⟨jArc x (idx x r i u t - 1) r i u t j :: pa, ⟨?_, by rw [hhead]; exact hch⟩, ?_, ?_, ?_⟩
        · unfold jArc; exact htail
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact harc
          · exact hmem a ha
        · have hlab : labs (jArc x (idx x r i u t - 1) r i u t j :: pa) = (j : ℕ) :: labs pa := by
            simp [labs, jArc]
          rw [hlab, List.nodup_cons]
          refine ⟨fun h => ?_, hnd⟩
          have : j ∈ jobsF I.n (labs pa) := by rw [mem_jobsF']; exact h
          rw [hjobs] at this; simp [D'] at this
        · have hlab : labs (jArc x (idx x r i u t - 1) r i u t j :: pa) = (j : ℕ) :: labs pa := by
            simp [labs, jArc]
          rw [hlab]
          ext y
          rw [mem_jobsF', List.mem_cons]
          constructor
          · rintro (h | h)
            · rw [show y = j from Fin.ext h]; exact hjD
            · have : y ∈ jobsF I.n (labs pa) := by rw [mem_jobsF']; exact h
              rw [hjobs] at this; exact Finset.mem_of_mem_erase this
          · intro hy
            by_cases hyj : y = j
            · left; rw [hyj]
            · right
              have : y ∈ D' := Finset.mem_erase.2 ⟨hyj, hy⟩
              rw [← hjobs, mem_jobsF'] at this; exact this
      · 
        push Not at hDi
        have hgt : ∀ y ∈ D, i + 1 ≤ R y := by
          intro y hy; have := (hH1 y hy).1; have := hDi y hy; omega
        have hi1 : i + 1 < Md x := lt_of_le_of_lt (hgt j0 hj0) (hRMd j0 (hDC hj0))
        have hval' : Val x r (i + 1) u (Lo x) := ⟨hv.1, hi1, hv.2.2.1, hLH⟩
        have harc : (idx x r i u t - 1 + 1, idx x r (i + 1) u (Lo x), none) ∈ raw x :=
          hmemA _ ((mem_arcsAt x).2 (Or.inr (Or.inl ⟨hi1, rfl⟩)))
        obtain ⟨pa, hch, hmem, hnd, hjobs⟩ := ih (D.card * (Md x + 1) + (Md x - (i + 1)))
          (by rw [hN']; omega) D (i + 1) u (Lo x) rfl hDC hval'
          (fun y hy => ⟨hgt y hy, fun _ => by rw [hLo]; exact (hW2 y (hDC hy)).1⟩) hH2 hH3 hH4
        refine ⟨(idx x r i u t - 1 + 1, idx x r (i + 1) u (Lo x), none) :: pa, ⟨htail, hch⟩, ?_,
          by simpa [labs] using hnd, by simpa [labs] using hjobs⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact harc
        · exact hmem a ha
  have hinjB : injB x r = true := by
    rw [injB_iff]
    intro a ha b hb h
    rw [hxal] at ha hb
    obtain ⟨af, rfl, hafC⟩ := hAsub a ha
    obtain ⟨bf, rfl, hbfC⟩ := hAsub b hb
    rw [hinjC af hafC bf hbfC h]
  have hr' : r < (rsx x).length := by rw [hxrs]; exact hr
  have hroot : (0, idx x r 0 0 (Lo x), none) ∈ raw x :=
    (mem_raw x).2 (Or.inr (Or.inl ((mem_rootArcs x).2 ⟨r, hr', hinjB, rfl⟩)))
  have hval0 : Val x r 0 0 (Lo x) := ⟨hr', Md_pos x, P2_pos x, hLH⟩
  obtain ⟨pa, hch, hmem, hnd, hjobs⟩ := main _ C 0 0 (Lo x) rfl (fun _ h => h) hval0
    (fun j hj => ⟨Nat.zero_le _, fun _ => by rw [hLo]; exact (hW2 j hj).1⟩)
    (fun j _ => Nat.zero_testBit _)
    (fun a ha => by obtain ⟨af, rfl, hafC⟩ := hAsub a ha; exact Or.inr ⟨af, hafC, rfl⟩)
    (by rw [cardU_zero, hxK]; omega)
  refine ⟨(0, idx x r 0 0 (Lo x), none) :: pa, ⟨rfl, hch⟩, ?_, by simpa [labs] using hnd,
    by simpa [labs] using hjobs⟩
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hroot
  · exact hmem a ha
end
end CoordBoundaries.Throughput.M2.DAG
end

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ y ∈ l, y ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun y hy => h y (by simp [hy])))
theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := ih (fun b hb => h b (by simp [hb]))
    have := h a (by simp)
    nlinarith
theorem two_pow_B_le (c T : ℕ) : 2 ^ (c * (Nat.log 2 T + 1)) ≤ (T + 2) ^ (2 * c) := by
  have h1 : 2 ^ (Nat.log 2 T) ≤ T + 2 := by
    by_cases hT : T = 0
    · subst hT; simp
    · have := Nat.pow_log_le_self 2 hT; omega
  have h2 : 2 ^ (Nat.log 2 T + 1) ≤ (T + 2) ^ 2 := by
    rw [pow_succ]; nlinarith
  calc 2 ^ (c * (Nat.log 2 T + 1)) = (2 ^ (Nat.log 2 T + 1)) ^ c := by
        rw [mul_comm, pow_mul]
    _ ≤ ((T + 2) ^ 2) ^ c := Nat.pow_le_pow_left h2 c
    _ = (T + 2) ^ (2 * c) := by rw [← pow_mul]
theorem arcsAt_len (x : DIn) (v r i u t : ℕ) :
    (arcsAt x v r i u t).length ≤ (Lx x).2.length + 2 := by
  unfold arcsAt nextA accA
  simp only [List.length_append, List.length_map]
  have := List.length_filter_le (cond x r i u t) (List.range (Lx x).2.length)
  rw [List.length_range] at this
  split_ifs <;> simp <;> omega
theorem raw_len (x : DIn) :
    (raw x).length ≤ 1 + (rsx x).length + nS x * ((Lx x).2.length + 2) := by
  unfold raw
  simp only [List.length_cons, List.length_append]
  have h1 : (rootArcs x).length ≤ (rsx x).length := by
    unfold rootArcs; rw [List.length_map]
    have := List.length_filter_le (injB x) (List.range (rsx x).length)
    rwa [List.length_range] at this
  have h2 := length_flatMap_le (List.range (min (nS x) (fu x))) (arcsFrom x)
    ((Lx x).2.length + 2) (fun v _ => arcsAt_len x _ _ _ _ _)
  rw [List.length_range] at h2
  have h3 : min (nS x) (fu x) * ((Lx x).2.length + 2) ≤ nS x * ((Lx x).2.length + 2) :=
    Nat.mul_le_mul_right _ (min_le_left _ _)
  omega
theorem dg_len (x : DIn) : (dg x).length ≤ (raw x).length :=
  (List.eraseDupsBy_sublist _).length_le
theorem size_bound (x : DIn) (c T : ℕ) (hK : Kx x ≤ c * (Nat.log 2 T + 1))
    (hρ : ∀ ρ ∈ rsx x, ∀ y ∈ ρ, y ≤ c * (Nat.log 2 T + 1)) (hH : Hh x ≤ T) :
    let X := ((rsx x).length + 1) * ((Lx x).2.length + 2) * (T + 2)
    (raw x).length ≤ X ^ (4 * c + 3) ∧ kap (rsx x) ≤ X ^ (4 * c + 3) ∧ nS x ≤ X ^ (4 * c + 3) := by
  intro X
  set B := c * (Nat.log 2 T + 1)
  set Y := T + 2
  set R := (rsx x).length
  set n := (Lx x).2.length
  have hY : 2 ≤ Y := by omega
  have hB : 2 ^ B ≤ Y ^ (2 * c) := two_pow_B_le c T
  have hBl : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
  have hkap : kap (rsx x) ≤ B + 1 := by
    unfold kap
    have : ((rsx x).map fun ρ => ρ.foldr max 0).foldr max 0 ≤ B := by
      apply foldr_max_le
      intro y hy
      obtain ⟨ρ, hρm, rfl⟩ := List.mem_map.1 hy
      exact foldr_max_le (hρ ρ hρm)
    omega
  have hP2 : P2 x ≤ Y ^ (2 * c + 1) := by
    unfold P2
    calc 2 ^ cK x ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num)
          (le_trans (min_le_left _ _) hkap)
      _ = 2 * 2 ^ B := by rw [pow_succ]; ring
      _ ≤ Y * Y ^ (2 * c) := Nat.mul_le_mul hY hB
      _ = Y ^ (2 * c + 1) := by rw [pow_succ]; ring
  have hMd : Md x ≤ Y ^ (2 * c) := by
    unfold Md
    have : max 1 (min (Lx x).1 (Kx x)) ≤ B + 1 := by
      apply max_le (by omega); exact le_trans (min_le_right _ _) (by omega)
    omega
  have hHh : Hh x + 1 ≤ Y := by omega
  have hnS : nS x ≤ R * Y ^ (4 * c + 2) := by
    unfold nS
    calc R * Md x * P2 x * (Hh x + 1) ≤ R * Y ^ (2 * c) * Y ^ (2 * c + 1) * Y := by
          gcongr
      _ = R * Y ^ (4 * c + 2) := by ring
  have hX1 : 1 ≤ X := by
    have : 1 ≤ (R + 1) * (n + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : 1 * 1 ≤ (R + 1) * (n + 2) * Y := Nat.mul_le_mul this (by omega)
    simpa using this
  have hXY : Y ≤ X := by
    have : 1 ≤ (R + 1) * (n + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc Y = 1 * Y := by ring
      _ ≤ (R + 1) * (n + 2) * Y := Nat.mul_le_mul_right _ this
  have hYp : ∀ a, Y ^ a ≤ X ^ a := fun a => Nat.pow_le_pow_left hXY a
  have hXpow : ∀ a b, a ≤ b → X ^ a ≤ X ^ b := fun a b h => Nat.pow_le_pow_right hX1 h
  have hY1 : 1 ≤ Y ^ (4 * c + 2) := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hr := raw_len x
    calc (raw x).length ≤ 1 + R + nS x * (n + 2) := hr
      _ ≤ 1 + R + R * Y ^ (4 * c + 2) * (n + 2) := by gcongr
      _ ≤ 2 * ((R + 1) * (n + 2) * Y ^ (4 * c + 2)) := by nlinarith
      _ ≤ Y * ((R + 1) * (n + 2) * Y ^ (4 * c + 2)) := Nat.mul_le_mul_right _ hY
      _ = X * Y ^ (4 * c + 2) := by simp only [X]; ring
      _ ≤ X * X ^ (4 * c + 2) := Nat.mul_le_mul_left _ (hYp _)
      _ = X ^ (4 * c + 3) := by ring
  · calc kap (rsx x) ≤ B + 1 := hkap
      _ ≤ Y ^ (2 * c) := le_trans hBl hB
      _ ≤ X ^ (2 * c) := hYp _
      _ ≤ X ^ (4 * c + 3) := hXpow _ _ (by omega)
  · calc nS x ≤ R * Y ^ (4 * c + 2) := hnS
      _ ≤ X * X ^ (4 * c + 2) := by
          apply Nat.mul_le_mul _ (hYp _)
          calc R ≤ R + 1 := by omega
            _ = (R + 1) * 1 * 1 := by ring
            _ ≤ (R + 1) * (n + 2) * Y := by gcongr <;> omega
      _ = X ^ (4 * c + 3) := by ring
end CoordBoundaries.Throughput.M2.DAG
end

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
theorem topNode_dg (x : DIn) (hLH : Lo x ≤ Hh x) (ws : List (ℕ × ℕ)) (hws : ws.length = (dg x).length) :
    topNode (withW (dg x) ws) = nS x + 2 := by
  have hmap : (withW (dg x) ws).map (·.2.1) = (dg x).map (·.2.1) := by
    have := strip_withW (dg x) ws hws
    calc (withW (dg x) ws).map (·.2.1) = ((withW (dg x) ws).map strip).map (·.2.1) := by
          rw [List.map_map]; rfl
      _ = (dg x).map (·.2.1) := by rw [this]
  unfold topNode
  rw [hmap]
  apply le_antisymm
  · apply foldr_max_le
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact (arc_ok x hLH ((mem_dg x).1 ha)).2.1
  · apply le_foldr_max
    exact List.mem_map.2 ⟨(nS x + 1, nS x + 2, none), (mem_dg x).2 ((mem_raw x).2 (Or.inl rfl)), rfl⟩
theorem walkLaw_ne_zero {n : ℕ} {G : WDag} {C : Finset (Fin n)} (h : walkLaw n G C ≠ 0) :
    ∃ w ∈ walks G G.length 0, w.2 ≠ 0 ∧ jobsF n w.1 = C := by
  by_contra hne
  push Not at hne
  apply h
  unfold walkLaw
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_filter] at hw
  by_contra hw0
  exact hne w hw.1 hw0 (by simpa using hw.2)
theorem dg_spec (c : ℕ) : ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL) (K : ℕ)
      (ρs : List (List ℕ)) (k : Fin P.len) (hl al : List ℕ), PartOf pl P →
      K ≤ c * (Nat.log 2 I.T + 1) →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      hl.Nodup → hl.length ≤ 8 * K → (∀ j ∈ hl, j < I.n) → al.Nodup → (∀ j ∈ al, j ∈ hl) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      let G := dg ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I)
      G.length ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
      (∀ a ∈ G, a.1 < a.2.1 ∧ ∀ j, a.2.2 = some j → j < I.n) ∧
      (∀ ws : List (ℕ × ℕ), ws.length = G.length → FlowOK (withW G ws) →
        0 < outW (withW G ws) 0 →
        (∀ C, walkLaw I.n (withW G ws) C ≠ 0 →
          C ∈ P.configs K k ∧ C ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs C) ∧
        ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
          walkLaw I.n (withW G ws) C = labW (withW G ws) j / outW (withW G ws) 0) ∧
      ∀ C ∈ P.configs K k, C ∩ jobsF I.n hl = jobsF I.n al → Colorful ρs C →
        ∃ g : List ℕ, g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
          outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
          ∀ j : Fin I.n, labW (withW G (g.map fun x => (x, 1))) j = if j ∈ C then 1 else 0 := by
  refine ⟨4 * c + 3, ?_⟩
  intro I hI P pl K ρs k hl al hP hK hρ hlnd hllen hhl hand hal fuel hfuel
  intro G
  set x : DIn := ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I) with hx
  have hlenL : (Lx x).2.length = I.n := len_ofInst I
  have hLo : Lo x = P.lo k := loB_eq hP k
  have hHh : Hh x = P.hi k := hiB_eq hP k
  have hLH : Lo x ≤ Hh x := by rw [hLo, hHh]; exact le_of_lt (lo_lt_hi hP k)
  obtain ⟨hsz, hkap, hnS⟩ := size_bound x c I.T hK (fun ρ hρm y hy => (hρ ρ hρm).2 y hy)
    (by rw [hHh]; exact hi_le_T hP k)
  simp only [hlenL] at hsz hkap hnS
  have hκ : kap (rsx x) ≤ fu x := le_trans hkap hfuel
  have hN : nS x ≤ fu x := le_trans hnS hfuel
  have hGx : G = dg x := rfl
  have hlt : ∀ a ∈ dg x, a.1 < a.2.1 := fun a ha => (arc_ok x hLH ((mem_dg x).1 ha)).1
  have hsound : ∀ as, Chain 0 as (nS x + 2) → (∀ a ∈ as, a ∈ dg x) →
      ((labs as).Nodup ∧ ∀ y ∈ labs as, y < I.n) ∧ jobsF I.n (labs as) ∈ P.configs K k ∧
        jobsF I.n (labs as) ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs (jobsF I.n (labs as)) := by
    intro as hch hm
    obtain ⟨r, hr, hinj, w, hG⟩ := sound_root hκ hN hLH hch (fun a ha => (mem_dg x).1 (hm a ha))
    exact good_root hP hI K fuel ρs k hl al hal hr hinj hG
  refine ⟨le_trans (dg_len x) hsz, fun a ha => ?_, fun ws hws hF h0 => ?_, fun C hC hCA hcol => ?_⟩
  · obtain ⟨h1, -, h3⟩ := arc_ok x hLH ((mem_dg x).1 ha)
    exact ⟨h1, fun j hj => hlenL ▸ h3 j hj⟩
  · have htop := topNode_dg x hLH ws hws
    have hstrip := strip_withW (dg x) ws hws
    have hpath : ∀ as, Chain 0 as (topNode (withW G ws)) → (∀ a ∈ as, a ∈ (withW G ws).map strip) →
        (labs as).Nodup ∧ ∀ y ∈ labs as, y < I.n := by
      intro as hch hm
      rw [htop] at hch; rw [hstrip] at hm
      exact (hsound as hch hm).1
    refine ⟨fun C hC => ?_, fun j => walk_marg hF h0 hpath j⟩
    obtain ⟨w, hw, hw0, hwC⟩ := walkLaw_ne_zero hC
    obtain ⟨as, hch, hm, hl'⟩ := walk_root_chain hF h0 w hw hw0
    rw [htop] at hch; rw [hstrip] at hm
    obtain ⟨-, h2, h3, h4⟩ := hsound as hch hm
    rw [← hwC, hl']
    exact ⟨h2, h3, h4⟩
  · obtain ⟨pa, hch, hm, hnd, hjobs⟩ := compl_chain hP hI K ρs k hl al hhl hal x rfl rfl rfl rfl rfl
      rfl rfl hκ hN C hC hCA hcol
    obtain ⟨hgl, hF, hout, hlab⟩ := path_flow (dg x) pa (nS x + 2) (dg_nodup x) hlt
      (fun a ha => (mem_dg x).2 (hm a ha)) hch (by omega) (fun ws hws => topNode_dg x hLH ws hws)
    refine ⟨_, hgl, hF, hout, fun j => ?_⟩
    rw [hlab j, filter_label_count]
    by_cases hj : j ∈ C
    · rw [if_pos hj]
      have : (j : ℕ) ∈ labs pa := by rw [← mem_jobsF', hjobs]; exact hj
      rw [List.count_eq_one_of_mem hnd this]; simp
    · rw [if_neg hj]
      have : (j : ℕ) ∉ labs pa := by rw [← mem_jobsF', hjobs]; exact hj
      rw [List.count_eq_zero_of_not_mem this]; simp
end CoordBoundaries.Throughput.M2.DAG
end

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2.DAG
open Alg Smp M1
theorem exists_dag' : ∃ dg : (ℕ × ℕ) × PartL × List (List ℕ) × ℕ × List ℕ × List ℕ × LInst → List Arc,
    ComputableInPolyTime dg
      (encPair (encPair encNat encUnary) (encPair encPL (encPair encRho (encPair encNat
        (encPair (encList encNat) (encPair (encList encNat) encL)))))) (encList encArc) ∧
    ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL) (K : ℕ)
      (ρs : List (List ℕ)) (k : Fin P.len) (hl al : List ℕ), PartOf pl P →
      K ≤ c * (Nat.log 2 I.T + 1) →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      hl.Nodup → hl.length ≤ 8 * K → (∀ j ∈ hl, j < I.n) → al.Nodup → (∀ j ∈ al, j ∈ hl) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      let G := dg ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I)
      G.length ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
      (∀ a ∈ G, a.1 < a.2.1 ∧ ∀ j, a.2.2 = some j → j < I.n) ∧
      (∀ ws : List (ℕ × ℕ), ws.length = G.length → FlowOK (withW G ws) →
        0 < outW (withW G ws) 0 →
        (∀ C, walkLaw I.n (withW G ws) C ≠ 0 →
          C ∈ P.configs K k ∧ C ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs C) ∧
        ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
          walkLaw I.n (withW G ws) C = labW (withW G ws) j / outW (withW G ws) 0) ∧
      ∀ C ∈ P.configs K k, C ∩ jobsF I.n hl = jobsF I.n al → Colorful ρs C →
        ∃ g : List ℕ, g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
          outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
          ∀ j : Fin I.n, labW (withW G (g.map fun x => (x, 1))) j = if j ∈ C then 1 else 0 :=
  ⟨dg, dg_poly, dg_spec⟩
end CoordBoundaries.Throughput.M2.DAG
end

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_dag : ∃ dg : (ℕ × ℕ) × PartL × List (List ℕ) × ℕ × List ℕ × List ℕ × LInst → List Arc,
    ComputableInPolyTime dg
      (encPair (encPair encNat encUnary) (encPair encPL (encPair encRho (encPair encNat
        (encPair (encList encNat) (encPair (encList encNat) encL)))))) (encList encArc) ∧
    ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL) (K : ℕ)
      (ρs : List (List ℕ)) (k : Fin P.len) (hl al : List ℕ), PartOf pl P →
      K ≤ c * (Nat.log 2 I.T + 1) →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      hl.Nodup → hl.length ≤ 8 * K → (∀ j ∈ hl, j < I.n) → al.Nodup → (∀ j ∈ al, j ∈ hl) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      let G := dg ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I)
      G.length ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
      (∀ a ∈ G, a.1 < a.2.1 ∧ ∀ j, a.2.2 = some j → j < I.n) ∧
      (∀ ws : List (ℕ × ℕ), ws.length = G.length → FlowOK (withW G ws) →
        0 < outW (withW G ws) 0 →
        (∀ C, walkLaw I.n (withW G ws) C ≠ 0 →
          C ∈ P.configs K k ∧ C ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs C) ∧
        ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
          walkLaw I.n (withW G ws) C = labW (withW G ws) j / outW (withW G ws) 0) ∧
      ∀ C ∈ P.configs K k, C ∩ jobsF I.n hl = jobsF I.n al → Colorful ρs C →
        ∃ g : List ℕ, g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
          outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
          ∀ j : Fin I.n, labW (withW G (g.map fun x => (x, 1))) j = if j ∈ C then 1 else 0 := by
  first
  | exact @CoordBoundaries.Throughput.M2.DAG.exists_dag'
  | exact CoordBoundaries.Throughput.M2.DAG.exists_dag'
  | (apply CoordBoundaries.Throughput.M2.DAG.exists_dag' <;> assumption)
end CoordBoundaries.Throughput.M2
end


