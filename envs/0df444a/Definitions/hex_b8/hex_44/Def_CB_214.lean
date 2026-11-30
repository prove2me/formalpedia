-- Prove2me | Definitions.hex_b8.hex_44.Def_CB_214
-- name    : CB_214
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:31.645962+00:00
-- url     : https://prove2.me/theorems/b8444036-e610-5e17-a45c-c03a2d2ebbd2
-- title:
--   Coordinating Boundaries library, part 214
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ALG2.Law`, `Solutions.ALG2.S1`, `Solutions.ALG2.S2W`, `Solutions.ALG2.S2S`, `Solutions.ALG2.Out`, `Solutions.ALG2.Mu`, `Solutions.ALG2.MainC`, `Solutions.ALG2.PolyO`, `Solutions.ALG2.Main`, `Stub:CoordBoundaries.Throughput.M2.exists_alg2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_171`, `Definitions.Def_CB_174`, `Definitions.Def_CB_104`, `Definitions.Def_CB_126`, `Definitions.Def_CB_22`, `Definitions.Def_CB_23`, `Definitions.Def_CB_173`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_c1.hex_f6.Def_CB_171
import Definitions.hex_81.hex_27.Def_CB_174
import Definitions.hex_9c.hex_72.Def_CB_104
import Definitions.hex_71.hex_8a.Def_CB_126
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_01.hex_3d.Def_CB_23
import Definitions.hex_d8.hex_de.Def_CB_173
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
section Gen
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
  (H : Fin P.len → Finset (Fin I.n)) (π : Finset (Fin P.len) → Tuple I P → ℝ)
  (E : Finset (Fin P.len × Fin P.len)) (ν : Tuple I P → ℝ)
theorem recon_props (hπc : Consistent (fun B => (H B).powerset) (s.stateMass H) π)
    (hgood : GoodLaw (fun B => (H B).powerset) π Finset.univ E ν) :
    IsLaw P K (recon s H ν) ∧ s.HasMarginals (recon s H ν) := by
  have hp0 : ∀ B a, 0 ≤ s.stateMass H B a := fun B a =>
    Finset.sum_nonneg (fun C _ => s.x_nonneg B C)
  have hνB : ∀ B (a : Finset (Fin I.n)), a ⊆ H B →
      ∑ A ∈ (Box (fun B => (H B).powerset) Finset.univ).filter (fun A => A B = a), ν A =
        s.stateMass H B a := by
    intro B a ha
    have hD := singleT_mem_Box (St := fun B => (H B).powerset) (Finset.mem_powerset.2 ha)
    rw [← hπc.single B a (Finset.mem_powerset.2 ha),
      ← hgood.marg {B} (Or.inl ⟨B, Finset.mem_univ _, rfl⟩) _ hD]
    unfold msum
    exact Finset.sum_congr (Finset.filter_congr
      (fun ω _ => (restrictT_single_iff ω B a).symm)) (fun _ _ => rfl)
  have F1 : ∀ A, ν A ≠ 0 → ∀ B, s.stateMass H B (A B) ≠ 0 := by
    intro A hA B
    have hAB : A ∈ Box (fun B => (H B).powerset) Finset.univ := by
      by_contra hc; exact hA (hgood.supp A hc)
    have hsub : A B ⊆ H B := Finset.mem_powerset.1 ((mem_Box.1 hAB).2 B (Finset.mem_univ _))
    have hle : ν A ≤ s.stateMass H B (A B) := by
      rw [← hνB B (A B) hsub]
      exact Finset.single_le_sum (fun A _ => hgood.nonneg A) (Finset.mem_filter.2 ⟨hAB, rfl⟩)
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (hgood.nonneg A) (Ne.symm hA)) hle)
  have hinner : ∀ (A : Tuple I P) (B : Fin P.len),
      ∑ C ∈ (P.configs K B).filter (fun C => C ∩ H B = A B),
      s.x B C / s.stateMass H B (A B) = s.stateMass H B (A B) / s.stateMass H B (A B) := by
    intro A B
    rw [← Finset.sum_div]
    rfl
  refine ⟨⟨fun ω => ?_, fun ω hω => ?_, ?_⟩, ?_⟩
  · simp only [recon]
    split_ifs
    · exact mul_nonneg (hgood.nonneg _) (Finset.prod_nonneg fun B _ =>
        div_nonneg (s.x_nonneg _ _) (hp0 _ _))
    · exact le_refl 0
  · simp only [recon, if_neg hω]
  · rw [recon_group s H ν (outcomes P K)
      (fun A B => (P.configs K B).filter (fun C => C ∩ H B = A B)) ?_ (subset_refl _) ?_]
    · rw [← hgood.total]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      by_cases hA : ν A = 0
      · simp [hA]
      · rw [Finset.prod_congr rfl (fun B _ => hinner A B)]
        rw [Finset.prod_congr rfl (fun B _ => div_self (F1 A hA B))]
        simp
    · intro A ω
      simp only [outcomes, Fintype.mem_piFinset, Finset.mem_filter, psi, funext_iff]
      constructor
      · rintro ⟨h1, h2⟩ B; exact ⟨h1 B, h2 B⟩
      · intro h; exact ⟨fun B => (h B).1, fun B => (h B).2⟩
    · intro A B C hC; exact (Finset.mem_filter.1 hC).2
  · intro B0 C0
    by_cases hC0 : C0 ∈ P.configs K B0
    · set a0 := C0 ∩ H B0 with ha0
      rw [recon_group s H ν ((outcomes P K).filter (fun ω => ω B0 = C0))
        (fun A B => (P.configs K B).filter (fun C => (B = B0 → C = C0) ∧ C ∩ H B = A B))
        ?_ (Finset.filter_subset _ _) ?_]
      · have hterm : ∀ A ∈ Box (fun B => (H B).powerset) Finset.univ,
            ν A * ∏ B, ∑ C ∈ (P.configs K B).filter
              (fun C => (B = B0 → C = C0) ∧ C ∩ H B = A B),
              s.x B C / s.stateMass H B (A B) =
            if A B0 = a0 then ν A * (s.x B0 C0 / s.stateMass H B0 a0) else 0 := by
          intro A _
          by_cases hA : ν A = 0
          · simp [hA]
          · rw [Fintype.prod_eq_single B0 (fun B hB => ?_)]
            · by_cases hA0 : A B0 = a0
              · have : (P.configs K B0).filter
                    (fun C => (B0 = B0 → C = C0) ∧ C ∩ H B0 = A B0) = {C0} := by
                  ext C
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨_, h, _⟩; exact h trivial
                  · rintro rfl; exact ⟨hC0, fun _ => rfl, hA0.symm⟩
                rw [this, Finset.sum_singleton, if_pos hA0, hA0]
              · have : (P.configs K B0).filter
                    (fun C => (B0 = B0 → C = C0) ∧ C ∩ H B0 = A B0) = ∅ := by
                  ext C
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                  rintro ⟨_, h, h'⟩
                  have hC := h trivial
                  subst hC
                  exact hA0 h'.symm
                rw [this, Finset.sum_empty, if_neg hA0, mul_zero]
            · have : (P.configs K B).filter (fun C => (B = B0 → C = C0) ∧ C ∩ H B = A B) =
                  (P.configs K B).filter (fun C => C ∩ H B = A B) :=
                Finset.filter_congr (fun C _ => by simp [hB])
              rw [this, hinner A B, div_self (F1 A hA B)]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul,
          hνB B0 a0 Finset.inter_subset_right]
        by_cases h0 : s.stateMass H B0 a0 = 0
        · have hle : s.x B0 C0 ≤ s.stateMass H B0 a0 :=
            Finset.single_le_sum (fun C _ => s.x_nonneg B0 C) (Finset.mem_filter.2 ⟨hC0, rfl⟩)
          rw [h0] at hle ⊢
          rw [le_antisymm hle (s.x_nonneg B0 C0)]; simp
        · rw [mul_div_cancel₀ _ h0]
      · intro A ω
        simp only [outcomes, Fintype.mem_piFinset, Finset.mem_filter, psi, funext_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩ B
          exact ⟨h1 B, fun hB => hB ▸ h2, h3 B⟩
        · intro h; exact ⟨⟨fun B => (h B).1, (h B0).2.1 rfl⟩, fun B => (h B).2.2⟩
      · intro A B C hC; exact (Finset.mem_filter.1 hC).2.2
    · rw [s.x_supp B0 C0 hC0]
      refine Finset.sum_eq_zero (fun ω hω => ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω
      exact absurd (h2 ▸ (Fintype.mem_piFinset.1 h1) B0) hC0
theorem recon_sep (hI : I.Valid) (hπc : Consistent (fun B => (H B).powerset) (s.stateMass H) π)
    (J : Finset (Fin I.n)) (hJ : ∀ j ∈ J, P.IsGlobal j)
    (htr : ∀ j ∈ J, j ∈ trackedAt H (P.BL j) ∧ j ∈ trackedAt H (P.BR j))
    (hgood : GoodLaw (fun B => (H B).powerset) π Finset.univ (chords P J) ν) :
    Separates P (recon s H ν) J := by
  intro ω hω
  have hνω : ν (psi H ω) ≠ 0 := by
    intro h; apply hω; simp only [recon, h, zero_mul, ite_self]
  refine sep_of_chords (τ := psi H ω) (fun e he => hgood.disjoint_of_ne_zero hπc
    (chords_valid hI hJ) hνω he) ?_
  intro j hj t ht htj hjω
  refine Finset.mem_inter.2 ⟨hjω, ?_⟩
  have := htr j hj
  rcases htj with rfl | rfl
  · have h := this.1; unfold trackedAt at h; rwa [dif_pos ht] at h
  · have h := this.2; unfold trackedAt at h; rwa [dif_pos ht] at h
end Gen
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
noncomputable def nuL (pl : PartL) (d : OutL) (s : ConfigSol I P K) : Tuple I P → ℝ :=
  law (fun B => (HOf (P := P) d B).powerset) (piOf (I := I) (P := P) d) R3.nbRule Finset.univ
    (chords P (JF pl d s))
noncomputable def muL (pl : PartL) (d : OutL) (s : ConfigSol I P K) : Tuple I P → ℝ :=
  recon s (HOf (P := P) d) (nuL pl d s)
variable (hI : I.Valid) (hP : PartOf pl P) (hB : BlkOK I P K d) (hx : s.x = xOf d)
  (hC : P.IsCopy K (yOf d) (xOf d)) (hPC : s.ProjConsistent (HOf d) (piOf d))
include hI hP hB hx hC hPC
theorem JF_global : ∀ j ∈ JF pl d s, P.IsGlobal j := T35.coord_global s _ _
theorem JF_nc : P.Noncrossing (JF pl d s) := T35.coord_noncrossing s _ (XF_max hP hB hx hC) _
theorem JF_tracked : ∀ j ∈ JF pl d s,
    j ∈ trackedAt (HOf (P := P) d) (P.BL j) ∧ j ∈ trackedAt (HOf (P := P) d) (P.BR j) := by
  intro j hj
  have h := Finset.mem_filter.1 hj
  obtain ⟨_, hg, _, hm⟩ := h
  by_contra hc
  exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, hc⟩)
theorem nuL_good : GoodLaw (fun B => (HOf (P := P) d B).powerset) (piOf (I := I) (P := P) d)
    Finset.univ (chords P (JF pl d s)) (nuL pl d s) :=
  law_good hPC.2 R3.nbRule R3.nbRule_ok (chords_valid hI (JF_global hI hP hB hx hC hPC))
    (chords_nc (JF_nc hI hP hB hx hC hPC))
theorem muL_props : IsLaw P K (muL pl d s) ∧ s.HasMarginals (muL pl d s) ∧
    Separates P (muL pl d s) (JF pl d s) :=
  ⟨(recon_props s _ _ _ _ hPC.2 (nuL_good hI hP hB hx hC hPC)).1,
    (recon_props s _ _ _ _ hPC.2 (nuL_good hI hP hB hx hC hPC)).2,
    recon_sep s _ _ _ hI hPC.2 _ (JF_global hI hP hB hx hC hPC) (JF_tracked hI hP hB hx hC hPC)
      (nuL_good hI hP hB hx hC hPC)⟩
end Setting
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
theorem regroup (n : ℕ) (Ls : List (List ℕ × ℝ)) (Φ : Finset (Fin n) → ℝ) :
    ∑ C : Finset (Fin n), ((Ls.filter fun w => jobsF n w.1 = C).map fun w => w.2).sum * Φ C =
      (Ls.map fun w => w.2 * Φ (jobsF n w.1)).sum := by
  induction Ls with
  | nil => simp
  | cons w Ls ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    have : ∀ C : Finset (Fin n),
        ((if decide (jobsF n w.1 = C) = true then w :: Ls.filter (fun w => decide (jobsF n w.1 = C))
          else Ls.filter (fun w => decide (jobsF n w.1 = C))).map fun w => w.2).sum * Φ C =
        (if jobsF n w.1 = C then w.2 * Φ C else 0) +
          ((Ls.filter fun w => decide (jobsF n w.1 = C)).map fun w => w.2).sum * Φ C := by
      intro C
      by_cases h : jobsF n w.1 = C
      · simp [h, add_mul]
      · simp [h]
    rw [Finset.sum_congr rfl fun C _ => this C, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
theorem walkLaw_sum (n : ℕ) (G : WDag) (Φ : Finset (Fin n) → ℝ) :
    ∑ C : Finset (Fin n), walkLaw n G C * Φ C =
      ((walks G G.length 0).map fun w => w.2 * Φ (jobsF n w.1)).sum := regroup n _ Φ
theorem walkLaw_total (n : ℕ) (G : WDag) : ∑ C : Finset (Fin n), walkLaw n G C = 1 := by
  have h := walkLaw_sum n G (fun _ => 1)
  simp only [mul_one] at h
  rw [h, walks_mass]
theorem walkLaw_nonneg (n : ℕ) (G : WDag) (C : Finset (Fin n)) : 0 ≤ walkLaw n G C :=
  List.sum_nonneg fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact walks_nonneg G _ _ w (List.mem_filter.1 hw).1
theorem Er_walkF (n : ℕ) (G : WDag) (W : ℕ) (hW : G.length ≤ W) (Φ : Finset (Fin n) → ℝ) :
    Er (wW G G.length 0) W (fun m => Φ (jobsF n (follow G G.length 0 m))) =
      ∑ C : Finset (Fin n), walkLaw n G C * Φ C := by
  rw [walkLaw_sum, Er_walk G G.length W 0 (fun l => Φ (jobsF n l)) hW]
theorem dag_le_Wk (d : OutL) (k i : ℕ) : (dagOf d k i).length ≤ Wk d k := by
  unfold dagOf stOf Wk
  by_cases hi : i < (sts d k).length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : (sts d k)[i] ∈ sts d k := List.getElem_mem _
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun st : StL => st.2.2.length + 1) hmem)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [dfltSt]
theorem finset_sum_list_comm {α β : Type*} [Fintype α] (L : List β) (f : β → α → ℝ) :
    ∑ a : α, (L.map fun b => f b a).sum = (L.map fun b => ∑ a : α, f b a).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [Finset.sum_add_distrib, ih]
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
variable (hB : BlkOK I P K d) (hx : s.x = xOf d) (hC : P.IsCopy K (yOf d) (xOf d))
include hB hx hC
theorem xOf_eq (k : Fin P.len) (C : Finset (Fin I.n)) :
    xOf d k C = ((sts d k).map fun st => qOf st.2.1 * walkLaw I.n st.2.2 C).sum := rfl
theorem mass_sum (k : Fin P.len) : ((sts d k).map fun st => qOf st.2.1).sum = 1 := by
  have h1 := s.x_sum k
  rw [hx] at h1
  rw [Finset.sum_subset (Finset.subset_univ _) (fun C _ hC' => hC.2.1 k C hC')] at h1
  rw [← h1]
  simp_rw [xOf_eq hB hx hC]
  rw [finset_sum_list_comm]
  congr 1
  apply List.map_congr_left
  intro st _
  rw [← Finset.mul_sum, walkLaw_total, mul_one]
theorem blk1 (k : Fin P.len) (Φ : Finset (Fin I.n) → ℝ) :
    Er (g1B d k) (Wk d k + 1) (fun m => Φ (jobsF I.n (lab1B d k m))) =
      ∑ C : Finset (Fin I.n), s.x k C * Φ C := by
  rw [Er_succ]
  have hms := mass_sum hB hx hC k
  set l := (sts d k).map fun st => st.2.1 with hl
  have hq : ∑ i ∈ Finset.range l.length, qOf (l.getD i (0, 1)) = 1 := by
    rw [← hms, hl, List.length_map, ← sum_range_getD_map (sts d k) (fun st => qOf st.2.1) dfltSt]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hsum : ((R3.cdw l).sum : ℝ) = R3.cden l := by
    rw [R3.cdw_sum, hq, mul_one]
  have hpos : 0 < (R3.cdw l).sum := by
    have : (0 : ℝ) < ((R3.cdw l).sum : ℝ) := by rw [hsum]; exact_mod_cast R3.cden_pos l
    exact_mod_cast this
  have hg : g1B d k [] = R3.cdw l := by
    simp only [g1B, R3.fixW]; rw [if_neg (Nat.pos_iff_ne_zero.mp hpos)]
  rw [hg, R3.cdw_length, hl, List.length_map]
  have e1 : ∀ i ∈ Finset.range (sts d k).length,
      ((R3.cdw l).getD i 0 : ℝ) / ((R3.cdw l).sum : ℝ) *
        Er (fun m => g1B d k (i :: m)) (Wk d k) (fun m => Φ (jobsF I.n (lab1B d k (i :: m)))) =
      qOf ((sts d k).getD i dfltSt).2.1 *
        ∑ C : Finset (Fin I.n), walkLaw I.n ((sts d k).getD i dfltSt).2.2 C * Φ C := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [R3.cdw_getD l i (by simpa [hl] using hi'), hsum]
    have hc : (R3.cden l : ℝ) ≠ 0 := by exact_mod_cast (R3.cden_pos l).ne'
    rw [mul_div_cancel_left₀ _ hc]
    congr 1
    · simp only [hl, List.getElem_map, List.getD_eq_getElem _ _ hi']
    · exact Er_walkF I.n (dagOf d k i) (Wk d k) (dag_le_Wk d k i) Φ
  rw [Finset.sum_congr rfl e1, sum_range_getD_map (sts d k)
    (fun st => qOf st.2.1 * ∑ C : Finset (Fin I.n), walkLaw I.n st.2.2 C * Φ C) dfltSt]
  rw [hx]
  show _ = ∑ C, ((sts d k).map fun st => qOf st.2.1 * walkLaw I.n st.2.2 C).sum * Φ C
  simp_rw [← List.sum_map_mul_right]
  rw [finset_sum_list_comm]
  congr 1
  apply List.map_congr_left
  intro st _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => by ring
theorem ns1_length : (ns1 d).length = P.len := by simp [ns1, nbk, hB.2.2.2.1]
theorem stage1 (Φ : List (Finset (Fin I.n)) → ℝ) (hΦ : ∀ l, 0 ≤ Φ l) :
    ∑ ω : Fin P.len → Finset (Fin I.n), s.prodProb ω * Φ (List.ofFn ω) ≤
      Er (blockW (ns1 d) (g1B d)) (ns1 d).sum
        (fun l => Φ (decB (ns1 d) (fun k m => jobsF I.n (lab1B d k m)) l)) := by
  have h := Er_blockW (ns1 d) (g1B d) (fun k m => jobsF I.n (lab1B d k m))
    (fun k C => if h : k < P.len then s.x ⟨k, h⟩ C else 0) Φ
    (fun k C => by split_ifs <;> [exact s.x_nonneg _ _; exact le_rfl]) hΦ ?_
  · rw [ns1_length hB hx hC, Tgt_eq] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    unfold ConfigSol.prodProb
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [dif_pos k.2]
  · intro k hk Φ' _
    rw [ns1_length hB hx hC] at hk
    have hget : (ns1 d).getD k 0 = Wk d k + 1 := by
      have : k < (ns1 d).length := by rw [ns1_length hB hx hC]; exact hk
      rw [List.getD_eq_getElem _ _ this]; simp [ns1]
    rw [hget, blk1 hB hx hC ⟨k, hk⟩ Φ']
    simp [dif_pos hk]
end Setting
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {d : OutL}
theorem ns2_length (hB : BlkOK I P K d) : (ns2 d).length = P.len := by simp [ns2, nbk, hB.2.2.2.1]
theorem stage2W (hB : BlkOK I P K d) (ord : List (ℕ × List ℕ)) (ms : List ℕ)
    (Φ : List (Finset (Fin I.n)) → ℝ) (hΦ : ∀ l, 0 ≤ Φ l) :
    ∑ ω : Fin P.len → Finset (Fin I.n),
        (∏ k : Fin P.len, walkLaw I.n (dagOf d k (ms.getD (posO ord k) 0)) (ω k)) * Φ (List.ofFn ω) ≤
      Er (blockW (ns2 d) (gs2 ord d ms)) (ns2 d).sum
        (fun l => Φ (decB (ns2 d) (fun k m => jobsF I.n (lab2B ord d ms k m)) l)) := by
  have h := Er_blockW (ns2 d) (gs2 ord d ms) (fun k m => jobsF I.n (lab2B ord d ms k m))
    (fun k C => walkLaw I.n (dagOf d k (ms.getD (posO ord k) 0)) C) Φ
    (fun k C => walkLaw_nonneg _ _ _) hΦ ?_
  · rw [ns2_length hB, Tgt_eq] at h
    exact h
  · intro k hk Φ' _
    have hget : (ns2 d).getD k 0 = Wk d k := by
      rw [List.getD_eq_getElem _ _ hk]; simp [ns2]
    rw [hget]
    exact le_of_eq (Er_walkF I.n _ (Wk d k) (dag_le_Wk d k _) Φ').symm
end Setting
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
theorem lookup_eq_find' {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List (α × β)) (a : α) :
    l.lookup a = (l.find? fun e => decide (e.1 = a)).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨b, c⟩
    simp only [List.lookup, List.find?_cons]
    by_cases h : b = a
    · subst h
      simp only [beq_self_eq_true, decide_true, Option.map_some]
    · have h' : (a == b) = false := beq_false_of_ne (Ne.symm h)
      simp only [h', decide_eq_false h, ih]
theorem qOf_piLookA (pa : PiA) (key : List ℕ × List (List ℕ)) :
    qOf (piLookA pa key) = match pa.lookup key with | none => 0 | some e => qOf e := by
  unfold piLookA
  rw [lookup_eq_find']
  cases (pa.find? fun e => decide (e.1 = key)) <;> simp [qOf]
theorem probFrom_eq_prod' (wt : List ℕ → List ℕ) : ∀ (l hist : List ℕ),
    R3.probFrom wt hist l = ∏ q ∈ Finset.range l.length, R3.wn wt (hist ++ l.take q) (l.getD q 0)
  | [], _ => by simp [R3.probFrom]
  | i :: l, hist => by
    rw [R3.probFrom, probFrom_eq_prod' wt l, List.length_cons, Finset.prod_range_succ']
    simp [mul_comm]
theorem wn_fixW_ge' (w : List ℕ) (hist : List ℕ) (wt : List ℕ → List ℕ) (hw : wt hist = R3.fixW w)
    (i : ℕ) (g : ℝ) (hg : 0 < w.sum → g ≤ ((w.getD i 0 : ℕ) : ℝ) / (w.sum : ℝ)) (hg0 : w.sum = 0 → g ≤ 0) :
    g ≤ R3.wn wt hist i := by
  unfold R3.wn; rw [hw]
  rcases Nat.eq_zero_or_pos w.sum with h | h
  · refine (hg0 h).trans ?_
    unfold R3.fixW; rw [if_pos h]; positivity
  · unfold R3.fixW; rw [if_neg (by omega)]; exact hg h
theorem list_prod_eq_range {β : Type*} (L : List β) (g : β → ℝ) (dflt : β) :
    (L.map g).prod = ∏ q ∈ Finset.range L.length, g (L.getD q dflt) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, Finset.prod_range_succ']
    simp [mul_comm]
theorem list_prod_eq_range' (L : List ℝ) : L.prod = ∏ q ∈ Finset.range L.length, L.getD q 1 := by
  simpa using list_prod_eq_range L id 1
noncomputable def ιS (d : OutL) (n k : ℕ) (A : Finset (Fin n)) : ℕ :=
  ((sts d k).map fun st => jobsF n st.1).idxOf A
theorem sum_pi_single {I : Instance} {P : Partition I.T} {St : Fin P.len → Finset (Finset (Fin I.n))}
    {μ : Fin P.len → Finset (Fin I.n) → ℝ} {π : Finset (Fin P.len) → Tuple I P → ℝ}
    (hπ : Consistent St μ π) (v : Fin P.len) :
    ∑ c ∈ St v, π (insert v ∅) (Function.update (fun _ => ∅) v c) = 1 := by
  have h1 : ∑ C ∈ Box St (insert v ∅), π (insert v ∅) C = 1 := by
    rw [← Finset.sum_subset (Omega_subset_Box _) (fun C _ hC => hπ.supp _ C hC)]
    exact hπ.norm _ (Finset.insert_nonempty _ _) (by simp)
  rw [sum_Box_insert (Finset.notMem_empty v), Box_empty, Finset.sum_singleton] at h1
  exact h1
theorem getD_length_le_sum {α : Type*} : ∀ (L : List (List α)) (k : ℕ),
    (L.getD k []).length ≤ (L.map List.length).sum
  | [], k => by simp
  | a :: L, 0 => by simp
  | a :: L, k + 1 => by
    simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
    have := getD_length_le_sum L k
    omega
theorem gS_length (ord : List (ℕ × List ℕ)) (d : OutL) (m : List ℕ) :
    (gS ord d m).length ≤ 1 + (d.2.2.1.map List.length).sum := by
  unfold gS R3.fixW
  have h := getD_length_le_sum d.2.2.1 (ord.getD m.length (0, [])).1
  split_ifs
  · simp
  · rw [R3.cdw_length, List.length_map, List.length_range]
    unfold sts; omega
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
theorem ιS_spec (hB : BlkOK I P K d) (k : Fin P.len) (A : Finset (Fin I.n)) (hA : A ⊆ HOf (P := P) d k) :
    ιS d I.n k A < (sts d k).length ∧ jobsF I.n (stOf d k (ιS d I.n k A)).1 = A := by
  obtain ⟨st, hst, hA'⟩ := ((hB.2.2.2.2 k).2.2.1 A).1 hA
  have hmem : A ∈ (sts d k).map fun st => jobsF I.n st.1 := List.mem_map.2 ⟨st, hst, hA'⟩
  have hlt := List.idxOf_lt_length_iff.2 hmem
  rw [List.length_map] at hlt
  refine ⟨hlt, ?_⟩
  have := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
  unfold stOf ιS
  rw [List.getD_eq_getElem _ _ hlt]
  rw [List.getElem_map] at this
  exact this
theorem stOf_canon (hB : BlkOK I P K d) (k : Fin P.len) (i : ℕ) (hi : i < (sts d k).length) :
    (stOf d k i).1 = jl (jobsF I.n (stOf d k i).1) := by
  unfold stOf
  rw [List.getD_eq_getElem _ _ hi]
  exact (hB.2.2.2.2 k).1 _ (List.getElem_mem _)
theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (L : List α) (a : α) : (L.map f).idxOf (f a) = L.idxOf a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : b = a
    · subst h; simp
    · have h' : ¬ (f b = f a) := fun e => h (hf e)
      rw [beq_false_of_ne h', beq_false_of_ne h, ih]
theorem idxOf_lt_of_mem_take {α : Type*} [DecidableEq α] (L : List α) (a : α) (q : ℕ)
    (h : a ∈ L.take q) : L.idxOf a < q := by
  have hL : L = L.take q ++ L.drop q := (List.take_append_drop q L).symm
  rw [hL, List.idxOf_append_of_mem h]
  exact lt_of_lt_of_le (List.idxOf_lt_length_iff.2 h) (List.length_take_le _ _)
noncomputable def idxOrd (pl : PartL) (d : OutL) (s : ConfigSol I P K) (A : Tuple I P) : List ℕ :=
  (ordF pl d s).map fun t => ιS d I.n t.1 (A t.1)
variable (hI : I.Valid) (hP : PartOf pl P) (hB : BlkOK I P K d) (hx : s.x = xOf d)
  (hC : P.IsCopy K (yOf d) (xOf d)) (hPC : s.ProjConsistent (HOf d) (piOf d))
include hI hP hB hx hC hPC
theorem ordF_props :
    (((ordF pl d s).map Prod.fst).Nodup ∧ ((ordF pl d s).map Prod.fst).toFinset = Finset.univ ∧
    (∀ q (hq : q < (ordF pl d s).length),
      ((ordF pl d s)[q]).2 ⊆ ((((ordF pl d s).take q).map Prod.fst).toFinset)) ∧
    (∀ t ∈ ordF pl d s, (t.2 = ∅ ∨ (t.2.Nonempty ∧ t.1 ∉ t.2 ∧ (insert t.1 t.2).card ≤ 3)) ∧
      insert t.1 t.2 ⊆ Finset.univ)) :=
  R3.elimF_props P.len Finset.univ (chords P (JF pl d s)) (by simp)
    (chords_valid hI (JF_global hI hP hB hx hC hPC)) (chords_nc (JF_nc hI hP hB hx hC hPC))
theorem ordF_len : (ordF pl d s).length = P.len := by
  have h := ordF_props hI hP hB hx hC hPC
  have h1 := List.toFinset_card_of_nodup h.1
  rw [h.2.1, List.length_map] at h1
  rw [← h1]; simp
theorem posO_eq (A : Tuple I P) (q : ℕ) (hq : q < P.len) (B : Fin P.len)
    (hBR : B ∈ ((ordF pl d s)[q]'(by rw [ordF_len hI hP hB hx hC hPC]; exact hq)).2) :
    posO (ordL pl d (ofInst I)) B < q ∧
      ((idxOrd pl d s A).take q).getD (posO (ordL pl d (ofInst I)) B) 0 = ιS d I.n B (A B) := by
  have hprops := ordF_props hI hP hB hx hC hPC
  have hlen := ordF_len hI hP hB hx hC hPC
  have hpos : posO (ordL pl d (ofInst I)) B = ((ordF pl d s).map Prod.fst).idxOf B := by
    unfold posO
    rw [ordL_eq hI hP hB hx hC, List.map_map]
    have : (Prod.fst ∘ fun t : Fin P.len × Finset (Fin P.len) =>
        ((t.1 : ℕ), ((insert t.1 t.2).sort (· ≤ ·)).map Fin.val)) = Fin.val ∘ Prod.fst := by
      funext t; rfl
    rw [this, ← List.map_map, idxOf_map_inj Fin.val Fin.val_injective]
  have hmem := hprops.2.2.1 q (by rw [hlen]; exact hq) hBR
  rw [List.mem_toFinset, List.map_take] at hmem
  have hlt := idxOf_lt_of_mem_take _ _ _ hmem
  rw [hpos]
  refine ⟨hlt, ?_⟩
  have hlt2 : ((ordF pl d s).map Prod.fst).idxOf B < (ordF pl d s).length := by
    rw [hlen]; omega
  rw [List.getD_eq_getElem _ _ (by simp [idxOrd, hlen]; omega)]
  simp only [List.getElem_take, idxOrd, List.getElem_map]
  have hB' : ((ordF pl d s)[((ordF pl d s).map Prod.fst).idxOf B]'hlt2).1 = B := by
    have := List.getElem_idxOf (List.idxOf_lt_length_iff.2
      (List.mem_of_mem_take hmem : B ∈ (ordF pl d s).map Prod.fst))
    rw [List.getElem_map] at this
    exact this
  rw [hB']
omit hI hP hx hC hPC in
theorem sum_states (k : Fin P.len) (f : Finset (Fin I.n) → ℝ) :
    ∑ i ∈ Finset.range (sts d k).length, f (jobsF I.n (stOf d k i).1) =
      ∑ c ∈ (HOf (P := P) d k).powerset, f c := by
  refine Finset.sum_nbij' (fun i => jobsF I.n (stOf d k i).1) (fun c => ιS d I.n k c) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [Finset.mem_coe, Finset.mem_powerset]
    refine ((hB.2.2.2.2 k).2.2.1 _).2 ⟨stOf d k i, ?_, rfl⟩
    unfold stOf; rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_powerset] at hc
    simp only [Finset.mem_coe, Finset.mem_range]
    exact (ιS_spec hB k c hc).1
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    have hnd := (hB.2.2.2.2 k).2.1
    have := hnd.idxOf_getElem i (by simpa [sts] using hi')
    simp only [List.getElem_map] at this
    unfold ιS stOf; rw [List.getD_eq_getElem _ _ hi']; exact this
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_powerset] at hc
    exact (ιS_spec hB k c hc).2
  · intro i _; rfl
omit hI hP hx hC in
theorem gF_nonneg (v : Fin P.len) (R : Finset (Fin P.len)) (A : Tuple I P) :
    0 ≤ R3.gF (piOf (I := I) (P := P) d) v R A := by
  unfold R3.gF
  apply div_nonneg (hPC.2.nonneg _ _)
  split_ifs
  · norm_num
  · exact hPC.2.nonneg _ _
theorem factor (A : Tuple I P) (hA : A ∈ Box (fun B => (HOf (P := P) d B).powerset) Finset.univ)
    (q : ℕ) (hq : q < (ordF pl d s).length) :
    R3.gF (piOf (I := I) (P := P) d) ((ordF pl d s)[q]).1 ((ordF pl d s)[q]).2 A ≤
      R3.wn (gS (ordL pl d (ofInst I)) d) ((idxOrd pl d s A).take q) ((idxOrd pl d s A).getD q 0) := by
  have hprops := ordF_props hI hP hB hx hC hPC
  have hlen := ordF_len hI hP hB hx hC hPC
  have hpos := posO_eq hI hP hB hx hC hPC A q (by rw [← hlen]; exact hq)
  have hmem : (ordF pl d s)[q] ∈ ordF pl d s := List.getElem_mem _
  have hstruct := hprops.2.2.2 _ hmem
  have hidx : (idxOrd pl d s A).getD q 0 = ιS d I.n ((ordF pl d s)[q]).1 (A ((ordF pl d s)[q]).1) := by
    rw [List.getD_eq_getElem _ _ (by simp [idxOrd]; exact hq)]
    simp [idxOrd]
  have hmlen : ((idxOrd pl d s A).take q).length = q := by
    simp [idxOrd]; omega
  have hord : (ordL pl d (ofInst I)).getD q (0, []) = ((((ordF pl d s)[q]).1 : ℕ),
      ((insert ((ordF pl d s)[q]).1 ((ordF pl d s)[q]).2).sort (· ≤ ·)).map Fin.val) := by
    rw [ordL_eq hI hP hB hx hC, List.getD_eq_getElem _ _ (by simp; exact hq), List.getElem_map]
  rw [hidx]
  generalize (idxOrd pl d s A).take q = m at hmlen hpos ⊢
  generalize hv : ((ordF pl d s)[q]).1 = v at hord hstruct hpos ⊢
  generalize hR : ((ordF pl d s)[q]).2 = R at hord hstruct hpos ⊢
  have hAH : ∀ B, A B ⊆ HOf (P := P) d B := fun B =>
    Finset.mem_powerset.1 ((mem_Box.1 hA).2 B (Finset.mem_univ _))
  set N := (sts d v).length with hN
  set ord := ordL pl d (ofInst I) with hordd
  set U := insert v R with hU
  let Ci : ℕ → Tuple I P := fun i => Function.update (restrictT R A) v (jobsF I.n (stOf d v i).1)
  let F : ℕ → ℕ × ℕ := fun i =>
    piLookA d.2.2.2 (keyS ord d m (v : ℕ) ((U.sort (· ≤ ·)).map Fin.val) i)
  have hgS : gS ord d m = R3.fixW (R3.cdw ((List.range N).map F)) := by
    unfold gS; rw [hmlen, hord]
  have hvR : v ∉ R := by
    rcases hstruct.1 with h | h
    · rw [h]; exact Finset.notMem_empty v
    · exact h.2.1
  have hF : ∀ i < N, qOf (F i) = piOf (I := I) (P := P) d U (Ci i) := by
    intro i hi
    have hkey : keyS ord d m (v : ℕ) ((U.sort (· ≤ ·)).map Fin.val) i =
        ((U.sort (· ≤ ·)).map Fin.val, (U.sort (· ≤ ·)).map fun B => jl (Ci i B)) := by
      unfold keyS
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro B hBU
      rw [Finset.mem_sort] at hBU
      simp only [Function.comp_apply]
      by_cases hBv : B = v
      · subst hBv
        rw [if_pos rfl]
        simp only [Ci, Function.update_self]
        exact stOf_canon hB B i hi
      · rw [if_neg (fun h => hBv (Fin.ext h))]
        have hBR : B ∈ R := (Finset.mem_insert.1 hBU).resolve_left hBv
        have hp := (hpos B hBR).2
        rw [hp]
        have hs := ιS_spec hB B (A B) (hAH B)
        simp only [Ci, Function.update_of_ne hBv, restrictT, if_pos hBR]
        rw [stOf_canon hB B _ hs.1, hs.2]
    simp only [F]
    rw [qOf_piLookA, hkey]
    unfold piOf
    rw [if_pos]
    · cases d.2.2.2.lookup _ <;> rfl
    · intro B hBU
      have hBv : B ≠ v := fun h => hBU (h ▸ Finset.mem_insert_self _ _)
      have hBR : B ∉ R := fun h => hBU (Finset.mem_insert_of_mem h)
      simp only [Ci, Function.update_of_ne hBv, restrictT, if_neg hBR]
  have hι := ιS_spec hB v (A v) (hAH v)
  have hCi0 : Ci (ιS d I.n v (A v)) = restrictT U A := by
    simp only [Ci]
    rw [hι.2, hU, ← restrictT_insert_update hvR A (A v), Function.update_eq_self]
  have hsumF : ∑ i ∈ Finset.range ((List.range N).map F).length,
      qOf (((List.range N).map F).getD i (0, 1)) =
      (if R = ∅ then 1 else piOf (I := I) (P := P) d R (restrictT R A)) := by
    rw [List.length_map, List.length_range]
    have : ∀ i ∈ Finset.range N, qOf (((List.range N).map F).getD i (0, 1)) =
        (fun c => piOf (I := I) (P := P) d U (Function.update (restrictT R A) v c))
          (jobsF I.n (stOf d v i).1) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
      exact hF i hi'
    rw [Finset.sum_congr rfl this]
    refine (sum_states hB v (fun c => piOf (I := I) (P := P) d U (Function.update (restrictT R A) v c))).trans ?_
    split_ifs with hR0
    · subst hR0
      have h0 : restrictT (∅ : Finset (Fin P.len)) A = fun _ => ∅ := by
        funext B; simp [restrictT]
      rw [h0]
      exact sum_pi_single hPC.2 v
    · exact sum_pi_update hPC.2 hvR (Finset.nonempty_iff_ne_empty.2 hR0)
        ((hstruct.1.resolve_left hR0).2.2) (restrictT_mem_Box hA (Finset.subset_univ R))
  have hlt : ιS d I.n v (A v) < ((List.range N).map F).length := by simpa using hι.1
  have hnum : qOf (((List.range N).map F)[ιS d I.n v (A v)]) =
      piOf (I := I) (P := P) d U (restrictT U A) := by
    rw [List.getElem_map, List.getElem_range, hF _ hι.1, hCi0]
  have hcd : (R3.cden ((List.range N).map F) : ℝ) ≠ 0 := by exact_mod_cast (R3.cden_pos _).ne'
  apply wn_fixW_ge' _ m _ hgS
  · intro _
    rw [R3.cdw_getD _ _ hlt, R3.cdw_sum, hsumF, hnum, mul_div_mul_left _ _ hcd]
    unfold R3.gF
    exact le_refl _
  · intro h0
    have h := R3.cdw_sum ((List.range N).map F)
    rw [h0, hsumF] at h
    simp only [Nat.cast_zero] at h
    have hden : (if R = ∅ then (1 : ℝ) else piOf (I := I) (P := P) d R (restrictT R A)) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' hcd
      · exact h'
    unfold R3.gF
    rw [hden, div_zero]
theorem nuL_le (A : Tuple I P) (hA : A ∈ Box (fun B => (HOf (P := P) d B).powerset) Finset.univ) :
    nuL pl d s A ≤ R3.probFrom (gS (ordL pl d (ofInst I)) d) [] (idxOrd pl d s A) := by
  have hlen := ordF_len hI hP hB hx hC hPC
  have hnu : nuL pl d s A = ((ordF pl d s).map fun t => R3.gF (piOf (I := I) (P := P) d) t.1 t.2 A).prod := by
    unfold nuL law ordF
    rw [show (Finset.univ : Finset (Fin P.len)).card = P.len by simp]
    rw [R3.lawRec_prod _ _ P.len Finset.univ _ (by simp)
      (chords_valid hI (JF_global hI hP hB hx hC hPC)) (chords_nc (JF_nc hI hP hB hx hC hPC)) A hA]
  rw [hnu, probFrom_eq_prod', list_prod_eq_range' _]
  have hl : (idxOrd pl d s A).length = ((ordF pl d s).map fun t =>
      R3.gF (piOf (I := I) (P := P) d) t.1 t.2 A).length := by simp [idxOrd]
  rw [hl]
  apply Finset.prod_le_prod
  · intro q hq
    have hq' := Finset.mem_range.1 hq
    rw [List.getD_eq_getElem _ _ hq', List.getElem_map]
    exact gF_nonneg hB hPC _ _ _
  · intro q hq
    have hq' := Finset.mem_range.1 hq
    rw [List.getD_eq_getElem _ _ hq', List.getElem_map, List.nil_append]
    rw [List.length_map] at hq'
    exact factor hI hP hB hx hC hPC A hA q hq'
theorem idxOrd_inj : Set.InjOn (idxOrd pl d s)
    (Box (fun B => (HOf (P := P) d B).powerset) Finset.univ : Set (Tuple I P)) := by
  intro A hA A' hA' h
  have hprops := ordF_props hI hP hB hx hC hPC
  funext B
  have hBm : B ∈ (ordF pl d s).map Prod.fst := by
    rw [← List.mem_toFinset, hprops.2.1]; exact Finset.mem_univ _
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hBm
  have he := (List.map_inj_left.1 h) t ht
  have h1 := ιS_spec hB t.1 (A t.1) (Finset.mem_powerset.1 ((mem_Box.1 (Finset.mem_coe.1 hA)).2 _ (Finset.mem_univ _)))
  have h2 := ιS_spec hB t.1 (A' t.1) (Finset.mem_powerset.1 ((mem_Box.1 (Finset.mem_coe.1 hA')).2 _ (Finset.mem_univ _)))
  rw [← h1.2, ← h2.2]
  rw [he]
theorem stage2S (Ψ : List ℕ → ℝ) (hΨ : ∀ l, 0 ≤ Ψ l) :
    ∑ A ∈ Box (fun B => (HOf (P := P) d B).powerset) Finset.univ, nuL pl d s A * Ψ (idxOrd pl d s A) ≤
      Er (gS (ordL pl d (ofInst I)) d) P.len Ψ := by
  have hlen := ordF_len hI hP hB hx hC hPC
  set Lm := 1 + (d.2.2.1.map List.length).sum
  set g := gS (ordL pl d (ofInst I)) d
  have hEr : Er g P.len Ψ = ((R3.seqs Lm P.len).map fun l => R3.probFrom g [] l * Ψ l).sum := by
    unfold Er
    rw [R3.idealSeq_eq_sum g Ψ Lm (fun hist => gS_length _ d hist) P.len []]
    simp
  rw [hEr, ← List.sum_toFinset _ (R3.seqs_nodup _ _)]
  calc ∑ A ∈ Box (fun B => (HOf (P := P) d B).powerset) Finset.univ, nuL pl d s A * Ψ (idxOrd pl d s A)
      ≤ ∑ A ∈ Box (fun B => (HOf (P := P) d B).powerset) Finset.univ,
          R3.probFrom g [] (idxOrd pl d s A) * Ψ (idxOrd pl d s A) :=
        Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_right (nuL_le hI hP hB hx hC hPC A hA) (hΨ _)
    _ = ∑ l ∈ (Box (fun B => (HOf (P := P) d B).powerset) Finset.univ).image (idxOrd pl d s),
          R3.probFrom g [] l * Ψ l := (Finset.sum_image (f := fun l => R3.probFrom g [] l * Ψ l) (idxOrd_inj hI hP hB hx hC hPC)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hl
        rw [List.mem_toFinset, R3.mem_seqs]
        refine ⟨by simp [idxOrd, hlen], fun i hi => ?_⟩
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi
        have h1 := ιS_spec hB t.1 (A t.1)
          (Finset.mem_powerset.1 ((mem_Box.1 hA).2 _ (Finset.mem_univ _)))
        have h2 := getD_length_le_sum d.2.2.1 t.1
        unfold sts at h1
        omega
      · intro l _ _
        exact mul_nonneg (R3.probFrom_nonneg _ _ _) (hΨ _)
end Setting
end ALG2
end CoordBoundaries.Throughput
end

section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
theorem mem_jl' {n : ℕ} (C : Finset (Fin n)) (j : ℕ) : j ∈ jl C ↔ ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ C := by
  unfold jl
  simp only [List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, hc⟩; exact ⟨_, hc, rfl⟩
theorem mem_jl_fin' {n : ℕ} (C : Finset (Fin n)) (j : Fin n) : (j : ℕ) ∈ jl C ↔ j ∈ C := by
  rw [mem_jl']; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩
theorem nodup_jl' {n : ℕ} (C : Finset (Fin n)) : (jl C).Nodup :=
  (C.sort_nodup _).map Fin.val_injective
theorem canon_eq_jl (n : ℕ) (l : List ℕ) : canon n l = jl (jobsF n l) := by
  apply List.SortedLT.eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    exact List.pairwise_lt_range.filter _
  · apply List.Pairwise.sortedLT
    exact ((jobsF n l).sortedLT_sort.pairwise).map _ (fun a b h => h)
  · intro j
    rw [mem_jl']
    unfold canon
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hj⟩; exact ⟨h, R3.mem_jobsF.2 hj⟩
    · rintro ⟨h, hj⟩; exact ⟨h, R3.mem_jobsF.1 hj⟩
theorem len_clean_better' (L : LInst) (a b : LSched) (ha : feasB L a = true) (hb : feasB L b = true) :
    max a.length b.length ≤ (clean L (better L a b)).length := by
  have hc : clean L (better L a b) = better L a b := by unfold clean; rw [if_pos (feasB_better' L a b)]
  have h1 := better_ge_left' L a b
  have h2 := better_ge_right' L a b
  unfold clean at h1 h2
  rw [if_pos ha] at h1; rw [if_pos hb] at h2
  rw [hc]; omega
theorem mmF_spec' (E : List (ℕ × ℕ)) :
    BM.IsMatchingL E (mmF E) ∧ ∀ M, BM.IsMatchingL E M → M.length ≤ (mmF E).length :=
  (Classical.choose_spec BM.exists_maxMatch).2 E
theorem schedOf_eq' {I : Instance} (w : LSched) (j : Fin I.n) :
    schedOf I w j = match execOf w j with
      | some iu => if h : iu.1 < I.m then some (⟨iu.1, h⟩, (iu.2 : ℝ)) else none
      | none => none := by
  unfold schedOf execOf
  cases w.find? (fun t => decide (t.1 = (j : ℕ))) <;> rfl
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
  {wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched} {fuel : ℕ}
noncomputable def cl (ω : Tuple I P) : List (List ℕ) := (List.ofFn ω).map jl
theorem cl_getD (ω : Tuple I P) (k : Fin P.len) : (cl ω).getD k [] = jl (ω k) := by
  unfold cl
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem cl_getD_ge (ω : Tuple I P) (k : ℕ) (hk : P.len ≤ k) : (cl ω).getD k [] = [] := by
  unfold cl
  rw [List.getD_eq_default _ _ (by simpa using hk)]
theorem mem_cl (ω : Tuple I P) (t : ℕ) (j : ℕ) (h : j ∈ (cl ω).getD t []) :
    ∃ (ht : t < P.len) (hj : j < I.n), (⟨j, hj⟩ : Fin I.n) ∈ ω ⟨t, ht⟩ := by
  by_cases ht : t < P.len
  · rw [cl_getD ω ⟨t, ht⟩, mem_jl'] at h
    exact ⟨ht, h⟩
  · rw [cl_getD_ge ω t (by omega)] at h; simp at h
variable (hP : PartOf pl P) (hS : StoreBy wit fuel s)
include hP hS
theorem store_eq {ω : Tuple I P} (hω : ω ∈ outcomes P K) (k : Fin P.len) :
    s.store k (ω k) = schedOf I (stored wit pl (ofInst I) fuel k ((cl ω).getD k [])) := by
  rw [hS k (ω k) (Fintype.mem_piFinset.1 hω k), cl_getD]
  unfold stored
  rw [loP_eq hP, hiP_eq hP]
omit hS in
theorem mem_slots (ω1 : Tuple I P) (σ : ℕ × ℕ) :
    σ ∈ slots pl (cl ω1) ↔ ∃ (k : Fin P.len) (j : Fin I.n), σ = ((k : ℕ), (j : ℕ)) ∧ j ∈ ω1 k := by
  unfold slots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hσ⟩
    rw [List.mem_range, hP.1] at hk
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hσ
    rw [cl_getD ω1 ⟨k, hk⟩, mem_jl'] at hj'
    obtain ⟨hjn, hj⟩ := hj'
    exact ⟨⟨k, hk⟩, ⟨j', hjn⟩, rfl, hj⟩
  · rintro ⟨k, j, rfl, hj⟩
    refine ⟨k, by rw [List.mem_range, hP.1]; exact k.2, List.mem_map.2 ⟨j, ?_, rfl⟩⟩
    rw [cl_getD ω1 k]; exact (mem_jl_fin' _ _).2 hj
omit hS in
theorem slots_nodup (ω1 : Tuple I P) : (slots pl (cl ω1)).Nodup := by
  unfold slots
  rw [List.nodup_flatMap]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [List.mem_range, hP.1] at hk
    rw [cl_getD ω1 ⟨k, hk⟩]
    exact (nodup_jl' _).map (fun a b h => by simpa using h)
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro x ⟨_, _, rfl⟩ ⟨_, _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm
theorem slotEx_eq (ω1 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (k : Fin P.len) (j : Fin I.n)
    (hj : j ∈ ω1 k) :
    s.slotExec ω1 (k, j) = match slotEx wit pl (ofInst I) fuel (cl ω1) ((k : ℕ), (j : ℕ)) with
      | some iu => if h : iu.1 < I.m then some (⟨iu.1, h⟩, (iu.2 : ℝ)) else none
      | none => none := by
  unfold ConfigSol.slotExec slotEx
  simp only [hj, if_true]
  rw [store_eq hP hS hω1 k, schedOf_eq']
theorem compat_iff (ω1 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (j : Fin I.n) (k : Fin P.len)
    (j' : Fin I.n) (hj' : j' ∈ ω1 k) :
    s.Compat ω1 j (k, j') ↔ compatB wit pl (ofInst I) fuel (cl ω1) j ((k : ℕ), (j' : ℕ)) = true := by
  unfold ConfigSol.Compat compatB
  rw [slotEx_eq hP hS ω1 hω1 k j' hj']
  cases slotEx wit pl (ofInst I) fuel (cl ω1) ((k : ℕ), (j' : ℕ)) with
  | none => simp
  | some iu =>
    simp only
    rw [R3.job_ofInst, R3.job_ofInst]
    simp only [ofInst]
    by_cases him : iu.1 < I.m
    · simp only [him, dif_pos, Option.some.injEq, Prod.mk.injEq, decide_true, Bool.true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, u, ⟨rfl, rfl⟩, h⟩
        exact_mod_cast h
      · intro h
        exact ⟨_, _, ⟨rfl, rfl⟩, by exact_mod_cast h⟩
    · simp [him, ofInst]
theorem Ax_le (ω1 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) :
    s.Ax ω1 ≤ (matchS wit pl (ofInst I) fuel (cl ω1)).length := by
  set sl := slots pl (cl ω1)
  unfold matchS ConfigSol.Ax
  rw [List.length_map]
  apply Finset.sup_le
  intro M hM
  have hMm := (Finset.mem_filter.1 hM).2
  set f : Fin I.n × Slot I P → ℕ × ℕ := fun e => ((e.1 : ℕ), sl.idxOf ((e.2.1 : ℕ), (e.2.2 : ℕ)))
  have hin : ∀ e ∈ M, ((e.2.1 : ℕ), (e.2.2 : ℕ)) ∈ sl := by
    intro e he
    obtain ⟨i, u, hex, _⟩ := hMm.1 e he
    have : e.2.2 ∈ ω1 e.2.1 := by
      by_contra hc; unfold ConfigSol.slotExec at hex; simp [hc] at hex
    exact (mem_slots hP ω1 _).2 ⟨e.2.1, e.2.2, rfl, this⟩
  have hmatch : BM.IsMatchingL (edges wit pl (ofInst I) fuel (cl ω1)) (M.toList.map f) := by
    refine ⟨fun e he => ?_, ?_, ?_⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      have he0' := Finset.mem_toList.1 he0
      have hsl := hin e0 he0'
      have hidx : sl.idxOf ((e0.2.1 : ℕ), (e0.2.2 : ℕ)) < sl.length := List.idxOf_lt_length_iff.2 hsl
      have hj' : e0.2.2 ∈ ω1 e0.2.1 := by
        obtain ⟨k, j, hkj, hj⟩ := (mem_slots hP ω1 _).1 hsl
        simp only [Prod.mk.injEq] at hkj
        rw [Fin.ext hkj.1, Fin.ext hkj.2]; exact hj
      unfold edges
      rw [List.mem_flatMap]
      refine ⟨e0.1, by rw [List.mem_range, R3.ofInst_len]; exact e0.1.2, List.mem_map.2 ⟨_, ?_, rfl⟩⟩
      rw [List.mem_filter, List.mem_range]
      refine ⟨hidx, ?_⟩
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
      exact (compat_iff hP hS ω1 hω1 e0.1 e0.2.1 e0.2.2 hj').1 (hMm.1 e0 he0')
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ (Finset.nodup_toList M)
      intro x hx y hy hxy
      exact hMm.2.1 x (Finset.mem_toList.1 hx) y (Finset.mem_toList.1 hy) (Fin.ext hxy)
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ (Finset.nodup_toList M)
      intro x hx y hy hxy
      have hx' := hin x (Finset.mem_toList.1 hx)
      have hy' := hin y (Finset.mem_toList.1 hy)
      have hxy' : sl.idxOf ((x.2.1 : ℕ), (x.2.2 : ℕ)) = sl.idxOf ((y.2.1 : ℕ), (y.2.2 : ℕ)) := hxy
      have h2 : ((x.2.1 : ℕ), (x.2.2 : ℕ)) = ((y.2.1 : ℕ), (y.2.2 : ℕ)) := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.2 hx'),
          ← List.getElem_idxOf (List.idxOf_lt_length_iff.2 hy')]
        simp only [hxy']
      simp only [Prod.mk.injEq] at h2
      apply hMm.2.2 x (Finset.mem_toList.1 hx) y (Finset.mem_toList.1 hy)
      exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
  have := (mmF_spec' _).2 _ hmatch
  rw [List.length_map, Finset.length_toList] at this
  exact this
theorem edge_info (ω1 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (e : ℕ × ℕ)
    (he : e ∈ edges wit pl (ofInst I) fuel (cl ω1)) :
    ∃ (j : Fin I.n) (k : Fin P.len) (j' : Fin I.n) (i : Fin I.m) (u : ℕ),
      e.1 = j ∧ e.2 < (slots pl (cl ω1)).length ∧
      (slots pl (cl ω1)).getD e.2 (0, 0) = ((k : ℕ), (j' : ℕ)) ∧
      slotEx wit pl (ofInst I) fuel (cl ω1) ((k : ℕ), (j' : ℕ)) = some ((i : ℕ), u) ∧
      s.store k (ω1 k) j' = some (i, (u : ℝ)) ∧
      max (I.r j) u + I.p j ≤ min (I.d j) (u + I.p j') := by
  unfold edges at he
  set sl := slots pl (cl ω1)
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 he
  rw [List.mem_filter, List.mem_range] at hidx
  rw [List.mem_range, R3.ofInst_len] at hj
  have hσ : sl.getD idx (0, 0) ∈ sl := by
    rw [List.getD_eq_getElem _ _ hidx.1]; exact List.getElem_mem _
  obtain ⟨k, j', hkj, hj'⟩ := (mem_slots hP ω1 _).1 hσ
  have hc := hidx.2
  rw [hkj] at hc
  have hcomp := (compat_iff hP hS ω1 hω1 ⟨j, hj⟩ k j' hj').2 hc
  obtain ⟨i, u, hex, hineq⟩ := hcomp
  have hex' := hex
  rw [slotEx_eq hP hS ω1 hω1 k j' hj'] at hex'
  cases hsl : slotEx wit pl (ofInst I) fuel (cl ω1) ((k : ℕ), (j' : ℕ)) with
  | none => rw [hsl] at hex'; simp at hex'
  | some iu =>
    rw [hsl] at hex'
    simp only at hex'
    split_ifs at hex' with him
    simp only [Option.some.injEq, Prod.mk.injEq] at hex'
    obtain ⟨rfl, rfl⟩ := hex'
    have hstore : s.store k (ω1 k) j' = some (⟨iu.1, him⟩, (iu.2 : ℝ)) := by
      unfold ConfigSol.slotExec at hex
      simp only [hj', if_true] at hex
      exact hex
    refine ⟨⟨j, hj⟩, k, j', ⟨iu.1, him⟩, iu.2, rfl, hidx.1, hkj, by simpa using hsl, hstore, ?_⟩
    exact_mod_cast hineq
theorem matchS_ok (ω1 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) :
    feasB (ofInst I) (matchS wit pl (ofInst I) fuel (cl ω1)) = true := by
  unfold matchS
  set sl := slots pl (cl ω1)
  set E := edges wit pl (ofInst I) fuel (cl ω1)
  have hmm := (mmF_spec' E).1
  have hval : ∀ e ∈ mmF E, ∃ (j : Fin I.n) (k : Fin P.len) (j' : Fin I.n) (i : Fin I.m) (u : ℕ),
      e.1 = j ∧ e.2 < sl.length ∧ sl.getD e.2 (0, 0) = ((k : ℕ), (j' : ℕ)) ∧
      ((slotEx wit pl (ofInst I) fuel (cl ω1) (sl.getD e.2 (0, 0))).getD (0, 0)) = ((i : ℕ), u) ∧
      s.store k (ω1 k) j' = some (i, (u : ℝ)) ∧ max (I.r j) u + I.p j ≤ min (I.d j) (u + I.p j') := by
    intro e he
    obtain ⟨j, k, j', i, u, h1, h2, h3, h4, h5, h6⟩ := edge_info hP hS ω1 hω1 e (hmm.1 e he)
    exact ⟨j, k, j', i, u, h1, h2, h3, by rw [h3, h4]; rfl, h5, h6⟩
  refine R3.feasB_of I _ ?_ ?_ ?_
  · rw [List.map_map]; exact hmm.2.1
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨j, k, j', i, u, h1, _, _, h4, _, h6⟩ := hval e he
    refine ⟨j, i, h1, by rw [h4], ?_, ?_⟩
    · simp only [h4, h1, R3.job_ofInst]; exact le_max_left _ _
    · simp only [h4, h1, R3.job_ofInst]; exact h6.trans (min_le_left _ _)
  · intro t ht t' ht' hne hmi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 ht'
    obtain ⟨j, k, j', i, u, h1, h2, h3, h4, h5, h6⟩ := hval e he
    obtain ⟨jj, kk, jj', ii, uu, h1', h2', h3', h4', h5', h6'⟩ := hval e' he'
    simp only [h4, h4'] at hmi ⊢
    have hii : i = ii := Fin.ext hmi
    subst hii
    have hee : e ≠ e' := fun h => hne (by rw [h])
    have h22 : e.2 ≠ e'.2 := fun h => hee (List.inj_on_of_nodup_map hmm.2.2 he he' h)
    have hslot : ((k : ℕ), (j' : ℕ)) ≠ ((kk : ℕ), (jj' : ℕ)) := by
      intro h
      rw [← h3, ← h3', List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h2'] at h
      exact h22 ((List.Nodup.getElem_inj_iff (slots_nodup hP ω1)).1 h)
    have hd := R3.store_disj s hω1 k kk j' jj' i _ _ h5 h5' (fun h => hslot (by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1], by rw [h.2]⟩))
    rw [h1, h1', R3.job_ofInst, R3.job_ofInst]
    simp only
    have hm1 : max (I.r j) u + I.p j ≤ u + I.p j' := h6.trans (min_le_right _ _)
    have hm2 : max (I.r jj) uu + I.p jj ≤ uu + I.p jj' := h6'.trans (min_le_right _ _)
    have hu1 : u ≤ max (I.r j) u := le_max_right _ _
    have hu2 : uu ≤ max (I.r jj) uu := le_max_right _ _
    rcases hd with hd | hd
    · left; have : u + I.p j' ≤ uu := by exact_mod_cast hd
      omega
    · right; have : uu + I.p jj' ≤ u := by exact_mod_cast hd
      omega
omit hP hS in
theorem mem_atN (ω2 : Tuple I P) (t : ℕ) (j : Fin I.n) :
    j ∈ atN ω2 t ↔ (j : ℕ) ∈ (cl ω2).getD t [] := by
  unfold atN
  split_ifs with ht
  · rw [cl_getD ω2 ⟨t, ht⟩, mem_jl_fin']
  · rw [cl_getD_ge ω2 t (by omega)]; simp
theorem storeAt_eq (ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (t : ℕ) (ht : t < P.len) (j : Fin I.n) :
    s.storeAt ω2 t j = schedOf I (stored wit pl (ofInst I) fuel t ((cl ω2).getD t [])) j := by
  unfold ConfigSol.storeAt
  rw [dif_pos ht, store_eq hP hS hω2 ⟨t, ht⟩]
variable {hI : I.Valid} (hB : BlkOK I P K d) (hx : s.x = xOf d) (hC : P.IsCopy K (yOf d) (xOf d))
include hB hx hC
omit hS in
theorem keep_eq (ω2 : Tuple I P) (j : Fin I.n) :
    s.keepSched (fun j => sideB pl d (ofInst I) j) (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) ω2 j =
      if j ∈ atN ω2 (keepBlk pl d (ofInst I) (cl ω2) j) then
        s.storeAt ω2 (keepBlk pl d (ofInst I) (cl ω2) j) j else none := by
  unfold ConfigSol.keepSched keepBlk Partition.IsLocal
  rw [blN_eq hP, brN_eq hP]
  have hJ := mem_Jl hP hB hx hC j
  have hA := mem_atN ω2 (P.BL j) j
  by_cases h1 : P.BL j = P.BR j
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    by_cases h2 : j ∈ s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))
    · have h2' : (j : ℕ) ∈ Jl pl d (ofInst I) := hJ.2 h2
      simp only [h2, h2', if_true]
      by_cases h3 : j ∈ atN ω2 (P.BL j)
      · simp only [if_pos h3, if_pos (hA.1 h3)]
      · have h3' : (j : ℕ) ∉ (cl ω2).getD (P.BL j) [] := fun h => h3 (hA.2 h)
        simp only [if_neg h3, if_neg h3']
    · have h2' : (j : ℕ) ∉ Jl pl d (ofInst I) := fun h => h2 (hJ.1 h)
      simp only [h2, h2', if_false]
omit hB hx hC in
def keepBody (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (d : OutL) (L : LInst) (fuel : ℕ)
    (c2 : List (List ℕ)) (j : ℕ) : LSched :=
  if j ∈ c2.getD (keepBlk pl d L c2 j) [] then
    match execOf (stored wit pl L fuel (keepBlk pl d L c2 j) (c2.getD (keepBlk pl d L c2 j) [])) j with
    | some iu => if iu.1 < L.1 then [(j, iu.1, iu.2)] else []
    | none => []
  else []
omit hP hS hB hx hC in
theorem keepS_eq' (c2 : List (List ℕ)) (L : LInst) :
    keepS wit pl d L fuel c2 = (List.range L.2.length).flatMap (keepBody wit pl d L fuel c2) := rfl
theorem keepBody_spec (ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (j : Fin I.n) :
    let ks := s.keepSched (fun j => sideB pl d (ofInst I) j)
      (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) ω2
    let b := keepBody wit pl d (ofInst I) fuel (cl ω2) j
    (b.length = if (ks j).isSome then 1 else 0) ∧
    ∀ e ∈ b, e.1 = j ∧ ∃ i : Fin I.m, e.2.1 = i ∧ ks j = some (i, (e.2.2 : ℝ)) := by
  intro ks b
  have hk : ks j = _ := keep_eq hP hB hx hC ω2 j
  set t := keepBlk pl d (ofInst I) (cl ω2) j with ht
  have hA := mem_atN ω2 t j
  set c := (cl ω2).getD t [] with hc
  have hb : b = if (j : ℕ) ∈ c then
      (match execOf (stored wit pl (ofInst I) fuel t c) j with
        | some iu => if iu.1 < I.m then [((j : ℕ), iu.1, iu.2)] else []
        | none => []) else [] := by
    simp only [b, keepBody, ← ht, ← hc]; rfl
  by_cases hj : (j : ℕ) ∈ c
  · have hj' : j ∈ atN ω2 t := hA.2 hj
    obtain ⟨htl, _, _⟩ := mem_cl ω2 t j hj
    rw [hk, if_pos hj', storeAt_eq hP hS ω2 hω2 t htl, schedOf_eq', hb, if_pos hj]
    cases execOf (stored wit pl (ofInst I) fuel t c) j with
    | none => simp
    | some iu =>
      by_cases him : iu.1 < I.m
      · simp [him]
      · simp [him]
  · have hj' : j ∉ atN ω2 t := fun h => hj (hA.1 h)
    rw [hk, if_neg hj', hb, if_neg hj]
    simp
omit hS in
theorem keep_store (ω2 : Tuple I P) (j : Fin I.n) (i : Fin I.m) (S : ℝ)
    (h : s.keepSched (fun j => sideB pl d (ofInst I) j)
      (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) ω2 j = some (i, S)) :
    ∃ B : Fin P.len, s.store B (ω2 B) j = some (i, S) := by
  rw [keep_eq hP hB hx hC ω2 j] at h
  split_ifs at h with h1
  unfold ConfigSol.storeAt at h
  split_ifs at h with h2
  exact ⟨_, h⟩
theorem keepS_ok (ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) :
    feasB (ofInst I) (keepS wit pl d (ofInst I) fuel (cl ω2)) = true ∧
    s.Akeep (fun j => sideB pl d (ofInst I) j) (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) ω2 =
      (keepS wit pl d (ofInst I) fuel (cl ω2)).length := by
  set ks := s.keepSched (fun j => sideB pl d (ofInst I) j)
      (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) ω2 with hks
  have hspec := keepBody_spec hP hS hB hx hC ω2 hω2
  rw [keepS_eq', R3.ofInst_len]
  have hmem : ∀ e ∈ (List.range I.n).flatMap (keepBody wit pl d (ofInst I) fuel (cl ω2)),
      ∃ j : Fin I.n, e.1 = j ∧ ∃ i : Fin I.m, e.2.1 = i ∧ ks j = some (i, (e.2.2 : ℝ)) := by
    intro e he
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
    have hj' := List.mem_range.1 hj
    obtain ⟨h1, h2⟩ := (hspec ⟨j, hj'⟩).2 e he
    exact ⟨⟨j, hj'⟩, h1, h2⟩
  have hreal : ∀ (j : Fin I.n) (i : Fin I.m) (S : ℕ), ks j = some (i, (S : ℝ)) →
      I.r j ≤ S ∧ S + I.p j ≤ I.d j := by
    intro j i S h
    obtain ⟨B, hBs⟩ := keep_store hP hB hx hC ω2 j i S h
    have := R3.store_exec s hω2 B j i S hBs
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1⟩
  refine ⟨R3.feasB_of I _ ?_ ?_ ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · have hl : (keepBody wit pl d (ofInst I) fuel (cl ω2) j).length ≤ 1 := by
        have := (hspec ⟨j, List.mem_range.1 hj⟩).1
        simp only at this
        rw [this]; split_ifs <;> omega
      apply R3.nodup_of_len_le_one
      rw [List.length_map]; exact hl
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b ha hb hab
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro x ⟨e, he, rfl⟩ ⟨e', he', hee⟩
      have h1 := ((hspec ⟨a, List.mem_range.1 ha⟩).2 e he).1
      have h2 := ((hspec ⟨b, List.mem_range.1 hb⟩).2 e' he').1
      exact hab (by simp only at h1 h2; rw [← h1, ← h2, hee])
  · intro e he
    obtain ⟨j, h1, i, h2, h3⟩ := hmem e he
    exact ⟨j, i, h1, h2, hreal j i _ h3⟩
  · intro e he e' he' hne hmi
    obtain ⟨j, h1, i, h2, h3⟩ := hmem e he
    obtain ⟨j', h1', i', h2', h3'⟩ := hmem e' he'
    have hii : i = i' := Fin.ext (by rw [← h2, ← h2', hmi])
    subst hii
    obtain ⟨B, hBs⟩ := keep_store hP hB hx hC ω2 j i _ h3
    obtain ⟨B', hBs'⟩ := keep_store hP hB hx hC ω2 j' i _ h3'
    have hjj : j ≠ j' := fun h => hne (by rw [h1, h1', h])
    have hd := R3.store_disj s hω2 B B' j j' i _ _ hBs hBs' (fun h => hjj (Prod.ext_iff.1 h).2)
    rw [h1, h1', R3.job_ofInst, R3.job_ofInst]
    simp only
    rcases hd with hd | hd
    · left; exact_mod_cast hd
    · right; exact_mod_cast hd
  · unfold ConfigSol.Akeep scheduled
    rw [List.length_flatMap, R3.list_sum_range_nat', Finset.sum_range, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hspec j).1]
theorem out_ge (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (hω2 : ω2 ∈ outcomes P K) :
    (max (s.Ax ω1) (s.Akeep (fun j => sideB pl d (ofInst I) j)
      (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) ω2) : ℝ) ≤
    ((clean (ofInst I) (outC wit pl d (ofInst I) fuel (cl ω1) (cl ω2))).length : ℝ) := by
  have hk := keepS_ok hP hS hB hx hC ω2 hω2
  have hm := matchS_ok hP hS ω1 hω1
  have hax := Ax_le hP hS ω1 hω1
  have := len_clean_better' (ofInst I) _ _ hm hk.1
  unfold outC
  rw [hk.2]
  exact_mod_cast (max_le_max hax le_rfl).trans this
end Setting
end ALG2
end CoordBoundaries.Throughput
end

section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
section Blk
variable (hB : BlkOK I P K d) (hx : s.x = xOf d) (hC : P.IsCopy K (yOf d) (xOf d))
include hB hx hC
theorem x_single (k : Fin P.len) (C : Finset (Fin I.n)) :
    s.x k C = qOf (stOf d k (ιS d I.n k (C ∩ HOf (P := P) d k))).2.1 *
      walkLaw I.n (dagOf d k (ιS d I.n k (C ∩ HOf (P := P) d k))) C := by
  set a := C ∩ HOf (P := P) d k
  have hι := ιS_spec hB k a Finset.inter_subset_right
  set i0 := ιS d I.n k a
  rw [hx, xOf_eq hB hx hC, ← sum_range_getD_map (sts d k) _ dfltSt]
  rw [Finset.sum_eq_single i0]
  · rfl
  · intro i hi hne
    have hi' := Finset.mem_range.1 hi
    have hmem : (sts d k).getD i dfltSt ∈ sts d k := by
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
    rcases (qOf_nonneg ((sts d k).getD i dfltSt).2.1).lt_or_eq with hpos | h0
    · by_contra hne0
      have hw : walkLaw I.n ((sts d k).getD i dfltSt).2.2 C ≠ 0 := by
        intro h; apply hne0; rw [h, mul_zero]
      have hspec := (((hB.2.2.2.2 k).2.2.2 _ hmem).2.2.2 hpos).1 C hw
      have hjob : jobsF I.n ((sts d k).getD i dfltSt).1 = jobsF I.n ((sts d k).getD i0 dfltSt).1 := by
        rw [← hspec.2]; exact hι.2.symm
      have hnd := (hB.2.2.2.2 k).2.1
      have hi0 : i0 < (sts d k).length := hι.1
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi0] at hjob
      have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := i0) (hi := by simpa [sts] using hi')
        (hj := by simpa [sts] using hi0)).1 (by simpa [sts] using hjob)
      exact hne this
    · rw [← h0, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hι.1) h
theorem x_ratio_le (k : Fin P.len) (C : Finset (Fin I.n)) :
    s.x k C / s.stateMass (HOf (P := P) d) k (C ∩ HOf (P := P) d k) ≤
      walkLaw I.n (dagOf d k (ιS d I.n k (C ∩ HOf (P := P) d k))) C := by
  set a := C ∩ HOf (P := P) d k with ha
  have hι := ιS_spec hB k a Finset.inter_subset_right
  set st0 := stOf d k (ιS d I.n k a)
  have hxC := x_single hB hx hC k C
  rw [← ha] at hxC
  rcases (qOf_nonneg st0.2.1).lt_or_eq with hpos | h0
  · have hmem : st0 ∈ sts d k := by
      show stOf d k (ιS d I.n k a) ∈ _
      unfold stOf; rw [List.getD_eq_getElem _ _ hι.1]; exact List.getElem_mem _
    have hsupp := (((hB.2.2.2.2 k).2.2.2 _ hmem).2.2.2 hpos).1
    have hmass : s.stateMass (HOf (P := P) d) k a = qOf st0.2.1 := by
      unfold ConfigSol.stateMass
      have e1 : ∀ C' ∈ (P.configs K k).filter (fun C' => C' ∩ HOf (P := P) d k = a),
          s.x k C' = qOf st0.2.1 * walkLaw I.n st0.2.2 C' := by
        intro C' hC'
        have h := x_single hB hx hC k C'
        rw [(Finset.mem_filter.1 hC').2] at h
        exact h
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      have e2 : ∑ C' ∈ (P.configs K k).filter (fun C' => C' ∩ HOf (P := P) d k = a),
          walkLaw I.n st0.2.2 C' = ∑ C' : Finset (Fin I.n), walkLaw I.n st0.2.2 C' := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro C' _ hC'
        by_contra hne
        have := hsupp C' hne
        apply hC'
        rw [Finset.mem_filter]
        exact ⟨this.1, by rw [this.2]; exact hι.2⟩
      rw [e2, walkLaw_total, mul_one]
    rw [hmass, hxC, mul_div_cancel_left₀ _ hpos.ne']
  · rw [hxC, ← h0, zero_mul, zero_div]
    exact walkLaw_nonneg _ _ _
end Blk
variable (hI : I.Valid) (hP : PartOf pl P) (hB : BlkOK I P K d) (hx : s.x = xOf d)
  (hC : P.IsCopy K (yOf d) (xOf d)) (hPC : s.ProjConsistent (HOf d) (piOf d))
include hI hP hB hx hC hPC
theorem mu_le (ω : Tuple I P) (hω : ω ∈ outcomes P K) :
    muL pl d s ω ≤ nuL pl d s (psi (HOf (P := P) d) ω) *
      ∏ k : Fin P.len, walkLaw I.n (dagOf d k (ιS d I.n k (ω k ∩ HOf (P := P) d k))) (ω k) := by
  unfold muL recon
  rw [if_pos hω]
  apply mul_le_mul_of_nonneg_left _ ((nuL_good hI hP hB hx hC hPC).nonneg _)
  apply Finset.prod_le_prod
  · intro k _
    exact div_nonneg (s.x_nonneg _ _) (Finset.sum_nonneg fun C _ => s.x_nonneg _ _)
  · intro k _
    exact x_ratio_le hB hx hC k (ω k)
theorem idx_posO (A : Tuple I P) (B : Fin P.len) :
    (idxOrd pl d s A).getD (posO (ordL pl d (ofInst I)) B) 0 = ιS d I.n B (A B) := by
  have hprops := ordF_props hI hP hB hx hC hPC
  have hlen := ordF_len hI hP hB hx hC hPC
  have hpos : posO (ordL pl d (ofInst I)) B = ((ordF pl d s).map Prod.fst).idxOf B := by
    unfold posO
    rw [ordL_eq hI hP hB hx hC, List.map_map]
    have : (Prod.fst ∘ fun t : Fin P.len × Finset (Fin P.len) =>
        ((t.1 : ℕ), ((insert t.1 t.2).sort (· ≤ ·)).map Fin.val)) = Fin.val ∘ Prod.fst := by
      funext t; rfl
    rw [this, ← List.map_map, idxOf_map_inj Fin.val Fin.val_injective]
  have hBm : B ∈ (ordF pl d s).map Prod.fst := by
    rw [← List.mem_toFinset, hprops.2.1]; exact Finset.mem_univ _
  have hlt := List.idxOf_lt_length_iff.2 hBm
  rw [List.length_map] at hlt
  rw [hpos, List.getD_eq_getElem _ _ (by simp [idxOrd]; exact hlt)]
  simp only [idxOrd, List.getElem_map]
  have hB' : ((ordF pl d s)[((ordF pl d s).map Prod.fst).idxOf B]'hlt).1 = B := by
    have := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hBm)
    rw [List.getElem_map] at this
    exact this
  rw [hB']
theorem stage2 (Ψ : List (Finset (Fin I.n)) → ℝ) (hΨ : ∀ l, 0 ≤ Ψ l) :
    ∑ ω ∈ outcomes P K, muL pl d s ω * Ψ (List.ofFn ω) ≤
      Er (gS (ordL pl d (ofInst I)) d) P.len (fun ms =>
        Er (blockW (ns2 d) (gs2 (ordL pl d (ofInst I)) d ms)) (ns2 d).sum
          (fun m => Ψ (decB (ns2 d) (fun k l => jobsF I.n (lab2B (ordL pl d (ofInst I)) d ms k l)) m))) := by
  set ord := ordL pl d (ofInst I)
  set St : Fin P.len → Finset (Finset (Fin I.n)) := fun B => (HOf (P := P) d B).powerset
  set wl : Tuple I P → Tuple I P → ℝ := fun A ω =>
    ∏ k : Fin P.len, walkLaw I.n (dagOf d k (ιS d I.n k (A k))) (ω k)
  have hwl : ∀ A ω, wl A ω = ∏ k : Fin P.len, walkLaw I.n (dagOf d k (ιS d I.n k (A k))) (ω k) :=
    fun _ _ => rfl
  set Wl : List ℕ → ℝ := fun ms => ∑ ω : Fin P.len → Finset (Fin I.n),
    (∏ k : Fin P.len, walkLaw I.n (dagOf d k (ms.getD (posO ord k) 0)) (ω k)) * Ψ (List.ofFn ω)
  have hwl0 : ∀ A ω, 0 ≤ wl A ω := fun A ω => Finset.prod_nonneg fun k _ => walkLaw_nonneg _ _ _
  have hν0 := (nuL_good hI hP hB hx hC hPC).nonneg
  have hWl0 : ∀ ms, 0 ≤ Wl ms := fun ms => Finset.sum_nonneg fun ω _ =>
    mul_nonneg (Finset.prod_nonneg fun k _ => walkLaw_nonneg _ _ _) (hΨ _)
  calc ∑ ω ∈ outcomes P K, muL pl d s ω * Ψ (List.ofFn ω)
      ≤ ∑ ω ∈ outcomes P K, nuL pl d s (psi (HOf (P := P) d) ω) *
          (wl (psi (HOf (P := P) d) ω) ω * Ψ (List.ofFn ω)) := by
        apply Finset.sum_le_sum
        intro ω hω
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mu_le hI hP hB hx hC hPC ω hω) (hΨ _)
    _ = ∑ A ∈ Box St Finset.univ, ∑ ω ∈ (outcomes P K).filter (fun ω => psi (HOf (P := P) d) ω = A),
          nuL pl d s A * (wl A ω * Ψ (List.ofFn ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := outcomes P K) (t := Box St Finset.univ)
          (g := psi (HOf (P := P) d))]
        · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun ω hω => ?_
          rw [(Finset.mem_filter.1 hω).2]
        · intro ω _
          rw [mem_Box]
          exact ⟨fun B hB => absurd (Finset.mem_univ B) hB,
            fun B _ => Finset.mem_powerset.2 Finset.inter_subset_right⟩
    _ ≤ ∑ A ∈ Box St Finset.univ, nuL pl d s A * Wl (idxOrd pl d s A) := by
        apply Finset.sum_le_sum
        intro A _
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hν0 A)
        have : Wl (idxOrd pl d s A) = ∑ ω : Fin P.len → Finset (Fin I.n), wl A ω * Ψ (List.ofFn ω) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          congr 1
          rw [hwl]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [idx_posO hI hP hB hx hC hPC A k]
        rw [this]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun ω _ _ => mul_nonneg (hwl0 A ω) (hΨ _))
    _ ≤ Er (gS ord d) P.len Wl := stage2S hI hP hB hx hC hPC Wl hWl0
    _ ≤ _ := by
        apply Er_mono
        intro ms
        exact stage2W hB ord ms Ψ hΨ
end Setting
end ALG2
end CoordBoundaries.Throughput
end

section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp L22
theorem decB_map {β γ : Type*} (f : β → γ) : ∀ (ns : List ℕ) (decs : ℕ → List ℕ → β) (l : List ℕ),
    (decB ns decs l).map f = decB ns (fun k m => f (decs k m)) l
  | [], _, _ => rfl
  | n0 :: ns, decs, l => by
    simp only [decB, List.map_cons]
    rw [decB_map f ns]
theorem blockW_prop (Pr : List ℕ → Prop) (h1 : Pr [1]) : ∀ (ns : List ℕ) (gs : ℕ → List ℕ → List ℕ)
    (m : List ℕ), (∀ k m, Pr (gs k m)) → Pr (blockW ns gs m)
  | [], _, _, _ => h1
  | n0 :: ns, gs, m, hg => by
    unfold blockW
    split_ifs
    · exact hg _ _
    · exact blockW_prop Pr h1 ns _ _ (fun k m => hg _ _)
theorem getD_le_sum {β : Type*} (f : β → ℕ) (dflt : β) (hf : f dflt = 0) :
    ∀ (L : List β) (k : ℕ), f (L.getD k dflt) ≤ (L.map f).sum
  | [], k => by simp [hf]
  | a :: L, 0 => by simp
  | a :: L, k + 1 => by
    simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
    have := getD_le_sum f dflt hf L k
    omega
theorem len_le_sum_succ {β : Type*} (g : β → ℕ) : ∀ (L : List β), L.length ≤ (L.map fun x => g x + 1).sum
  | [] => by simp
  | a :: L => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := len_le_sum_succ g L
    omega
theorem map_range_getD {β γ : Type*} (L : List β) (dflt : β) (f : β → γ) :
    (List.range L.length).map (fun k => f (L.getD k dflt)) = L.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
theorem Wk_le (d : OutL) (k : ℕ) : Wk d k ≤ szOut d := by
  unfold Wk sts szOut
  have := getD_le_sum (fun bl : List StL => (bl.map fun st => st.2.2.length + 1).sum) [] (by simp)
    d.2.2.1 k
  omega
theorem sts_le (d : OutL) (k : ℕ) : (sts d k).length ≤ szOut d :=
  (len_le_sum_succ (fun st : StL => st.2.2.length) _).trans (Wk_le d k)
theorem sum_Wk (d : OutL) : ((List.range (nbk d)).map (Wk d)).sum =
    (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length + 1).sum).sum := by
  unfold nbk Wk sts
  rw [map_range_getD d.2.2.1 [] (fun bl : List StL => (bl.map fun st => st.2.2.length + 1).sum)]
theorem Tn_le (pl : PartL) (d : OutL) (hlen : pl.2.length = nbk d) : Tn pl d ≤ 2 * szOut d := by
  unfold Tn ns1 ns2 szOut
  have h1 : ((List.range (nbk d)).map fun k => Wk d k + 1).sum =
      ((List.range (nbk d)).map (Wk d)).sum + nbk d := by
    rw [List.sum_map_add]; simp
  rw [h1, sum_Wk, hlen]
  unfold nbk; omega
theorem wW_ok (d : OutL) (G : WDag) (hG : G.length ≤ Wk d 0 ∨ True) (f v : ℕ) (l : List ℕ)
    (k : ℕ) (hGk : G.length ≤ Wk d k) :
    0 < (wW G f v l).sum ∧ (wW G f v l).length ≤ szOut d + 1 :=
  ⟨wW_pos G f v l, (wW_length G f v l).trans (by have := Wk_le d k; omega)⟩
theorem wtA_ok (pl : PartL) (d : OutL) (L : LInst) (hist : List ℕ) :
    0 < (wtA pl d L hist).sum ∧ (wtA pl d L hist).length ≤ szOut d + 1 := by
  have h1 : 0 < ([1] : List ℕ).sum ∧ ([1] : List ℕ).length ≤ szOut d + 1 := by simp
  unfold wtA
  split_ifs
  · apply blockW_prop (fun w => 0 < w.sum ∧ w.length ≤ szOut d + 1) h1
    intro k m
    cases m with
    | nil =>
      refine ⟨R3.fixW_pos _, ?_⟩
      unfold g1B R3.fixW
      split_ifs
      · simp
      · rw [R3.cdw_length, List.length_map]; have := sts_le d k; omega
    | cons i l => exact wW_ok d _ (Or.inr trivial) _ _ _ k (dag_le_Wk d k i)
  · unfold g2
    split_ifs
    · refine ⟨R3.fixW_pos _, ?_⟩
      have := gS_length (ordL pl d L) d ((hist.drop (ns1 d).sum))
      unfold gS R3.fixW
      have h2 := sts_le d ((ordL pl d L).getD (hist.drop (ns1 d).sum).length (0, [])).1
      split_ifs
      · simp
      · rw [R3.cdw_length, List.length_map, List.length_range]; omega
    · apply blockW_prop (fun w => 0 < w.sum ∧ w.length ≤ szOut d + 1) h1
      intro k m
      exact wW_ok d _ (Or.inr trivial) _ _ _ k (dag_le_Wk d k _)
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL} {s : ConfigSol I P K}
  {wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched} {fuel : ℕ}
variable (hI : I.Valid) (hP : PartOf pl P) (hB : BlkOK I P K d) (hx : s.x = xOf d)
  (hC : P.IsCopy K (yOf d) (xOf d)) (hS : StoreBy wit fuel s) (hPC : s.ProjConsistent (HOf d) (piOf d))
include hI hP hB hx hC hS hPC
theorem main_ineq :
    ∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * muL pl d s w.2 *
        (max (s.Ax w.1) (s.Akeep (fun j => sideB pl d (ofInst I) j)
          (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) w.2) : ℝ) ≤
      idealSeq (wtA pl d (ofInst I))
        (fun l => ((clean (ofInst I) (outH wit pl d (ofInst I) fuel l)).length : ℝ)) (Tn pl d) [] := by
  set ord := ordL pl d (ofInst I)
  set S1 := (ns1 d).sum
  set S2 := (ns2 d).sum
  set HO : List (Finset (Fin I.n)) → List (Finset (Fin I.n)) → ℝ := fun F1 F2 =>
    ((clean (ofInst I) (outC wit pl d (ofInst I) fuel (F1.map jl) (F2.map jl))).length : ℝ)
  have hHO : ∀ F1 F2, 0 ≤ HO F1 F2 := fun _ _ => by positivity
  set Φ : List (Finset (Fin I.n)) → ℝ := fun F1 => ∑ ω ∈ outcomes P K, muL pl d s ω * HO F1 (List.ofFn ω)
  have hlaw := muL_props hI hP hB hx hC hPC
  have hΦ : ∀ F1, 0 ≤ Φ F1 := fun F1 => Finset.sum_nonneg fun ω _ => mul_nonneg (hlaw.1.1 ω) (hHO _ _)
  set Inner : List (Finset (Fin I.n)) → ℝ := fun F1 =>
    Er (gS ord d) P.len (fun ms =>
      Er (blockW (ns2 d) (gs2 ord d ms)) S2
        (fun m => HO F1 (decB (ns2 d) (fun k l => jobsF I.n (lab2B ord d ms k l)) m)))
  have hpp : ∀ ω : Tuple I P, 0 ≤ s.prodProb ω := fun ω => Finset.prod_nonneg fun k _ => s.x_nonneg _ _
  have hlen : pl.2.length = P.len := hP.1
  have hc : ∀ (ns : List ℕ) (lab : ℕ → List ℕ → List ℕ) (m : List ℕ),
      (decB ns lab m).map (canon (ofInst I).2.length) =
        (decB ns (fun k l => jobsF I.n (lab k l)) m).map jl := by
    intro ns lab m
    rw [decB_map, decB_map]
    simp only [canon_eq_jl, R3.ofInst_len]
  have hh : ∀ m1 ms m : List ℕ, m1.length = S1 → ms.length = P.len →
      ((clean (ofInst I) (outH wit pl d (ofInst I) fuel (m1 ++ (ms ++ m)))).length : ℝ) =
        HO (decB (ns1 d) (fun k l => jobsF I.n (lab1B d k l)) m1)
          (decB (ns2 d) (fun k l => jobsF I.n (lab2B ord d ms k l)) m) := by
    intro m1 ms m h1 h2
    unfold outH
    rw [List.take_left' h1, List.drop_left' h1, hlen, List.take_left' h2, List.drop_left' h2, hc, hc]
  calc _ ≤ ∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * muL pl d s w.2 *
          HO (List.ofFn w.1) (List.ofFn w.2) := by
        apply Finset.sum_le_sum
        intro w hw
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hpp _) (hlaw.1.1 _))
        exact out_ge hP hS hB hx hC w.1 w.2 (Finset.mem_product.1 hw).1 (Finset.mem_product.1 hw).2
    _ = ∑ ω1 ∈ outcomes P K, s.prodProb ω1 * Φ (List.ofFn ω1) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun ω1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω2 _ => ?_
        ring
    _ ≤ ∑ ω1 : Fin P.len → Finset (Fin I.n), s.prodProb ω1 * Φ (List.ofFn ω1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun ω _ _ => mul_nonneg (hpp _) (hΦ _))
    _ ≤ Er (blockW (ns1 d) (g1B d)) S1
          (fun l => Φ (decB (ns1 d) (fun k m => jobsF I.n (lab1B d k m)) l)) := stage1 hB hx hC Φ hΦ
    _ ≤ Er (blockW (ns1 d) (g1B d)) S1
          (fun l => Inner (decB (ns1 d) (fun k m => jobsF I.n (lab1B d k m)) l)) := by
        apply Er_mono
        intro l
        exact stage2 hI hP hB hx hC hPC _ (fun l => hHO _ _)
    _ = idealSeq (wtA pl d (ofInst I))
          (fun l => ((clean (ofInst I) (outH wit pl d (ofInst I) fuel l)).length : ℝ)) (Tn pl d) [] := by
        rw [show idealSeq (wtA pl d (ofInst I))
            (fun l => ((clean (ofInst I) (outH wit pl d (ofInst I) fuel l)).length : ℝ)) (Tn pl d) [] =
            Er (wtA pl d (ofInst I)) (S1 + (P.len + S2))
              (fun l => ((clean (ofInst I) (outH wit pl d (ofInst I) fuel l)).length : ℝ)) by
              unfold Er Tn; rw [hlen]]
        rw [Er_add _ _ S1 (P.len + S2) (fun _ m => g2 pl d (ofInst I) m)
          (fun m1 m h1 _ => by
            unfold wtA
            rw [if_neg (by rw [List.length_append, h1]; simp [S1]), List.drop_left' h1])]
        symm
        apply Er_congr
        · intro m hm
          unfold wtA
          rw [if_pos hm]
        · intro m1 hm1
          simp only [Inner]
          rw [Er_add _ _ P.len S2 (fun ms m => blockW (ns2 d) (gs2 ord d ms) m)
            (fun ms m h1 _ => by
              unfold g2
              rw [if_neg (by simp [h1, hlen]), hlen, List.take_left' h1, List.drop_left' h1])]
          apply Er_congr
          · intro ms hms
            unfold g2
            rw [if_pos (by rw [hlen]; exact hms)]
          · intro ms hms
            apply Er_congr
            · intro _ _; rfl
            · intro m _
              exact hh m1 ms m hm1 hms
theorem a2F_correct (b R : ℕ) (hbR : 4 * (I.n + 1) * (szOut d + 1) * b ≤ R) :
    (∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * muL pl d s w.2 *
        (max (s.Ax w.1) (s.Akeep (fun j => sideB pl d (ofInst I) j)
          (s.coordSet (XF pl d I) (s.JmissOf (HOf (P := P) d))) w.2) : ℝ)) -
      4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b ≤
    avgC R (fun cs => ((clean (ofInst I) (a2F wit ((pl, d), ofInst I, (fuel, b), cs))).length : ℝ)) := by
  set wt := wtA pl d (ofInst I)
  set h : List ℕ → ℝ := fun l => ((clean (ofInst I) (outH wit pl d (ofInst I) fuel l)).length : ℝ)
  have hmain := main_ineq hI hP hB hx hC hS hPC (wit := wit) (fuel := fuel)
  have hT := Tn_le pl d (by rw [hP.1, nbk, hB.2.2.2.1])
  have hTb : Tn pl d * b ≤ R := by
    calc Tn pl d * b ≤ 2 * szOut d * b := Nat.mul_le_mul_right _ hT
      _ ≤ 4 * (I.n + 1) * (szOut d + 1) * b := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ ≤ R := hbR
  have hclose := runSeq_close' wt h (I.n : ℝ) (szOut d + 1) b (Tn pl d) R []
    (fun hist => wtA_ok pl d (ofInst I) hist)
    (fun l => by
      rw [abs_of_nonneg (by positivity)]
      simp only [h]; exact_mod_cast R3.clean_len I _)
    hTb
  have ha : (fun cs => ((clean (ofInst I) (a2F wit ((pl, d), ofInst I, (fuel, b), cs))).length : ℝ)) =
      fun cs => h (runSeq wt b (Tn pl d) [] cs) := by
    funext cs
    simp only [a2F, h, wt]
  rw [ha]
  have habs := (abs_le.1 hclose).1
  have herr : ((Tn pl d : ℕ) : ℝ) * ((szOut d + 1 : ℕ) : ℝ) * (I.n : ℝ) / 2 ^ b ≤
      4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hT' : ((Tn pl d : ℕ) : ℝ) ≤ 2 * (szOut d : ℝ) := by exact_mod_cast hT
    have hn : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
    have hs : (0 : ℝ) ≤ szOut d := Nat.cast_nonneg _
    push_cast
    have h1 : ((Tn pl d : ℕ) : ℝ) * ((szOut d : ℝ) + 1) * (I.n : ℝ) ≤
        2 * (szOut d : ℝ) * ((szOut d : ℝ) + 1) * (I.n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hn
      exact mul_le_mul_of_nonneg_right hT' (by positivity)
    have hA : (szOut d : ℝ) * I.n ≤ ((szOut d : ℝ) + 1) * ((I.n : ℝ) + 1) := by nlinarith
    have hB2 : ((I.n : ℝ) + 1) ≤ 2 * ((I.n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 2 * (szOut d : ℝ) * ((szOut d : ℝ) + 1) * (I.n : ℝ) ≤
        2 * ((szOut d : ℝ) + 1) * (((szOut d : ℝ) + 1) * ((I.n : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * ((szOut d : ℝ) + 1))
      nlinarith
    have h3 : 2 * ((szOut d : ℝ) + 1) * (((szOut d : ℝ) + 1) * ((I.n : ℝ) + 1)) ≤
        4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hB2 (by positivity : (0 : ℝ) ≤ 2 * ((szOut d : ℝ) + 1) ^ 2)
      nlinarith
    linarith
  linarith
end Setting
end ALG2
end CoordBoundaries.Throughput
end

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono size_add encP2 encPP)
section
variable {wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched} (hwit : ComputableInPolyTime wit encWitIn encS)
include hwit
@[fun_prop]
theorem stored' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {fuel k : γ → ℕ}
    {c : γ → List ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hf : ComputableInPolyTime fuel encIn encUnary) (hk : ComputableInPolyTime k encIn encNat)
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun x => stored wit (pl x) (L x) (fuel x) (k x) (c x)) encIn encS := by
  unfold stored
  have h := hwit.comp (hf.prod ((loP' hp hk).prod ((hiP' hp hk).prod (hc.prod hL))))
  exact h
omit hwit in
theorem execOf_eq (w : LSched) (j : ℕ) :
    execOf w j = (w.find? fun t => decide (t.1 = j)).elim none (fun t => some (t.2.1, t.2.2)) := by
  unfold execOf; cases w.find? fun t => decide (t.1 = j) <;> rfl
omit hwit in
@[fun_prop]
theorem execOf' {γ : Type} {encIn : γ ↪ List Bool} {w : γ → LSched} {j : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encS) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => execOf (w x) (j x)) encIn (encOption encP2) := by
  simp only [execOf_eq]
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => decide (p.2.1 = j p.1))
      (encPair encIn encT) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun x t => decide (t.1 = j x)) hw ht
  have hb : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => some (p.2.2.1, p.2.2.2))
      (encPair encIn encT) (encOption encP2) := by fun_prop
  have h := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => (none : Option (ℕ × ℕ)))
    (body := fun _ t => some (t.2.1, t.2.2)) hf (by fun_prop) hb
  exact h
omit hwit in
@[fun_prop]
theorem slots' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {c : γ → List (List ℕ)}
    (hp : ComputableInPolyTime pl encIn encPL) (hc : ComputableInPolyTime c encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => slots (pl x) (c x)) encIn encPP := by
  unfold slots
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (pl x).2) encIn (encList encNat) by
    fun_prop))
  have hf : ComputableInPolyTime (fun q : γ × ℕ => ((c q.1).getD q.2 []).map fun j' => (q.2, j'))
      (encPair encIn encNat) encPP := by
    have he : ComputableInPolyTime (fun q : γ × ℕ => (c q.1).getD q.2 [])
        (encPair encIn encNat) (encList encNat) :=
      getD_bin _ (hc.comp (ComputableInPolyTime.fst encIn encNat)) (ComputableInPolyTime.snd encIn encNat)
    have hg : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => (r.1.2, r.2))
        (encPair (encPair encIn encNat) encNat) encP2 := by fun_prop
    have h := ComputableInPolyTime.mapWithInput (encB := encP2)
      (f := fun (q : γ × ℕ) (j' : ℕ) => (q.2, j')) he hg
    exact h
  have h := ComputableInPolyTime.flatMapWithInput (encB := encP2)
    (f := fun (x : γ) (k : ℕ) => ((c x).getD k []).map fun j' => (k, j')) hr hf
  exact h
@[fun_prop]
theorem slotEx' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {fuel : γ → ℕ}
    {c : γ → List (List ℕ)} {σ : γ → ℕ × ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hf : ComputableInPolyTime fuel encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) (hσ : ComputableInPolyTime σ encIn encP2) :
    ComputableInPolyTime (fun x => slotEx wit (pl x) (L x) (fuel x) (c x) (σ x)) encIn (encOption encP2) := by
  unfold slotEx
  have h1 : ComputableInPolyTime (fun x => (σ x).1) encIn encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun x => (σ x).2) encIn encNat := by fun_prop
  exact execOf' (stored' hwit hp hL hf h1 (getD_bin _ hc h1)) h2
omit hwit in
theorem compatB_eq (pl : PartL) (L : LInst) (fuel : ℕ) (c : List (List ℕ)) (j : ℕ) (σ : ℕ × ℕ) :
    compatB wit pl L fuel c j σ = (slotEx wit pl L fuel c σ).elim false (fun iu => decide (iu.1 < L.1) &&
      decide (max (job L j).2.1 iu.2 + (job L j).1 ≤ min (job L j).2.2 (iu.2 + (job L σ.2).1))) := by
  unfold compatB
  rcases h : slotEx wit pl L fuel c σ with _ | iu <;> simp only [Option.elim]
@[fun_prop]
theorem compatB' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {fuel : γ → ℕ}
    {c : γ → List (List ℕ)} {j : γ → ℕ} {σ : γ → ℕ × ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hfu : ComputableInPolyTime fuel encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) (hj : ComputableInPolyTime j encIn encNat)
    (hσ : ComputableInPolyTime σ encIn encP2) :
    ComputableInPolyTime (fun x => compatB wit (pl x) (L x) (fuel x) (c x) (j x) (σ x)) encIn encBool := by
  simp only [compatB_eq]
  have hs := slotEx' hwit hp hL hfu hc hσ
  have hJ1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => job (L p.1) (j p.1)) (encPair encIn encP2) encT :=
    job_poly' (hL.comp (ComputableInPolyTime.fst encIn encP2)) (hj.comp (ComputableInPolyTime.fst encIn encP2))
  have hJ2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => job (L p.1) (σ p.1).2) (encPair encIn encP2) encT :=
    job_poly' (hL.comp (ComputableInPolyTime.fst encIn encP2))
      ((ComputableInPolyTime.snd encNat encNat).comp (hσ.comp (ComputableInPolyTime.fst encIn encP2)))
  have hm : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (L p.1).1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat (encList encT)).comp (hL.comp (ComputableInPolyTime.fst encIn encP2))
  have a1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (j p.1)).2.1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd encNat encP2).comp hJ1)
  have a2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (j p.1)).2.2) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.snd encNat encP2).comp hJ1)
  have a3 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (j p.1)).1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encP2).comp hJ1
  have a4 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (σ p.1).2).1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encP2).comp hJ2
  have u1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.1) (encPair encIn encP2) encNat := by fun_prop
  have u2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2) (encPair encIn encP2) encNat := by fun_prop
  have hmax := max_bin a1 u2
  have hadd : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2 + (job (L p.1) (σ p.1).2).1)
      (encPair encIn encP2) encNat := by
    have h := ComputableInPolyTime.binary_add.comp (u2.prod a4); exact h
  have hmin := min_bin a2 hadd
  have hb : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 < (L p.1).1) &&
      decide (max (job (L p.1) (j p.1)).2.1 p.2.2 + (job (L p.1) (j p.1)).1 ≤
        min (job (L p.1) (j p.1)).2.2 (p.2.2 + (job (L p.1) (σ p.1).2).1)))
      (encPair encIn encP2) encBool := by
    have hadd2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) =>
        max (job (L p.1) (j p.1)).2.1 p.2.2 + (job (L p.1) (j p.1)).1) (encPair encIn encP2) encNat := by
      have h := ComputableInPolyTime.binary_add.comp (hmax.prod a3); exact h
    have c1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 < (L p.1).1))
        (encPair encIn encP2) encBool := by
      have h := ComputableInPolyTime.binary_lt.comp (u1.prod hm); exact h
    have c2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (max (job (L p.1) (j p.1)).2.1 p.2.2 +
        (job (L p.1) (j p.1)).1 ≤ min (job (L p.1) (j p.1)).2.2 (p.2.2 + (job (L p.1) (σ p.1).2).1)))
        (encPair encIn encP2) encBool := by
      have h := ComputableInPolyTime.binary_le.comp (hadd2.prod hmin); exact h
    exact ComputableInPolyTime.bool_and' c1 c2
  have h := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => false)
    (body := fun x iu => decide (iu.1 < (L x).1) &&
      decide (max (job (L x) (j x)).2.1 iu.2 + (job (L x) (j x)).1 ≤
        min (job (L x) (j x)).2.2 (iu.2 + (job (L x) (σ x).2).1))) hs (by fun_prop) hb
  exact h
@[fun_prop]
theorem edges' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {fuel : γ → ℕ}
    {c : γ → List (List ℕ)}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hfu : ComputableInPolyTime fuel encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => edges wit (pl x) (L x) (fuel x) (c x)) encIn encPP := by
  unfold edges
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) by fun_prop))
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      ((List.range (slots (pl q.1) (c q.1)).length).filter fun s =>
        compatB wit (pl q.1) (L q.1) (fuel q.1) (c q.1) q.2 ((slots (pl q.1) (c q.1)).getD s (0, 0))).map
          fun s => (q.2, s)) (encPair encIn encNat) encPP := by
    have hp' := hp.comp (ComputableInPolyTime.fst encIn encNat)
    have hL' := hL.comp (ComputableInPolyTime.fst encIn encNat)
    have hfu' := hfu.comp (ComputableInPolyTime.fst encIn encNat)
    have hc' := hc.comp (ComputableInPolyTime.fst encIn encNat)
    have hsl := slots' hp' hc'
    have hr2 := rangeB' (lenU' hsl)
    have ht : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ =>
        compatB wit (pl r.1.1) (L r.1.1) (fuel r.1.1) (c r.1.1) r.1.2 ((slots (pl r.1.1) (c r.1.1)).getD r.2 (0, 0)))
        (encPair (encPair encIn encNat) encNat) encBool := by
      have f1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
      have hs2 := hsl.comp f1
      have hg : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => (slots (pl r.1.1) (c r.1.1)).getD r.2 (0, 0))
          (encPair (encPair encIn encNat) encNat) encP2 :=
        getD_bin _ hs2 (ComputableInPolyTime.snd _ _)
      have hj : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.1.2)
          (encPair (encPair encIn encNat) encNat) encNat := by fun_prop
      exact compatB' hwit (hp'.comp f1) (hL'.comp f1) (hfu'.comp f1) (hc'.comp f1) hj hg
    have hfl := ComputableInPolyTime.filterWithInput
      (test := fun (q : γ × ℕ) s =>
        compatB wit (pl q.1) (L q.1) (fuel q.1) (c q.1) q.2 ((slots (pl q.1) (c q.1)).getD s (0, 0)))
      hr2 ht
    have hg : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => (r.1.2, r.2))
        (encPair (encPair encIn encNat) encNat) encP2 := by fun_prop
    have h := ComputableInPolyTime.mapWithInput (encB := encP2) (f := fun (q : γ × ℕ) (s : ℕ) => (q.2, s)) hfl hg
    exact h
  have h := ComputableInPolyTime.flatMapWithInput (encB := encP2)
    (f := fun (x : γ) (j : ℕ) => ((List.range (slots (pl x) (c x)).length).filter fun s =>
        compatB wit (pl x) (L x) (fuel x) (c x) j ((slots (pl x) (c x)).getD s (0, 0))).map fun s => (j, s)) hr hf
  exact h
omit hwit in
theorem mmF_poly : ComputableInPolyTime mmF encPP encPP :=
  (Classical.choose_spec BM.exists_maxMatch).1
@[fun_prop]
theorem matchS' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {fuel : γ → ℕ}
    {c : γ → List (List ℕ)}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hfu : ComputableInPolyTime fuel encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => matchS wit (pl x) (L x) (fuel x) (c x)) encIn encS := by
  unfold matchS
  have hm : ComputableInPolyTime (fun x => mmF (edges wit (pl x) (L x) (fuel x) (c x))) encIn encPP := by
    have h := mmF_poly.comp (edges' hwit hp hL hfu hc); exact h
  have hp' := hp.comp (ComputableInPolyTime.fst encIn encP2)
  have hL' := hL.comp (ComputableInPolyTime.fst encIn encP2)
  have hfu' := hfu.comp (ComputableInPolyTime.fst encIn encP2)
  have hc' := hc.comp (ComputableInPolyTime.fst encIn encP2)
  have hsl := slots' hp' hc'
  have hg : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (slots (pl q.1) (c q.1)).getD q.2.2 (0, 0))
      (encPair encIn encP2) encP2 := getD_bin _ hsl (by fun_prop)
  have hx : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      (slotEx wit (pl q.1) (L q.1) (fuel q.1) (c q.1) ((slots (pl q.1) (c q.1)).getD q.2.2 (0, 0))).getD (0, 0))
      (encPair encIn encP2) encP2 := by
    have h1 := slotEx' hwit hp' hL' hfu' hc' hg
    have h := ComputableInPolyTime.optionGetDWithInput h1
      (ComputableInPolyTime.const (encIn := encPair encIn encP2) (encOut := encP2) (0, 0))
    exact h
  have he1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2.1) (encPair encIn encP2) encNat := by fun_prop
  have hj := job_poly' hL' he1
  have hr : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (job (L q.1) q.2.1).2.1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd encNat encP2).comp hj)
  have hx1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      ((slotEx wit (pl q.1) (L q.1) (fuel q.1) (c q.1) ((slots (pl q.1) (c q.1)).getD q.2.2 (0, 0))).getD
        (0, 0)).1) (encPair encIn encP2) encNat := (ComputableInPolyTime.fst encNat encNat).comp hx
  have hx2 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      ((slotEx wit (pl q.1) (L q.1) (fuel q.1) (c q.1) ((slots (pl q.1) (c q.1)).getD q.2.2 (0, 0))).getD
        (0, 0)).2) (encPair encIn encP2) encNat := (ComputableInPolyTime.snd encNat encNat).comp hx
  have hmx := max_bin hr hx2
  have hf : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (q.2.1,
      ((slotEx wit (pl q.1) (L q.1) (fuel q.1) (c q.1) ((slots (pl q.1) (c q.1)).getD q.2.2 (0, 0))).getD
        (0, 0)).1,
      max (job (L q.1) q.2.1).2.1
        ((slotEx wit (pl q.1) (L q.1) (fuel q.1) (c q.1) ((slots (pl q.1) (c q.1)).getD q.2.2 (0, 0))).getD
          (0, 0)).2))
      (encPair encIn encP2) encT := by
    have h := he1.prod (hx1.prod hmx); exact h
  have h := ComputableInPolyTime.mapWithInput (encB := encT)
    (f := fun (x : γ) (e : ℕ × ℕ) => (e.1,
      ((slotEx wit (pl x) (L x) (fuel x) (c x) ((slots (pl x) (c x)).getD e.2 (0, 0))).getD (0, 0)).1,
      max (job (L x) e.1).2.1
        ((slotEx wit (pl x) (L x) (fuel x) (c x) ((slots (pl x) (c x)).getD e.2 (0, 0))).getD (0, 0)).2))
    hm hf
  exact h
omit hwit in
theorem iteP' {γ β : Type} {encIn : γ ↪ List Bool} {encO : β ↪ List Bool} (p : γ → Prop)
    [DecidablePred p] {f g : γ → β}
    (hc : ComputableInPolyTime (fun x => decide (p x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encO) (hg : ComputableInPolyTime g encIn encO) :
    ComputableInPolyTime (fun x => if p x then f x else g x) encIn encO := by
  have h := ComputableInPolyTime.ite' hc hf hg
  simpa using h
omit hwit in
@[fun_prop]
theorem keepBlk' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    {c : γ → List (List ℕ)} {j : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL)
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => keepBlk (pl x) (d x) (L x) (c x) (j x)) encIn encNat := by
  unfold keepBlk
  have hl := blN' hp hL hj
  have hr := brN' hp hL hj
  have c1 : ComputableInPolyTime (fun x => decide (blN (pl x) (L x) (j x) = brN (pl x) (L x) (j x)))
      encIn encBool := by fun_prop
  have c2 : ComputableInPolyTime (fun x => decide (j x ∈ Jl (pl x) (d x) (L x))) encIn encBool :=
    ComputableInPolyTime.decide_mem (Jl' hp hd hL) hj
  have c3 : ComputableInPolyTime (fun x => decide (j x ∈ (c x).getD (blN (pl x) (L x) (j x)) []))
      encIn encBool :=
    ComputableInPolyTime.decide_mem (getD_bin _ hc hl) hj
  have c4 := sideB' hp hd hL hj
  refine iteP' _ c1 hl (iteP' _ c2 (iteP' _ c3 hl hr) ?_)
  have h := ComputableInPolyTime.ite' c4 hl hr
  exact h
def keepF (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (d : OutL) (L : LInst) (fuel : ℕ)
    (c : List (List ℕ)) (j : ℕ) : LSched :=
  if j ∈ c.getD (keepBlk pl d L c j) [] then
    (execOf (stored wit pl L fuel (keepBlk pl d L c j) (c.getD (keepBlk pl d L c j) [])) j).elim []
      (fun iu => if iu.1 < L.1 then [(j, iu.1, iu.2)] else [])
  else []
omit hwit in
theorem keepS_eq2 (pl : PartL) (d : OutL) (L : LInst) (fuel : ℕ) (c : List (List ℕ)) :
    keepS wit pl d L fuel c = (List.range L.2.length).flatMap (keepF wit pl d L fuel c) := by
  unfold keepS keepF
  congr 1
  funext j
  split_ifs with h
  · rcases execOf (stored wit pl L fuel (keepBlk pl d L c j) (c.getD (keepBlk pl d L c j) [])) j with _ | iu
      <;> rfl
  · rfl
@[fun_prop]
theorem keepS' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    {fuel : γ → ℕ} {c : γ → List (List ℕ)}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) (hfu : ComputableInPolyTime fuel encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => keepS wit (pl x) (d x) (L x) (fuel x) (c x)) encIn encS := by
  simp only [keepS_eq2]
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) by fun_prop))
  have hp' := hp.comp (ComputableInPolyTime.fst encIn encNat)
  have hd' := hd.comp (ComputableInPolyTime.fst encIn encNat)
  have hL' := hL.comp (ComputableInPolyTime.fst encIn encNat)
  have hfu' := hfu.comp (ComputableInPolyTime.fst encIn encNat)
  have hc' := hc.comp (ComputableInPolyTime.fst encIn encNat)
  have hj := ComputableInPolyTime.snd encIn encNat
  have hk := keepBlk' hp' hd' hL' hc' hj
  have hcl := getD_bin [] hc' hk
  have c1 : ComputableInPolyTime (fun q : γ × ℕ => decide (q.2 ∈ (c q.1).getD
      (keepBlk (pl q.1) (d q.1) (L q.1) (c q.1) q.2) [])) (encPair encIn encNat) encBool :=
    ComputableInPolyTime.decide_mem hcl hj
  have hx := execOf' (stored' hwit hp' hL' hfu' hk hcl) hj
  have hb : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) =>
      if r.2.1 < (L r.1.1).1 then [(r.1.2, r.2.1, r.2.2)] else [])
      (encPair (encPair encIn encNat) encP2) encS := by
    have hm : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => (L r.1.1).1)
        (encPair (encPair encIn encNat) encP2) encNat := by fun_prop
    have u : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => r.2.1)
        (encPair (encPair encIn encNat) encP2) encNat := by fun_prop
    have c : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => decide (r.2.1 < (L r.1.1).1))
        (encPair (encPair encIn encNat) encP2) encBool := by
      have h := ComputableInPolyTime.binary_lt.comp (u.prod hm); exact h
    exact iteP' _ c (by fun_prop) (by fun_prop)
  have hel := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => ([] : LSched))
    (body := fun (q : γ × ℕ) (iu : ℕ × ℕ) => if iu.1 < (L q.1).1 then [(q.2, iu.1, iu.2)] else []) hx
    (by fun_prop) hb
  have hf := iteP' _ c1 hel (show ComputableInPolyTime (fun _ : γ × ℕ => ([] : LSched))
    (encPair encIn encNat) encS by fun_prop)
  have h := ComputableInPolyTime.flatMapWithInput (encB := encT)
    (f := fun (x : γ) (j : ℕ) => keepF wit (pl x) (d x) (L x) (fuel x) (c x) j) hr hf
  exact h
omit hwit in
theorem canon' {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {l : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => canon (n x) (l x)) encIn (encList encNat) := by
  unfold canon
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 ∈ l p.1)) (encPair encIn encNat) encBool :=
    ComputableInPolyTime.decide_mem (hl.comp (ComputableInPolyTime.fst encIn encNat))
      (ComputableInPolyTime.snd encIn encNat)
  exact ComputableInPolyTime.filterWithInput (rangeB' hn) ht
omit hwit in
theorem canonMap' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {ls : γ → List (List ℕ)}
    (hL : ComputableInPolyTime L encIn encL) (hl : ComputableInPolyTime ls encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => (ls x).map (canon (L x).2.length)) encIn (encList (encList encNat)) := by
  have hf : ComputableInPolyTime (fun p : γ × List ℕ => canon (L p.1).2.length p.2)
      (encPair encIn (encList encNat)) (encList encNat) :=
    canon' (lenU' (show ComputableInPolyTime (fun p : γ × List ℕ => (L p.1).2) (encPair encIn (encList encNat))
      (encList encT) by fun_prop)) (ComputableInPolyTime.snd _ _)
  have h := ComputableInPolyTime.mapWithInput (f := fun x l => canon (L x).2.length l) hl hf
  exact h
theorem outH' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    {fuel : γ → ℕ} {hist : γ → List ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) (hfu : ComputableInPolyTime fuel encIn encUnary)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => outH wit (pl x) (d x) (L x) (fuel x) (hist x)) encIn encS := by
  unfold outH outC
  have hS := sumN' (ns1' hd)
  have hn := lenB' (show ComputableInPolyTime (fun x => (pl x).2) encIn (encList encNat) by fun_prop)
  have ht1 := take' hh hS
  have hdr := drop' hh hS
  have hms := take' hdr hn
  have hrest := drop' hdr hn
  have hg1 : ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => lab1B (d p.1) p.2.1 p.2.2)
      (encPair encIn (encPair encNat (encList encNat))) (encList encNat) := by
    have h := lab1B_poly.comp ((hd.comp (ComputableInPolyTime.fst encIn (encPair encNat (encList encNat)))).prod
      (ComputableInPolyTime.snd encIn (encPair encNat (encList encNat))))
    exact h
  have hA := ns1' hd
  have hc1r : ComputableInPolyTime (fun x => decB (ns1 (d x)) (lab1B (d x)) ((hist x).take (ns1 (d x)).sum))
      encIn (encList (encList encNat)) := decB' hA ht1 hg1
  have ho := ordL' hp hd hL
  have hg2 := lab2B' ho hd hms
  have hB := ns2' hd
  have hc2r : ComputableInPolyTime (fun x => decB (ns2 (d x))
      (lab2B (ordL (pl x) (d x) (L x)) (d x) (((hist x).drop (ns1 (d x)).sum).take (pl x).2.length))
      (((hist x).drop (ns1 (d x)).sum).drop (pl x).2.length)) encIn (encList (encList encNat)) :=
    decB' hB hrest hg2
  have hc1 := canonMap' hL hc1r
  have hc2 := canonMap' hL hc2r
  have hm := matchS' hwit hp hL hfu hc1
  have hk := keepS' hwit hp hd hL hfu hc2
  have h := better_polytime'.comp (hL.prod (hm.prod hk))
  exact h
theorem a2F_poly : ComputableInPolyTime (a2F wit)
    (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encS := by
  have hrs := runSeq_polytime' encPDL (fun p hist => wtA p.1 p.2.1 p.2.2 hist) wtA_poly
    (fun p => szOut p.2.1 + 1)
    (PolyBounded.of_forall_le 1 1 (fun p => by
      have h1 := szOut_le p.2.1
      have h2 := enc_le_pair_left encOut encL p.2
      have h3 := enc_le_pair_right encPL (encPair encOut encL) p
      change _ ≤ (encPair encPL (encPair encOut encL) p).length at h3
      have h4 : (encPDL p).length = (encPair encPL (encPair encOut encL) p).length := rfl
      simp only [pow_one, one_mul]
      omega))
    (fun p hist => (wtA_ok p.1 p.2.1 p.2.2 hist).2)
  have hpdl : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => (x.1.1, x.1.2, x.2.1))
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encPDL := by
    fun_prop
  have hb : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => x.2.2.1.2)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encUnary := by
    fun_prop
  have hT : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => Tn x.1.1 x.1.2)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encUnary := by
    have h := Tn_unary.comp hpdl; exact h
  have hcs : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => x.2.2.2)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encBits := by
    fun_prop
  have hhist : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool =>
      runSeq (wtA x.1.1 x.1.2 x.2.1) x.2.2.1.2 (Tn x.1.1 x.1.2) [] x.2.2.2)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits)))
      (encList encNat) := by
    have h := hrs.comp (hpdl.prod ((hb.prod hT).prod hcs)); exact h
  have hp : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => x.1.1)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encPL := by
    fun_prop
  have hd : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => x.1.2)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encOut := by
    fun_prop
  have hL : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => x.2.1)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encL := by
    fun_prop
  have hfu : ComputableInPolyTime (fun x : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool => x.2.2.1.1)
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encUnary := by
    fun_prop
  have h := outH' hwit hp hd hL hfu hhist
  have he : a2F wit = fun x => outH wit x.1.1 x.1.2 x.2.1 x.2.2.1.1
      (runSeq (wtA x.1.1 x.1.2 x.2.1) x.2.2.1.2 (Tn x.1.1 x.1.2) [] x.2.2.2) := rfl
  rw [he]; exact h
end
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg Smp M1 M2
theorem exists_alg2' : ∀ wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched,
    ComputableInPolyTime wit encWitIn encS →
    ∃ a2 : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool → LSched,
    ComputableInPolyTime a2
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encS ∧
    ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (d : OutL)
      (s : ConfigSol I P K) (fuel : ℕ),
      PartOf pl P → BlkOK I P K d → s.x = xOf d → P.IsCopy K (yOf d) (xOf d) → StoreBy wit fuel s →
      s.ProjConsistent (HOf d) (piOf d) →
      ∃ (X : Finset (Fin I.n × Fin I.n)) (side : Fin I.n → Bool) (μ : Tuple I P → ℝ),
        s.IsMaximalCrossMatching X ∧ s.SideRule side ∧ IsLaw P K μ ∧ s.HasMarginals μ ∧
        Separates P μ (s.coordSet X (s.JmissOf (HOf d))) ∧
        ∀ b R : ℕ, 4 * (I.n + 1) * (szOut d + 1) * b ≤ R →
          (∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * μ w.2 *
              (max (s.Ax w.1) (s.Akeep side (s.coordSet X (s.JmissOf (HOf d))) w.2) : ℝ)) -
            4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (a2 ((pl, d), ofInst I, (fuel, b), cs))).length : ℝ)) := by
  intro wit hwit
  refine ⟨a2F wit, a2F_poly hwit, ?_⟩
  intro I hI P K pl d s fuel hP hB hx hC hS hPC
  refine ⟨XF pl d I, fun j => sideB pl d (ofInst I) j, muL pl d s, XF_max hP hB hx hC, side_ok hP hB hx hC,
    (muL_props hI hP hB hx hC hPC).1, (muL_props hI hP hB hx hC hPC).2.1,
    (muL_props hI hP hB hx hC hPC).2.2, ?_⟩
  intro b R hbR
  exact a2F_correct hI hP hB hx hC hS hPC b R hbR
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_alg2 : ∀ wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched,
    ComputableInPolyTime wit encWitIn encS →
    ∃ a2 : (PartL × OutL) × LInst × (ℕ × ℕ) × List Bool → LSched,
    ComputableInPolyTime a2
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) encS ∧
    ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (d : OutL)
      (s : ConfigSol I P K) (fuel : ℕ),
      PartOf pl P → BlkOK I P K d → s.x = xOf d → P.IsCopy K (yOf d) (xOf d) → StoreBy wit fuel s →
      s.ProjConsistent (HOf d) (piOf d) →
      ∃ (X : Finset (Fin I.n × Fin I.n)) (side : Fin I.n → Bool) (μ : Tuple I P → ℝ),
        s.IsMaximalCrossMatching X ∧ s.SideRule side ∧ IsLaw P K μ ∧ s.HasMarginals μ ∧
        Separates P μ (s.coordSet X (s.JmissOf (HOf d))) ∧
        ∀ b R : ℕ, 4 * (I.n + 1) * (szOut d + 1) * b ≤ R →
          (∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * μ w.2 *
              (max (s.Ax w.1) (s.Akeep side (s.coordSet X (s.JmissOf (HOf d))) w.2) : ℝ)) -
            4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (a2 ((pl, d), ofInst I, (fuel, b), cs))).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.ALG2.exists_alg2'
  | exact CoordBoundaries.Throughput.ALG2.exists_alg2'
  | (apply CoordBoundaries.Throughput.ALG2.exists_alg2' <;> assumption)
end CoordBoundaries.Throughput.M2
end


