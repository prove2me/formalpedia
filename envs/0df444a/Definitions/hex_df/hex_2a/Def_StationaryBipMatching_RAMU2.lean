-- Prove2me | Definitions.hex_df.hex_2a.Def_StationaryBipMatching_RAMU2
-- name    : StationaryBipMatching_RAMU2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:52:38.371329+00:00
-- url     : https://prove2.me/theorems/df2a19ce-69dc-50a1-8ff8-b9ffba237f05
-- title:
--   Real-RAM library for Algorithm 3, part 2: valid separation oracle, oracle optimality, run lemma, bootstrap
-- statement:
--   Library, part 2 of 3, for the real-RAM implementation of Algorithm 3 (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Appendix E.1, p. 43; the separation-oracle model of Claim 2.2, Appendix C.2, p. 30).
--
--   It proves that the separation routine of part 1 is a valid strong separation oracle whose accepted set is exactly the (TLPoff) (resp. (TLPon)) feasible region, using the reduction to threshold sets (`subset_separation`); that the oracle's output is an optimal LP solution whenever the oracle is called on this region with the objective $\sum_{i,j} r_{i,j}x_{i,j}$ (using `lp_attainment`); a run lemma for programs of the shape "prefix; one `convexOpt` call; suffix; halt"; and the bootstrap code of a decision program (moving the natural inputs $m,k,j,|L|$ and the listed types above the scratch registers, copying the real input, writing the objective).
--
--   **Formalization Note** Namespace `SBMRam`; imports part 1.
-- source:
--   AmaniHamedani-Aouad-Pollner-Saberi, arXiv:2411.08218v1, Appendix E.1 (Algorithm 3, p. 43), Claim 2.2 proof (Appendix C.2, p. 30)

import Definitions.hex_b4.hex_a3.Def_StationaryBipMatching_RAMU1
import Theorems.hex_55.hex_1b.Thm_StationaryBipMatching_subset_separation
import Theorems.hex_ee.hex_41.Thm_StationaryBipMatching_lp_attainment
namespace SBMRam
open StationaryBipMatching
variable {m k : ℕ}
structure SepPre (M : Market m k) (HR FB : ℕ) (s : Mem) : Prop where
  n3 : s.nat 3 = m
  n4 : s.nat 4 = k
  n7 : s.nat 7 = m*k+m
  n8 : s.nat 8 = m*k
  n9 : s.nat 9 = HR
  n10 : s.nat 10 = FB
  hHR : 64 + (m*k+m) ≤ HR
  hFB : 64 ≤ FB
  mkt : ∀ r, r < 2*m+k+m*k → s.real (HR + r) = (marketReals M)[r]?.getD 0
noncomputable def loadMem (s : Mem) {D : ℕ} (y : Fin D → ℝ) : Mem :=
  ⟨s.nat, fun r => if h : 64 ≤ r ∧ r - 64 < D then y ⟨r - 64, h.2⟩ else s.real r⟩
def SB (m k : ℕ) : ℕ := 6 + ((m*k+m)*(6*(m*k+m)+14)+2) + (m*(6*(m*k+m)+15*k+27)+2) +
  (k*(m*(6*(m*k+m)+33*m+35)+9)+2) + (m*(k*(6*(m*k+m)+37)+5)+2) + 1
lemma thr_all (M : Market m k) (x : LPSol m k) (j : Fin k) (h : ∀ i0, ThrOK M x j i0) :
    ∀ H : Finset (Fin m), ∑ i ∈ H, x.edge i j ≤
      M.onRate j * (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i))) := by
  have hg := M.onRate_pos j
  have hw : ∀ i, 0 < ww M i := fun i => div_pos (M.offRate_pos i) (M.patience_pos i)
  have key := (subset_separation (vv M x j) (ww M) hw).mpr (by
    intro i0
    simp only
    have := h i0
    unfold ThrOK at this
    have e : ∑ i ∈ Bset M x j i0, vv M x j i = (∑ i ∈ Bset M x j i0, x.edge i j) / M.onRate j := by
      simp only [vv]; rw [Finset.sum_div]
    unfold Bset at e
    rw [e, div_le_iff₀ hg]
    unfold Bset at this
    linarith)
  intro H
  have := key H
  have e : ∑ i ∈ H, vv M x j i = (∑ i ∈ H, x.edge i j) / M.onRate j := by
    simp only [vv]; rw [Finset.sum_div]
  rw [e, div_le_iff₀ hg] at this
  simp only [ww] at this
  linarith
lemma feas_of_checks (on : Bool) (M : Market m k) (y : Fin (m*k+m) → ℝ)
    (h1 : ∀ l, 0 ≤ y l)
    (h2 : ∀ i : Fin m, (decV m k y).abandon i + ∑ j, (decV m k y).edge i j = M.offRate i)
    (h3 : ∀ (j : Fin k) (i0 : Fin m), ThrOK M (decV m k y) j i0)
    (h4 : on = true → ∀ (i : Fin m) (j : Fin k), C4 M (decV m k y) i j) :
    Feas on M (decV m k y) := by
  have hoff : M.offFeasible (decV m k y) := by
    refine ⟨h2, fun j H => thr_all M _ j (h3 j) H, fun i j => ?_, fun i => ?_⟩
    · rw [decV_edge]; exact h1 _
    · rw [decV_ab]; exact h1 _
  cases on
  · exact hoff
  · exact ⟨hoff, fun i j => h4 rfl i j⟩
theorem sep_ev (on : Bool) (M : Market m k) (HR FB : ℕ) (s : Mem) (hpre : SepPre M HR FB s)
    (y : Fin (m*k+m) → ℝ) :
    ∃ t n, Ev (sepCmd on) (loadMem s y) t n ∧ n ≤ SB m k ∧
      (t.nat 0 = 1 ↔ Feas on M (decV m k y)) ∧ (t.nat 0 ≠ 1 → ValidOut on M t y) := by
  set s0 := execList [.natConst 1 1, .natConst 2 0, .natConst 40 0, .realConst 30 0, .realConst 31 1,
    .realConst 43 (-1)] (loadMem s y) with hs0
  have e0 : Ev sepInit (loadMem s y) s0 6 := Ev.blk (l := [.natConst 1 1, .natConst 2 0, .natConst 40 0,
    .realConst 30 0, .realConst 31 1, .realConst 43 (-1)]) (by decide) _
  have hHR := hpre.hHR
  have hb0 : Base M HR FB s0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    all_goals first
      | (simp [hs0, execList, exec, loadMem, hpre.n3, hpre.n4, hpre.n7, hpre.n8, hpre.n9, hpre.n10]; done)
      | skip
    · simp only [hs0, execList, exec, loadMem, Mem.N_real, Mem.R_real, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_neg (by omega)]
      exact hpre.mkt r hr
  have hpt0 : Pt s0 y := by
    intro l hl
    simp only [hs0, execList, exec, loadMem, Mem.N_real, Mem.R_real, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos ⟨by omega, by omega⟩]
    congr 1; ext; simp
  have hst0 : St on M y True s0 := Or.inl ⟨by simp [hs0, execList, exec], hpt0, trivial⟩
  obtain ⟨s1, e1, hp1, hst1⟩ := check1_spec on M HR FB y True s0 hb0 hHR hst0
  have hb1 := hb0.prot hHR hp1
  obtain ⟨s2, e2, hp2, hst2⟩ := check2_spec on M HR FB y _ s1 hb1 hHR hst1
  have hb2 := hb1.prot hHR hp2
  obtain ⟨s3, e3, hp3, hst3⟩ := check3_spec on M HR FB y _ s2 hb2 hHR hpre.hFB hst2
  have hb3 := hb2.prot hHR hp3
  obtain ⟨s4, n4, e4, hn4, hp4, hst4⟩ : ∃ s4 n4, Ev (if on then check4 else .skip) s3 s4 n4 ∧
      n4 ≤ m*(k*(6*(m*k+m)+37)+5)+2 ∧ Prot (m*k+m) s3 s4 ∧
      St on M y ((((True ∧ ∀ l : Fin (m*k+m), 0 ≤ y l) ∧
        ∀ i : Fin m, (decV m k y).abandon i + ∑ j, (decV m k y).edge i j = M.offRate i) ∧
        ∀ (j : Fin k) (i0 : Fin m), ThrOK M (decV m k y) j i0) ∧
        (on = true → ∀ (i : Fin m) (j : Fin k), C4 M (decV m k y) i j)) s4 := by
    cases on
    · exact ⟨s3, 0, Ev.skip, by omega, Prot.refl _ _, hst3.mono (fun h => ⟨h, fun h => absurd h (by simp)⟩)⟩
    · obtain ⟨s4, e4, hp4, hst4⟩ := check4_spec M HR FB y _ s3 hb3 hHR hst3
      exact ⟨s4, _, e4, le_rfl, hp4, hst4.mono (fun ⟨a, b⟩ => ⟨a, fun _ => b⟩)⟩
  have hb4 := hb3.prot hHR hp4
  set t := exec (.natSub 0 1 40) s4 with ht
  have ht0 : t.nat 0 = 1 - s4.nat 40 := by simp [ht, exec, hb4.n1]
  have htr : t.real = s4.real := rfl
  refine ⟨t, _, Ev.seq e0 (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 (Ev.seq e4 (Ev.atom (ins := .natSub 0 1 40)
    trivial))))), ?_, ?_, ?_⟩
  · unfold SB; omega
  · rcases hst4 with ⟨h40, _, ⟨⟨⟨⟨-, ha⟩, hb⟩, hc⟩, hd⟩⟩ | ⟨h40, hv⟩
    · rw [ht0, h40]; simp only [Nat.sub_zero, true_iff]
      exact feas_of_checks on M y ha hb hc hd
    · rw [ht0, h40]; simp only [Nat.sub_self, zero_ne_one, false_iff]
      intro hf
      have := hv.2 y hf
      linarith [hv.1]
  · intro hne
    rcases hst4 with ⟨h40, _⟩ | ⟨h40, hv⟩
    · rw [ht0, h40] at hne; simp at hne
    · exact hv
def sepCode (on : Bool) : List Instr := (sepCmd on).code 0 ++ [.halt]
theorem sep_run (on : Bool) (M : Market m k) (HR FB : ℕ) (s : Mem) (hpre : SepPre M HR FB s)
    (y : Fin (m*k+m) → ℝ) (b : ℕ) (hb : SB m k + 1 ≤ b) :
    ∃ t n, runPlain (sepCode on) b ((loadMem s y).at 0) = some (t.at (sepCmd on).len, n) ∧
      (t.nat 0 = 1 ↔ Feas on M (decV m k y)) ∧ (t.nat 0 ≠ 1 → ValidOut on M t y) := by
  obtain ⟨t, n, e, hn, hacc, hval⟩ := sep_ev on M HR FB s hpre y
  have hhas : Has (sepCode on) 0 ((sepCmd on).code 0) := ⟨[], [.halt], by simp [sepCode], rfl⟩
  obtain ⟨l, hl, htr⟩ := realize (stepper_plain (sepCode on)) e hhas
  have hhalt : (sepCode on)[(sepCmd on).len]? = some .halt := by
    simp [sepCode, List.getElem?_append_right]
  refine ⟨t, l, ?_, hacc, hval⟩
  obtain ⟨f, rfl⟩ : ∃ f, b = l + (f + 1) := ⟨b - l - 1, by omega⟩
  rw [htr (f+1), zero_add, runPlain_halt _ f t _ hhalt]
  simp
theorem valid_sep (on : Bool) (M : Market m k) (HR FB : ℕ) (S : RAMState)
    (hpre : SepPre M HR FB ⟨S.nat, S.real⟩) (b : ℕ) (hb : SB m k + 1 ≤ b) :
    ValidSeparation (sepCode on) b S (S.nat 7) 64 64 63 ∧
      ∀ y : Fin (S.nat 7) → ℝ, sepAccepts (sepCode on) b S (S.nat 7) 64 y ↔ Feas on M (decV m k y) := by
  have hD : S.nat 7 = m*k+m := hpre.n7
  generalize S.nat 7 = D at hD ⊢
  subst hD
  have hacc : ∀ y : Fin (m*k+m) → ℝ, sepAccepts (sepCode on) b S (m*k+m) 64 y ↔ Feas on M (decV m k y) := by
    intro y
    obtain ⟨t, n, hrun, hiff, -⟩ := sep_run on M HR FB _ hpre y b hb
    constructor
    · rintro ⟨u, n', hu, hu0⟩
      have : loadPoint S 64 (m*k+m) y = (loadMem ⟨S.nat, S.real⟩ y).at 0 := rfl
      rw [this, hrun] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rw [← hu.1] at hu0
      exact hiff.mp hu0
    · intro hf
      exact ⟨t.at (sepCmd on).len, n, hrun, hiff.mpr hf⟩
  refine ⟨fun x => ?_, hacc⟩
  obtain ⟨t, n, hrun, -, hval⟩ := sep_run on M HR FB _ hpre x b hb
  refine ⟨t.at (sepCmd on).len, n, hrun, fun hne => ?_⟩
  obtain ⟨h1, h2⟩ := hval hne
  exact ⟨h1, fun y hy => h2 y ((hacc y).mp hy)⟩
end SBMRam
namespace SBMRam
open StationaryBipMatching
variable {m k : ℕ}
def IsOpt (on : Bool) (M : Market m k) (x : LPSol m k) : Prop :=
  if on then M.IsTLPonOptimal x else M.IsTLPoffOptimal x
noncomputable def encV (x : LPSol m k) : Fin (m*k+m) → ℝ := fun l =>
  if h : l.val < m*k then x.edge ⟨l.val / k, by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at h
      · exact (Nat.div_lt_iff_lt_mul hk).mpr h⟩ ⟨l.val % k, by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at h
      · exact Nat.mod_lt _ hk⟩
    else x.abandon ⟨l.val - m*k, by omega⟩
lemma decV_encV (x : LPSol m k) : decV m k (encV x) = x := by
  have hk : ∀ (i : Fin m) (j : Fin k), 0 < k := fun _ j => by have := j.isLt; omega
  cases x with
  | mk e a =>
    show LPSol.mk _ _ = LPSol.mk _ _
    congr 1
    · funext i j
      rw [dif_pos (by have := ik_lt i j; omega)]
      simp only [encV, dif_pos (ik_lt i j)]
      have h1 : (i.val*k + j.val) / k = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hk i j), Nat.div_eq_of_lt j.isLt]; simp
      have h2 : (i.val*k + j.val) % k = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      congr 1 <;> ext <;> simp [h1, h2]
    · funext i
      rw [dif_pos (by omega)]
      simp only [encV, dif_neg (show ¬ (m*k + i.val < m*k) by omega)]
      congr 1; ext; simp
lemma obj_sum (M : Market m k) (c : ℕ → ℝ)
    (hc1 : ∀ (i : Fin m) (j : Fin k), c (i.val*k + j.val) = M.reward i j)
    (hc2 : ∀ i : Fin m, c (m*k + i.val) = 0) (y : Fin (m*k+m) → ℝ) :
    ∑ l : Fin (m*k+m), c l * y l = M.lpGain (decV m k y) := by
  rw [sum_split]; simp [hc1, hc2, Market.lpGain]
theorem oracle_opt (O : ConvexOracle) (on : Bool) (M : Market m k) (D : ℕ) (hD : D = m*k+m)
    (K : Set (Fin D → ℝ)) (c : Fin D → ℝ) (hK : ∀ y, y ∈ K ↔ Feas on M (decV m k y))
    (cf : ℕ → ℝ) (hcf : ∀ l : Fin D, c l = cf l.val)
    (hc1 : ∀ (i : Fin m) (j : Fin k), cf (i.val*k + j.val) = M.reward i j)
    (hc2 : ∀ i : Fin m, cf (m*k + i.val) = 0) :
    IsOpt on M (decV m k (O.solve D K c)) := by
  subst hD
  have hobj : ∀ y, ∑ l, c l * y l = M.lpGain (decV m k y) := by
    intro y; rw [← obj_sum M cf hc1 hc2 y]; simp only [hcf]
  have hfe : ∀ x : LPSol m k, Feas on M x → encV x ∈ K := fun x hx => (hK _).mpr (by rw [decV_encV]; exact hx)
  obtain ⟨x0, hx0⟩ : ∃ x, IsOpt on M x := by
    cases on
    · exact (lp_attainment M).1
    · exact (lp_attainment M).2
  have hx0f : Feas on M x0 := by cases on <;> exact hx0.1
  have hx0o : ∀ y, Feas on M y → M.lpGain y ≤ M.lpGain x0 := by cases on <;> exact hx0.2
  obtain ⟨hmem, hmax⟩ := O.correct _ K c ⟨encV x0, hfe x0 hx0f, fun y hy => by
    rw [hobj, hobj, decV_encV]; exact hx0o _ ((hK y).mp hy)⟩
  have hf := (hK _).mp hmem
  have ho : ∀ y, Feas on M y → M.lpGain y ≤ M.lpGain (decV m k (O.solve _ K c)) := by
    intro y hy
    have := hmax (encV y) (hfe y hy)
    rwa [hobj, hobj, decV_encV] at this
  cases on
  · exact ⟨hf, ho⟩
  · exact ⟨hf, ho⟩
end SBMRam
namespace SBMRam
open StationaryBipMatching
def cvx : Instr := .convexOpt 7 64 64 64 64 63
def mainCode (c1 c2 : Cmd) : List Instr := c1.code 0 ++ [cvx] ++ c2.code (c1.len + 1) ++ [.halt]
noncomputable def afterCvx (O : ConvexOracle) (sep : List Instr) (b : ℕ) (s : Mem) (p : ℕ) : Mem :=
  ⟨s.nat, fun r => if h : 64 ≤ r ∧ r - 64 < s.nat 7 then
    O.solve (s.nat 7) {y | sepAccepts sep b (s.at p) (s.nat 7) 64 y} (fun l => s.real (64 + l)) ⟨r - 64, h.2⟩
    else s.real r⟩
theorem run_shape (O : ConvexOracle) (c1 c2 : Cmd) (sep : List Instr) (b : ℕ) (s0 s1 s2 : Mem) (n1 n2 : ℕ)
    (e1 : Ev c1 s0 s1 n1) (hv : ValidSeparation sep b (s1.at c1.len) (s1.nat 7) 64 64 63)
    (e2 : Ev c2 (afterCvx O sep b s1 c1.len) s2 n2) (f : ℕ) (hf : n1 + n2 + 2 ≤ f) :
    ∃ n, run O ⟨mainCode c1 c2, sep⟩ b f (s0.at 0) = some (s2.at (c1.len + 1 + c2.len), n) := by
  have hst := stepper_run O ⟨mainCode c1 c2, sep⟩ b
  have h1 : Has (mainCode c1 c2) 0 (c1.code 0) := ⟨[], [cvx] ++ c2.code (c1.len + 1) ++ [.halt], by
    simp [mainCode, List.append_assoc], rfl⟩
  have h2 : Has (mainCode c1 c2) (c1.len + 1) (c2.code (c1.len + 1)) := ⟨c1.code 0 ++ [cvx], [.halt], by
    simp [mainCode, List.append_assoc], by simp⟩
  obtain ⟨l1, hl1, t1⟩ := realize hst e1 h1
  obtain ⟨l2, hl2, t2⟩ := realize hst e2 h2
  have hcv : (mainCode c1 c2)[c1.len]? = some cvx := by
    have hl : (c1.code 0).length = c1.len := by simp
    simp only [mainCode]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    simp
  have hhalt : (mainCode c1 c2)[c1.len + 1 + c2.len]? = some .halt := by
    have hl : (c1.code 0 ++ [cvx] ++ c2.code (c1.len + 1)).length = c1.len + 1 + c2.len := by
      simp; omega
    simp only [mainCode]
    rw [← hl]; exact List.getElem?_concat_length
  obtain ⟨g, rfl⟩ : ∃ g, f = l1 + (1 + (l2 + (g + 1))) := ⟨f - l1 - l2 - 2, by omega⟩
  refine ⟨l2 + 1 + l1, ?_⟩
  rw [t1, zero_add, Nat.add_comm 1, run]
  have hpc : (s1.at c1.len).pc = c1.len := rfl
  have hcv' : (({ main := mainCode c1 c2, sep := sep } : Program).main)[(s1.at c1.len).pc]? = some cvx := by
    rw [hpc]; exact hcv
  rw [hcv']
  dsimp only [cvx]
  have hv' : ValidSeparation sep b (s1.at c1.len) ((s1.at c1.len).nat 7) 64 64 63 := hv
  rw [if_pos hv']
  erw [t2 (g+1)]
  rw [run_halt O _ b g s2 _ hhalt]
  simp
theorem valid_mono {sep : List Instr} {b b' : ℕ} (hbb : b ≤ b') {s : RAMState} {d ps ns oa : ℕ}
    (hv : ValidSeparation sep b s d ps ns oa) :
    ValidSeparation sep b' s d ps ns oa ∧ ∀ y, sepAccepts sep b' s d ps y ↔ sepAccepts sep b s d ps y := by
  have hacc : ∀ y, sepAccepts sep b' s d ps y ↔ sepAccepts sep b s d ps y := by
    intro y
    obtain ⟨t, n, hr, -⟩ := hv y
    have hr' := runPlain_mono' sep hbb hr
    constructor
    · rintro ⟨u, n', hu, hu0⟩
      rw [hr'] at hu; simp only [Option.some.injEq, Prod.mk.injEq] at hu
      exact ⟨t, n, hr, hu.1 ▸ hu0⟩
    · rintro ⟨u, n', hu, hu0⟩
      rw [hr] at hu; simp only [Option.some.injEq, Prod.mk.injEq] at hu
      exact ⟨t, n, hr', hu.1 ▸ hu0⟩
  refine ⟨fun x => ?_, hacc⟩
  obtain ⟨t, n, hr, hx⟩ := hv x
  exact ⟨t, n, runPlain_mono' sep hbb hr, fun hne => ⟨(hx hne).1, fun y hy => (hx hne).2 y ((hacc y).mp hy)⟩⟩
theorem run_budget_mono (O : ConvexOracle) (P : Program) {b b' : ℕ} (hbb : b ≤ b') :
    ∀ f (s : RAMState) p, run O P b f s = some p → run O P b' f s = some p
  | 0, s, p, h => by simp [run] at h
  | f+1, s, p, h => by
    rw [run] at h ⊢
    rcases hc : P.main[s.pc]? with _ | ins
    · simp [hc] at h
    · simp only [hc] at h ⊢
      cases ins <;> simp only at h ⊢
      all_goals first
        | exact h
        | (obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
           exact Option.map_eq_some_iff.mpr ⟨q, run_budget_mono O P hbb f _ q hq, rfl⟩)
        | skip
      rename_i dr cs os ps ns oa
      split_ifs at h with hv
      obtain ⟨hv', hacc⟩ := valid_mono hbb hv
      rw [if_pos hv']
      have hK : {y | sepAccepts P.sep b' s (s.nat dr) ps y} = {y | sepAccepts P.sep b s (s.nat dr) ps y} :=
        Set.ext (fun y => hacc y)
      simp only [hK]
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨q, run_budget_mono O P hbb f _ q hq, rfl⟩
end SBMRam
namespace SBMRam
open StationaryBipMatching
variable {m k : ℕ}
def realBoot (bnd : ℕ) : Cmd := forC 12 bnd (block [.natAdd 13 9 12, .realLoad 0 12, .realStore 13 0])
def objLoop1 : Cmd := forC 12 8 (block [.natAdd 13 9 3, .natAdd 13 13 3, .natAdd 13 13 4, .natAdd 13 13 12,
  .realLoad 0 13, .natConst 14 64, .natAdd 14 14 12, .realStore 14 0])
def objLoop2 : Cmd := forC 12 3 (block [.realConst 0 0, .natConst 14 64, .natAdd 14 14 8, .natAdd 14 14 12,
  .realStore 14 0])
noncomputable def mrd (M : Market m k) (r : ℕ) : ℝ := (marketReals M)[r]?.getD 0
def lenR (m k : ℕ) : ℕ := 2*m + k + m*k
lemma realBoot_spec (bnd : ℕ) (hbnd : bnd ≠ 12 ∧ bnd ≠ 13 ∧ bnd ≠ 1) (s : Mem) (H N : ℕ) (g : ℕ → ℝ)
    (h1 : s.nat 1 = 1) (h9 : s.nat 9 = H) (hN : s.nat bnd = N) (hNH : N ≤ H) (hr : s.real = g) :
    ∃ t, Ev (realBoot bnd) s t (N * 6 + 2) ∧ (∀ r, r ≠ 12 → r ≠ 13 → t.nat r = s.nat r) ∧
      (∀ r, r < N → t.real (H + r) = g r) ∧ (∀ r, H + N ≤ r → t.real r = g r) ∧
      (∀ r, 0 < r → r < H → t.real r = g r) := by
  obtain ⟨t, et, ⟨hn, hA, hC, -, hE⟩, -, -, -⟩ := Ev.forC (c := 12) (b := bnd) (N := N) (K := 3)
    (body := block [.natAdd 13 9 12, .realLoad 0 12, .realStore 13 0])
    (fun n s' => (∀ r, r ≠ 12 → r ≠ 13 → s'.nat r = s.nat r) ∧
      (∀ r, r < n → s'.real (H + r) = g r) ∧
      (∀ r, 0 < r → r < H → s'.real r = g r) ∧ (n = 0 → s'.real 0 = g 0) ∧
      (∀ r, H + n ≤ r → s'.real r = g r)) s
    (by omega) (by decide) hN h1
    ⟨fun r a _ => by simp [Function.update_apply, a], fun r hr => absurd hr (Nat.not_lt_zero _),
     fun r _ _ => by simp [hr], fun _ => by simp [hr], fun r _ => by simp [hr]⟩
    (by
      intro n hn s' ⟨hA, hB, hC, hD, hE⟩ hc hb h1'
      have n9 : s'.nat 9 = H := by rw [hA 9 (by decide) (by decide)]; exact h9
      have hrd : s'.real n = g n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; exact hD rfl
        · exact hC n h0 (by omega)
      refine ⟨_, Ev.blk (by decide) s', ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, Function.update_apply, hb, hbnd.2.1]
      · simp [execList, exec, h1']
      · refine ⟨fun r a b => ?_, fun r hr => ?_, fun r a b => ?_, fun h => absurd h (by omega), fun r hr => ?_⟩
        · simp [execList, exec, Function.update_apply, a, b]; exact hA r a b
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n9, hc]
          by_cases hrn : r = n
          · subst hrn; simp; exact hrd
          · rw [if_neg (by omega), if_neg (by omega)]; exact hB r (by omega)
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n9, hc]
          rw [if_neg (by omega), if_neg (by omega)]; exact hC r a b
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n9, hc]
          rw [if_neg (by omega), if_neg (by omega)]; exact hE r (by omega))
  exact ⟨t, Ev.mono et (by ring_nf; omega), hn, hA, hE, hC⟩
lemma obj_spec (M : Market m k) (s : Mem) (HR : ℕ) (h1 : s.nat 1 = 1) (h3 : s.nat 3 = m) (h4 : s.nat 4 = k)
    (h8 : s.nat 8 = m*k) (h9 : s.nat 9 = HR) (hHR : 64 + (m*k+m) ≤ HR)
    (hmk : ∀ r, r < lenR m k → s.real (HR + r) = mrd M r) :
    ∃ t, Ev (.seq objLoop1 objLoop2) s t (m*k*11+2 + (m*8+2)) ∧
      (∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → t.nat r = s.nat r) ∧
      (∀ l, l < m*k → t.real (64 + l) = mrd M (2*m+k+l)) ∧ (∀ i, i < m → t.real (64 + (m*k+i)) = 0) ∧
      (∀ r, r ≠ 0 → (r < 64 ∨ 64 + (m*k+m) ≤ r) → t.real r = s.real r) := by
  obtain ⟨t1, e1, ⟨hn1, hA1, hB1⟩, -, -, -⟩ := Ev.forC (c := 12) (b := 8) (N := m*k) (K := 8)
    (body := block [.natAdd 13 9 3, .natAdd 13 13 3, .natAdd 13 13 4, .natAdd 13 13 12,
      .realLoad 0 13, .natConst 14 64, .natAdd 14 14 12, .realStore 14 0])
    (fun n s' => (∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → s'.nat r = s.nat r) ∧
      (∀ l, l < n → s'.real (64 + l) = mrd M (2*m+k+l)) ∧
      (∀ r, r ≠ 0 → (r < 64 ∨ 64 + n ≤ r) → s'.real r = s.real r)) s
    (by decide) (by decide) h8 h1
    ⟨fun r a _ _ => by simp [Function.update_apply, a], fun l hl => absurd hl (Nat.not_lt_zero _),
     fun r _ _ => rfl⟩
    (by
      intro n hn s' ⟨hA, hB, hC⟩ hc hb h1'
      have n9 : s'.nat 9 = HR := by rw [hA 9 (by decide) (by decide) (by decide)]; exact h9
      have n3 : s'.nat 3 = m := by rw [hA 3 (by decide) (by decide) (by decide)]; exact h3
      have n4 : s'.nat 4 = k := by rw [hA 4 (by decide) (by decide) (by decide)]; exact h4
      have hrd : s'.real (HR + m + m + k + n) = mrd M (2*m+k+n) := by
        rw [hC _ (by omega) (Or.inr (by omega)), show HR + m + m + k + n = HR + (2*m+k+n) by ring]
        exact hmk _ (by unfold lenR; omega)
      refine ⟨_, Ev.blk (by decide) s', ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · refine ⟨fun r a b d => ?_, fun l hl => ?_, fun r a b => ?_⟩
        · simp [execList, exec, Function.update_apply, a, b, d]; exact hA r a b d
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n9, n3, n4, hc, hrd]
          by_cases hln : l = n
          · subst hln; simp
          · rw [if_neg (by omega), if_neg (by omega)]; exact hB l (by omega)
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n9, n3, n4, hc, hrd]
          rw [if_neg (by omega), if_neg a]; exact hC r a (by omega))
  obtain ⟨t2, e2, ⟨hn2, hA2, hB2⟩, -, -, -⟩ := Ev.forC (c := 12) (b := 3) (N := m) (K := 5)
    (body := block [.realConst 0 0, .natConst 14 64, .natAdd 14 14 8, .natAdd 14 14 12, .realStore 14 0])
    (fun n s' => (∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → s'.nat r = s.nat r) ∧
      (∀ i, i < n → s'.real (64 + (m*k+i)) = 0) ∧
      (∀ r, r ≠ 0 → (r < 64 + m*k ∨ 64 + m*k + n ≤ r) → s'.real r = t1.real r)) t1
    (by decide) (by decide) (by rw [hn1 3 (by decide) (by decide) (by decide)]; exact h3)
    (by rw [hn1 1 (by decide) (by decide) (by decide)]; exact h1)
    ⟨fun r a b d => by simp [Function.update_apply, a]; exact hn1 r a b d,
     fun l hl => absurd hl (Nat.not_lt_zero _), fun r _ _ => rfl⟩
    (by
      intro n hn s' ⟨hA, hB, hC⟩ hc hb h1'
      have n8 : s'.nat 8 = m*k := by rw [hA 8 (by decide) (by decide) (by decide)]; exact h8
      refine ⟨_, Ev.blk (by decide) s', ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · refine ⟨fun r a b d => ?_, fun i hi => ?_, fun r a b => ?_⟩
        · simp [execList, exec, Function.update_apply, a, b, d]; exact hA r a b d
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n8, hc]
          by_cases hin : i = n
          · subst hin; simp [show 64 + (m*k+i) = 64 + m*k + i by ring]
          · rw [if_neg (by omega), if_neg (by omega)]; exact hB i (by omega)
        · simp only [Mem.N_real, execList, exec, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, n8, hc]
          rw [if_neg (by omega), if_neg a]; exact hC r a (by omega))
  refine ⟨t2, Ev.seq e1 e2, fun r a b d => by rw [hn2 r a b d], fun l hl => ?_, hA2, fun r a b => ?_⟩
  · rw [hB2 _ (by omega) (Or.inl (by omega))]; exact hA1 l hl
  · rw [hB2 r a (by omega), hB1 r a (by omega)]
end SBMRam
namespace SBMRam
open StationaryBipMatching
theorem upd_eq' {α : Type} {f : ℕ → α} {a b : ℕ} {v : α} (h : a = b) : Function.update f a v b = v := by
  subst h; simp
lemma exec_rep (n : ℕ) (s : Mem) :
    execList (List.replicate n (.natAdd 3 3 1)) s = ⟨Function.update s.nat 3 (s.nat 3 + n * s.nat 1), s.real⟩ := by
  induction n generalizing s with
  | zero => cases s; simp [execList]
  | succ n ih =>
    rw [List.replicate_succ, execList, ih]
    simp only [exec, Mem.N, Mem.mk.injEq, and_true]
    funext r
    by_cases hr : r = 3
    · subst hr; simp; ring
    · simp [Function.update_apply, hr]
def bootBL : List Instr := [.natStore 3 0, .natAdd 3 3 1, .natStore 3 2, .natAdd 3 3 1, .natStore 3 4,
  .natAdd 3 3 1, .natStore 3 5, .natAdd 3 3 1, .natStore 3 6, .natAdd 3 3 1, .natStore 3 7, .natAdd 3 3 1,
  .natConst 4 1, .natConst 6 70, .natMul 6 1 6, .natSub 7 3 6, .natConst 5 64, .natAdd 5 3 5, .natAdd 6 5 7,
  .natConst 0 4, .natAdd 6 6 0, .natCopy 0 5]
def bootLoopBody : Cmd := block [.natSub 2 0 5, .natLoad 7 2, .natStore 0 7, .natAdd 0 0 4]
def patch (s : ℕ) : List Instr := [.natLoad 7 2, .natConst 0 s, .natAdd 0 5 0, .natStore 0 7, .natAdd 2 2 1]
def bootDL : List Instr := [.natConst 6 70, .natMul 6 1 6, .natSub 7 3 6, .natConst 0 3, .natAdd 0 5 0,
  .natStore 0 7, .natConst 6 6, .natMul 6 1 6, .natSub 2 3 6] ++ patch 0 ++ patch 2 ++ patch 4 ++ patch 5 ++
  patch 6 ++ patch 7
def bootEL : List Instr := [.natCopy 30 5, .natConst 1 1, .natConst 2 0, .natLoad 3 30, .natAdd 31 30 1,
  .natLoad 4 31, .natAdd 31 31 1, .natLoad 5 31, .natAdd 31 31 1, .natLoad 6 31, .natAdd 16 31 1,
  .natMul 8 3 4, .natAdd 7 8 3, .natAdd 11 3 3, .natAdd 11 11 4, .natAdd 11 11 8, .natAdd 18 11 6,
  .natAdd 18 18 6, .natAdd 18 18 1, .natConst 9 64, .natAdd 9 9 7, .natAdd 9 9 18, .natAdd 17 16 6,
  .natAdd 10 17 6, .natAdd 19 9 18]
def bootCmd : Cmd := .seq (block (List.replicate 64 (.natAdd 3 3 1))) (.seq (block bootBL)
  (.seq (.loop 0 6 bootLoopBody) (.seq (block bootDL) (block bootEL))))
lemma stageB (s : Mem) (L K : ℕ) (hk : 1 ≤ K) (h1 : s.nat 1 = K) (h3 : s.nat 3 = L + 64 * K) :
    let t := execList bootBL s
    t.nat 5 = L + 70*K + 64 ∧ t.nat 6 = L + 70*K + 64 + L + 4 ∧ t.nat 0 = L + 70*K+64 ∧ t.nat 4 = 1 ∧
    t.nat 3 = L + 70 * K ∧ t.nat 1 = K ∧
    t.nat (L + 64*K) = s.nat 0 ∧ t.nat (L + 65*K) = s.nat 2 ∧ t.nat (L+66*K) = s.nat 4 ∧
    t.nat (L+67*K) = s.nat 5 ∧ t.nat (L+68*K) = s.nat 6 ∧ t.nat (L+69*K) = s.nat 7 ∧
    (∀ r, r ≠ 0 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r < L + 64*K → t.nat r = s.nat r) ∧
    t.real = s.real := by
  intro t
  simp (disch := omega) only [t, bootBL, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1, h3]
  refine ⟨by omega, by omega, by omega, trivial, by omega, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, ?_, by simp [Mem.N]⟩
  intro r a b c d e f g hlt
  simp (disch := omega) only [Function.update_of_ne]
lemma stageLoop (u0 : Mem) (H L : ℕ) (hH : L + 4 ≤ H) (h64 : 64 ≤ H) (h0 : u0.nat 0 = H) (h4 : u0.nat 4 = 1)
    (h5 : u0.nat 5 = H) (h6 : u0.nat 6 = H + L + 4) :
    ∃ u, Ev (.loop 0 6 bootLoopBody) u0 u ((L+4)*6+1) ∧
      (∀ r, r ≠ 0 → r ≠ 2 → r ≠ 7 → r < H → u.nat r = u0.nat r) ∧
      (∀ x, x < L + 4 → x ≠ 0 → x ≠ 2 → x ≠ 7 → u.nat (H + x) = u0.nat x) ∧
      u.nat 5 = H ∧ u.nat 4 = 1 ∧ u.real = u0.real := by
  obtain ⟨u, eu, -, h4', h5', hfr, hcp, hre⟩ := Ev.forLoop (c := 0) (j := 6) (body := bootLoopBody)
    (N := H + L + 4) (K := 4)
    (fun n u => H ≤ n ∧ u.nat 4 = 1 ∧ u.nat 5 = H ∧ (∀ r, r ≠ 0 → r ≠ 2 → r ≠ 7 → r < H → u.nat r = u0.nat r) ∧
      (∀ x, x < n - H → x ≠ 0 → x ≠ 2 → x ≠ 7 → u.nat (H + x) = u0.nat x) ∧ u.real = u0.real)
    (by
      intro n hn u ⟨hnH, h4', h5', hfr, hcp, hre⟩ hc hj
      refine ⟨execList [.natSub 2 0 5, .natLoad 7 2, .natStore 0 7, .natAdd 0 0 4] u,
        Ev.blk (by decide) u, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', hc, h5', h4']
      · simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', hc, h5', h4']
      · intro r a b c hr
        simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', hc, h5', h4']
        exact hfr r a b c hr
      · intro x hx a b c
        simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', hc, h5', h4']
        by_cases hxn : x = n - H
        · subst hxn
          rw [upd_eq' (by omega)]
          simp (disch := omega) only [Function.update_of_ne]
          exact hfr _ a b c (by omega)
        · simp (disch := omega) only [Function.update_of_ne]
          exact hcp x (by omega) a b c
      · simp [execList, exec, hre]
      · simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', hc, h5', h4']
      · simp (disch := omega) only [execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', hc, h5', h4', hj])
    H (by omega) u0 ⟨le_rfl, h4, h5, fun r _ _ _ _ => rfl, fun x hx => absurd hx (by omega), rfl⟩ h0 h6
  refine ⟨u, Ev.mono eu (by omega), hfr, fun x hx => hcp x (by omega), h5', h4', hre⟩
lemma execList_append (l1 l2 : List Instr) (s : Mem) :
    execList (l1 ++ l2) s = execList l2 (execList l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons i l ih => exact ih _
def bootDpre : List Instr := [.natConst 6 70, .natMul 6 1 6, .natSub 7 3 6, .natConst 0 3, .natAdd 0 5 0,
  .natStore 0 7, .natConst 6 6, .natMul 6 1 6, .natSub 2 3 6]
lemma patch_nat (w : Mem) (s A H K : ℕ) (h2 : w.nat 2 = A) (h5 : w.nat 5 = H) (h1 : w.nat 1 = K)
    (hH : 64 ≤ H) (hA : 64 ≤ A) (hs : s < 8) :
    execList (patch s) w = ⟨Function.update (Function.update (Function.update (Function.update w.nat 7 (w.nat A))
      0 (H+s)) (H+s) (w.nat A)) 2 (A+K), w.real⟩ := by
  simp (disch := omega) only [patch, execList, exec, Mem.N, Function.update_of_ne, upd_eq', h1, h2, h5,
    Function.update_idem]
lemma patch_prop (w : Mem) (s A H K : ℕ) (h2 : w.nat 2 = A) (h5 : w.nat 5 = H) (h1 : w.nat 1 = K)
    (hH : 64 ≤ H) (hs : s < 8) :
    (execList (patch s) w).nat 2 = A + K ∧ (execList (patch s) w).nat 5 = H ∧
    (execList (patch s) w).nat 1 = K ∧ (execList (patch s) w).nat (H+s) = w.nat A ∧
    (∀ r, r ≠ 0 → r ≠ 2 → r ≠ 7 → r ≠ H + s → (execList (patch s) w).nat r = w.nat r) ∧
    (execList (patch s) w).real = w.real := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro r x0 x2 x7 xs
  all_goals try simp (disch := omega) only [patch, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1,
    h2, h5]
  rfl
set_option maxHeartbeats 1600000 in
lemma stageD (w : Mem) (L K H a0 a2 a4 a5 a6 a7 : ℕ) (hk : 1 ≤ K) (hH : H = L + 70*K + 64)
    (h1 : w.nat 1 = K) (h3 : w.nat 3 = L + 70*K) (h5 : w.nat 5 = H)
    (s0 : w.nat (L+64*K) = a0) (s2 : w.nat (L+65*K) = a2) (s4 : w.nat (L+66*K) = a4)
    (s5 : w.nat (L+67*K) = a5) (s6 : w.nat (L+68*K) = a6) (s7 : w.nat (L+69*K) = a7) :
    let t := execList bootDL w
    t.nat H = a0 ∧ t.nat (H+2) = a2 ∧ t.nat (H+3) = L ∧ t.nat (H+4) = a4 ∧ t.nat (H+5) = a5 ∧
    t.nat (H+6) = a6 ∧ t.nat (H+7) = a7 ∧ t.nat 5 = H ∧ t.nat 1 = K ∧
    (∀ r, r ≠ 0 → r ≠ 2 → r ≠ 6 → r ≠ 7 → (r < H ∨ H + 8 ≤ r ∨ r = H + 1) → t.nat r = w.nat r) ∧
    t.real = w.real := by
  intro t
  have hD : bootDL = bootDpre ++ patch 0 ++ patch 2 ++ patch 4 ++ patch 5 ++ patch 6 ++ patch 7 := rfl
  set w1 := execList bootDpre w with hw1
  have e0 : L + 70 * K - K * 6 = L + 64 * K := by omega
  have e6 : L + 70 * K - K * 70 = L := by omega
  have q2 : w1.nat 2 = L + 64*K := by
    simp (disch := omega) only [hw1, bootDpre, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1, h3,
      h5, e0, e6]
  have q5 : w1.nat 5 = H := by
    simp (disch := omega) only [hw1, bootDpre, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1, h3,
      h5, e0, e6]
  have q1 : w1.nat 1 = K := by
    simp (disch := omega) only [hw1, bootDpre, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1, h3,
      h5, e0, e6]
  have q3 : w1.nat (H+3) = L := by
    simp (disch := omega) only [hw1, bootDpre, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1, h3,
      h5, e0, e6]
  have qf : ∀ r, r ≠ 0 → r ≠ 2 → r ≠ 6 → r ≠ 7 → r ≠ H + 3 → w1.nat r = w.nat r := by
    intro r a b c d e
    simp (disch := omega) only [hw1, bootDpre, execList, exec, Mem.N_nat, Function.update_of_ne, upd_eq', h1, h3,
      h5, e0, e6]
  have qr : w1.real = w.real := by simp [hw1, bootDpre, execList, exec]
  have hH64 : 64 ≤ H := by omega
  have t0 : w1.nat (L+64*K) = a0 := by
    rw [qf (L+64*K) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s0
  have t2 : w1.nat (L+64*K+K) = a2 := by
    rw [qf (L+64*K+K) (by omega) (by omega) (by omega) (by omega) (by omega), show L+64*K+K = L+65*K by ring]; exact s2
  have t4 : w1.nat (L+64*K+K+K) = a4 := by
    rw [qf (L+64*K+K+K) (by omega) (by omega) (by omega) (by omega) (by omega), show L+64*K+K+K = L+66*K by ring]; exact s4
  have t5 : w1.nat (L+64*K+K+K+K) = a5 := by
    rw [qf (L+64*K+K+K+K) (by omega) (by omega) (by omega) (by omega) (by omega), show L+64*K+K+K+K = L+67*K by ring]; exact s5
  have t6 : w1.nat (L+64*K+K+K+K+K) = a6 := by
    rw [qf (L+64*K+K+K+K+K) (by omega) (by omega) (by omega) (by omega) (by omega), show L+64*K+K+K+K+K = L+68*K by ring]
    exact s6
  have t7 : w1.nat (L+64*K+K+K+K+K+K) = a7 := by
    rw [qf (L+64*K+K+K+K+K+K) (by omega) (by omega) (by omega) (by omega) (by omega), show L+64*K+K+K+K+K+K = L+69*K by ring]
    exact s7
  simp only [t, hD, execList_append]
  rw [← hw1]
  clear_value w1
  obtain ⟨a1, a2', a3, a4', a5', a6'⟩ := patch_prop w1 0 _ H K q2 q5 q1 hH64 (by clear * - hH hk; omega)
  generalize execList (patch 0) w1 = w2 at a1 a2' a3 a4' a5' a6'
  rw [Nat.add_zero] at a4' a5'
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := patch_prop w2 2 _ H K a1 a2' a3 hH64 (by clear * - hH hk; omega)
  generalize execList (patch 2) w2 = w3 at b1 b2 b3 b4 b5 b6
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := patch_prop w3 4 _ H K b1 b2 b3 hH64 (by clear * - hH hk; omega)
  generalize execList (patch 4) w3 = w4 at c1 c2 c3 c4 c5 c6
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := patch_prop w4 5 _ H K c1 c2 c3 hH64 (by clear * - hH hk; omega)
  generalize execList (patch 5) w4 = w5 at d1 d2 d3 d4 d5 d6
  obtain ⟨e1, e2, e3, e4, e5, e6'⟩ := patch_prop w5 6 _ H K d1 d2 d3 hH64 (by clear * - hH hk; omega)
  generalize execList (patch 6) w5 = w6 at e1 e2 e3 e4 e5 e6'
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := patch_prop w6 7 _ H K e1 e2 e3 hH64 (by clear * - hH hk; omega)
  generalize execList (patch 7) w6 = w7 at g1 g2 g3 g4 g5 g6
  have fr : ∀ r, r ≠ 0 → r ≠ 2 → r ≠ 7 → r ≠ H → r ≠ H+2 → r ≠ H+4 → r ≠ H+5 → r ≠ H+6 → r ≠ H+7 →
      w7.nat r = w1.nat r := by
    intro r x0 x2 x7 y0 y2 y4 y5 y6 y7
    rw [g5 r x0 x2 x7 y7, e5 r x0 x2 x7 y6, d5 r x0 x2 x7 y5, c5 r x0 x2 x7 y4, b5 r x0 x2 x7 y2,
      a5' r x0 x2 x7 y0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, g2, g3, ?_, by rw [g6, e6', d6, c6, b6, a6', qr]⟩
  · rw [g5 H (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      e5 H (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      d5 H (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      c5 H (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      b5 H (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      a4']
    exact t0
  · rw [g5 (H+2) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      e5 (H+2) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      d5 (H+2) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      c5 (H+2) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      b4,
      a5' (L+64*K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega)]
    exact t2
  · rw [fr (H+3) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega)]
    exact q3
  · rw [g5 (H+4) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      e5 (H+4) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      d5 (H+4) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      c4,
      b5 (L+64*K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      a5' (L+64*K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega)]
    exact t4
  · rw [g5 (H+5) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      e5 (H+5) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      d4,
      c5 (L+64*K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      b5 (L+64*K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      a5' (L+64*K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega)]
    exact t5
  · rw [g5 (H+6) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      e4,
      d5 (L+64*K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      c5 (L+64*K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      b5 (L+64*K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      a5' (L+64*K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega)]
    exact t6
  · rw [g4,
      e5 (L+64*K+K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      d5 (L+64*K+K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      c5 (L+64*K+K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      b5 (L+64*K+K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega),
      a5' (L+64*K+K+K+K+K+K) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega) (by clear * - hH hk; omega)]
    exact t7
  · intro r x0 x2 x6 x7 hr
    rw [fr r x0 x2 x7 (by clear * - hH hr; omega) (by clear * - hH hr; omega) (by clear * - hH hr; omega)
      (by clear * - hH hr; omega) (by clear * - hH hr; omega) (by clear * - hH hr; omega)]
    by_cases hr3 : r = H + 3
    · exfalso; clear * - hH hr hr3; omega
    · exact qf r x0 x2 x6 x7 hr3
lemma stageE (w : Mem) (H m K J L : ℕ) (hH : 64 ≤ H) (h5 : w.nat 5 = H) (h0 : w.nat H = m)
    (h1 : w.nat (H+1) = K) (h2 : w.nat (H+2) = J) (h3 : w.nat (H+3) = L) :
    let t := execList bootEL w
    t.nat 1 = 1 ∧ t.nat 2 = 0 ∧ t.nat 3 = m ∧ t.nat 4 = K ∧ t.nat 5 = J ∧ t.nat 6 = L ∧
    t.nat 7 = m*K+m ∧ t.nat 8 = m*K ∧ t.nat 11 = 2*m+K+m*K ∧ t.nat 18 = (2*m+K+m*K) + 2*L + 1 ∧
    t.nat 9 = 64 + (m*K+m) + ((2*m+K+m*K) + 2*L + 1) ∧ t.nat 16 = H + 4 ∧ t.nat 17 = H + 4 + L ∧
    t.nat 10 = H + 4 + L + L ∧ t.nat 19 = 64 + (m*K+m) + ((2*m+K+m*K) + 2*L + 1) + ((2*m+K+m*K) + 2*L + 1) ∧
    (∀ r, 32 ≤ r → t.nat r = w.nat r) ∧ t.real = w.real := by
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro r hr
  all_goals try simp (disch := omega) only [t, bootEL, execList, exec, Mem.N_nat, Function.update_of_ne,
    upd_eq', h5, h0, h1, h2, h3, Nat.reduceEqDiff, ite_true, ite_false, Function.update_self]
  all_goals try ring
  all_goals rfl
set_option maxHeartbeats 1600000 in
theorem boot_spec (s0 : Mem) (m K J L : ℕ) (ty : ℕ → ℕ) (hk : 1 ≤ K) (h0 : s0.nat 0 = m) (h1 : s0.nat 1 = K)
    (h2 : s0.nat 2 = J) (h3 : s0.nat 3 = L) (hty : ∀ l < L, s0.nat (4+l) = ty l) :
    ∃ t, Ev bootCmd s0 t (6*L + 200) ∧
    t.nat 1 = 1 ∧ t.nat 2 = 0 ∧ t.nat 3 = m ∧ t.nat 4 = K ∧ t.nat 5 = J ∧ t.nat 6 = L ∧
    t.nat 7 = m*K+m ∧ t.nat 8 = m*K ∧ t.nat 11 = 2*m+K+m*K ∧ t.nat 18 = (2*m+K+m*K) + 2*L + 1 ∧
    t.nat 9 = 64 + (m*K+m) + ((2*m+K+m*K) + 2*L + 1) ∧ t.nat 16 = L + 70*K + 68 ∧
    t.nat 17 = L + 70*K + 68 + L ∧ t.nat 10 = L + 70*K + 68 + L + L ∧
    t.nat 19 = 64 + (m*K+m) + ((2*m+K+m*K) + 2*L + 1) + ((2*m+K+m*K) + 2*L + 1) ∧
    (∀ l < L, t.nat (L + 70*K + 68 + l) = ty l) ∧ t.real = s0.real := by
  set H := L + 70*K + 64 with hH
  have eA := Ev.block (l := List.replicate 64 (.natAdd 3 3 1))
    (by intro ins h; rw [List.mem_replicate] at h; rw [h.2]; trivial) s0
  rw [exec_rep] at eA
  set sA : Mem := ⟨Function.update s0.nat 3 (s0.nat 3 + 64 * s0.nat 1), s0.real⟩ with hsA
  have hA1 : sA.nat 1 = K := by simp [hsA, h1]
  have hA3 : sA.nat 3 = L + 64*K := by simp [hsA, h1, h3]
  have hAf : ∀ r, r ≠ 3 → sA.nat r = s0.nat r := fun r hr => by simp [hsA, hr]
  obtain ⟨b5, b6, b0, b4, b3, b1, bs0, bs2, bs4, bs5, bs6, bs7, bfr, bre⟩ := stageB sA L K hk hA1 hA3
  have eB := Ev.blk (l := bootBL) (by decide) sA
  set sB := execList bootBL sA with hsB
  clear_value sB
  obtain ⟨sC, eC, cfr, ccp, c5, c4, cre⟩ := stageLoop sB H L (by omega) (by omega) (by rw [b0]) b4
    (by rw [b5]) (by rw [b6])
  have w1 : sC.nat 1 = K := by rw [cfr 1 (by omega) (by omega) (by omega) (by omega), b1]
  have w3 : sC.nat 3 = L + 70*K := by rw [cfr 3 (by omega) (by omega) (by omega) (by omega), b3]
  have hslot : ∀ r, L + 64*K ≤ r → r < H → sC.nat r = sB.nat r := fun r h h' =>
    cfr r (by omega) (by omega) (by omega) h'
  obtain ⟨d0, d2, d3, d4, d5', d6, d7, d5, d1, dfr, dre⟩ := stageD sC L K H (s0.nat 0) (s0.nat 2) (sA.nat 4)
    (sA.nat 5) (sA.nat 6) (sA.nat 7) hk hH w1 w3 c5
    (by rw [hslot _ (by omega) (by omega), bs0, hAf 0 (by omega)])
    (by rw [hslot _ (by omega) (by omega), bs2, hAf 2 (by omega)])
    (by rw [hslot _ (by omega) (by omega), bs4])
    (by rw [hslot _ (by omega) (by omega), bs5])
    (by rw [hslot _ (by omega) (by omega), bs6])
    (by rw [hslot _ (by omega) (by omega), bs7])
  have eD := Ev.blk (l := bootDL) (by decide) sC
  set sD := execList bootDL sC with hsD
  clear_value sD
  have hreg : ∀ x, x < L + 4 → sD.nat (H + x) = s0.nat x := by
    intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ (4 ≤ x ∧ x < 8) ∨ 8 ≤ x by omega) with
      hx0 | hx1 | hx2 | hx3 | hx4 | hx8
    · subst hx0; simpa using d0
    · subst hx1
      rw [dfr _ (by omega) (by omega) (by omega) (by omega) (by omega),
        ccp 1 hx (by omega) (by omega) (by omega), b1, h1]
    · subst hx2; exact d2
    · subst hx3; rw [d3, h3]
    · obtain ⟨hx4, hx8⟩ := hx4
      rcases (show x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega) with h | h | h | h <;> subst h
      · rw [d4, hAf 4 (by omega)]
      · rw [d5', hAf 5 (by omega)]
      · rw [d6, hAf 6 (by omega)]
      · rw [d7, hAf 7 (by omega)]
    · rw [dfr _ (by omega) (by omega) (by omega) (by omega) (by omega),
        ccp x hx (by omega) (by omega) (by omega),
        bfr x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hAf x (by omega)]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e11, e18, e9, e16, e17, e10, e19, efr, ere⟩ :=
    stageE sD H m K J L (by omega) d5 (by simpa [h0] using hreg 0 (by omega))
      (by rw [hreg 1 (by omega), h1]) (by rw [hreg 2 (by omega), h2]) (by rw [hreg 3 (by omega), h3])
  have eE := Ev.blk (l := bootEL) (by decide) sD
  refine ⟨execList bootEL sD, Ev.mono (Ev.seq eA (Ev.seq eB (Ev.seq eC (Ev.seq eD eE)))) ?_,
    e1, e2, e3, e4, e5, e6, e7, e8, e11, e18, e9, by rw [e16], by rw [e17], by rw [e10], e19, ?_, ?_⟩
  · simp [bootBL, bootDL, bootEL, patch]; omega
  · intro l hl
    rw [efr _ (by omega), show L + 70*K + 68 + l = H + (4 + l) by omega, hreg _ (by omega), hty l hl]
  · rw [ere, dre, cre, bre]
end SBMRam


