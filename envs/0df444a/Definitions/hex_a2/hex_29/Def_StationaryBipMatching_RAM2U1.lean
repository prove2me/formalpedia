-- Prove2me | Definitions.hex_a2.hex_29.Def_StationaryBipMatching_RAM2U1
-- name    : StationaryBipMatching_RAM2U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:06:24.550122+00:00
-- url     : https://prove2.me/theorems/a229906e-97a6-5c09-ad9d-cd6e000f8100
-- title:
--   Selection program library I (VWHC test, Balanced Greedy scans)
-- statement:
--   This is a library unit for the real-RAM implementation of the selection step of Theorem 1.1 (Balanced Greedy versus Correlated Proposals). It supports the theorem `StationaryBipMatching.selection_implementation`.
--
--   It contains two parts.
--
--   1. **A finite characterisation of the Balanced Greedy quantities.** For an arriving online type $j$, the candidate reference rewards are $\{r_{c,j} : c < m\} \cup \{0\}$. The type $j$ is hard exactly when some candidate passes the band test of Definition 3.3. The reference reward $\mathrm{ref}_j$ is the smallest passing candidate. The VWHC test of Definition 3.4 becomes
--   $$\sum_{j\ \text{not hard}} \mathrm{LPGain}_{\{j\}} < \varepsilon \sum_{j} \mathrm{LPGain}_{\{j\}}.$$
--   The unit also shows that the two scans of `greedyTopBot` are first-index searches.
--
--   2. **Real-RAM commands and their big-step specifications**, built on the command calculus of `Def_StationaryBipMatching_RAMU1`:
--      - a candidate test that computes the band sums;
--      - the VWHC flag;
--      - the reference-reward loop;
--      - the TOP and BOT scans of Balanced Greedy.
--
--      Each specification states the exact output and the registers the command preserves, together with an explicit step bound.
--
--   **Formalization Note.** All constants are rational `realConst` instructions with the parameter $q$ hardcoded. Division follows Lean's convention $x/0 = 0$, which matches `pOn`.
-- source:
--   Improved Approximations for Stationary Bipartite Matching, Definitions 3.3-3.4, Algorithm 2 (Balanced Greedy)

import Definitions.hex_b4.hex_a3.Def_StationaryBipMatching_RAMU1
import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy
import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals
open Finset
open scoped Classical
namespace SBMRam2
open StationaryBipMatching
variable {m k : ℕ}
noncomputable def cv (M : Market m k) (j : Fin k) (c : ℕ) : ℝ :=
  if h : c < m then M.reward ⟨c, h⟩ j else 0
def Pass (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) (r : ℝ) : Prop :=
  M.lpGainBand x j r (r * (1 + ε)) ≥ (1 - ε) * M.lpGainSet x {j} ∧
    ∑ i ∈ Finset.univ.filter (fun i => r ≤ M.reward i j ∧ M.reward i j ≤ r * (1 + ε) ∧
        1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j ≥ 1 - 2 * ε'
lemma cv_nonneg (M : Market m k) (j : Fin k) (c : ℕ) : 0 ≤ cv M j c := by
  unfold cv; split_ifs
  · exact M.reward_nonneg _ _
  · exact le_rfl
lemma mem_bgCands (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) (r : ℝ) :
    r ∈ M.bgCands x ε ε' j ↔ (∃ c ≤ m, cv M j c = r) ∧ Pass M x ε ε' j r := by
  unfold Market.bgCands
  rw [Finset.mem_filter]
  apply and_congr _ Iff.rfl
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨i, -, rfl⟩)
    · exact ⟨m, le_rfl, by simp [cv]⟩
    · exact ⟨i.val, i.isLt.le, by simp [cv]⟩
  · rintro ⟨c, hc, rfl⟩
    unfold cv
    split_ifs with h
    · exact Or.inr ⟨⟨c, h⟩, Finset.mem_univ _, rfl⟩
    · exact Or.inl rfl
lemma hard_cands (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x) (ε ε' : ℝ) (hε : 0 < ε)
    (j : Fin k) (hj : M.IsHard x ε ε' j) : (M.bgCands x ε ε' j).Nonempty := by
  classical
  obtain ⟨rj, hrj0, hband, hprob⟩ := hj
  set F := univ.filter (fun i => rj ≤ M.reward i j ∧ M.reward i j ≤ rj * (1 + ε)) with hF
  have tnn1 : ∀ i, 0 ≤ x.edge i j * M.reward i j :=
    fun i => mul_nonneg (hx.1.2.2.1 i j) (M.reward_nonneg i j)
  have tnn2 : ∀ i, 0 ≤ x.edge i j / M.onRate j :=
    fun i => div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le
  by_cases hFn : F.Nonempty
  · have hIm : (F.image (fun i => M.reward i j)).Nonempty := hFn.image _
    set r' := (F.image (fun i => M.reward i j)).min' hIm with hr'
    obtain ⟨i0, hi0, hi0r⟩ := Finset.mem_image.mp (Finset.min'_mem _ hIm)
    have hi0F := (Finset.mem_filter.mp hi0).2
    have hr'ge : rj ≤ r' := by rw [hr', ← hi0r]; exact hi0F.1
    have hmin : ∀ i ∈ F, r' ≤ M.reward i j := fun i hi =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    have hsub : ∀ i ∈ F, r' ≤ M.reward i j ∧ M.reward i j ≤ r' * (1 + ε) := by
      intro i hi
      refine ⟨hmin i hi, (Finset.mem_filter.mp hi).2.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right hr'ge (by linarith)
    refine ⟨r', ?_⟩
    unfold Market.bgCands
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      rw [hr', ← hi0r]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · refine hband.trans ?_
      unfold Market.lpGainBand
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i hi⟩
      · intro i _ _; exact tnn1 i
    · refine le_trans hprob ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hi
        have := hsub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.1, this.2, h3⟩
      · intro i _ _; exact tnn2 i
  · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFn
    have hb0 : M.lpGainBand x j rj (rj * (1 + ε)) = 0 := by
      unfold Market.lpGainBand; rw [← hF, hFe, Finset.sum_empty]
    have hp0 : ∑ i ∈ univ.filter (fun i => rj ≤ M.reward i j ∧ M.reward i j ≤ rj * (1 + ε) ∧
        1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.mp hi
      have : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      rw [hFe] at this; simp at this
    refine ⟨0, ?_⟩
    unfold Market.bgCands
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [hb0] at hband
      refine hband.trans ?_
      unfold Market.lpGainBand
      exact Finset.sum_nonneg (fun i _ => tnn1 i)
    · rw [hp0] at hprob
      refine hprob.trans ?_
      exact Finset.sum_nonneg (fun i _ => tnn2 i)
lemma hard_iff (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x) (ε ε' : ℝ) (hε : 0 < ε)
    (j : Fin k) : M.IsHard x ε ε' j ↔ ∃ c ≤ m, Pass M x ε ε' j (cv M j c) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := hard_cands M x hx ε ε' hε j h
    obtain ⟨⟨c, hc, rfl⟩, hp⟩ := (mem_bgCands M x ε ε' j r).mp hr
    exact ⟨c, hc, hp⟩
  · rintro ⟨c, -, hp⟩
    exact ⟨cv M j c, cv_nonneg M j c, hp.1, hp.2⟩
lemma vwhc_iff (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x) (ε ε' : ℝ) (hε : 0 < ε) :
    M.IsVWHC x ε ε' ↔
      ∑ j ∈ univ.filter (fun j => ¬ ∃ c ≤ m, Pass M x ε ε' j (cv M j c)), M.lpGainSet x {j} <
        ε * ∑ j, M.lpGainSet x {j} := by
  classical
  unfold Market.IsVWHC
  have h1 : M.lpGainSet x (univ \ M.hardSet x ε ε') =
      ∑ j ∈ univ.filter (fun j => ¬ ∃ c ≤ m, Pass M x ε ε' j (cv M j c)), M.lpGainSet x {j} := by
    unfold Market.lpGainSet Market.hardSet
    simp only [Finset.sum_singleton]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp [hard_iff M x hx ε ε' hε j]
  have h2 : M.lpGainSet x univ = ∑ j, M.lpGainSet x {j} := by
    unfold Market.lpGainSet; simp
  rw [h1, h2]
lemma bgRef_eq_some (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) (c0 : ℕ) (hc0 : c0 ≤ m)
    (hp0 : Pass M x ε ε' j (cv M j c0))
    (hmin : ∀ c ≤ m, Pass M x ε ε' j (cv M j c) → cv M j c0 ≤ cv M j c) :
    M.bgRef x ε ε' j = some (cv M j c0) := by
  have hmem : cv M j c0 ∈ M.bgCands x ε ε' j := (mem_bgCands M x ε ε' j _).mpr ⟨⟨c0, hc0, rfl⟩, hp0⟩
  have hne : (M.bgCands x ε ε' j).Nonempty := ⟨_, hmem⟩
  unfold Market.bgRef
  rw [dif_pos hne]
  congr 1
  apply le_antisymm (Finset.min'_le _ _ hmem)
  apply Finset.le_min'
  intro r hr
  obtain ⟨⟨c, hc, rfl⟩, hp⟩ := (mem_bgCands M x ε ε' j r).mp hr
  exact hmin c hc hp
lemma bgRef_eq_none (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k)
    (h : ∀ c ≤ m, ¬ Pass M x ε ε' j (cv M j c)) : M.bgRef x ε ε' j = none := by
  have hne : ¬ (M.bgCands x ε ε' j).Nonempty := by
    rintro ⟨r, hr⟩
    obtain ⟨⟨c, hc, rfl⟩, hp⟩ := (mem_bgCands M x ε ε' j r).mp hr
    exact h c hc hp
  unfold Market.bgRef
  rw [dif_neg hne]
lemma sum_step (n : ℕ) (hn : n < m) (P : Fin m → Prop) [DecidablePred P] (f : Fin m → ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val < n + 1 ∧ P i), f i =
      ∑ i ∈ univ.filter (fun i : Fin m => i.val < n ∧ P i), f i +
        (if P ⟨n, hn⟩ then f ⟨n, hn⟩ else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have : (if P ⟨n, hn⟩ then f ⟨n, hn⟩ else 0) =
      ∑ i : Fin m, if i = ⟨n, hn⟩ then (if P i then f i else 0) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : i.val < n
  · have h2 : i ≠ ⟨n, hn⟩ := fun h => by rw [h] at h1; simp at h1
    simp [h1, h2, show i.val < n + 1 by omega]
  · by_cases h3 : i.val = n
    · have h4 : i = ⟨n, hn⟩ := Fin.ext h3
      subst h4; simp
    · have h2 : i ≠ ⟨n, hn⟩ := fun h => h3 (by rw [h])
      simp [h1, h2, show ¬ i.val < n + 1 by omega]
lemma sum_zero_init (P : Fin m → Prop) [DecidablePred P] (f : Fin m → ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val < 0 ∧ P i), f i = 0 := by
  apply Finset.sum_eq_zero; intro i hi; simp at hi
lemma sum_full (P : Fin m → Prop) [DecidablePred P] (f : Fin m → ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val < m ∧ P i), f i = ∑ i ∈ univ.filter P, f i := by
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i; simp
lemma find_finRange_some {n : ℕ} (Q : Fin n → Prop) [DecidablePred Q] (r : Fin n) (hr : Q r)
    (hmin : ∀ r' : Fin n, r'.val < r.val → ¬ Q r') :
    (List.finRange n).find? (fun r => decide (Q r)) = some r := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hr, r.val, by simp, by simp, fun j hj => ?_⟩
  have hjn : j < n := by omega
  simpa using hmin ⟨j, hjn⟩ hj
lemma find_finRange_none {n : ℕ} (Q : Fin n → Prop) [DecidablePred Q] (h : ∀ r, ¬ Q r) :
    (List.finRange n).find? (fun r => decide (Q r)) = none := by
  rw [List.find?_eq_none]
  intro r _
  simpa using h r
lemma find_some' {n : ℕ} (p : Fin n → Bool) (r : Fin n) (hr : p r = true)
    (hmin : ∀ r' : Fin n, r'.val < r.val → p r' = false) : (List.finRange n).find? p = some r := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hr, r.val, by simp, by simp, fun j hj => ?_⟩
  have hjn : j < n := by omega
  simpa using hmin ⟨j, hjn⟩ hj
lemma find_none' {n : ℕ} (p : Fin n → Bool) (h : ∀ r, p r = false) :
    (List.finRange n).find? p = none := by
  rw [List.find?_eq_none]
  intro r _
  simp [h r]
end SBMRam2
open Finset
open scoped Classical
namespace SBMRam2
open StationaryBipMatching SBMRam
variable {m k : ℕ}
theorem updE {α : Type} {f : ℕ → α} {a b : ℕ} {v : α} (h : a = b) : Function.update f a v b = v := by
  subst h; simp
structure Ctx (M : Market m k) (x : LPSol m k) (HR : ℕ) (s : Mem) : Prop where
  n1 : s.nat 1 = 1
  n2 : s.nat 2 = 0
  n3 : s.nat 3 = m
  n4 : s.nat 4 = k
  n8 : s.nat 8 = m*k
  n9 : s.nat 9 = HR
  hHR : 64 + (m*k+m) ≤ HR
  xe : ∀ (i : Fin m) (j : Fin k), s.real (64 + (i.val*k + j.val)) = x.edge i j
  xa : ∀ i : Fin m, s.real (64 + (m*k + i.val)) = x.abandon i
  mu : ∀ i : Fin m, s.real (HR + (m + i.val)) = M.patience i
  ga : ∀ j : Fin k, s.real (HR + (2*m + j.val)) = M.onRate j
  rew : ∀ (i : Fin m) (j : Fin k), s.real (HR + (2*m + k + (i.val*k + j.val))) = M.reward i j
lemma Ctx.frame {M : Market m k} {x : LPSol m k} {HR : ℕ} {s t : Mem} (h : Ctx M x HR s)
    (hn : ∀ r, (1 ≤ r ∧ r < 38 ∨ 64 ≤ r) → t.nat r = s.nat r)
    (hr : ∀ r, (r < 38 ∨ 64 ≤ r) → t.real r = s.real r) : Ctx M x HR t where
  n1 := by rw [hn 1 (by omega)]; exact h.n1
  n2 := by rw [hn 2 (by omega)]; exact h.n2
  n3 := by rw [hn 3 (by omega)]; exact h.n3
  n4 := by rw [hn 4 (by omega)]; exact h.n4
  n8 := by rw [hn 8 (by omega)]; exact h.n8
  n9 := by rw [hn 9 (by omega)]; exact h.n9
  hHR := h.hHR
  xe i j := by rw [hr _ (by omega)]; exact h.xe i j
  xa i := by rw [hr _ (by omega)]; exact h.xa i
  mu i := by have := h.hHR; rw [hr _ (by omega)]; exact h.mu i
  ga j := by have := h.hHR; rw [hr _ (by omega)]; exact h.ga j
  rew i j := by have := h.hHR; rw [hr _ (by omega)]; exact h.rew i j
lemma ik_lt' (i : Fin m) (j : Fin k) : i.val * k + j.val < m * k := by
  have hi := i.isLt; have hj := j.isLt
  have : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hi
  nlinarith
lemma Ev.blk2 {l : List Instr} (h : ∀ ins ∈ l, Plain ins) (s : Mem) :
    Ev (block l) s (execList l s) l.length := Ev.block h s
def cvC (jr : ℕ) : Cmd := .condN 3 41 (.atom (.realConst 40 0))
  (block [.natMul 49 41 4, .natAdd 49 49 jr, .natAdd 51 9 3, .natAdd 51 51 3, .natAdd 51 51 4,
    .natAdd 51 51 49, .realLoad 40 51])
def candInitL (q : ℚ) : List Instr := [.realConst 41 (1+q), .realMul 42 40 41, .realConst 43 0,
  .realConst 44 0, .realConst 45 0, .realConst 54 (1 - 2*q)]
def loadIL (jr : ℕ) : List Instr := [.natMul 49 45 4, .natAdd 49 49 jr, .natConst 50 64,
  .natAdd 50 50 49, .realLoad 47 50, .natAdd 51 9 3, .natAdd 51 51 3, .natAdd 51 51 4,
  .natAdd 51 51 49, .realLoad 46 51, .realMul 58 46 47, .realAdd 43 43 58]
def inBandL (jr : ℕ) : List Instr := [.realMul 58 47 46, .realAdd 44 44 58,
  .natAdd 52 9 3, .natAdd 52 52 3, .natAdd 52 52 jr, .realLoad 48 52,
  .natConst 53 64, .natAdd 53 53 8, .natAdd 53 53 45, .realLoad 49 53,
  .natAdd 54 9 3, .natAdd 54 54 45, .realLoad 50 54,
  .realDiv 51 47 48, .realDiv 52 49 50, .realDiv 53 51 52]
def inBand (jr : ℕ) : Cmd := .seq (block (inBandL jr)) (.condR 54 53 (.atom (.realAdd 45 45 51)) .skip)
def bandC (jr : ℕ) : Cmd := .condR 40 46 (.condR 46 42 (inBand jr) .skip) .skip
def candLoop (jr : ℕ) : Cmd := forC 45 3 (.seq (block (loadIL jr)) (bandC jr))
def candFinL (q : ℚ) : List Instr :=
  [.natConst 46 0, .realConst 55 (1-q), .realMul 56 55 43, .realConst 57 (1 - 4*q)]
def candFin (q : ℚ) : Cmd :=
  .seq (block (candFinL q)) (.condR 56 44 (.condR 57 45 (.atom (.natConst 46 1)) .skip) .skip)
def candCheck (q : ℚ) (jr : ℕ) : Cmd :=
  .seq (cvC jr) (.seq (block (candInitL q)) (.seq (candLoop jr) (candFin q)))
lemma cvC_spec (M : Market m k) (x : LPSol m k) (HR : ℕ) (jr : ℕ) (hjr : jr < 40) (s : Mem)
    (hc : Ctx M x HR s) (j : Fin k) (c : ℕ) (hj : s.nat jr = j.val) (h41 : s.nat 41 = c) :
    ∃ t, Ev (cvC jr) s t 9 ∧ t.real 40 = cv M j c ∧
      (∀ r, r ≠ 49 → r ≠ 51 → t.nat r = s.nat r) ∧ (∀ r, r ≠ 40 → t.real r = s.real r) := by
  by_cases hmc : s.nat 3 ≤ s.nat 41
  · refine ⟨_, Ev.mono (Ev.yesN hmc (Ev.atom (ins := .realConst 40 0) trivial)) (by norm_num), ?_, ?_, ?_⟩
    · have : ¬ c < m := by rw [← h41, ← hc.n3]; omega
      simp [exec, cv, this]
    · intro r _; simp [exec]
    · intro r hr; simp [exec, Function.update_apply, hr]
  · have hcm : c < m := by rw [← h41, ← hc.n3]; omega
    refine ⟨_, Ev.mono (Ev.noN hmc (Ev.blk2 (l := [.natMul 49 41 4, .natAdd 49 49 jr, .natAdd 51 9 3,
      .natAdd 51 51 3, .natAdd 51 51 4, .natAdd 51 51 49, .realLoad 40 51]) (by simp [Plain]) s)) (by norm_num),
      ?_, ?_, ?_⟩
    · simp (disch := omega) only [execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
        Function.update_self, Function.update_of_ne, updE, hj, h41, hc.n3, hc.n4, hc.n9]
      rw [show HR + m + m + k + (c * k + j.val) = HR + (2*m + k + ((⟨c, hcm⟩ : Fin m).val * k + j.val)) by
        simp; ring, hc.rew]
      simp [cv, hcm]
    · intro r a b; simp [execList, exec, Function.update_apply, a, b]
    · intro r a; simp [execList, exec, Function.update_apply, a]
lemma bandC_spec (jr : ℕ) (hjr : jr < 40) (w : Mem) (HR i j : ℕ) (a b rr xx g xa mu th : ℝ)
    (h45 : w.nat 45 = i) (hj : w.nat jr = j) (h9 : w.nat 9 = HR)
    (h40 : w.real 40 = a) (h42 : w.real 42 = b) (h46 : w.real 46 = rr) (h47 : w.real 47 = xx)
    (h54 : w.real 54 = th)
    (hg : w.real (HR + w.nat 3 + w.nat 3 + j) = g) (hxa : w.real (64 + w.nat 8 + i) = xa)
    (hmu : w.real (HR + w.nat 3 + i) = mu) (hHR : 64 ≤ HR) :
    ∃ t, Ev (bandC jr) w t 23 ∧
      t.real 44 = w.real 44 + (if a ≤ rr ∧ rr ≤ b then xx * rr else 0) ∧
      t.real 45 = w.real 45 + (if a ≤ rr ∧ rr ≤ b ∧ th ≤ (xx / g) / (xa / mu) then xx / g else 0) ∧
      (∀ r, r ≠ 52 → r ≠ 53 → r ≠ 54 → t.nat r = w.nat r) ∧
      (∀ r, r ≠ 44 → r ≠ 45 → (r < 48 ∨ 54 ≤ r) → r ≠ 58 → t.real r = w.real r) := by
  by_cases c1 : w.real 40 ≤ w.real 46
  · by_cases c2 : w.real 46 ≤ w.real 42
    · set w1 := execList (inBandL jr) w with hw1
      have e1 := Ev.blk2 (l := inBandL jr) (by simp [inBandL, Plain]) w
      have hw1n : ∀ r, r ≠ 52 → r ≠ 53 → r ≠ 54 → w1.nat r = w.nat r := fun r x y z => by
        simp [w1, inBandL, execList, exec, Function.update_apply, x, y, z]
      have hw1r : ∀ r, r ≠ 58 → r ≠ 44 → r ≠ 48 → r ≠ 49 → r ≠ 50 → r ≠ 51 → r ≠ 52 → r ≠ 53 →
          w1.real r = w.real r := fun r x1 x2 x3 x4 x5 x6 x7 x8 => by
        simp [w1, inBandL, execList, exec, Function.update_apply, x1, x2, x3, x4, x5, x6, x7, x8]
      have w44 : w1.real 44 = w.real 44 + xx * rr := by
        simp [w1, inBandL, execList, exec, Function.update_apply, h46, h47]
      have w51 : w1.real 51 = xx / g := by
        simp (disch := omega) only [w1, inBandL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
          Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hj, h9]
        rw [h47, hg]
      have w53 : w1.real 53 = (xx / g) / (xa / mu) := by
        simp (disch := omega) only [w1, inBandL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
          Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hj, h9, h45]
        rw [h47, hg, hxa, hmu]
      have w54 : w1.real 54 = th := by rw [hw1r 54 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), h54]
      have w45 : w1.real 45 = w.real 45 := hw1r 45 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [← hw1] at e1
      clear_value w1
      by_cases c3 : w1.real 54 ≤ w1.real 53
      · refine ⟨_, Ev.mono (Ev.yesR c1 (Ev.yesR c2 (Ev.seq e1 (Ev.yesR c3
          (Ev.atom (ins := .realAdd 45 45 51) trivial))))) (by simp [inBandL]), ?_, ?_, ?_, ?_⟩
        · simp only [exec, Mem.R_real]
          rw [Function.update_of_ne (by norm_num), w44]
          rw [if_pos ⟨by rw [← h40, ← h46]; exact c1, by rw [← h46, ← h42]; exact c2⟩]
        · rw [w54, w53] at c3
          simp only [exec, Mem.R_real, Function.update_self, w45, w51]
          rw [if_pos ⟨by rw [← h40, ← h46]; exact c1, by rw [← h46, ← h42]; exact c2, c3⟩]
        · intro r x y z; simp [exec]; exact hw1n r x y z
        · intro r x y z u; simp [exec, Function.update_apply, y]
          rcases z with z | z
          · by_cases r48 : r = 47
            · subst r48; exact hw1r _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega)
            · by_cases r46 : r = 46
              · subst r46; exact hw1r _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega)
              · exact hw1r _ u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hw1r _ u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · refine ⟨_, Ev.mono (Ev.yesR c1 (Ev.yesR c2 (Ev.seq e1 (Ev.noR c3 Ev.skip))))
          (by simp [inBandL]), ?_, ?_, ?_, ?_⟩
        · rw [w44]
          rw [if_pos ⟨by rw [← h40, ← h46]; exact c1, by rw [← h46, ← h42]; exact c2⟩]
        · rw [w54, w53] at c3
          rw [w45, if_neg (fun h => c3 h.2.2), add_zero]
        · exact hw1n
        · intro r x y z u
          rcases z with z | z
          · by_cases r48 : r = 47
            · subst r48; exact hw1r _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega)
            · by_cases r46 : r = 46
              · subst r46; exact hw1r _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega)
              · exact hw1r _ u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hw1r _ u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine ⟨_, Ev.mono (Ev.yesR c1 (Ev.noR c2 Ev.skip)) (by norm_num), ?_, ?_, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl⟩
      · rw [if_neg (fun h => c2 (by rw [h46, h42]; exact h.2)), add_zero]
      · rw [if_neg (fun h => c2 (by rw [h46, h42]; exact h.2.1)), add_zero]
  · refine ⟨_, Ev.mono (Ev.noR c1 Ev.skip) (by norm_num), ?_, ?_, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
    · rw [if_neg (fun h => c1 (by rw [h40, h46]; exact h.1)), add_zero]
    · rw [if_neg (fun h => c1 (by rw [h40, h46]; exact h.1)), add_zero]
lemma loadI_spec (jr : ℕ) (hjr : jr < 40) (M : Market m k) (x : LPSol m k) (HR : ℕ) (w : Mem)
    (hc : Ctx M x HR w) (i : Fin m) (j : Fin k) (h45 : w.nat 45 = i.val) (hj : w.nat jr = j.val) :
    let w1 := execList (loadIL jr) w
    w1.real 47 = x.edge i j ∧ w1.real 46 = M.reward i j ∧
      w1.real 43 = w.real 43 + M.reward i j * x.edge i j ∧
      (∀ r, r ≠ 49 → r ≠ 50 → r ≠ 51 → w1.nat r = w.nat r) ∧
      (∀ r, r ≠ 47 → r ≠ 46 → r ≠ 58 → r ≠ 43 → w1.real r = w.real r) := by
  intro w1
  have hHR := hc.hHR
  have hik := ik_lt' i j
  have a1 : w1.real 47 = x.edge i j := by
    simp (disch := omega) only [w1, loadIL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
      Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hj, h45, hc.n3, hc.n4, hc.n9]
    exact hc.xe i j
  have a2 : w1.real 46 = M.reward i j := by
    simp (disch := omega) only [w1, loadIL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
      Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hj, h45, hc.n3, hc.n4, hc.n9]
    rw [show HR + m + m + k + (i.val * k + j.val) = HR + (2*m + k + (i.val * k + j.val)) by ring]
    exact hc.rew i j
  refine ⟨a1, a2, ?_, ?_, ?_⟩
  · have e : w1.real 43 = w.real 43 + w1.real 46 * w1.real 47 := by
      simp [w1, loadIL, execList, exec, Function.update_apply]
    rw [e, a1, a2]
  · intro r x1 x2 x3; simp [w1, loadIL, execList, exec, Function.update_apply, x1, x2, x3]
  · intro r x1 x2 x3 x4; simp [w1, loadIL, execList, exec, Function.update_apply, x1, x2, x3, x4]
noncomputable def gSum (M : Market m k) (x : LPSol m k) (j : Fin k) (n : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin m => i.val < n ∧ True), M.reward i j * x.edge i j
noncomputable def bSum (M : Market m k) (x : LPSol m k) (j : Fin k) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin m => i.val < n ∧ (a ≤ M.reward i j ∧ M.reward i j ≤ b)),
    x.edge i j * M.reward i j
noncomputable def sSum (M : Market m k) (x : LPSol m k) (j : Fin k) (a b th : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin m => i.val < n ∧
    (a ≤ M.reward i j ∧ M.reward i j ≤ b ∧ th ≤ M.pOn x i j)), x.edge i j / M.onRate j
lemma candLoop_spec (jr : ℕ) (hjr : jr < 40) (M : Market m k) (x : LPSol m k) (HR : ℕ) (s : Mem)
    (hc : Ctx M x HR s) (j : Fin k) (hj : s.nat jr = j.val) (a b th : ℝ) (h40 : s.real 40 = a)
    (h42 : s.real 42 = b) (h54 : s.real 54 = th) (h43 : s.real 43 = 0) (h44 : s.real 44 = 0)
    (h45 : s.real 45 = 0) :
    ∃ t, Ev (candLoop jr) s t (m*38+2) ∧ t.real 43 = gSum M x j m ∧ t.real 44 = bSum M x j a b m ∧
      t.real 45 = sSum M x j a b th m ∧
      (∀ r, r ≠ 45 → (r < 49 ∨ 55 ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, r ≠ 43 → r ≠ 44 → r ≠ 45 → (r < 46 ∨ 54 ≤ r) → r ≠ 58 → t.real r = s.real r) := by
  have hHR := hc.hHR
  obtain ⟨t, e, ⟨tn, tr, t43, t44, t45⟩, -, -, -⟩ := Ev.forC (c := 45) (b := 3) (N := m) (K := 35)
    (body := .seq (block (loadIL jr)) (bandC jr))
    (fun n w => (∀ r, r ≠ 45 → (r < 49 ∨ 55 ≤ r) → w.nat r = s.nat r) ∧
      (∀ r, r ≠ 43 → r ≠ 44 → r ≠ 45 → (r < 46 ∨ 54 ≤ r) → r ≠ 58 → w.real r = s.real r) ∧
      w.real 43 = gSum M x j n ∧ w.real 44 = bSum M x j a b n ∧ w.real 45 = sSum M x j a b th n) s
    (by decide) (by decide) hc.n3 hc.n1
    ⟨fun r h1 _ => by simp [Function.update_apply, h1], fun _ _ _ _ _ _ => rfl,
      by simp [gSum, sum_zero_init, h43], by simp [bSum, sum_zero_init, h44],
      by simp [sSum, sum_zero_init, h45]⟩
    (by
      intro n hn w ⟨wn, wr, w43, w44, w45⟩ hcn hb h1
      have hcw : Ctx M x HR w := hc.frame (fun r hr => wn r (by omega) (by omega))
        (fun r hr => wr r (by omega) (by omega) (by omega) (by omega) (by omega))
      have wj : w.nat jr = j.val := by rw [wn jr (by omega) (by omega)]; exact hj
      obtain ⟨a47, a46, a43, an, ar⟩ := loadI_spec jr hjr M x HR w hcw ⟨n, hn⟩ j hcn wj
      set w1 := execList (loadIL jr) w with hw1
      have e1 := Ev.blk2 (l := loadIL jr) (by simp [loadIL, Plain]) w
      rw [← hw1] at e1
      clear_value w1
      have w1n : ∀ r, r ≠ 45 → (r < 49 ∨ 55 ≤ r) → w1.nat r = s.nat r := fun r x1 x2 => by
        rw [an r (by omega) (by omega) (by omega)]; exact wn r x1 x2
      obtain ⟨t, et, t44, t45, tn, tr⟩ := bandC_spec jr hjr w1 HR n j.val a b (M.reward ⟨n, hn⟩ j)
        (x.edge ⟨n, hn⟩ j) (M.onRate j) (x.abandon ⟨n, hn⟩) (M.patience ⟨n, hn⟩) th
        (by rw [an 45 (by omega) (by omega) (by omega)]; exact hcn)
        (by rw [an jr (by omega) (by omega) (by omega)]; exact wj)
        (by rw [an 9 (by omega) (by omega) (by omega)]; exact hcw.n9)
        (by rw [ar 40 (by omega) (by omega) (by omega) (by omega), wr 40 (by omega) (by omega)
          (by omega) (by omega) (by omega)]; exact h40)
        (by rw [ar 42 (by omega) (by omega) (by omega) (by omega), wr 42 (by omega) (by omega)
          (by omega) (by omega) (by omega)]; exact h42)
        a46 a47
        (by rw [ar 54 (by omega) (by omega) (by omega) (by omega), wr 54 (by omega) (by omega)
          (by omega) (by omega) (by omega)]; exact h54)
        (by rw [an 3 (by omega) (by omega) (by omega), hcw.n3, ar _ (by omega) (by omega) (by omega)
          (by omega), show HR + m + m + j.val = HR + (2*m + j.val) by ring]; exact hcw.ga j)
        (by rw [an 8 (by omega) (by omega) (by omega), hcw.n8, ar _ (by omega) (by omega) (by omega)
          (by omega), show 64 + m*k + n = 64 + (m*k + (⟨n, hn⟩ : Fin m).val) by simp; ring]
            exact hcw.xa ⟨n, hn⟩)
        (by rw [an 3 (by omega) (by omega) (by omega), hcw.n3, ar _ (by omega) (by omega) (by omega)
          (by omega), show HR + m + n = HR + (m + (⟨n, hn⟩ : Fin m).val) by simp; ring]
            exact hcw.mu ⟨n, hn⟩)
        (by omega)
      refine ⟨t, Ev.mono (Ev.seq e1 et) (by simp [loadIL]), ?_, ?_, ?_, ?_⟩
      · rw [tn 45 (by omega) (by omega) (by omega)]; exact (an 45 (by omega) (by omega) (by omega)).trans hcn
      · rw [tn 3 (by omega) (by omega) (by omega), an 3 (by omega) (by omega) (by omega)]; exact hb
      · rw [tn 1 (by omega) (by omega) (by omega), an 1 (by omega) (by omega) (by omega)]; exact h1
      · refine ⟨fun r x1 x2 => ?_, fun r x1 x2 x3 x4 x5 => ?_, ?_, ?_, ?_⟩
        · simp only [Mem.N_nat, Function.update_apply, x1, if_false]
          rw [tn r (by omega) (by omega) (by omega)]; exact w1n r x1 x2
        · simp only [Mem.N_real]
          rw [tr r x2 x3 (by omega) x5, ar r (by omega) (by omega) x5 x1]
          exact wr r x1 x2 x3 x4 x5
        · simp only [Mem.N_real]
          rw [tr 43 (by omega) (by omega) (by omega) (by omega), a43, w43]
          unfold gSum; rw [sum_step n hn]; simp
        · simp only [Mem.N_real]
          rw [t44, ar 44 (by omega) (by omega) (by omega) (by omega), w44]
          unfold bSum; rw [sum_step n hn]
        · simp only [Mem.N_real]
          rw [t45, ar 45 (by omega) (by omega) (by omega) (by omega), w45]
          unfold sSum; rw [sum_step n hn]
          rfl)
  exact ⟨t, Ev.mono e (by ring_nf; omega), t43, t44, t45, tn, tr⟩
lemma pass_iff_sums (M : Market m k) (x : LPSol m k) (q : ℚ) (j : Fin k) (r : ℝ) :
    Pass M x (q : ℝ) (2 * (q : ℝ)) j r ↔
      ((1 - q : ℚ) : ℝ) * gSum M x j m ≤ bSum M x j r (r * ((1 + q : ℚ) : ℝ)) m ∧
        ((1 - 4 * q : ℚ) : ℝ) ≤ sSum M x j r (r * ((1 + q : ℚ) : ℝ)) ((1 - 2 * q : ℚ) : ℝ) m := by
  unfold Pass gSum bSum sSum
  rw [sum_full, sum_full, sum_full]
  push_cast
  have hg : M.lpGainSet x {j} = ∑ i ∈ univ.filter (fun _ : Fin m => True), M.reward i j * x.edge i j := by
    simp [Market.lpGainSet]
  rw [hg]
  unfold Market.lpGainBand
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
lemma candFin_spec (q : ℚ) (s : Mem) :
    ∃ t, Ev (candFin q) s t 9 ∧
      (t.nat 46 = 1 ↔ ((1 - q : ℚ) : ℝ) * s.real 43 ≤ s.real 44 ∧ ((1 - 4 * q : ℚ) : ℝ) ≤ s.real 45) ∧
      t.nat 46 ≤ 1 ∧ (∀ r, r ≠ 46 → t.nat r = s.nat r) ∧
      (∀ r, r ≠ 55 → r ≠ 56 → r ≠ 57 → t.real r = s.real r) := by
  set w := execList (candFinL q) s with hw
  have e1 := Ev.blk2 (l := candFinL q) (by simp [candFinL, Plain]) s
  have w56 : w.real 56 = ((1 - q : ℚ) : ℝ) * s.real 43 := by simp [w, candFinL, execList, exec]
  have w57 : w.real 57 = ((1 - 4 * q : ℚ) : ℝ) := by simp [w, candFinL, execList, exec]
  have w44 : w.real 44 = s.real 44 := by simp [w, candFinL, execList, exec, Function.update_apply]
  have w45 : w.real 45 = s.real 45 := by simp [w, candFinL, execList, exec, Function.update_apply]
  have w46 : w.nat 46 = 0 := by simp [w, candFinL, execList, exec]
  have wn : ∀ r, r ≠ 46 → w.nat r = s.nat r := fun r h => by
    simp [w, candFinL, execList, exec, Function.update_apply, h]
  have wr : ∀ r, r ≠ 55 → r ≠ 56 → r ≠ 57 → w.real r = s.real r := fun r a b c => by
    simp [w, candFinL, execList, exec, Function.update_apply, a, b, c]
  rw [← hw] at e1
  clear_value w
  by_cases c1 : w.real 56 ≤ w.real 44
  · by_cases c2 : w.real 57 ≤ w.real 45
    · refine ⟨_, Ev.mono (Ev.seq e1 (Ev.yesR c1 (Ev.yesR c2 (Ev.atom (ins := .natConst 46 1) trivial))))
        (by simp [candFinL]), ?_, by simp [exec], ?_, ?_⟩
      · simp only [exec, Mem.N_nat, Function.update_self, true_iff]
        rw [w56, w44] at c1; rw [w57, w45] at c2; exact ⟨c1, c2⟩
      · intro r h; simp [exec, Function.update_apply, h]; exact wn r h
      · intro r a b c; simp [exec]; exact wr r a b c
    · refine ⟨_, Ev.mono (Ev.seq e1 (Ev.yesR c1 (Ev.noR c2 Ev.skip))) (by simp [candFinL]), ?_,
        by rw [w46]; omega, wn, wr⟩
      rw [w46]; simp only [zero_ne_one, false_iff, not_and]
      intro _ h; rw [w57, w45] at c2; exact c2 h
  · refine ⟨_, Ev.mono (Ev.seq e1 (Ev.noR c1 Ev.skip)) (by simp [candFinL]), ?_,
      by rw [w46]; omega, wn, wr⟩
    rw [w46]; simp only [zero_ne_one, false_iff, not_and]
    intro h; rw [w56, w44] at c1; exact absurd h c1
theorem candCheck_spec (q : ℚ) (jr : ℕ) (hjr : jr < 40) (M : Market m k) (x : LPSol m k) (HR : ℕ)
    (s : Mem) (hc : Ctx M x HR s) (j : Fin k) (c : ℕ) (hj : s.nat jr = j.val) (h41 : s.nat 41 = c) :
    ∃ t, Ev (candCheck q jr) s t (m*38+26) ∧
      (t.nat 46 = 1 ↔ Pass M x (q : ℝ) (2 * (q : ℝ)) j (cv M j c)) ∧ t.nat 46 ≤ 1 ∧
      t.real 43 = M.lpGainSet x {j} ∧ t.real 40 = cv M j c ∧
      (∀ r, r ≠ 45 → r ≠ 46 → (r < 49 ∨ 55 ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, (r < 40 ∨ 59 ≤ r) → t.real r = s.real r) := by
  have hHR := hc.hHR
  obtain ⟨s1, e1, s1_40, s1n, s1r⟩ := cvC_spec M x HR jr hjr s hc j c hj h41
  have hc1 : Ctx M x HR s1 := hc.frame (fun r hr => s1n r (by omega) (by omega))
    (fun r hr => s1r r (by omega))
  set s2 := execList (candInitL q) s1 with hs2
  have e2 := Ev.blk2 (l := candInitL q) (by simp [candInitL, Plain]) s1
  have s2n : ∀ r, s2.nat r = s1.nat r := fun r => by simp [s2, candInitL, execList, exec]
  have s2r : ∀ r, r ≠ 41 → r ≠ 42 → r ≠ 43 → r ≠ 44 → r ≠ 45 → r ≠ 54 → s2.real r = s1.real r :=
    fun r a b c d e f => by simp [s2, candInitL, execList, exec, Function.update_apply, a, b, c, d, e, f]
  have s2_40 : s2.real 40 = cv M j c := by rw [s2r 40 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega), s1_40]
  have s2_42 : s2.real 42 = cv M j c * ((1 + q : ℚ) : ℝ) := by
    simp [s2, candInitL, execList, exec, Function.update_apply, s1_40]
  have s2_54 : s2.real 54 = ((1 - 2 * q : ℚ) : ℝ) := by simp [s2, candInitL, execList, exec]
  have s2_43 : s2.real 43 = 0 := by simp [s2, candInitL, execList, exec, Function.update_apply]
  have s2_44 : s2.real 44 = 0 := by simp [s2, candInitL, execList, exec, Function.update_apply]
  have s2_45 : s2.real 45 = 0 := by simp [s2, candInitL, execList, exec, Function.update_apply]
  rw [← hs2] at e2
  clear_value s2
  have hc2 : Ctx M x HR s2 := hc1.frame (fun r _ => s2n r)
    (fun r hr => s2r r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hj2 : s2.nat jr = j.val := by rw [s2n, s1n jr (by omega) (by omega)]; exact hj
  obtain ⟨s3, e3, s3_43, s3_44, s3_45, s3n, s3r⟩ := candLoop_spec jr hjr M x HR s2 hc2 j hj2
    _ _ _ s2_40 s2_42 s2_54 s2_43 s2_44 s2_45
  obtain ⟨s4, e4, s4_46, s4le, s4n, s4r⟩ := candFin_spec q s3
  refine ⟨s4, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 e4))) (by simp [candInitL]; ring_nf; omega),
    ?_, s4le, ?_, ?_, ?_, ?_⟩
  · rw [s4_46, s3_43, s3_44, s3_45, pass_iff_sums]
  · rw [s4r 43 (by omega) (by omega) (by omega), s3_43]
    unfold gSum; rw [sum_full]; simp [Market.lpGainSet]
  · rw [s4r 40 (by omega) (by omega) (by omega), s3r 40 (by omega) (by omega) (by omega) (by omega)
      (by omega), s2_40]
  · intro r a b d
    rw [s4n r b, s3n r a d, s2n, s1n r (by omega) (by omega)]
  · intro r hr
    rw [s4r r (by omega) (by omega) (by omega), s3r r (by omega) (by omega) (by omega) (by omega)
      (by omega), s2r r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      s1r r (by omega)]
end SBMRam2
open Finset
open scoped Classical
namespace SBMRam2
open StationaryBipMatching SBMRam
variable {m k : ℕ}
def cBody (q : ℚ) : Cmd := .seq (candCheck q 38) (.condN 46 2 .skip (.atom (.natConst 43 1)))
def cLoop (q : ℚ) : Cmd := forC 41 42 (cBody q)
def jBody (q : ℚ) : Cmd := .seq (.atom (.natConst 43 0)) (.seq (cLoop q)
  (.seq (.atom (.realAdd 60 60 43)) (.condN 43 2 (.atom (.realAdd 59 59 43)) .skip)))
def vwhcInitL : List Instr := [.natAdd 42 3 1, .realConst 59 0, .realConst 60 0]
def vwhcFinL (q : ℚ) : List Instr := [.natConst 44 0, .realConst 61 q, .realMul 62 61 60]
def vwhcCmd (q : ℚ) : Cmd := .seq (block vwhcInitL) (.seq (forC 38 4 (jBody q))
  (.seq (block (vwhcFinL q)) (.condR 62 59 .skip (.atom (.natConst 44 1)))))
def HardC (M : Market m k) (x : LPSol m k) (q : ℚ) (j : Fin k) : Prop :=
  ∃ c ≤ m, Pass M x (q : ℝ) (2 * (q : ℝ)) j (cv M j c)
lemma cLoop_spec (q : ℚ) (M : Market m k) (x : LPSol m k) (HR : ℕ) (s : Mem) (hc : Ctx M x HR s)
    (j : Fin k) (hj : s.nat 38 = j.val) (h42 : s.nat 42 = m + 1) (h43 : s.nat 43 = 0) :
    ∃ t, Ev (cLoop q) s t ((m+1)*(m*38+31+3)+2) ∧ (t.nat 43 = 1 ↔ HardC M x q j) ∧ t.nat 43 ≤ 1 ∧
      t.real 43 = M.lpGainSet x {j} ∧
      (∀ r, (r < 41 ∨ r = 42 ∨ 64 ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, (r < 40 ∨ 59 ≤ r) → t.real r = s.real r) := by
  have hHR := hc.hHR
  obtain ⟨t, e, ⟨tn, tr, t43, t43le, tg⟩, -, -, -⟩ := Ev.forC (c := 41) (b := 42) (N := m+1) (K := m*38+31)
    (body := cBody q)
    (fun n w => (∀ r, (r < 41 ∨ r = 42 ∨ 64 ≤ r) → w.nat r = s.nat r) ∧
      (∀ r, (r < 40 ∨ 59 ≤ r) → w.real r = s.real r) ∧
      (w.nat 43 = 1 ↔ ∃ c < n, Pass M x (q : ℝ) (2 * (q : ℝ)) j (cv M j c)) ∧ w.nat 43 ≤ 1 ∧
      (0 < n → w.real 43 = M.lpGainSet x {j})) s
    (by decide) (by decide) h42 hc.n1
    ⟨fun r hr => by simp [Function.update_apply]; omega, fun _ _ => rfl,
      by simp [Function.update_apply, h43], by simp [Function.update_apply, h43], fun h => absurd h (by omega)⟩
    (by
      intro n hn w ⟨wn, wr, w43, w43le, wg⟩ hcn hb h1
      have hcw : Ctx M x HR w := hc.frame (fun r hr => wn r (by omega)) (fun r hr => wr r (by omega))
      have wj : w.nat 38 = j.val := by rw [wn 38 (by omega)]; exact hj
      obtain ⟨w1, e1, p1, p1le, g1, -, n1, r1⟩ := candCheck_spec q 38 (by omega) M x HR w hcw j n wj hcn
      have w1_43 : w1.nat 43 = w.nat 43 := n1 43 (by omega) (by omega) (by omega)
      by_cases hp : w1.nat 46 ≤ w1.nat 2
      · have hn2 : w1.nat 2 = 0 := by rw [n1 2 (by omega) (by omega) (by omega)]; exact hcw.n2
        have hnp : ¬ Pass M x (q : ℝ) (2 * (q : ℝ)) j (cv M j n) := fun h => by
          have := p1.mpr h; omega
        refine ⟨w1, Ev.mono (Ev.seq e1 (Ev.yesN hp Ev.skip)) (by omega), ?_, ?_, ?_, ?_⟩
        · rw [n1 41 (by omega) (by omega) (by omega)]; exact hcn
        · rw [n1 42 (by omega) (by omega) (by omega)]; exact hb
        · rw [n1 1 (by omega) (by omega) (by omega)]; exact h1
        · refine ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_, fun _ => ?_⟩
          · simp only [Mem.N_nat, Function.update_apply]
            rw [if_neg (by omega), n1 r (by omega) (by omega) (by omega)]; exact wn r hr
          · simp only [Mem.N_real]; rw [r1 r (by omega)]; exact wr r hr
          · simp only [Mem.N_nat, Function.update_apply, if_neg (show (43:ℕ) ≠ 41 by omega), w1_43, w43]
            constructor
            · rintro ⟨c, hc, hpc⟩; exact ⟨c, by omega, hpc⟩
            · rintro ⟨c, hc, hpc⟩
              refine ⟨c, ?_, hpc⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | h
              · exact h
              · subst h; exact absurd hpc hnp
          · simp only [Mem.N_nat, Function.update_apply, if_neg (show (43:ℕ) ≠ 41 by omega), w1_43]
            exact w43le
          · simp only [Mem.N_real]; exact g1
      · have hpp : Pass M x (q : ℝ) (2 * (q : ℝ)) j (cv M j n) := by
          have hn2 : w1.nat 2 = 0 := by rw [n1 2 (by omega) (by omega) (by omega)]; exact hcw.n2
          exact p1.mp (by omega)
        refine ⟨_, Ev.mono (Ev.seq e1 (Ev.noN hp (Ev.atom (ins := .natConst 43 1) trivial))) (by omega),
          ?_, ?_, ?_, ?_⟩
        · simp [exec]; rw [n1 41 (by omega) (by omega) (by omega)]; exact hcn
        · simp [exec]; rw [n1 42 (by omega) (by omega) (by omega)]; exact hb
        · simp [exec]; rw [n1 1 (by omega) (by omega) (by omega)]; exact h1
        · refine ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_, fun _ => ?_⟩
          · simp only [exec, Mem.N_nat, Function.update_apply]
            rw [if_neg (by omega), if_neg (by omega), n1 r (by omega) (by omega) (by omega)]
            exact wn r hr
          · simp only [exec, Mem.N_real]; rw [r1 r (by omega)]; exact wr r hr
          · simp only [exec, Mem.N_nat, Function.update_apply, if_neg (show (43:ℕ) ≠ 41 by omega),
              if_true, true_iff]
            exact ⟨n, by omega, hpp⟩
          · simp [exec, Function.update_apply]
          · simp only [exec, Mem.N_real]; exact g1)
  refine ⟨t, Ev.mono e le_rfl, ?_, t43le, tg (by omega), tn, tr⟩
  rw [t43]; unfold HardC
  constructor
  · rintro ⟨c, hc, hp⟩; exact ⟨c, by omega, hp⟩
  · rintro ⟨c, hc, hp⟩; exact ⟨c, by omega, hp⟩
noncomputable def aSum (M : Market m k) (x : LPSol m k) (q : ℚ) (n : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin k => j.val < n ∧ ¬ HardC M x q j), M.lpGainSet x {j}
noncomputable def bSumJ (M : Market m k) (x : LPSol m k) (n : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin k => j.val < n ∧ True), M.lpGainSet x {j}
lemma jBody_spec (q : ℚ) (M : Market m k) (x : LPSol m k) (HR : ℕ) (s : Mem) (hc : Ctx M x HR s)
    (j : Fin k) (hj : s.nat 38 = j.val) (h42 : s.nat 42 = m + 1) :
    ∃ t, Ev (jBody q) s t ((m+1)*(m*38+34)+8) ∧
      t.real 60 = s.real 60 + M.lpGainSet x {j} ∧
      t.real 59 = s.real 59 + (if ¬ HardC M x q j then M.lpGainSet x {j} else 0) ∧
      (∀ r, (r < 41 ∨ r = 42 ∨ 64 ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, (r < 40 ∨ 64 ≤ r) → t.real r = s.real r) := by
  have e0 := Ev.atom (ins := .natConst 43 0) (s := s) trivial
  set s0 := exec (.natConst 43 0) s with hs0
  have s0n : ∀ r, r ≠ 43 → s0.nat r = s.nat r := fun r h => by simp [s0, exec, Function.update_apply, h]
  have hc0 : Ctx M x HR s0 := hc.frame (fun r hr => s0n r (by omega)) (fun r _ => rfl)
  obtain ⟨s1, e1, h1, h1le, g1, n1, r1⟩ := cLoop_spec q M x HR s0 hc0 j
    (by rw [s0n 38 (by omega)]; exact hj) (by rw [s0n 42 (by omega)]; exact h42) (by simp [s0, exec])
  have e2 := Ev.atom (ins := .realAdd 60 60 43) (s := s1) trivial
  set s2 := exec (.realAdd 60 60 43) s1 with hs2
  have s2_60 : s2.real 60 = s.real 60 + M.lpGainSet x {j} := by
    simp [s2, exec, g1]; rw [r1 60 (by omega)]; rfl
  have hn2 : s2.nat 2 = 0 := by simp [s2, exec]; rw [n1 2 (by omega), s0n 2 (by omega)]; exact hc.n2
  have e43 : s2.nat 43 = s1.nat 43 := rfl
  by_cases hh : s2.nat 43 ≤ s2.nat 2
  · have hnh : ¬ HardC M x q j := fun h => by
      have := h1.mpr h; omega
    refine ⟨_, Ev.mono (Ev.seq e0 (Ev.seq e1 (Ev.seq e2 (Ev.yesN hh (Ev.atom (ins := .realAdd 59 59 43)
      trivial))))) (by ring_nf; omega), ?_, ?_, ?_, ?_⟩
    · simp [exec, Function.update_apply]; exact s2_60
    · simp only [exec, Mem.R_real, Function.update_self]
      rw [if_pos hnh]; simp [s2, exec, Function.update_apply, g1]; rw [r1 59 (by omega)]; rfl
    · intro r hr; simp [exec, s2]; rw [n1 r hr, s0n r (by omega)]
    · intro r hr; simp [exec, s2, Function.update_apply, show r ≠ 59 by omega, show r ≠ 60 by omega]
      rw [r1 r (by omega)]; rfl
  · have hh' : HardC M x q j := h1.mp (by omega)
    refine ⟨_, Ev.mono (Ev.seq e0 (Ev.seq e1 (Ev.seq e2 (Ev.noN hh Ev.skip)))) (by ring_nf; omega),
      s2_60, ?_, ?_, ?_⟩
    · rw [if_neg (not_not.mpr hh'), add_zero]
      simp [s2, exec, Function.update_apply]; rw [r1 59 (by omega)]; rfl
    · intro r hr; simp [s2, exec]; rw [n1 r hr, s0n r (by omega)]
    · intro r hr; simp [s2, exec, Function.update_apply, show r ≠ 60 by omega]; rw [r1 r (by omega)]; rfl
theorem vwhc_spec (q : ℚ) (hq : 0 < q) (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x) (HR : ℕ)
    (s : Mem) (hc : Ctx M x HR s) :
    ∃ t, Ev (vwhcCmd q) s t (k*((m+1)*(m*38+34)+11)+12) ∧
      (t.nat 44 = 1 ↔ M.IsVWHC x (q : ℝ) (2 * (q : ℝ))) ∧ t.nat 44 ≤ 1 ∧
      (∀ r, (r < 38 ∨ 64 ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, (r < 38 ∨ 64 ≤ r) → t.real r = s.real r) := by
  have hHR := hc.hHR
  set s1 := execList vwhcInitL s with hs1
  have e1 := Ev.blk2 (l := vwhcInitL) (by simp [vwhcInitL, Plain]) s
  have s1n : ∀ r, r ≠ 42 → s1.nat r = s.nat r := fun r h => by
    simp [s1, vwhcInitL, execList, exec, Function.update_apply, h]
  have s1r : ∀ r, r ≠ 59 → r ≠ 60 → s1.real r = s.real r := fun r a b => by
    simp [s1, vwhcInitL, execList, exec, Function.update_apply, a, b]
  have s1_42 : s1.nat 42 = m + 1 := by simp [s1, vwhcInitL, execList, exec, hc.n3, hc.n1]
  have s1_59 : s1.real 59 = 0 := by simp [s1, vwhcInitL, execList, exec, Function.update_apply]
  have s1_60 : s1.real 60 = 0 := by simp [s1, vwhcInitL, execList, exec, Function.update_apply]
  rw [← hs1] at e1
  clear_value s1
  have hc1 : Ctx M x HR s1 := hc.frame (fun r hr => s1n r (by omega)) (fun r hr => s1r r (by omega) (by omega))
  obtain ⟨s2, e2, ⟨n2, r2, a2, b2⟩, -, -, -⟩ := Ev.forC (c := 38) (b := 4) (N := k) (K := (m+1)*(m*38+34)+8)
    (body := jBody q)
    (fun n w => (∀ r, (r < 38 ∨ r = 42 ∨ 64 ≤ r) → w.nat r = s1.nat r) ∧
      (∀ r, (r < 40 ∨ 64 ≤ r) → w.real r = s1.real r) ∧
      w.real 59 = aSum M x q n ∧ w.real 60 = bSumJ M x n) s1
    (by decide) (by decide) hc1.n4 hc1.n1
    ⟨fun r hr => by simp [Function.update_apply]; omega, fun _ _ => rfl,
      by simp [aSum, sum_zero_init, s1_59], by simp [bSumJ, sum_zero_init, s1_60]⟩
    (by
      intro n hn w ⟨wn, wr, w59, w60⟩ hcn hb h1
      have hcw : Ctx M x HR w := hc1.frame (fun r hr => wn r (by omega)) (fun r hr => wr r (by omega))
      obtain ⟨t, et, t60, t59, tn, tr⟩ := jBody_spec q M x HR w hcw ⟨n, hn⟩ hcn
        (by rw [wn 42 (by omega)]; exact s1_42)
      refine ⟨t, et, by rw [tn 38 (by omega)]; exact hcn, by rw [tn 4 (by omega)]; exact hb,
        by rw [tn 1 (by omega)]; exact h1, fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
      · simp only [Mem.N_nat, Function.update_apply]
        rw [if_neg (by omega), tn r (by omega)]; exact wn r hr
      · simp only [Mem.N_real]; rw [tr r hr]; exact wr r hr
      · simp only [Mem.N_real]; rw [t59, w59]; unfold aSum; rw [sum_step n hn]
      · simp only [Mem.N_real]; rw [t60, w60]; unfold bSumJ; rw [sum_step n hn]; simp)
  set s3 := execList (vwhcFinL q) s2 with hs3
  have e3 := Ev.blk2 (l := vwhcFinL q) (by simp [vwhcFinL, Plain]) s2
  have s3n : ∀ r, r ≠ 44 → s3.nat r = s2.nat r := fun r h => by
    simp [s3, vwhcFinL, execList, exec, Function.update_apply, h]
  have s3r : ∀ r, r ≠ 61 → r ≠ 62 → s3.real r = s2.real r := fun r a b => by
    simp [s3, vwhcFinL, execList, exec, Function.update_apply, a, b]
  have s3_44 : s3.nat 44 = 0 := by simp [s3, vwhcFinL, execList, exec]
  have s3_62 : s3.real 62 = (q : ℝ) * bSumJ M x k := by
    simp [s3, vwhcFinL, execList, exec, Function.update_apply, b2]
  have s3_59 : s3.real 59 = aSum M x q k := by rw [s3r 59 (by omega) (by omega), a2]
  rw [← hs3] at e3
  clear_value s3
  have key : M.IsVWHC x (q : ℝ) (2 * (q : ℝ)) ↔ aSum M x q k < (q : ℝ) * bSumJ M x k := by
    rw [vwhc_iff M x hx _ _ (by exact_mod_cast hq)]
    unfold aSum bSumJ HardC
    rw [sum_full, sum_full]
    simp
  have fr_n : ∀ r, (r < 38 ∨ 64 ≤ r) → s3.nat r = s.nat r := fun r hr => by
    rw [s3n r (by omega), n2 r (by omega), s1n r (by omega)]
  have fr_r : ∀ r, (r < 38 ∨ 64 ≤ r) → s3.real r = s.real r := fun r hr => by
    rw [s3r r (by omega) (by omega), r2 r (by omega), s1r r (by omega) (by omega)]
  by_cases c1 : s3.real 62 ≤ s3.real 59
  · refine ⟨s3, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 (Ev.yesR c1 Ev.skip))))
      (by simp [vwhcInitL, vwhcFinL]; ring_nf; omega), ?_, by omega, fr_n, fr_r⟩
    rw [s3_44, key]; rw [s3_62, s3_59] at c1
    simp only [zero_ne_one, false_iff, not_lt]; exact c1
  · refine ⟨_, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 (Ev.noR c1
      (Ev.atom (ins := .natConst 44 1) trivial))))) (by simp [vwhcInitL, vwhcFinL]; ring_nf; omega),
      ?_, by simp [exec], fun r hr => ?_, fun r hr => ?_⟩
    · simp only [exec, Mem.N_nat, Function.update_self, true_iff]
      rw [key]; rw [s3_62, s3_59] at c1; exact lt_of_not_ge c1
    · simp only [exec, Mem.N_nat, Function.update_apply]; rw [if_neg (by omega)]; exact fr_n r hr
    · simp only [exec, Mem.N_real]; exact fr_r r hr
end SBMRam2
open Finset
open scoped Classical
namespace SBMRam2
open StationaryBipMatching SBMRam
variable {m k : ℕ}
def rsBody (q : ℚ) : Cmd := .seq (candCheck q 5) (.condN 46 2 .skip
  (.condN 47 2 (block [.natConst 47 1, .realCopy 59 40]) (.condR 59 40 .skip (.atom (.realCopy 59 40)))))
def rsInitL : List Instr := [.natAdd 42 3 1, .natConst 47 0]
def rsCmd (q : ℚ) : Cmd := .seq (block rsInitL) (forC 41 42 (rsBody q))
def RsInv (M : Market m k) (x : LPSol m k) (q : ℚ) (J : Fin k) (n : ℕ) (w : Mem) : Prop :=
  (w.nat 47 = 1 ↔ ∃ c < n, Pass M x (q : ℝ) (2 * (q : ℝ)) J (cv M J c)) ∧ w.nat 47 ≤ 1 ∧
    (w.nat 47 = 1 → (∃ c0 < n, Pass M x (q : ℝ) (2 * (q : ℝ)) J (cv M J c0) ∧ cv M J c0 = w.real 59) ∧
      ∀ c < n, Pass M x (q : ℝ) (2 * (q : ℝ)) J (cv M J c) → w.real 59 ≤ cv M J c)
lemma rsCmd_spec (q : ℚ) (M : Market m k) (x : LPSol m k) (HR : ℕ) (s : Mem) (hc : Ctx M x HR s)
    (J : Fin k) (hJ : s.nat 5 = J.val) :
    ∃ t, Ev (rsCmd q) s t ((m+1)*(m*38+33+3)+4) ∧ RsInv M x q J (m+1) t ∧
      (∀ r, (r < 38 ∨ 64 ≤ r) → t.nat r = s.nat r) ∧
      (∀ r, (r < 38 ∨ 64 ≤ r) → t.real r = s.real r) := by
  have hHR := hc.hHR
  set s1 := execList rsInitL s with hs1
  have e1 := Ev.blk2 (l := rsInitL) (by simp [rsInitL, Plain]) s
  have s1n : ∀ r, r ≠ 42 → r ≠ 47 → s1.nat r = s.nat r := fun r a b => by
    simp [s1, rsInitL, execList, exec, Function.update_apply, a, b]
  have s1r : ∀ r, s1.real r = s.real r := fun r => by simp [s1, rsInitL, execList, exec]
  have s1_42 : s1.nat 42 = m + 1 := by simp [s1, rsInitL, execList, exec, hc.n3, hc.n1]
  have s1_47 : s1.nat 47 = 0 := by simp [s1, rsInitL, execList, exec]
  rw [← hs1] at e1
  clear_value s1
  have hc1 : Ctx M x HR s1 := hc.frame (fun r hr => s1n r (by omega) (by omega)) (fun r _ => s1r r)
  obtain ⟨t, e, ⟨tn, tr, tI⟩, -, -, -⟩ := Ev.forC (c := 41) (b := 42) (N := m+1) (K := m*38+33)
    (body := rsBody q)
    (fun n w => (∀ r, (r < 41 ∨ r = 42 ∨ 64 ≤ r) → w.nat r = s1.nat r) ∧
      (∀ r, (r < 40 ∨ 64 ≤ r) → w.real r = s1.real r) ∧ RsInv M x q J n w) s1
    (by decide) (by decide) s1_42 hc1.n1
    ⟨fun r hr => by simp [Function.update_apply]; omega, fun _ _ => rfl,
      by simp [RsInv, Function.update_apply, s1_47]⟩
    (by
      intro n hn w ⟨wn, wr, w47, w47le, wmin⟩ hcn hb h1
      have hcw : Ctx M x HR w := hc1.frame (fun r hr => wn r (by omega)) (fun r hr => wr r (by omega))
      have wJ : w.nat 5 = J.val := by rw [wn 5 (by omega), s1n 5 (by omega) (by omega)]; exact hJ
      obtain ⟨w1, e1, p1, p1le, -, c1, n1, r1⟩ := candCheck_spec q 5 (by omega) M x HR w hcw J n wJ hcn
      have hn2 : w1.nat 2 = 0 := by rw [n1 2 (by omega) (by omega) (by omega)]; exact hcw.n2
      have w1_47 : w1.nat 47 = w.nat 47 := n1 47 (by omega) (by omega) (by omega)
      have w1_59 : w1.real 59 = w.real 59 := r1 59 (by omega)
      have fn : ∀ r, (r < 41 ∨ r = 42 ∨ 64 ≤ r) → w1.nat r = s1.nat r := fun r hr => by
        rw [n1 r (by omega) (by omega) (by omega)]; exact wn r hr
      have fr : ∀ r, (r < 40 ∨ 64 ≤ r) → w1.real r = s1.real r := fun r hr => by
        rw [r1 r (by omega)]; exact wr r hr
      by_cases hp : w1.nat 46 ≤ w1.nat 2
      · 
        have hnp : ¬ Pass M x (q : ℝ) (2 * (q : ℝ)) J (cv M J n) := fun h => by
          have := p1.mpr h; omega
        refine ⟨w1, Ev.mono (Ev.seq e1 (Ev.yesN hp Ev.skip)) (by omega),
          by rw [n1 41 (by omega) (by omega) (by omega)]; exact hcn,
          by rw [n1 42 (by omega) (by omega) (by omega)]; exact hb,
          by rw [n1 1 (by omega) (by omega) (by omega)]; exact h1, ?_, ?_, ?_⟩
        · intro r hr; simp only [Mem.N_nat, Function.update_apply]; rw [if_neg (by omega)]; exact fn r hr
        · intro r hr; exact fr r hr
        · simp only [RsInv, Mem.N_nat, Mem.N_real, Function.update_apply,
            if_neg (show (47:ℕ) ≠ 41 by omega), w1_47, w1_59]
          refine ⟨?_, w47le, fun h => ?_⟩
          · rw [w47]; constructor
            · rintro ⟨c, hc, hpc⟩; exact ⟨c, by omega, hpc⟩
            · rintro ⟨c, hc, hpc⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | h
              · exact ⟨c, h, hpc⟩
              · subst h; exact absurd hpc hnp
          · obtain ⟨⟨c0, hc0, hp0, he0⟩, hm⟩ := wmin h
            refine ⟨⟨c0, by omega, hp0, he0⟩, fun c hc hpc => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h' | h'
            · exact hm c h' hpc
            · subst h'; exact absurd hpc hnp
      · have hpp : Pass M x (q : ℝ) (2 * (q : ℝ)) J (cv M J n) := p1.mp (by omega)
        by_cases hf : w1.nat 47 ≤ w1.nat 2
        · 
          have hnone : ∀ c < n, ¬ Pass M x (q : ℝ) (2 * (q : ℝ)) J (cv M J c) := fun c hc hpc => by
            have := w47.mpr ⟨c, hc, hpc⟩; omega
          set w2 := execList [.natConst 47 1, .realCopy 59 40] w1 with hw2
          have e2 := Ev.blk2 (l := [.natConst 47 1, .realCopy 59 40]) (by simp [Plain]) w1
          rw [← hw2] at e2
          have w2n : ∀ r, r ≠ 47 → w2.nat r = w1.nat r := fun r h => by
            simp [hw2, execList, exec, Function.update_apply, h]
          have w2r : ∀ r, r ≠ 59 → w2.real r = w1.real r := fun r h => by
            simp [hw2, execList, exec, Function.update_apply, h]
          have w2_47 : w2.nat 47 = 1 := by simp [hw2, execList, exec]
          have w2_59 : w2.real 59 = cv M J n := by simp [hw2, execList, exec, c1]
          clear_value w2
          refine ⟨w2, Ev.mono (Ev.seq e1 (Ev.noN hp (Ev.yesN hf e2))) (by simp <;> omega),
            by rw [w2n 41 (by omega), n1 41 (by omega) (by omega) (by omega)]; exact hcn,
            by rw [w2n 42 (by omega), n1 42 (by omega) (by omega) (by omega)]; exact hb,
            by rw [w2n 1 (by omega), n1 1 (by omega) (by omega) (by omega)]; exact h1, ?_, ?_, ?_⟩
          · intro r hr; simp only [Mem.N_nat, Function.update_apply]
            rw [if_neg (by omega), w2n r (by omega)]; exact fn r hr
          · intro r hr; rw [Mem.N_real, w2r r (by omega)]; exact fr r hr
          · have u47 : (w2.N 41 (n+1)).nat 47 = 1 := by simp [Function.update_apply, w2_47]
            have u59 : (w2.N 41 (n+1)).real 59 = cv M J n := by simp [w2_59]
            refine ⟨⟨fun _ => ⟨n, by omega, hpp⟩, fun _ => u47⟩, by rw [u47], fun _ =>
              ⟨⟨n, by omega, hpp, u59.symm⟩, fun c hc hpc => ?_⟩⟩
            rw [u59]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h' | h'
            · exact absurd hpc (hnone c h')
            · subst h'; exact le_rfl
        · have hfound : w.nat 47 = 1 := by omega
          obtain ⟨⟨c0, hc0, hp0, he0⟩, hm⟩ := wmin hfound
          by_cases hle : w1.real 59 ≤ w1.real 40
          · refine ⟨w1, Ev.mono (Ev.seq e1 (Ev.noN hp (Ev.noN hf (Ev.yesR hle Ev.skip)))) (by omega),
              by rw [n1 41 (by omega) (by omega) (by omega)]; exact hcn,
              by rw [n1 42 (by omega) (by omega) (by omega)]; exact hb,
              by rw [n1 1 (by omega) (by omega) (by omega)]; exact h1, ?_, ?_, ?_⟩
            · intro r hr; simp only [Mem.N_nat, Function.update_apply]; rw [if_neg (by omega)]; exact fn r hr
            · intro r hr; exact fr r hr
            · simp only [RsInv, Mem.N_nat, Mem.N_real, Function.update_apply,
                if_neg (show (47:ℕ) ≠ 41 by omega), w1_47, w1_59]
              rw [w1_59, c1] at hle
              refine ⟨⟨fun _ => ⟨n, by omega, hpp⟩, fun _ => hfound⟩, w47le, fun _ =>
                ⟨⟨c0, by omega, hp0, he0⟩, fun c hc hpc => ?_⟩⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h' | h'
              · exact hm c h' hpc
              · subst h'; exact hle
          · refine ⟨_, Ev.mono (Ev.seq e1 (Ev.noN hp (Ev.noN hf (Ev.noR hle
              (Ev.atom (ins := .realCopy 59 40) trivial))))) (by omega),
              by simp [exec]; rw [n1 41 (by omega) (by omega) (by omega)]; exact hcn,
              by simp [exec]; rw [n1 42 (by omega) (by omega) (by omega)]; exact hb,
              by simp [exec]; rw [n1 1 (by omega) (by omega) (by omega)]; exact h1, ?_, ?_, ?_⟩
            · intro r hr; simp only [exec, Mem.N_nat, Mem.R_nat, Function.update_apply]
              rw [if_neg (by omega)]; exact fn r hr
            · intro r hr; simp only [exec, Mem.N_real, Mem.R_real, Function.update_apply]
              rw [if_neg (by omega)]; exact fr r hr
            · simp only [RsInv, exec, Mem.N_nat, Mem.N_real, Mem.R_nat, Mem.R_real, Function.update_apply,
                if_neg (show (47:ℕ) ≠ 41 by omega), w1_47, if_true]
              rw [w1_59, c1] at hle
              refine ⟨⟨fun _ => ⟨n, by omega, hpp⟩, fun _ => hfound⟩, w47le, fun _ =>
                ⟨⟨n, by omega, hpp, c1.symm⟩, fun c hc hpc => ?_⟩⟩
              rw [c1]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h' | h'
              · exact (le_of_lt (lt_of_not_ge hle)).trans (hm c h' hpc)
              · subst h'; exact le_rfl)
  refine ⟨t, Ev.mono (Ev.seq e1 e) (by simp [rsInitL]; ring_nf; omega), tI, ?_, ?_⟩
  · intro r hr; rw [tn r (by omega), s1n r (by omega) (by omega)]
  · intro r hr; rw [tr r (by omega), s1r r]
def scanInitL (q : ℚ) : List Instr := [.natConst 0 0, .realConst 41 (1/2), .realConst 60 (1+q),
  .realMul 40 59 60, .realConst 42 (1 - 2*q)]
def loadTL : List Instr := [.natAdd 56 16 48, .natLoad 55 56,
  .natMul 57 55 4, .natAdd 57 57 5,
  .natConst 58 64, .natAdd 58 58 57, .realLoad 44 58,
  .natAdd 59 9 3, .natAdd 59 59 3, .natAdd 59 59 4, .natAdd 59 59 57, .realLoad 43 59,
  .natAdd 60 9 3, .natAdd 60 60 3, .natAdd 60 60 5, .realLoad 45 60,
  .natConst 61 64, .natAdd 61 61 8, .natAdd 61 61 55, .realLoad 46 61,
  .natAdd 62 9 3, .natAdd 62 62 55, .realLoad 47 62,
  .realDiv 48 44 45, .realDiv 49 46 47, .realDiv 50 48 49,
  .natAdd 63 9 11, .natAdd 63 63 48, .realLoad 51 63]
def coinC : Bool → Cmd
  | true => .condR 41 51 .skip (.atom (.natAdd 0 48 1))
  | false => .condR 41 51 (.atom (.natAdd 0 48 1)) .skip
def keptC (top : Bool) : Cmd :=
  .condN 47 2 .skip (.condR 59 43 (.condR 43 40 (.condR 42 50 (coinC top) .skip) .skip) .skip)
def scanBody (top : Bool) : Cmd := .condN 0 2 (.seq (block loadTL) (keptC top)) .skip
def scanLoop (top : Bool) : Cmd := forC 48 6 (scanBody top)
def CoinOK (top : Bool) (co : ℝ) : Prop := if top then co < 1 / 2 else 1 / 2 ≤ co
lemma coinC_spec (top : Bool) (w : Mem) (n : ℕ) (h48 : w.nat 48 = n) (h41 : w.real 41 = 1/2)
    (h1 : w.nat 1 = 1) :
    ∃ t, Ev (coinC top) w t 3 ∧
      t.nat 0 = (if CoinOK top (w.real 51) then n + 1 else w.nat 0) ∧
      (∀ r, r ≠ 0 → t.nat r = w.nat r) ∧ t.real = w.real := by
  cases top
  · by_cases c : w.real 41 ≤ w.real 51
    · refine ⟨_, Ev.mono (Ev.yesR c (Ev.atom (ins := .natAdd 0 48 1) trivial)) (by norm_num), ?_, ?_, ?_⟩
      · rw [h41] at c
        have : CoinOK false (w.real 51) := by simp only [CoinOK, Bool.false_eq_true, if_false]; exact c
        rw [if_pos this]; simp [exec, h48, h1]
      · intro r h; simp [exec, Function.update_apply, h]
      · simp [exec]
    · refine ⟨_, Ev.mono (Ev.noR c Ev.skip) (by norm_num), ?_, fun _ _ => rfl, rfl⟩
      rw [h41] at c
      have : ¬ CoinOK false (w.real 51) := by simp only [CoinOK, Bool.false_eq_true, if_false]; exact c
      rw [if_neg this]
  · by_cases c : w.real 41 ≤ w.real 51
    · refine ⟨_, Ev.mono (Ev.yesR c Ev.skip) (by norm_num), ?_, fun _ _ => rfl, rfl⟩
      rw [h41] at c
      have : ¬ CoinOK true (w.real 51) := by simp only [CoinOK, if_true]; exact not_lt.mpr c
      rw [if_neg this]
    · refine ⟨_, Ev.mono (Ev.noR c (Ev.atom (ins := .natAdd 0 48 1) trivial)) (by norm_num), ?_, ?_, ?_⟩
      · rw [h41] at c
        have : CoinOK true (w.real 51) := by simp only [CoinOK, if_true]; exact lt_of_not_ge c
        rw [if_pos this]; simp [exec, h48, h1]
      · intro r h; simp [exec, Function.update_apply, h]
      · simp [exec]
lemma keptC_spec (top : Bool) (w : Mem) (n : ℕ) (h48 : w.nat 48 = n) (h41 : w.real 41 = 1/2)
    (h1 : w.nat 1 = 1) (h2 : w.nat 2 = 0) (h47 : w.nat 47 ≤ 1) :
    ∃ t, Ev (keptC top) w t 11 ∧
      t.nat 0 = (if w.nat 47 = 1 ∧ w.real 59 ≤ w.real 43 ∧ w.real 43 ≤ w.real 40 ∧
        w.real 42 ≤ w.real 50 ∧ CoinOK top (w.real 51) then n + 1 else w.nat 0) ∧
      (∀ r, r ≠ 0 → t.nat r = w.nat r) ∧ t.real = w.real := by
  by_cases c1 : w.nat 47 ≤ w.nat 2
  · refine ⟨w, Ev.mono (Ev.yesN c1 Ev.skip) (by norm_num), ?_, fun _ _ => rfl, rfl⟩
    rw [if_neg (by omega)]
  have f1 : w.nat 47 = 1 := by omega
  by_cases c2 : w.real 59 ≤ w.real 43
  · by_cases c3 : w.real 43 ≤ w.real 40
    · by_cases c4 : w.real 42 ≤ w.real 50
      · obtain ⟨t, et, t0, tn, tr⟩ := coinC_spec top w n h48 h41 h1
        refine ⟨t, Ev.mono (Ev.noN c1 (Ev.yesR c2 (Ev.yesR c3 (Ev.yesR c4 et)))) (by norm_num), ?_, tn, tr⟩
        rw [t0]; simp [f1, c2, c3, c4]
      · refine ⟨w, Ev.mono (Ev.noN c1 (Ev.yesR c2 (Ev.yesR c3 (Ev.noR c4 Ev.skip)))) (by norm_num), ?_,
          fun _ _ => rfl, rfl⟩
        rw [if_neg (fun h => c4 h.2.2.2.1)]
    · refine ⟨w, Ev.mono (Ev.noN c1 (Ev.yesR c2 (Ev.noR c3 Ev.skip))) (by norm_num), ?_,
        fun _ _ => rfl, rfl⟩
      rw [if_neg (fun h => c3 h.2.2.1)]
  · refine ⟨w, Ev.mono (Ev.noN c1 (Ev.noR c2 Ev.skip)) (by norm_num), ?_, fun _ _ => rfl, rfl⟩
    rw [if_neg (fun h => c2 h.2.1)]
lemma loadT_spec (M : Market m k) (x : LPSol m k) (HR : ℕ) (w : Mem) (hc : Ctx M x HR w) (J : Fin k)
    (hJ : w.nat 5 = J.val) (n NB lenR : ℕ) (h48 : w.nat 48 = n) (h16 : w.nat 16 = NB)
    (h11 : w.nat 11 = lenR) (hNB : 64 ≤ NB) (i : Fin m) (hi : w.nat (NB + n) = i.val) :
    let t := execList loadTL w
    t.real 43 = M.reward i J ∧ t.real 50 = M.pOn x i J ∧ t.real 51 = w.real (HR + lenR + n) ∧
      (∀ r, (r < 55 ∨ 64 ≤ r) → t.nat r = w.nat r) ∧
      (∀ r, (r < 43 ∨ 52 ≤ r) → t.real r = w.real r) := by
  intro t
  have hHR := hc.hHR
  have hik := ik_lt' i J
  have hNBi : w.nat (NB + n) = i.val := hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [t, loadTL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
      Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hJ, h48, h16, h11, hNBi,
      hc.n3, hc.n4, hc.n9, hc.n8]
    rw [show HR + m + m + k + (i.val * k + J.val) = HR + (2*m + k + (i.val * k + J.val)) by ring]
    exact hc.rew i J
  · simp (disch := omega) only [t, loadTL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
      Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hJ, h48, h16, h11, hNBi,
      hc.n3, hc.n4, hc.n9, hc.n8]
    rw [show HR + m + m + J.val = HR + (2*m + J.val) by ring, show HR + m + i.val = HR + (m + i.val) by ring,
      show 64 + m * k + i.val = 64 + (m*k + i.val) by ring, hc.xe, hc.ga, hc.xa, hc.mu]
    rfl
  · simp (disch := omega) only [t, loadTL, execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real,
      Mem.R_nat, Function.update_self, Function.update_of_ne, updE, hJ, h48, h16, h11, hNBi,
      hc.n3, hc.n4, hc.n9, hc.n8]
  · intro r hr
    simp [t, loadTL, execList, exec, Function.update_apply, show r ≠ 55 by omega, show r ≠ 56 by omega,
      show r ≠ 57 by omega, show r ≠ 58 by omega, show r ≠ 59 by omega, show r ≠ 60 by omega,
      show r ≠ 61 by omega, show r ≠ 62 by omega, show r ≠ 63 by omega]
  · intro r hr
    simp [t, loadTL, execList, exec, Function.update_apply, show r ≠ 43 by omega, show r ≠ 44 by omega,
      show r ≠ 45 by omega, show r ≠ 46 by omega, show r ≠ 47 by omega, show r ≠ 48 by omega,
      show r ≠ 49 by omega, show r ≠ 50 by omega, show r ≠ 51 by omega]
def ScanQ (M : Market m k) (x : LPSol m k) (J : Fin k) (top : Bool) (fnd : Prop) (rs cu th : ℝ)
    {len : ℕ} (T : Fin len → Fin m) (co : ℕ → ℝ) (r : ℕ) : Prop :=
  ∃ h : r < len, fnd ∧ rs ≤ M.reward (T ⟨r, h⟩) J ∧ M.reward (T ⟨r, h⟩) J ≤ cu ∧
    th ≤ M.pOn x (T ⟨r, h⟩) J ∧ CoinOK top (co r)
lemma scanLoop_spec (top : Bool) (M : Market m k) (x : LPSol m k) (HR : ℕ) (w0 : Mem)
    (hc : Ctx M x HR w0) (J : Fin k) (hJ : w0.nat 5 = J.val) (NB lenR len : ℕ) (h6 : w0.nat 6 = len)
    (h16 : w0.nat 16 = NB) (h11 : w0.nat 11 = lenR) (hNB : 64 ≤ NB) (T : Fin len → Fin m)
    (hT : ∀ r (h : r < len), w0.nat (NB + r) = (T ⟨r, h⟩).val) (co : ℕ → ℝ)
    (hco : ∀ r < len, w0.real (HR + lenR + r) = co r) (h41 : w0.real 41 = 1/2) (h47 : w0.nat 47 ≤ 1) :
    let Q := ScanQ M x J top (w0.nat 47 = 1) (w0.real 59) (w0.real 40) (w0.real 42) T co
    ∃ t, Ev (scanLoop top) w0 t (len*45+2) ∧
      (w0.nat 0 ≠ 0 → t.nat 0 = w0.nat 0) ∧
      (w0.nat 0 = 0 → (t.nat 0 = 0 → ∀ r < len, ¬ Q r) ∧
        ∀ v, t.nat 0 = v + 1 → v < len ∧ Q v ∧ ∀ r < v, ¬ Q r) ∧
      (∀ r, r ≠ 0 → r ≠ 48 → (r < 55 ∨ 64 ≤ r) → t.nat r = w0.nat r) ∧
      (∀ r, (r < 43 ∨ 52 ≤ r) → t.real r = w0.real r) := by
  intro Q
  have hHR := hc.hHR
  obtain ⟨t, e, ⟨tn, tr, tA, tB⟩, -, -, -⟩ := Ev.forC (c := 48) (b := 6) (N := len) (K := 42)
    (body := scanBody top)
    (fun n w => (∀ r, r ≠ 0 → r ≠ 48 → (r < 55 ∨ 64 ≤ r) → w.nat r = w0.nat r) ∧
      (∀ r, (r < 43 ∨ 52 ≤ r) → w.real r = w0.real r) ∧
      (w0.nat 0 ≠ 0 → w.nat 0 = w0.nat 0) ∧
      (w0.nat 0 = 0 → (w.nat 0 = 0 → ∀ r < n, ¬ Q r) ∧
        ∀ v, w.nat 0 = v + 1 → v < n ∧ Q v ∧ ∀ r < v, ¬ Q r)) w0
    (by decide) (by decide) h6 hc.n1
    ⟨fun r h0 h48 _ => by simp [Function.update_apply, h48], fun _ _ => rfl,
      fun _ => by simp [Function.update_apply],
      fun hz => ⟨fun _ r hr => absurd hr (Nat.not_lt_zero _), fun v hv => by
        simp [Function.update_apply, hz] at hv⟩⟩
    (by
      intro n hn w ⟨wn, wr, wA, wB⟩ hcn hb h1
      have hcw : Ctx M x HR w := hc.frame (fun r hr => wn r (by omega) (by omega) (by omega))
        (fun r hr => wr r (by omega))
      have w2 : w.nat 2 = 0 := hcw.n2
      have w47 : w.nat 47 = w0.nat 47 := wn 47 (by omega) (by omega) (by omega)
      have w41 : w.real 41 = 1/2 := by rw [wr 41 (by omega)]; exact h41
      by_cases g : w.nat 0 ≤ w.nat 2
      · have g0 : w.nat 0 = 0 := by omega
        have hz : w0.nat 0 = 0 := by
          by_contra hne; have := wA hne; omega
        obtain ⟨a43, a50, a51, an, ar⟩ := loadT_spec M x HR w hcw J
          (by rw [wn 5 (by omega) (by omega) (by omega)]; exact hJ) n NB lenR hcn
          (by rw [wn 16 (by omega) (by omega) (by omega)]; exact h16)
          (by rw [wn 11 (by omega) (by omega) (by omega)]; exact h11) hNB (T ⟨n, hn⟩)
          (by rw [wn _ (by omega) (by omega) (by omega)]; exact hT n hn)
        set w1 := execList loadTL w with hw1
        have e1 := Ev.blk2 (l := loadTL) (by simp [loadTL, Plain]) w
        rw [← hw1] at e1
        clear_value w1
        obtain ⟨t, et, t0, tn', tr'⟩ := keptC_spec top w1 n
          (by rw [an 48 (by omega)]; exact hcn) (by rw [ar 41 (by omega)]; exact w41)
          (by rw [an 1 (by omega)]; exact h1) (by rw [an 2 (by omega)]; exact w2)
          (by rw [an 47 (by omega), w47]; exact h47)
        have hQ : (w1.nat 47 = 1 ∧ w1.real 59 ≤ w1.real 43 ∧ w1.real 43 ≤ w1.real 40 ∧
            w1.real 42 ≤ w1.real 50 ∧ CoinOK top (w1.real 51)) ↔ Q n := by
          rw [an 47 (by omega), w47, ar 59 (by omega), wr 59 (by omega), ar 40 (by omega),
            wr 40 (by omega), ar 42 (by omega), wr 42 (by omega), a43, a50, a51,
            wr _ (by omega), hco n hn]
          exact ⟨fun h => ⟨hn, h⟩, fun ⟨_, h⟩ => h⟩
        have t0' : t.nat 0 = if Q n then n + 1 else 0 := by
          rw [t0, an 0 (by omega), g0]
          by_cases hq : Q n
          · rw [if_pos (hQ.mpr hq), if_pos hq]
          · rw [if_neg (fun h => hq (hQ.mp h)), if_neg hq]
        clear t0
        refine ⟨t, Ev.mono (Ev.yesN g (Ev.seq e1 et)) (by simp [loadTL]),
          by rw [tn' 48 (by omega), an 48 (by omega)]; exact hcn,
          by rw [tn' 6 (by omega), an 6 (by omega)]; exact hb,
          by rw [tn' 1 (by omega), an 1 (by omega)]; exact h1, ?_, ?_, ?_, ?_⟩
        · intro r h0 h48 hr
          simp only [Mem.N_nat, Function.update_apply, h48, if_false]
          rw [tn' r h0, an r (by omega)]; exact wn r h0 h48 hr
        · intro r hr; simp only [Mem.N_real]; rw [tr', ar r hr]; exact wr r hr
        · intro hne; exact absurd hz hne
        · intro _
          simp only [Mem.N_nat, Function.update_apply, show (0:ℕ) ≠ 48 by omega, if_false]
          have hprev := (wB hz).1 g0
          by_cases hq : Q n
          · rw [if_pos hq] at t0'
            refine ⟨fun h => by omega, fun v hv => ?_⟩
            rw [t0'] at hv
            have : v = n := by omega
            subst this
            exact ⟨by omega, hq, hprev⟩
          · rw [if_neg hq] at t0'
            refine ⟨fun _ r hr => ?_, fun v hv => by omega⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | h
            · exact hprev r h
            · subst h; exact hq
      · refine ⟨w, Ev.mono (Ev.noN g Ev.skip) (by norm_num), hcn, hb, h1, ?_, ?_, ?_, ?_⟩
        · intro r h0 h48 hr
          simp only [Mem.N_nat, Function.update_apply, h48, if_false]; exact wn r h0 h48 hr
        · intro r hr; exact wr r hr
        · intro hne; simp only [Mem.N_nat, Function.update_apply, show (0:ℕ) ≠ 48 by omega, if_false]
          exact wA hne
        · intro hz
          simp only [Mem.N_nat, Function.update_apply, show (0:ℕ) ≠ 48 by omega, if_false]
          obtain ⟨_, hv⟩ := wB hz
          refine ⟨fun h => by omega, fun v hv' => ?_⟩
          obtain ⟨a, b, c⟩ := hv v hv'
          exact ⟨by omega, b, c⟩)
  exact ⟨t, Ev.mono e le_rfl, tA, tB, tn, tr⟩
def bgCmd (q : ℚ) : Cmd :=
  .seq (rsCmd q) (.seq (block (scanInitL q)) (.seq (scanLoop true) (scanLoop false)))
lemma kept_iff (M : Market m k) (x : LPSol m k) (q : ℚ) (J : Fin k) (w : Mem)
    (hI : RsInv M x q J (m+1) w) (i : Fin m) :
    M.bgKept x (q : ℝ) (2 * (q : ℝ)) i J ↔ (w.nat 47 = 1 ∧ w.real 59 ≤ M.reward i J ∧
      M.reward i J ≤ w.real 59 * ((1 + q : ℚ) : ℝ) ∧ ((1 - 2 * q : ℚ) : ℝ) ≤ M.pOn x i J) := by
  obtain ⟨hf, -, hmin⟩ := hI
  unfold Market.bgKept
  by_cases h47 : w.nat 47 = 1
  · obtain ⟨⟨c0, hc0, hp0, he0⟩, hm⟩ := hmin h47
    have href := bgRef_eq_some M x (q : ℝ) (2 * (q : ℝ)) J c0 (by omega) hp0
      (fun c hc hp => by rw [he0]; exact hm c (by omega) hp)
    rw [href, ← he0]
    push_cast
    constructor
    · rintro ⟨r, hr, h1, h2, h3⟩
      cases hr; exact ⟨h47, h1, h2, by linarith⟩
    · rintro ⟨-, h1, h2, h3⟩; exact ⟨_, rfl, h1, h2, by linarith⟩
  · have hnone := bgRef_eq_none M x (q : ℝ) (2 * (q : ℝ)) J (fun c hc hp => h47 (hf.mpr ⟨c, by omega, hp⟩))
    rw [hnone]
    simp [h47]
lemma greedy_out (E : Fin m → Fin k → Prop) (J : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ)
    (Qt Qb : ℕ → Prop)
    (hQt : ∀ r, Qt r ↔ ∃ h : r < L.length, E (L.get ⟨r, h⟩).2 J ∧ u r < 1 / 2)
    (hQb : ∀ r, Qb r ↔ ∃ h : r < L.length, E (L.get ⟨r, h⟩).2 J ∧ 1 / 2 ≤ u r) (z1 z2 : ℕ)
    (h1a : z1 = 0 → ∀ r < L.length, ¬ Qt r)
    (h1b : ∀ v, z1 = v + 1 → v < L.length ∧ Qt v ∧ ∀ r < v, ¬ Qt r)
    (h2a : z1 ≠ 0 → z2 = z1)
    (h2b : z1 = 0 → (z2 = 0 → ∀ r < L.length, ¬ Qb r) ∧
      ∀ v, z2 = v + 1 → v < L.length ∧ Qb v ∧ ∀ r < v, ¬ Qb r) :
    (if z2 = 0 then none else (L[z2 - 1]?).map Prod.fst) = greedyTopBot E J L u := by
  unfold greedyTopBot
  rcases Nat.eq_zero_or_pos z1 with hz | hz
  · rw [find_none' _ (fun r => by
      simp only [decide_eq_false_iff_not]
      exact fun h => h1a hz r.val r.isLt ((hQt r.val).mpr ⟨r.isLt, h⟩))]
    obtain ⟨h2a', h2b'⟩ := h2b hz
    rcases Nat.eq_zero_or_pos z2 with hz2 | hz2
    · rw [find_none' _ (fun r => by
        simp only [decide_eq_false_iff_not]
        exact fun h => h2a' hz2 r.val r.isLt ((hQb r.val).mpr ⟨r.isLt, h⟩))]
      simp [hz2]
    · obtain ⟨v, rfl⟩ : ∃ v, z2 = v + 1 := ⟨z2 - 1, by omega⟩
      obtain ⟨hv, hq, hmin⟩ := h2b' v rfl
      obtain ⟨hv', hq'⟩ := (hQb v).mp hq
      rw [find_some' _ ⟨v, hv⟩ (by simpa using hq') (fun r' hr' => by
        simp only [decide_eq_false_iff_not]
        exact fun h => hmin r'.val hr' ((hQb r'.val).mpr ⟨r'.isLt, h⟩))]
      simp [List.getElem?_eq_getElem hv]
  · obtain ⟨v, rfl⟩ : ∃ v, z1 = v + 1 := ⟨z1 - 1, by omega⟩
    obtain ⟨hv, hq, hmin⟩ := h1b v rfl
    obtain ⟨hv', hq'⟩ := (hQt v).mp hq
    rw [find_some' _ ⟨v, hv⟩ (by simpa using hq') (fun r' hr' => by
      simp only [decide_eq_false_iff_not]
      exact fun h => hmin r'.val hr' ((hQt r'.val).mpr ⟨r'.isLt, h⟩)), h2a (by omega)]
    simp [List.getElem?_eq_getElem hv]
theorem bg_spec (q : ℚ) (M : Market m k) (x : LPSol m k) (HR : ℕ) (s : Mem) (hc : Ctx M x HR s)
    (J : Fin k) (hJ : s.nat 5 = J.val) (L : List (ℕ × Fin m)) (u : ℕ → ℝ) (NB lenR : ℕ)
    (h6 : s.nat 6 = L.length) (h16 : s.nat 16 = NB) (h11 : s.nat 11 = lenR) (hNB : 64 ≤ NB)
    (hT : ∀ r (h : r < L.length), s.nat (NB + r) = (L.get ⟨r, h⟩).2.val)
    (hco : ∀ r < L.length, s.real (HR + lenR + r) = u r) :
    ∃ t, Ev (bgCmd q) s t ((m+1)*(m*38+36)+4 + 5 + (L.length*45+2) + (L.length*45+2)) ∧
      (if t.nat 0 = 0 then none else (L[t.nat 0 - 1]?).map Prod.fst) =
        M.bgRule x (q : ℝ) (2 * (q : ℝ)) J L u := by
  have hHR := hc.hHR
  obtain ⟨s1, e1, hI, s1n, s1r⟩ := rsCmd_spec q M x HR s hc J hJ
  have hc1 : Ctx M x HR s1 := hc.frame (fun r hr => s1n r (by omega)) (fun r hr => s1r r hr)
  set s2 := execList (scanInitL q) s1 with hs2
  have e2 := Ev.blk2 (l := scanInitL q) (by simp [scanInitL, Plain]) s1
  have s2n : ∀ r, r ≠ 0 → s2.nat r = s1.nat r := fun r h => by
    simp [s2, scanInitL, execList, exec, Function.update_apply, h]
  have s2r : ∀ r, r ≠ 40 → r ≠ 41 → r ≠ 42 → r ≠ 60 → s2.real r = s1.real r := fun r a b c d => by
    simp [s2, scanInitL, execList, exec, Function.update_apply, a, b, c, d]
  have s2_0 : s2.nat 0 = 0 := by simp [s2, scanInitL, execList, exec]
  have s2_41 : s2.real 41 = 1/2 := by simp [s2, scanInitL, execList, exec, Function.update_apply]
  have s2_40 : s2.real 40 = s1.real 59 * ((1 + q : ℚ) : ℝ) := by
    simp [s2, scanInitL, execList, exec, Function.update_apply]
  have s2_42 : s2.real 42 = ((1 - 2 * q : ℚ) : ℝ) := by
    simp [s2, scanInitL, execList, exec, Function.update_apply]
  rw [← hs2] at e2
  clear_value s2
  have hc2 : Ctx M x HR s2 := hc1.frame (fun r hr => s2n r (by omega))
    (fun r hr => s2r r (by omega) (by omega) (by omega) (by omega))
  have s2_47 : s2.nat 47 = s1.nat 47 := s2n 47 (by omega)
  have s2_59 : s2.real 59 = s1.real 59 := s2r 59 (by omega) (by omega) (by omega) (by omega)
  have h47le : s2.nat 47 ≤ 1 := by rw [s2_47]; exact hI.2.1
  let T : Fin L.length → Fin m := fun r => (L.get r).2
  have hT2 : ∀ r (h : r < L.length), s2.nat (NB + r) = (T ⟨r, h⟩).val := fun r h => by
    rw [s2n _ (by omega), s1n _ (by omega)]; exact hT r h
  have hco2 : ∀ r < L.length, s2.real (HR + lenR + r) = u r := fun r h => by
    rw [s2r _ (by omega) (by omega) (by omega) (by omega), s1r _ (by omega)]; exact hco r h
  obtain ⟨s3, e3, -, h3b, s3n, s3r⟩ := scanLoop_spec true M x HR s2 hc2 J
    (by rw [s2n 5 (by omega), s1n 5 (by omega)]; exact hJ) NB lenR L.length
    (by rw [s2n 6 (by omega), s1n 6 (by omega)]; exact h6)
    (by rw [s2n 16 (by omega), s1n 16 (by omega)]; exact h16)
    (by rw [s2n 11 (by omega), s1n 11 (by omega)]; exact h11) hNB T hT2 u hco2 s2_41 h47le
  have hc3 : Ctx M x HR s3 := hc2.frame (fun r hr => s3n r (by omega) (by omega) (by omega))
    (fun r hr => s3r r (by omega))
  obtain ⟨s4, e4, h4a, h4b, -, -⟩ := scanLoop_spec false M x HR s3 hc3 J
    (by rw [s3n 5 (by omega) (by omega) (by omega), s2n 5 (by omega), s1n 5 (by omega)]; exact hJ)
    NB lenR L.length
    (by rw [s3n 6 (by omega) (by omega) (by omega), s2n 6 (by omega), s1n 6 (by omega)]; exact h6)
    (by rw [s3n 16 (by omega) (by omega) (by omega), s2n 16 (by omega), s1n 16 (by omega)]; exact h16)
    (by rw [s3n 11 (by omega) (by omega) (by omega), s2n 11 (by omega), s1n 11 (by omega)]; exact h11)
    hNB T (fun r h => by rw [s3n _ (by omega) (by omega) (by omega)]; exact hT2 r h) u
    (fun r h => by rw [s3r _ (by omega)]; exact hco2 r h)
    (by rw [s3r 41 (by omega)]; exact s2_41)
    (by rw [s3n 47 (by omega) (by omega) (by omega)]; exact h47le)
  refine ⟨s4, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 e4))) (by simp [scanInitL]; ring_nf; omega), ?_⟩
  have s3_47 : s3.nat 47 = s2.nat 47 := s3n 47 (by omega) (by omega) (by omega)
  rw [s3_47, s3r 59 (by omega), s3r 40 (by omega), s3r 42 (by omega)] at h4b
  have hk := kept_iff M x q J s1 hI
  unfold Market.bgRule
  refine greedy_out _ J L u
    (ScanQ M x J true (s2.nat 47 = 1) (s2.real 59) (s2.real 40) (s2.real 42) T u)
    (ScanQ M x J false (s2.nat 47 = 1) (s2.real 59) (s2.real 40) (s2.real 42) T u)
    (fun r => exists_congr (fun h => ?_)) (fun r => exists_congr (fun h => ?_)) (s3.nat 0) (s4.nat 0)
    (h3b s2_0).1 (h3b s2_0).2 h4a h4b
  · rw [hk, s2_47, s2_59, s2_40, s2_42]
    simp only [CoinOK, if_true, T, and_assoc]
  · rw [hk, s2_47, s2_59, s2_40, s2_42]
    simp only [CoinOK, Bool.false_eq_true, if_false, T, and_assoc]
end SBMRam2


