-- Prove2me | Definitions.hex_bc.hex_a0.Def_ImpulseGames_IG_C1
-- name    : ImpulseGames_IG_C1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:42:26.924104+00:00
-- url     : https://prove2.me/theorems/bca09253-ae3a-41b6-b892-efb3a290f459
-- title:
--   Impulse games: Itô/stopping-time infrastructure (part 1)
-- statement:
--   Infrastructure library (part 1) for the verification theorem of nonzero-sum stochastic differential games with impulse controls: elementary lemmas on stages, exit times and realizations of impulse strategies; hitting/exit times of continuous adapted paths are stopping times under the usual conditions; stage indicators are measurable; second and fourth moment bounds, Lenglart-type truncation, and partial-sum identification for the dyadic step-sum approximations of the Brownian Itô integral.
--
--   **Formalization Note** Supporting lemmas only; no new mathematical objects beyond helper definitions (step coefficients, alive times, piece endpoints).
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, arXiv:1605.00039v4, Section 3 (Theorem 3.3 proof) — supporting infrastructure

import Mathlib
import Definitions.hex_97.hex_7f.Def_ImpulseGames_Verification_Game
import Definitions.hex_03.hex_d8.Def_ImpulseGames_Verification_QVI

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

variable {d : ℕ}

lemma le_exitAfter (p : ℝ≥0 → State d) (t₀ : ℝ≥0∞) (O : Set (State d)) :
    t₀ ≤ exitAfter p t₀ O := by
  unfold exitAfter
  exact le_iInf₂ fun s hs => hs.1.le

lemma exitAfter_le {p : ℝ≥0 → State d} {t₀ : ℝ≥0∞} {O : Set (State d)} {s : ℝ≥0}
    (h1 : t₀ < s) (h2 : p s ∉ O) : exitAfter p t₀ O ≤ s :=
  iInf₂_le (f := fun (s : ℝ≥0) (_ : t₀ < (s : ℝ≥0∞) ∧ p s ∉ O) => (s : ℝ≥0∞)) s ⟨h1, h2⟩

lemma mem_of_lt_exitAfter {p : ℝ≥0 → State d} {t₀ : ℝ≥0∞} {O : Set (State d)} {s : ℝ≥0}
    (h1 : t₀ < s) (h2 : (s : ℝ≥0∞) < exitAfter p t₀ O) : p s ∈ O := by
  by_contra h
  exact absurd (exitAfter_le h1 h) (not_le.2 h2)

lemma not_mem_exitAfter {p : ℝ≥0 → State d} {t₀ : ℝ≥0∞} {O : Set (State d)}
    (hO : IsOpen O) (hp : ContinuousOn p {s | t₀ ≤ (s : ℝ≥0∞)})
    (hfin : exitAfter p t₀ O < ⊤) : p (exitAfter p t₀ O).toNNReal ∉ O := by
  set a := exitAfter p t₀ O with ha_def
  set a' := a.toNNReal
  have ha : (a' : ℝ≥0∞) = a := ENNReal.coe_toNNReal hfin.ne
  intro hin
  have hle : t₀ ≤ (a' : ℝ≥0∞) := by rw [ha]; exact le_exitAfter _ _ _
  have hcont : ContinuousWithinAt p (Set.Ici a') a' :=
    (hp a' hle).mono (fun s hs => le_trans hle (by exact_mod_cast hs))
  have hev : p ⁻¹' O ∈ 𝓝[Set.Ici a'] a' := hcont (hO.mem_nhds hin)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hau : a < (u : ℝ≥0∞) := by rw [← ha]; exact_mod_cast hu
  rw [ha_def] at hau
  unfold exitAfter at hau
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 hau
  obtain ⟨hs1, hs2⟩ := iInf_lt_iff.1 hs
  have has : a ≤ (s : ℝ≥0∞) := exitAfter_le hs1.1 hs1.2
  have : a' ≤ s := by
    have : (a' : ℝ≥0∞) ≤ s := by rw [ha]; exact has
    exact_mod_cast this
  exact hs1.2 (hsub ⟨this, by exact_mod_cast hs2⟩)

variable {k : ℕ} (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)

lemma time_zero : (stage G x π y 0).time = 0 := rfl

lemma time_succ (n : ℕ) : (stage G x π y (n + 1)).time =
    min (exitAfter (stage G x π y n).path (stage G x π y n).time (π.C .one))
      (exitAfter (stage G x π y n).path (stage G x π y n).time (π.C .two)) := rfl

lemma path_succ (n : ℕ) (s : ℝ≥0) : (stage G x π y (n + 1)).path s =
    if (s : ℝ≥0∞) < (stage G x π y (n + 1)).time then (stage G x π y n).path s
    else y (n + 1) s := rfl

lemma exitS_succ (n : ℕ) : (stage G x π y (n + 1)).exitS =
    exitAfter (stage G x π y n).path (stage G x π y n).time G.S := rfl

lemma mover_succ (n : ℕ) : (stage G x π y (n + 1)).mover =
    if exitAfter (stage G x π y n).path (stage G x π y n).time (π.C .one) ≤
      exitAfter (stage G x π y n).path (stage G x π y n).time (π.C .two) then .one else .two :=
  rfl

lemma pre_succ (n : ℕ) : (stage G x π y (n + 1)).pre =
    (stage G x π y n).path (stage G x π y (n + 1)).time.toNNReal := rfl

lemma post_succ (n : ℕ) : (stage G x π y (n + 1)).post =
    if (stage G x π y (n + 1)).time < ⊤ then
      G.Γ (stage G x π y (n + 1)).mover (stage G x π y (n + 1)).pre
        (π.ξ (stage G x π y (n + 1)).mover (stage G x π y (n + 1)).pre) else 0 := rfl

lemma time_le_succ (n : ℕ) : (stage G x π y n).time ≤ (stage G x π y (n + 1)).time := by
  rw [time_succ]; exact le_min (le_exitAfter _ _ _) (le_exitAfter _ _ _)

lemma time_mono : Monotone (fun n => (stage G x π y n).time) :=
  monotone_nat_of_le_succ (time_le_succ G x π y)

lemma time_succ_of_mover (n : ℕ) (i : Player) (h : (stage G x π y (n + 1)).mover = i) :
    (stage G x π y (n + 1)).time =
      exitAfter (stage G x π y n).path (stage G x π y n).time (π.C i) := by
  rw [mover_succ] at h
  rw [time_succ]
  split_ifs at h with h1
  · subst h; exact min_eq_left h1
  · subst h; exact min_eq_right (le_of_lt (not_le.1 h1))

lemma path_eq_y (n : ℕ) (s : ℝ≥0) (h : (stage G x π y n).time ≤ s) :
    (stage G x π y n).path s = y n s := by
  cases n with
  | zero => rfl
  | succ n => rw [path_succ, if_neg (not_lt.2 h)]

lemma path_stable (n m : ℕ) (hnm : n ≤ m) (s : ℝ≥0)
    (hs : (s : ℝ≥0∞) < (stage G x π y (n + 1)).time) :
    (stage G x π y m).path s = (stage G x π y n).path s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [path_succ, if_pos (lt_of_lt_of_le hs (time_mono G x π y (by omega)))]
    exact ih

lemma alive_zero : alive G x π y 0 := by
  intro h hh
  obtain rfl : h = 0 := by omega
  simp [stage]

lemma alive_mono {n m : ℕ} (h : m ≤ n) (hn : alive G x π y n) : alive G x π y m :=
  fun j hj => hn j (le_trans hj h)

lemma alive_iff (n : ℕ) : alive G x π y n ↔ (n : ℕ∞) ≤ kbar G x π y := by
  constructor
  · intro h
    exact le_iSup₂ (f := fun (n : ℕ) (_ : alive G x π y n) => (n : ℕ∞)) n h
  · intro h
    by_contra hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (alive_zero G x π y)
    have : kbar G x π y ≤ ((n - 1 : ℕ) : ℕ∞) := by
      unfold kbar
      refine iSup₂_le fun m hm => ?_
      have : m < n := by
        by_contra hmn; exact hn (alive_mono G x π y (not_lt.1 hmn) hm)
      exact_mod_cast (by omega : m ≤ n - 1)
    have := le_trans h this
    have : n ≤ n - 1 := by exact_mod_cast this
    omega

lemma not_alive_succ_kbar (hk : kbar G x π y ≠ ⊤) :
    alive G x π y (kbar G x π y).toNat ∧ ¬ alive G x π y ((kbar G x π y).toNat + 1) := by
  constructor
  · rw [alive_iff, ENat.coe_toNat hk]
  · rw [alive_iff]
    intro h
    have h2 : (((kbar G x π y).toNat + 1 : ℕ) : ℕ∞) ≤ ((kbar G x π y).toNat : ℕ∞) := by
      rwa [ENat.coe_toNat hk]
    have : (kbar G x π y).toNat + 1 ≤ (kbar G x π y).toNat := by exact_mod_cast h2
    omega

lemma exitS_le_time_of_not_alive (n : ℕ) (hn : alive G x π y n)
    (hn1 : ¬ alive G x π y (n + 1)) :
    (stage G x π y (n + 1)).exitS ≤ (stage G x π y (n + 1)).time := by
  by_contra hlt
  apply hn1
  intro j hj
  rcases Nat.lt_or_ge j (n + 1) with h | h
  · exact hn j (by omega)
  · obtain rfl : j = n + 1 := by omega
    exact not_le.1 hlt

lemma ctrl_eq (n : ℕ) (s : ℝ≥0) (hn : (n : ℕ∞) ≤ kbar G x π y)
    (h1 : (stage G x π y n).time ≤ (s : ℝ≥0∞))
    (h2 : (n : ℕ∞) < kbar G x π y → (s : ℝ≥0∞) < (stage G x π y (n + 1)).time) :
    ctrl G x π y s = y n s := by
  unfold ctrl
  split_ifs with hk
  · have hlt : (n : ℕ∞) < kbar G x π y := by rw [hk]; exact ENat.coe_lt_top n
    have hconst : ∀ m ≥ n, (stage G x π y m).path s = y n s := by
      intro m hm
      rw [path_stable G x π y n m hm s (h2 hlt), path_eq_y G x π y n s h1]
    have ht : Tendsto (fun m => (stage G x π y m).path s) atTop (𝓝 (y n s)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => (hconst m hm).symm⟩)
    exact ht.limUnder_eq
  · have hK : n ≤ (kbar G x π y).toNat := by
      have : (n : ℕ∞) ≤ ((kbar G x π y).toNat : ℕ∞) := by rwa [ENat.coe_toNat hk]
      exact_mod_cast this
    rcases Nat.lt_or_ge n (kbar G x π y).toNat with hlt | hge
    · have hlt' : (n : ℕ∞) < kbar G x π y := by
        rw [← ENat.coe_toNat hk]; exact_mod_cast hlt
      rw [path_stable G x π y n _ hK s (h2 hlt'), path_eq_y G x π y n s h1]
    · obtain heq : (kbar G x π y).toNat = n := by omega
      rw [heq, path_eq_y G x π y n s h1]

lemma exists_index (s : ℝ≥0)
    (hlim : kbar G x π y = ⊤ → Tendsto (fun n => (stage G x π y n).time) atTop
      (𝓝 (⨆ n, (stage G x π y n).exitS)))
    (hs : (s : ℝ≥0∞) < exitTime G x π y) :
    ∃ n : ℕ, (n : ℕ∞) ≤ kbar G x π y ∧ (stage G x π y n).time ≤ (s : ℝ≥0∞) ∧
      ((n : ℕ∞) < kbar G x π y → (s : ℝ≥0∞) < (stage G x π y (n + 1)).time) := by
  classical
  by_cases hex : ∃ m : ℕ, (m : ℕ∞) ≤ kbar G x π y ∧ (s : ℝ≥0∞) < (stage G x π y m).time
  · set m := Nat.find hex with hm_def
    have hm := Nat.find_spec hex
    have hm0 : m ≠ 0 := by
      intro h0
      have := hm.2
      rw [← hm_def, h0, time_zero] at this
      exact absurd this (by simp)
    refine ⟨m - 1, ?_, ?_, ?_⟩
    · exact le_trans (by exact_mod_cast (Nat.sub_le m 1)) hm.1
    · have hmin := Nat.find_min hex (show m - 1 < m by omega)
      push_neg at hmin
      exact hmin (le_trans (by exact_mod_cast (Nat.sub_le m 1)) hm.1)
    · intro _
      have : m - 1 + 1 = m := by omega
      rw [this]; exact hm.2
  · push_neg at hex
    by_cases hk : kbar G x π y = ⊤
    · exfalso
      have hle : (⨆ n, (stage G x π y n).exitS) ≤ (s : ℝ≥0∞) :=
        le_of_tendsto' (hlim hk) (fun n => hex n (by rw [hk]; exact le_top))
      unfold exitTime at hs
      rw [if_pos hk] at hs
      exact absurd hs (not_lt.2 hle)
    · refine ⟨(kbar G x π y).toNat, by rw [ENat.coe_toNat hk], ?_, ?_⟩
      · exact hex _ (by rw [ENat.coe_toNat hk])
      · intro h; rw [ENat.coe_toNat hk] at h; exact absurd h (lt_irrefl _)

lemma count_zero (i : Player) : count G x π y i 0 = 0 := by
  simp [count]

lemma count_succ (i : Player) (l : ℕ) : count G x π y i (l + 1) =
    count G x π y i l + if (stage G x π y (l + 1)).mover = i then 1 else 0 := by
  classical
  unfold count
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_Icc_succ_top (by omega)]

lemma count_mono (i : Player) : Monotone (count G x π y i) := by
  apply monotone_nat_of_le_succ
  intro l; rw [count_succ]; omega

lemma eta_eq (i : Player) (n : ℕ) (hm : (stage G x π y n).mover = i) (hn : 1 ≤ n) :
    eta G x π y i (count G x π y i n) = n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hc : count G x π y i (n' + 1) = count G x π y i n' + 1 := by
    rw [count_succ, if_pos hm]
  unfold eta
  apply le_antisymm
  · exact Nat.sInf_le rfl
  · apply le_csInf (s := {l | count G x π y i l = count G x π y i (n' + 1)}) ⟨n' + 1, rfl⟩
    intro l hl
    simp only [Set.mem_setOf_eq] at hl
    by_contra hlt
    have := count_mono G x π y i (show l ≤ n' by omega)
    omega

lemma count_pos (i : Player) (n : ℕ) (hm : (stage G x π y n).mover = i) (hn : 1 ≤ n) :
    1 ≤ count G x π y i n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [count_succ, if_pos hm]; omega

lemma mem_interventionTimes (n : ℕ) (hn : 1 ≤ n) (hk : (n : ℕ∞) ≤ kbar G x π y)
    (hlt : (stage G x π y n).time < exitTime G x π y) :
    (stage G x π y n).time ∈ interventionTimes G x π y := by
  set i := (stage G x π y n).mover with hi
  have hc : ((count G x π y i n : ℕ) : ℕ∞) ≤ kbarI G x π y i :=
    le_iSup₂ (f := fun (l : ℕ) (_ : (l : ℕ∞) ≤ kbar G x π y) => (count G x π y i l : ℕ∞)) n hk
  have hT : interTime G x π y i (count G x π y i n) = (stage G x π y n).time := by
    unfold interTime; rw [if_pos hc, eta_eq G x π y i n hi.symm hn]
  exact ⟨i, count G x π y i n, count_pos G x π y i n hi.symm hn, by rw [hT]; exact hlt,
    hT.symm⟩

lemma eta_spec (i : Player) (c : ℕ) (hc : 1 ≤ c)
    (hlt : interTime G x π y i c < exitTime G x π y) :
    (c : ℕ∞) ≤ kbarI G x π y i ∧ 1 ≤ eta G x π y i c ∧
      ((eta G x π y i c : ℕ) : ℕ∞) ≤ kbar G x π y ∧
      (stage G x π y (eta G x π y i c)).mover = i ∧
      interTime G x π y i c = (stage G x π y (eta G x π y i c)).time := by
  classical
  have hcI : (c : ℕ∞) ≤ kbarI G x π y i := by
    by_contra h
    unfold interTime at hlt
    rw [if_neg h] at hlt
    exact lt_irrefl _ hlt

  have hl : ∃ l : ℕ, (l : ℕ∞) ≤ kbar G x π y ∧ c ≤ count G x π y i l := by
    by_contra hno
    push_neg at hno
    have : kbarI G x π y i ≤ ((c - 1 : ℕ) : ℕ∞) := by
      unfold kbarI
      refine iSup₂_le fun l hl => ?_
      have := hno l hl
      exact_mod_cast (by omega : count G x π y i l ≤ c - 1)
    have := le_trans hcI this
    have : c ≤ c - 1 := by exact_mod_cast this
    omega
  obtain ⟨l, hlk, hcl⟩ := hl
  have hex : ∃ l', c ≤ count G x π y i l' := ⟨l, hcl⟩
  set l' := Nat.find hex with hl'
  have hl'spec : c ≤ count G x π y i l' := Nat.find_spec hex
  have hl'le : l' ≤ l := Nat.find_min' hex hcl
  have hl'0 : l' ≠ 0 := by
    intro h0; rw [h0, count_zero] at hl'spec; omega
  have hl'eq : count G x π y i l' = c := by
    have hmin := Nat.find_min hex (show l' - 1 < l' by omega)
    push_neg at hmin
    have := count_succ G x π y i (l' - 1)
    rw [show l' - 1 + 1 = l' by omega] at this
    split_ifs at this <;> omega
  have hne : {j | count G x π y i j = c}.Nonempty := ⟨l', hl'eq⟩
  have hmem : count G x π y i (eta G x π y i c) = c := Nat.sInf_mem hne
  have hetale : eta G x π y i c ≤ l' := Nat.sInf_le hl'eq
  have heta0 : 1 ≤ eta G x π y i c := by
    by_contra h0
    have : eta G x π y i c = 0 := by omega
    rw [this, count_zero] at hmem; omega
  have hmover : (stage G x π y (eta G x π y i c)).mover = i := by
    have hprev : count G x π y i (eta G x π y i c - 1) ≠ c :=
      Nat.notMem_of_lt_sInf (s := {j | count G x π y i j = c})
        (show eta G x π y i c - 1 < eta G x π y i c by omega)
    have := count_succ G x π y i (eta G x π y i c - 1)
    rw [show eta G x π y i c - 1 + 1 = eta G x π y i c by omega] at this
    by_contra hm
    rw [if_neg hm] at this
    omega
  refine ⟨hcI, heta0, le_trans (by exact_mod_cast (le_trans hetale hl'le)) hlk, hmover, ?_⟩
  unfold interTime; rw [if_pos hcI]

lemma nhds_ev (n : ℕ) (s : ℝ≥0)
    (h2 : (n : ℕ∞) < kbar G x π y → (s : ℝ≥0∞) < (stage G x π y (n + 1)).time) :
    {s' : ℝ≥0 | (n : ℕ∞) < kbar G x π y → (s' : ℝ≥0∞) < (stage G x π y (n + 1)).time}
      ∈ 𝓝 s := by
  by_cases h : (n : ℕ∞) < kbar G x π y
  · have hopen : IsOpen {s' : ℝ≥0 | (s' : ℝ≥0∞) < (stage G x π y (n + 1)).time} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    filter_upwards [hopen.mem_nhds (h2 h)] with s' hs' _ using hs'
  · exact Filter.univ_mem' (fun s' h' => absurd h' h)

section Main

variable
    (hcont : ∀ n, alive G x π y n →
      ContinuousOn (y n) {s | (stage G x π y n).time ≤ (s : ℝ≥0∞)})
    (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post)
    (hlim : kbar G x π y = ⊤ → Tendsto (fun n => (stage G x π y n).time) atTop
      (𝓝 (⨆ n, (stage G x π y n).exitS)))

include hcont hlim in
lemma rcont (s : ℝ≥0) (hs : (s : ℝ≥0∞) < exitTime G x π y) :
    ContinuousWithinAt (ctrl G x π y) (Set.Ici s) s := by
  obtain ⟨n, hn, h1, h2⟩ := exists_index G x π y s hlim hs
  have hyc : ContinuousWithinAt (y n) (Set.Ici s) s :=
    ((hcont n ((alive_iff G x π y n).2 hn)) s h1).mono
      (fun s' hs' => le_trans h1 (by exact_mod_cast hs'))
  refine hyc.congr_of_eventuallyEq ?_ (ctrl_eq G x π y n s hn h1 h2)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (nhds_ev G x π y n s h2)]
    with s' hs' hs''
  exact ctrl_eq G x π y n s' hn (le_trans h1 (by exact_mod_cast hs')) hs''

include hcont hlim in
lemma ccont (s : ℝ≥0) (hs : (s : ℝ≥0∞) < exitTime G x π y)
    (hnot : (s : ℝ≥0∞) ∉ interventionTimes G x π y) :
    ContinuousAt (ctrl G x π y) s := by
  obtain ⟨n, hn, h1, h2⟩ := exists_index G x π y s hlim hs
  have hgood : {s' : ℝ≥0 | (stage G x π y n).time ≤ (s' : ℝ≥0∞)} ∈ 𝓝 s := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Filter.univ_mem' (fun s' => by simp [time_zero])
    · have hne : (stage G x π y n).time ≠ s := by
        intro heq; apply hnot; rw [← heq]
        exact mem_interventionTimes G x π y n hpos hn (by rw [heq]; exact hs)
      have hlt : (stage G x π y n).time < s := lt_of_le_of_ne h1 hne
      filter_upwards [(isOpen_lt continuous_const ENNReal.continuous_coe).mem_nhds hlt]
        with s' hs' using le_of_lt hs'
  have hyc : ContinuousAt (y n) s :=
    (hcont n ((alive_iff G x π y n).2 hn)).continuousAt hgood
  refine hyc.congr ?_
  filter_upwards [hgood, nhds_ev G x π y n s h2] with s' a b
  exact (ctrl_eq G x π y n s' hn a b).symm

include hcont hpost in
lemma jump (hπ : ∀ i, IsOpen (π.C i)) (i : Player) (c : ℕ) (hc : 1 ≤ c)
    (hlt : interTime G x π y i c < exitTime G x π y) :
    impulse G x π y i c = π.ξ i (preState G x π y i c) ∧
      preState G x π y i c ∉ π.C i ∧
      ((stage G x π y (eta G x π y i c)).time <
          (stage G x π y (eta G x π y i c + 1)).time →
        ctrl G x π y (interTime G x π y i c).toNNReal =
          G.Γ i (preState G x π y i c) (impulse G x π y i c)) := by
  obtain ⟨hcI, he1, hek, hmov, hIT⟩ := eta_spec G x π y i c hc hlt
  have himp : impulse G x π y i c = π.ξ i (preState G x π y i c) := by
    unfold impulse; rw [if_pos hcI]
  refine ⟨himp, ?_, ?_⟩
  · unfold preState
    obtain ⟨e', he'⟩ : ∃ e', eta G x π y i c = e' + 1 := ⟨eta G x π y i c - 1, by omega⟩
    rw [he'] at hmov hek hIT ⊢
    rw [pre_succ, time_succ_of_mover G x π y e' i hmov]
    apply not_mem_exitAfter (hπ i)
    · have ha : alive G x π y e' :=
        (alive_iff G x π y e').2 (le_trans (by exact_mod_cast (Nat.le_succ e')) hek)
      exact (hcont e' ha).congr (fun s hs => path_eq_y G x π y e' s hs)
    · rw [← time_succ_of_mover G x π y e' i hmov, ← hIT]; exact lt_of_lt_of_le hlt le_top
  · intro hlt2
    rw [himp]
    unfold preState
    obtain ⟨e', he'⟩ : ∃ e', eta G x π y i c = e' + 1 := ⟨eta G x π y i c - 1, by omega⟩
    rw [he'] at hmov hek hIT hlt2 ⊢
    have hfin : (stage G x π y (e' + 1)).time < ⊤ := by
      rw [← hIT]; exact lt_of_lt_of_le hlt le_top
    have hco : (((stage G x π y (e' + 1)).time.toNNReal : ℝ≥0) : ℝ≥0∞) =
        (stage G x π y (e' + 1)).time := ENNReal.coe_toNNReal hfin.ne
    rw [hIT, ctrl_eq G x π y (e' + 1) _ hek (by rw [hco]) (fun _ => by rw [hco]; exact hlt2),
      hpost (e' + 1) ((alive_iff G x π y _).2 hek) hfin, post_succ, if_pos hfin, hmov]

include hlim in
lemma stays (s : ℝ≥0) (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < exitTime G x π y)
    (hnot : (s : ℝ≥0∞) ∉ interventionTimes G x π y) :
    ctrl G x π y s ∈ π.C .one ∩ π.C .two := by
  obtain ⟨n, hn, h1, h2⟩ := exists_index G x π y s hlim hs
  have hlt1 : (stage G x π y n).time < s := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [time_zero]; exact_mod_cast hs0
    · refine lt_of_le_of_ne h1 (fun heq => hnot ?_)
      rw [← heq]
      exact mem_interventionTimes G x π y n hpos hn (by rw [heq]; exact hs)
  have hlt2 : (s : ℝ≥0∞) < (stage G x π y (n + 1)).time := by
    by_cases hk : (n : ℕ∞) < kbar G x π y
    · exact h2 hk
    · have hkn : kbar G x π y = n := le_antisymm (not_lt.1 hk) hn
      have hkt : kbar G x π y ≠ ⊤ := by rw [hkn]; exact ENat.coe_ne_top n
      have htn : (kbar G x π y).toNat = n := by rw [hkn]; rfl
      obtain ⟨ha, hna⟩ := not_alive_succ_kbar G x π y hkt
      rw [htn] at ha hna
      have := exitS_le_time_of_not_alive G x π y n ha hna
      have hE : exitTime G x π y = (stage G x π y (n + 1)).exitS := by
        unfold exitTime; rw [if_neg hkt, htn]
      rw [hE] at hs; exact lt_of_lt_of_le hs this
  rw [ctrl_eq G x π y n s hn h1 h2, ← path_eq_y G x π y n s h1]
  rw [time_succ] at hlt2
  exact ⟨mem_of_lt_exitAfter hlt1 (lt_of_lt_of_le hlt2 (min_le_left _ _)),
    mem_of_lt_exitAfter hlt1 (lt_of_lt_of_le hlt2 (min_le_right _ _))⟩

end Main

section Real

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m)
  (W : ℝ≥0 → Ω → (Fin k → ℝ))

lemma real_cont {Y : ℕ → ℝ≥0 → Ω → State d} (hY : IsRealization P 𝔽 W G x π Y) (ω : Ω)
    (n : ℕ) (ha : alive G x π (pathOf Y ω) n) :
    ContinuousOn (pathOf Y ω n) {s | (stage G x π (pathOf Y ω) n).time ≤ (s : ℝ≥0∞)} := by
  have h := (hY.1 n).1 ω
  simp only [if_pos ha] at h
  exact h

lemma real_post {Y : ℕ → ℝ≥0 → Ω → State d} (hY : IsRealization P 𝔽 W G x π Y) (ω : Ω)
    (n : ℕ) (ha : alive G x π (pathOf Y ω) n) (hf : (stage G x π (pathOf Y ω) n).time < ⊤) :
    pathOf Y ω n (stage G x π (pathOf Y ω) n).time.toNNReal =
      (stage G x π (pathOf Y ω) n).post := by
  have h := (hY.1 n).2.2.1 ω
  simp only [if_pos ha] at h
  exact h hf

end Real

section Mem

variable (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post)

include hpost in
lemma post_pre_mem (hG : G.Standing) (hx : x ∈ G.S) (hπ : ∀ i, ∀ z ∈ G.S, π.ξ i z ∈ G.Z i) :
    ∀ n, alive G x π y n → (stage G x π y n).post ∈ G.S ∧
      (1 ≤ n → (stage G x π y n).pre ∈ G.S) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hx, fun h => absurd h (by omega)⟩
  | succ n ih =>
    intro ha
    have han : alive G x π y n := alive_mono G x π y (Nat.le_succ n) ha
    have hlt : (stage G x π y (n + 1)).time < (stage G x π y (n + 1)).exitS := ha (n + 1) le_rfl
    have hfin : (stage G x π y (n + 1)).time < ⊤ := lt_of_lt_of_le hlt le_top
    have hco : (((stage G x π y (n + 1)).time.toNNReal : ℝ≥0) : ℝ≥0∞) =
        (stage G x π y (n + 1)).time := ENNReal.coe_toNNReal hfin.ne
    have hpre : (stage G x π y (n + 1)).pre ∈ G.S := by
      rw [pre_succ]
      rcases lt_or_eq_of_le (time_le_succ G x π y n) with h | h
      · apply mem_of_lt_exitAfter (t₀ := (stage G x π y n).time)
        · rw [hco]; exact h
        · rw [hco, ← exitS_succ]; exact hlt
      · have hfn : (stage G x π y n).time < ⊤ := by rw [h]; exact hfin
        have : (stage G x π y (n + 1)).time.toNNReal = (stage G x π y n).time.toNNReal := by
          rw [h]
        rw [this, path_eq_y G x π y n _ (by rw [ENNReal.coe_toNNReal hfn.ne]),
          hpost n han hfn]
        exact (ih han).1
    refine ⟨?_, fun _ => hpre⟩
    rw [post_succ, if_pos hfin]
    exact hG.2.2.2.2.1 _ _ hpre _ (hπ _ _ hpre)

end Mem

end IG
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG.Hit

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

lemma exitAfter_lt_iff (y : ℝ≥0 → State d) (t₀ t : ℝ≥0∞) (O : Set (State d)) :
    exitAfter y t₀ O < t ↔ ∃ s : ℝ≥0, t₀ < s ∧ y s ∉ O ∧ (s : ℝ≥0∞) < t := by
  unfold exitAfter
  constructor
  · intro h
    obtain ⟨s, hs⟩ := iInf_lt_iff.1 h
    obtain ⟨hp, hs'⟩ := iInf_lt_iff.1 hs
    exact ⟨s, hp.1, hp.2, hs'⟩
  · rintro ⟨s, h1, h2, h3⟩
    exact lt_of_le_of_lt (iInf₂_le (f := fun (s : ℝ≥0) (_ : t₀ < (s : ℝ≥0∞) ∧ y s ∉ O) =>
      (s : ℝ≥0∞)) s ⟨h1, h2⟩) h3

lemma isOpen_gt (a : ℝ≥0∞) : IsOpen {r : ℝ≥0 | a < (r : ℝ≥0∞)} :=
  isOpen_lt continuous_const ENNReal.continuous_coe

lemma isStoppingTime_of_lt (𝔽 : Filtration ℝ≥0 m)
    (hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s) (E : Ω → ℝ≥0∞)
    (hE : ∀ t : ℝ≥0, MeasurableSet[𝔽 t] {ω | E ω < (t : ℝ≥0∞)}) :
    IsStoppingTime 𝔽 (fun ω => (E ω : WithTop ℝ≥0)) := by
  intro t
  change MeasurableSet[𝔽 t] {ω | E ω ≤ (t : ℝ≥0∞)}
  rw [hrc t]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro s hs
  have hst : 0 < s - t := tsub_pos_of_lt hs
  set ε : ℕ → ℝ≥0 := fun n => (s - t) / ((n : ℝ≥0) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => div_pos hst (by positivity)
  have hεle : ∀ n, t + ε n ≤ s := by
    intro n
    have : ε n ≤ s - t := by
      rw [hε]; exact div_le_self (le_of_lt hst) (by simp)
    calc t + ε n ≤ t + (s - t) := add_le_add_right this t
      _ = s := add_tsub_cancel_of_le (le_of_lt hs)
  have heq : {ω | E ω ≤ (t : ℝ≥0∞)} = ⋂ n : ℕ, {ω | E ω < ((t + ε n : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h n
      refine lt_of_le_of_lt h ?_
      exact_mod_cast lt_add_of_pos_right t (hεpos n)
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ε n < δ := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((s - t) / δ)
        refine ⟨n, ?_⟩
        have h1 : (s - t) / δ < (n : ℝ≥0) + 1 := hn.trans (lt_add_one _)
        rw [div_lt_iff₀ hδ] at h1
        show (s - t) / ((n : ℝ≥0) + 1) < δ
        rw [div_lt_iff₀ (by positivity)]
        rwa [mul_comm]
      refine le_of_lt (lt_of_lt_of_le (h n) ?_)
      exact_mod_cast add_le_add_right (le_of_lt hn) t
  rw [heq]
  exact MeasurableSet.iInter fun n => 𝔽.mono (hεle n) _ (hE (t + ε n))

section
variable (𝔽 : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0,
      Measurable[𝔽 s] (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (α : Ω → ℝ≥0∞) (hα : IsStoppingTime 𝔽 (fun ω => (α ω : WithTop ℝ≥0)))
    (hτα : ∀ ω, τ ω ≤ α ω)

include hcont hτα in
lemma contAt (ω : Ω) (s : ℝ≥0) (hs : α ω < s) : ContinuousAt (fun r => Y r ω) s := by
  refine (hcont ω).continuousAt ?_
  refine Filter.mem_of_superset ((isOpen_gt (α ω)).mem_nhds hs) ?_
  intro r hr
  exact le_trans (hτα ω) (le_of_lt hr)

include hadapt hα hτα in
lemma meas_Y (t : ℝ≥0) (c : Prop) (q r : ℝ≥0) (hc : c → q ≤ r ∧ r ≤ t)
    (B : Set (State d)) (hB : MeasurableSet B) :
    MeasurableSet[𝔽 t] {ω | c ∧ α ω < q ∧ Y r ω ∈ B} := by
  by_cases h : c
  · obtain ⟨hqr, hrt⟩ := hc h
    have h1 : MeasurableSet[𝔽 t] {ω | (α ω : WithTop ℝ≥0) < (q : WithTop ℝ≥0)} :=
      𝔽.mono (hqr.trans hrt) _ (hα.measurableSet_lt q)
    have h2 : MeasurableSet[𝔽 t]
        ((fun ω => if τ ω ≤ (r : ℝ≥0∞) then Y r ω else 0) ⁻¹' B) :=
      𝔽.mono hrt _ ((hadapt r) hB)
    convert h1.inter h2 using 1
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨-, h3, h4⟩
      refine ⟨h3, ?_⟩
      have : τ ω ≤ (r : ℝ≥0∞) :=
        le_trans (hτα ω) (le_trans (le_of_lt h3) (WithTop.coe_le_coe.2 hqr))
      rw [if_pos this]; exact h4
    · rintro ⟨h3, h4⟩
      have : τ ω ≤ (r : ℝ≥0∞) :=
        le_trans (hτα ω) (le_trans (le_of_lt h3) (WithTop.coe_le_coe.2 hqr))
      rw [if_pos this] at h4
      exact ⟨h, h3, h4⟩
  · simp [h]

include hcont hadapt hα hτα in
lemma meas_lt (t : ℝ≥0) (O : Set (State d)) (hO : IsOpen O ∨ IsClosed O) :
    MeasurableSet[𝔽 t] {ω | exitAfter (fun s => Y s ω) (α ω) O < (t : ℝ≥0∞)} := by
  set D := TopologicalSpace.denseSeq ℝ≥0 with hD
  have hDd : DenseRange D := TopologicalSpace.denseRange_denseSeq ℝ≥0
  rcases hO with hO | hO
  · 
    by_cases hU : O = Set.univ
    · have : {ω | exitAfter (fun s => Y s ω) (α ω) O < (t : ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [hU]
        have : exitAfter (fun s => Y s ω) (α ω) Set.univ = ⊤ := by
          unfold exitAfter; simp
        rw [this]; exact le_top
      rw [this]; exact @MeasurableSet.empty _ (𝔽 t)
    set F := Oᶜ with hF
    have hFne : F.Nonempty := by
      rw [hF, Set.nonempty_compl]; exact hU
    have hFc : IsClosed F := hO.isClosed_compl
    have key : {ω | exitAfter (fun s => Y s ω) (α ω) O < (t : ℝ≥0∞)} =
        ⋃ n1 : ℕ, ⋃ n2 : ℕ, ⋂ j : ℕ, ⋃ n : ℕ,
          {ω | (D n1 < D n2 ∧ D n2 < t ∧ D n1 ≤ D n ∧ D n ≤ D n2) ∧ α ω < D n1 ∧
            Y (D n) ω ∈ {y | Metric.infDist y F < 1 / ((j : ℝ) + 1)}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      rw [exitAfter_lt_iff]
      constructor
      · rintro ⟨s, hs1, hs2, hs3⟩
        have hs3' : s < t := by exact_mod_cast hs3
        obtain ⟨r1, hr1a, hr1b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs1
        have hr1b' : r1 < s := by exact_mod_cast hr1b
        have hr1a' : (α ω).toNNReal < r1 := by
          have hαf : α ω ≠ ⊤ := ne_top_of_lt hr1a
          rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hαf]; exact hr1a
        obtain ⟨n1, hn1⟩ := hDd.exists_mem_open (isOpen_Ioo (a := (α ω).toNNReal) (b := s))
          ⟨r1, hr1a', hr1b'⟩
        obtain ⟨r2, hr2a, hr2b⟩ := exists_between hs3'
        obtain ⟨n2, hn2⟩ := hDd.exists_mem_open (isOpen_Ioo (a := s) (b := t)) ⟨r2, hr2a, hr2b⟩
        have hαn1 : α ω < D n1 := by
          have hαf : α ω ≠ ⊤ := ne_top_of_lt hr1a
          have := hn1.1
          rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hαf] at this; exact this
        refine ⟨n1, n2, fun j => ?_⟩
        have hca := contAt τ Y hcont α hτα ω s hs1
        have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        have hnb : {r : ℝ≥0 | dist (Y r ω) (Y s ω) < 1 / ((j : ℝ) + 1)} ∈ 𝓝 s :=
          hca (Metric.ball_mem_nhds _ hj)
        obtain ⟨V, hVsub, hVo, hsV⟩ := mem_nhds_iff.1 hnb
        obtain ⟨n, hn⟩ := hDd.exists_mem_open (hVo.inter (isOpen_Ioo (a := D n1) (b := D n2)))
          ⟨s, hsV, hn1.2, hn2.1⟩
        refine ⟨n, ⟨lt_trans hn1.2 hn2.1, hn2.2, le_of_lt hn.2.1, le_of_lt hn.2.2⟩, hαn1, ?_⟩
        show Metric.infDist (Y (D n) ω) F < 1 / ((j : ℝ) + 1)
        exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hs2) (hVsub hn.1)
      · intro h
        obtain ⟨n1, n2, h⟩ := h
        obtain ⟨n0, ⟨hc1, hc2, -, -⟩, hα1, -⟩ := h 0
        have hsub : Set.Icc (D n1) (D n2) ⊆ {r : ℝ≥0 | τ ω ≤ (r : ℝ≥0∞)} := by
          intro r hr
          exact le_trans (hτα ω) (le_trans (le_of_lt hα1) (WithTop.coe_le_coe.2 hr.1))
        have hcf : ContinuousOn (fun r => Metric.infDist (Y r ω) F) (Set.Icc (D n1) (D n2)) :=
          (Metric.continuous_infDist_pt F).comp_continuousOn ((hcont ω).mono hsub)
        obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.2 (le_of_lt hc1)) hcf
        have hzero : Metric.infDist (Y s ω) F = 0 := by
          refine le_antisymm ?_ Metric.infDist_nonneg
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
          obtain ⟨n, ⟨-, -, hn1, hn2⟩, -, hn⟩ := h j
          have := hmin ⟨hn1, hn2⟩
          simp only [Set.mem_ofPred_eq] at hn this
          linarith
        have hYF : Y s ω ∈ F := by
          rw [← hFc.closure_eq, Metric.mem_closure_iff_infDist_zero hFne]; exact hzero
        refine ⟨s, lt_of_lt_of_le hα1 (WithTop.coe_le_coe.2 hs.1), hYF, ?_⟩
        exact_mod_cast lt_of_le_of_lt hs.2 hc2
    rw [key]
    refine MeasurableSet.iUnion fun n1 => MeasurableSet.iUnion fun n2 =>
      MeasurableSet.iInter fun j => MeasurableSet.iUnion fun n => ?_
    refine meas_Y 𝔽 τ Y hadapt α hα hτα t _ (D n1) (D n) (fun h => ⟨h.2.2.1, h.2.2.2.trans
      (le_of_lt h.2.1)⟩) _ ?_
    exact (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const).measurableSet
  · 
    have key : {ω | exitAfter (fun s => Y s ω) (α ω) O < (t : ℝ≥0∞)} =
        ⋃ n : ℕ, {ω | D n < t ∧ α ω < D n ∧ Y (D n) ω ∈ Oᶜ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [exitAfter_lt_iff]
      constructor
      · rintro ⟨s, hs1, hs2, hs3⟩
        have hs3' : s < t := by exact_mod_cast hs3
        have hca := contAt τ Y hcont α hτα ω s hs1
        have hnb : (fun r => Y r ω) ⁻¹' Oᶜ ∈ 𝓝 s := hca (hO.isOpen_compl.mem_nhds hs2)
        obtain ⟨V, hVsub, hVo, hsV⟩ := mem_nhds_iff.1 hnb
        obtain ⟨n, hn⟩ := hDd.exists_mem_open
          ((hVo.inter (isOpen_gt (α ω))).inter (isOpen_Iio (a := t))) ⟨s, ⟨hsV, hs1⟩, hs3'⟩
        exact ⟨n, hn.2, hn.1.2, hVsub hn.1.1⟩
      · rintro ⟨n, h1, h2, h3⟩
        exact ⟨D n, h2, h3, by exact_mod_cast h1⟩
    rw [key]
    exact MeasurableSet.iUnion fun n => meas_Y 𝔽 τ Y hadapt α hα hτα t _ (D n) (D n)
      (fun h => ⟨le_rfl, le_of_lt h⟩) _ hO.isOpen_compl.measurableSet

end

lemma ind_pre {β : Type*} [Zero β] (S : Set Ω) (g : Ω → β) (B : Set β) :
    S.indicator g ⁻¹' B ∩ S = g ⁻¹' B ∩ S := by
  ext ω
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
  · simpa [Set.mem_preimage, Set.indicator_of_mem h2] using h1
  · simpa [Set.mem_preimage, Set.indicator_of_mem h2] using h1

section SV
variable (𝔽 : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0,
      Measurable[𝔽 s] (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (α : Ω → ℝ≥0) (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))

include hα in
lemma meas_min (t : ℝ≥0) : Measurable[𝔽 t] (fun ω => min (α ω) t) := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : t ≤ x
  · have : (fun ω => min (α ω) t) ⁻¹' Set.Iic x = Set.univ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (min_le_right _ _).trans hx
    rw [this]; exact @MeasurableSet.univ _ (𝔽 t)
  · push Not at hx
    have : (fun ω => min (α ω) t) ⁻¹' Set.Iic x = {ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ x} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe,
        min_le_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h (not_le.2 hx)
      · exact Or.inl
    rw [this]; exact 𝔽.mono (le_of_lt hx) _ (hα x)

lemma ceil_tendsto (a : ℝ≥0) :
    Tendsto (fun n : ℕ => ((⌈a * 2 ^ n⌉₊ : ℕ) : ℝ≥0) / 2 ^ n) atTop (𝓝 a) := by
  have hlow : ∀ n : ℕ, a ≤ ((⌈a * 2 ^ n⌉₊ : ℕ) : ℝ≥0) / 2 ^ n := by
    intro n
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hup : ∀ n : ℕ, ((⌈a * 2 ^ n⌉₊ : ℕ) : ℝ≥0) / 2 ^ n ≤ a + (1 / 2) ^ n := by
    intro n
    rw [div_le_iff₀ (by positivity), add_mul, one_div_pow,
      one_div_mul_cancel (by positivity)]
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have h2 : Tendsto (fun n : ℕ => a + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 a) := by
    have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num)).const_add a
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hlow hup

include hcont hadapt hα in
lemma meas_restrict (A' : Set Ω) (t s : ℝ≥0) (hts : t < s)
    (hA' : MeasurableSet[𝔽 t] A') (hA't : ∀ ω ∈ A', α ω ≤ t) (hτ : ∀ ω ∈ A', τ ω ≤ α ω) :
    Measurable[𝔽 s] (A'.indicator (fun ω => Y (α ω) ω)) := by
  let c : ℕ → Ω → ℕ := fun n ω => ⌈min (α ω) t * 2 ^ n⌉₊
  let r : ℕ → ℕ → ℝ≥0 := fun n k => min ((k : ℝ≥0) / 2 ^ n) s
  let g : ℕ → Ω → State d := fun n ω =>
    if τ ω ≤ ((r n (c n ω) : ℝ≥0) : ℝ≥0∞) then Y (r n (c n ω)) ω else 0
  have hgm : ∀ n, Measurable[𝔽 s] (g n) := by
    intro n
    have h1 : Measurable[𝔽 s] (c n) := by
      have := (meas_min 𝔽 α hα t).mono (𝔽.mono (le_of_lt hts)) le_rfl
      exact (Nat.measurable_ceil.comp (this.mul_const _))
    have h2 : Measurable[(𝔽 s).prod (inferInstance : MeasurableSpace ℕ)]
        (fun p : Ω × ℕ => if τ p.1 ≤ ((r n p.2 : ℝ≥0) : ℝ≥0∞) then Y (r n p.2) p.1 else 0) := by
      refine @measurable_from_prod_countable_left _ _ _ (𝔽 s) _ _ _ _ _ fun k => ?_
      exact (hadapt (r n k)).mono (𝔽.mono (min_le_right _ _)) le_rfl
    have h3 : @Measurable Ω (Ω × ℕ) (𝔽 s) ((𝔽 s).prod (inferInstance : MeasurableSpace ℕ))
        (fun ω => (ω, c n ω)) :=
      measurable_id.prodMk h1
    have h4 := @Measurable.comp _ _ _ (𝔽 s) _ _ _ _ h2 h3
    exact h4
  have hlim : Tendsto (fun n => A'.indicator (g n)) atTop
      (𝓝 (A'.indicator (fun ω => Y (α ω) ω))) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ A'
    · simp only [Set.indicator_of_mem hω]
      have hαt := hA't ω hω
      have hmin : min (α ω) t = α ω := min_eq_left hαt
      have hc := ceil_tendsto (α ω)
      have hβ : Tendsto (fun n : ℕ => r n (c n ω))
          atTop (𝓝 (α ω)) := by
        show Tendsto (fun n : ℕ => min (((⌈min (α ω) t * 2 ^ n⌉₊ : ℕ) : ℝ≥0) / 2 ^ n) s) _ _
        rw [hmin]
        have := hc.min (tendsto_const_nhds (x := s))
        rwa [min_eq_left (hαt.trans (le_of_lt hts))] at this
      have hge : ∀ n : ℕ, α ω ≤ r n (c n ω) := by
        intro n
        show α ω ≤ min (((⌈min (α ω) t * 2 ^ n⌉₊ : ℕ) : ℝ≥0) / 2 ^ n) s
        rw [hmin]
        refine le_min ?_ (hαt.trans (le_of_lt hts))
        rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
      have hcw : ContinuousWithinAt (fun r => Y r ω) {r : ℝ≥0 | τ ω ≤ (r : ℝ≥0∞)} (α ω) :=
        hcont ω (α ω) (hτ ω hω)
      have hmem : ∀ n : ℕ, τ ω ≤ ((r n (c n ω) : ℝ≥0) : ℝ≥0∞) :=
        fun n => (hτ ω hω).trans (ENNReal.coe_le_coe.2 (hge n))
      have hT : Tendsto (fun n : ℕ => r n (c n ω))
          atTop (𝓝[{r : ℝ≥0 | τ ω ≤ (r : ℝ≥0∞)}] (α ω)) :=
        tendsto_nhdsWithin_iff.2 ⟨hβ, Eventually.of_forall hmem⟩
      have := hcw.tendsto.comp hT
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, g, if_pos (hmem n)]
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  exact @measurable_of_tendsto_metrizable _ _ (𝔽 s) _ _ _ _ _ _
    (fun n => (hgm n).indicator ((𝔽.mono (le_of_lt hts)) _ hA')) hlim

include hcont hadapt in
lemma stopped_sm (hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A) (hτα : ∀ ω ∈ A, τ ω ≤ α ω) :
    StronglyMeasurable[hα.measurableSpace] (A.indicator (fun ω => Y (α ω) ω)) := by
  have key : ∀ B : Set (State d), MeasurableSet B → ∀ t : ℝ≥0,
      MeasurableSet[𝔽 t] (A.indicator (fun ω => Y (α ω) ω) ⁻¹' B ∩
        {ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) := by
    intro B hB t
    have hA' : MeasurableSet[𝔽 t] (A ∩ {ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) :=
      hA.2 t
    have heq := (ind_pre {ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
      (A.indicator (fun ω => Y (α ω) ω)) B).symm
    rw [Set.indicator_indicator] at heq
    rw [heq, hrc t]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro s hs
    have hm := meas_restrict 𝔽 τ Y hcont hadapt α hα
      ({ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} ∩ A) t s hs
      (by rw [Set.inter_comm]; exact hA')
      (fun ω hω => WithTop.coe_le_coe.1 hω.1) (fun ω hω => hτα ω hω.2)
    exact (hm hB).inter (𝔽.mono (le_of_lt hs) _ (hα t))
  refine Measurable.stronglyMeasurable ?_
  intro B hB
  refine ⟨?_, key B hB⟩
  have hU : A.indicator (fun ω => Y (α ω) ω) ⁻¹' B = ⋃ n : ℕ,
      (A.indicator (fun ω => Y (α ω) ω) ⁻¹' B ∩
        {ω | ((α ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, WithTop.coe_le_coe]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_ge (α ω)
      exact ⟨n, h, hn⟩
    · rintro ⟨n, h, -⟩; exact h
  rw [hU]
  exact MeasurableSet.iUnion fun n =>
    le_iSup (fun t : ℝ≥0 => (𝔽 t : MeasurableSpace Ω)) (n : ℝ≥0) _ (key B hB n)

end SV

end IG.Hit

namespace IG

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

theorem exitAfter_isStoppingTime (𝔽 : Filtration ℝ≥0 m)
    (hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s)
    (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0,
      Measurable[𝔽 s] (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (α : Ω → ℝ≥0∞) (hα : IsStoppingTime 𝔽 (fun ω => (α ω : WithTop ℝ≥0)))
    (hτα : ∀ ω, τ ω ≤ α ω)
    (O : Set (State d)) (hO : IsOpen O ∨ IsClosed O) :
    IsStoppingTime 𝔽 (fun ω => (exitAfter (fun s => Y s ω) (α ω) O : WithTop ℝ≥0)) :=
  IG.Hit.isStoppingTime_of_lt 𝔽 hrc _
    (fun t => IG.Hit.meas_lt 𝔽 τ Y hcont hadapt α hα hτα t O hO)

theorem stoppedValue_stronglyMeasurable (𝔽 : Filtration ℝ≥0 m)
    (hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s)
    (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0,
      Measurable[𝔽 s] (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0))
    (α : Ω → ℝ≥0) (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτα : ∀ ω ∈ A, τ ω ≤ α ω) :
    StronglyMeasurable[hα.measurableSpace] (A.indicator (fun ω => Y (α ω) ω)) :=
  IG.Hit.stopped_sm 𝔽 τ Y hcont hadapt α hα hrc A hA hτα

end IG
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

noncomputable def aliveTime (G : Game d k) (x : State d) (π : Profile G)
    (y : ℕ → ℝ≥0 → State d) (n : ℕ) : ℝ≥0∞ := by
  classical exact if alive G x π y n then (stage G x π y n).time else ⊤

noncomputable def pieceEnd (G : Game d k) (x : State d) (π : Profile G)
    (y : ℕ → ℝ≥0 → State d) (n : ℕ) : ℝ≥0∞ := by
  classical exact
    if alive G x π y n then min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS
    else ⊤

namespace Stop

variable {G : Game d k} {x : State d} {π : Profile G}

lemma exitAfter_top (p : ℝ≥0 → State d) (O : Set (State d)) : exitAfter p ⊤ O = ⊤ := by
  unfold exitAfter; simp

lemma exitAfter_congr {p q : ℝ≥0 → State d} {t₀ : ℝ≥0∞} (O : Set (State d))
    (h : ∀ s : ℝ≥0, t₀ < (s : ℝ≥0∞) → p s = q s) : exitAfter p t₀ O = exitAfter q t₀ O := by
  unfold exitAfter
  refine iInf_congr fun s => ?_
  by_cases hs : t₀ < (s : ℝ≥0∞)
  · rw [h s hs]
  · simp [hs]

lemma alive_succ_iff (y : ℕ → ℝ≥0 → State d) (n : ℕ) :
    alive G x π y (n + 1) ↔
      alive G x π y n ∧ (stage G x π y (n + 1)).time < (stage G x π y (n + 1)).exitS := by
  constructor
  · intro h; exact ⟨alive_mono G x π y (Nat.le_succ n) h, h (n + 1) le_rfl⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_ge j (n + 1) with hl | hl
    · exact h1 j (by omega)
    · obtain rfl : j = n + 1 := by omega
      exact h2

lemma time_lt_top_of_alive {y : ℕ → ℝ≥0 → State d} {n : ℕ} (h : alive G x π y n) :
    (stage G x π y n).time < ⊤ := lt_of_lt_of_le (h n le_rfl) le_top

lemma aliveTime_of_alive {y : ℕ → ℝ≥0 → State d} {n : ℕ} (h : alive G x π y n) :
    aliveTime G x π y n = (stage G x π y n).time := by
  unfold aliveTime; rw [if_pos h]

lemma aliveTime_of_not {y : ℕ → ℝ≥0 → State d} {n : ℕ} (h : ¬ alive G x π y n) :
    aliveTime G x π y n = ⊤ := by
  unfold aliveTime; rw [if_neg h]

lemma alive_iff_lt_top (y : ℕ → ℝ≥0 → State d) (n : ℕ) :
    alive G x π y n ↔ aliveTime G x π y n < ⊤ := by
  by_cases h : alive G x π y n
  · simp only [h, true_iff, aliveTime_of_alive h]; exact time_lt_top_of_alive h
  · simp only [h, aliveTime_of_not h, lt_self_iff_false]

noncomputable def eO (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (n : ℕ) (O : Set (State d)) : ℝ≥0∞ :=
  exitAfter (y n) (aliveTime G x π y n) O

lemma eO_alive {y : ℕ → ℝ≥0 → State d} {n : ℕ} (h : alive G x π y n) (O : Set (State d)) :
    eO G x π y n O = exitAfter (stage G x π y n).path (stage G x π y n).time O := by
  rw [eO, aliveTime_of_alive h]
  exact exitAfter_congr O (fun s hs => (path_eq_y G x π y n s hs.le).symm)

lemma eO_not {y : ℕ → ℝ≥0 → State d} {n : ℕ} (h : ¬ alive G x π y n) (O : Set (State d)) :
    eO G x π y n O = ⊤ := by
  rw [eO, aliveTime_of_not h, exitAfter_top]

lemma aliveTime_succ_eq (y : ℕ → ℝ≥0 → State d) (n : ℕ) :
    aliveTime G x π y (n + 1) =
      if min (eO G x π y n (π.C .one)) (eO G x π y n (π.C .two)) < eO G x π y n G.S then
        min (eO G x π y n (π.C .one)) (eO G x π y n (π.C .two)) else ⊤ := by
  by_cases h : alive G x π y n
  · rw [eO_alive h, eO_alive h, eO_alive h, ← time_succ, ← exitS_succ]
    by_cases h1 : alive G x π y (n + 1)
    · rw [aliveTime_of_alive h1, if_pos ((alive_succ_iff y n).1 h1).2]
    · rw [aliveTime_of_not h1, if_neg]
      intro hlt; exact h1 ((alive_succ_iff y n).2 ⟨h, hlt⟩)
  · rw [eO_not h, eO_not h, eO_not h,
      aliveTime_of_not (fun h1 => h (alive_mono G x π y (Nat.le_succ n) h1))]
    simp

lemma pieceEnd_eq (y : ℕ → ℝ≥0 → State d) (n : ℕ) :
    pieceEnd G x π y n =
      min (min (eO G x π y n (π.C .one)) (eO G x π y n (π.C .two))) (eO G x π y n G.S) := by
  by_cases h : alive G x π y n
  · unfold pieceEnd; rw [if_pos h, eO_alive h, eO_alive h, eO_alive h, time_succ, exitS_succ]
  · unfold pieceEnd; rw [if_neg h, eO_not h, eO_not h, eO_not h]; simp

variable {𝔽 : Filtration ℝ≥0 m}

lemma ist_ite_lt {σ₁ σ₂ : Ω → ℝ≥0∞}
    (h₁ : IsStoppingTime 𝔽 (fun ω => (σ₁ ω : WithTop ℝ≥0)))
    (h₂ : IsStoppingTime 𝔽 (fun ω => (σ₂ ω : WithTop ℝ≥0))) :
    IsStoppingTime 𝔽 (fun ω => ((if σ₁ ω < σ₂ ω then σ₁ ω else ⊤ : ℝ≥0∞) : WithTop ℝ≥0)) := by
  have hA : MeasurableSet[h₁.measurableSpace] {ω | σ₁ ω < σ₂ ω} := by
    have h := (IsStoppingTime.measurableSet_stopping_time_le h₂ h₁).compl
    convert h using 1
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
    exact not_le.symm
  intro i
  convert hA.2 i using 1
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · refine ⟨fun h' => ?_, fun h' => (h h'.1).elim⟩
    exact ((WithTop.coe_ne_top (top_le_iff.1 h')).elim)

lemma meas_of_ist {σ : Ω → ℝ≥0∞} (h : IsStoppingTime 𝔽 (fun ω => (σ ω : WithTop ℝ≥0))) :
    Measurable σ := by
  refine measurable_of_Iic fun r => ?_
  induction r using ENNReal.recTopCoe with
  | top => simp
  | coe r => exact 𝔽.le r _ (h r)

lemma meas_stopped (hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s)
    (τ₀ : Ω → ℝ≥0∞) (Z : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Z s ω) {s : ℝ≥0 | τ₀ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0,
      Measurable[𝔽 s] (fun ω => if τ₀ ω ≤ (s : ℝ≥0∞) then Z s ω else 0))
    (σ : Ω → ℝ≥0∞) (hσ : IsStoppingTime 𝔽 (fun ω => (σ ω : WithTop ℝ≥0)))
    (hτσ : ∀ ω, σ ω < ⊤ → τ₀ ω ≤ σ ω) :
    Measurable (fun ω => {ω | σ ω < ⊤}.indicator (fun ω => Z (σ ω).toNNReal ω) ω) := by
  have hco : ∀ (N : ℕ) ω, (((min (σ ω) ((N : ℝ≥0) : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) =
      min (σ ω) ((N : ℝ≥0) : ℝ≥0∞) := fun N ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hαst : ∀ N : ℕ, IsStoppingTime 𝔽
      (fun ω => (((min (σ ω) ((N : ℝ≥0) : ℝ≥0∞)).toNNReal : ℝ≥0) : WithTop ℝ≥0)) := by
    intro N
    have hfun : (fun ω => (((min (σ ω) ((N : ℝ≥0) : ℝ≥0∞)).toNNReal : ℝ≥0) : WithTop ℝ≥0))
        = fun ω => min (σ ω : WithTop ℝ≥0) ((N : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => hco N ω
    rw [hfun]
    exact hσ.min_const (N : ℝ≥0)
  have hA : ∀ N : ℕ, MeasurableSet[(hαst N).measurableSpace]
      {ω | σ ω < ((N : ℝ≥0) : ℝ≥0∞)} := by
    intro N
    have h := (hαst N).measurableSet_lt' (N : ℝ≥0)
    convert h using 1
    ext ω
    simp only [Set.mem_setOf_eq]
    change σ ω < ((N : ℝ≥0) : ℝ≥0∞) ↔
      ((((min (σ ω) ((N : ℝ≥0) : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞)) < ((N : ℝ≥0) : ℝ≥0∞)
    rw [hco N ω, min_lt_iff]
    simp
  have hmeas : ∀ N : ℕ, Measurable (fun ω => {ω | σ ω < ((N : ℝ≥0) : ℝ≥0∞)}.indicator
      (fun ω => Z ((min (σ ω) ((N : ℝ≥0) : ℝ≥0∞)).toNNReal) ω) ω) := by
    intro N
    have h := stoppedValue_stronglyMeasurable 𝔽 hrc τ₀ Z hcont hadapt
      (fun ω => (min (σ ω) ((N : ℝ≥0) : ℝ≥0∞)).toNNReal) (hαst N) _ (hA N)
      (fun ω hω => by
        have hω' : σ ω < ((N : ℝ≥0) : ℝ≥0∞) := hω
        rw [hco N ω, min_eq_left hω'.le]
        exact hτσ ω (lt_of_lt_of_le hω' le_top))
    exact h.measurable.mono (hαst N).measurableSpace_le le_rfl
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hfin : σ ω < ⊤
  · obtain ⟨N₀, hN₀⟩ := ENNReal.exists_nat_gt hfin.ne
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
    have hlt : σ ω < ((N : ℝ≥0) : ℝ≥0∞) := by
      refine lt_of_lt_of_le hN₀ ?_
      rw [ENNReal.coe_natCast]; exact_mod_cast hN
    simp only [Set.indicator, Set.mem_setOf_eq, hlt, hfin, if_true, min_eq_left hlt.le]
  · have hN : ∀ N : ℕ, ¬ σ ω < ((N : ℝ≥0) : ℝ≥0∞) := fun N h =>
      hfin (lt_of_lt_of_le h le_top)
    simp only [Set.indicator, Set.mem_setOf_eq, hN, hfin, if_false]
    exact tendsto_const_nhds

end Stop

open Stop in
lemma Stop_ist_eO (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (x : State d) (π : Profile G)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (n : ℕ)
    (O : Set (State d)) (hO : IsOpen O ∨ IsClosed O)
    (hα : IsStoppingTime 𝔽 (fun ω => (aliveTime G x π (pathOf Y ω) n : WithTop ℝ≥0))) :
    IsStoppingTime 𝔽 (fun ω => (eO G x π (pathOf Y ω) n O : WithTop ℝ≥0)) := by
  refine exitAfter_isStoppingTime 𝔽 hW.2.1.1 _ (Y n) (hY.1 n).1 (hY.1 n).2.1 _ hα
    (fun ω => ?_) O hO
  split_ifs with h
  · rw [aliveTime_of_alive h]
  · rw [aliveTime_of_not h]

open Stop in
lemma Stop_ist_aliveTime (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (x : State d) (π : Profile G)
    (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (n : ℕ) :
    IsStoppingTime 𝔽 (fun ω => (aliveTime G x π (pathOf Y ω) n : WithTop ℝ≥0)) := by
  induction n with
  | zero =>
    have hfun : (fun ω => (aliveTime G x π (pathOf Y ω) 0 : WithTop ℝ≥0)) =
        fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0) := funext fun ω => by
      rw [aliveTime_of_alive (alive_zero G x π _), time_zero]; rfl
    rw [hfun]
    exact isStoppingTime_const 𝔽 _
  | succ n ih =>
    have hfun : (fun ω => (aliveTime G x π (pathOf Y ω) (n + 1) : WithTop ℝ≥0)) =
        fun ω => ((if min (eO G x π (pathOf Y ω) n (π.C .one)) (eO G x π (pathOf Y ω) n (π.C .two))
            < eO G x π (pathOf Y ω) n G.S then
          min (eO G x π (pathOf Y ω) n (π.C .one)) (eO G x π (pathOf Y ω) n (π.C .two))
          else ⊤ : ℝ≥0∞) : WithTop ℝ≥0) :=
      funext fun ω => aliveTime_succ_eq _ n
    have h1 := Stop_ist_eO P 𝔽 W hW G x π Y hY n _ (Or.inl (hπ .one).1) ih
    have h2 := Stop_ist_eO P 𝔽 W hW G x π Y hY n _ (Or.inl (hπ .two).1) ih
    have h3 := Stop_ist_eO P 𝔽 W hW G x π Y hY n _ (Or.inl hG.2.1) ih
    rw [hfun]
    exact ist_ite_lt
      (σ₁ := fun ω => min (eO G x π (pathOf Y ω) n (π.C .one)) (eO G x π (pathOf Y ω) n (π.C .two)))
      (σ₂ := fun ω => eO G x π (pathOf Y ω) n G.S) (h1.min h2) h3

open Stop in
theorem stage_stopping (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (x : State d) (hx : x ∈ G.S) (π : Profile G)
    (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (n : ℕ) :
    IsStoppingTime 𝔽 (fun ω => (aliveTime G x π (pathOf Y ω) n : WithTop ℝ≥0)) ∧
    IsStoppingTime 𝔽 (fun ω => (pieceEnd G x π (pathOf Y ω) n : WithTop ℝ≥0)) := by
  have hA := Stop_ist_aliveTime P 𝔽 W hW G hG x π hπ Y hY n
  refine ⟨hA, ?_⟩
  have hfun : (fun ω => (pieceEnd G x π (pathOf Y ω) n : WithTop ℝ≥0)) =
      fun ω => ((min (min (eO G x π (pathOf Y ω) n (π.C .one))
        (eO G x π (pathOf Y ω) n (π.C .two))) (eO G x π (pathOf Y ω) n G.S) : ℝ≥0∞) :
          WithTop ℝ≥0) :=
    funext fun ω => pieceEnd_eq _ n
  rw [hfun]
  exact ((Stop_ist_eO P 𝔽 W hW G x π Y hY n _ (Or.inl (hπ .one).1) hA).min
    (Stop_ist_eO P 𝔽 W hW G x π Y hY n _ (Or.inl (hπ .two).1) hA)).min
    (Stop_ist_eO P 𝔽 W hW G x π Y hY n _ (Or.inl hG.2.1) hA)

open Stop in

theorem stage_measurable (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (x : State d) (hx : x ∈ G.S) (π : Profile G)
    (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (n : ℕ) :
    MeasurableSet {ω | alive G x π (pathOf Y ω) n} ∧
    Measurable (fun ω => aliveTime G x π (pathOf Y ω) n) ∧
    MeasurableSet {ω | alive G x π (pathOf Y ω) n ∧
      (stage G x π (pathOf Y ω) n).mover = Player.one} ∧
    Measurable (fun ω => {ω | alive G x π (pathOf Y ω) n}.indicator
      (fun ω => (stage G x π (pathOf Y ω) n).pre) ω) ∧
    Measurable (fun ω => {ω | alive G x π (pathOf Y ω) n}.indicator
      (fun ω => (stage G x π (pathOf Y ω) n).post) ω) := by
  classical
  have hrc := hW.2.1.1
  have hA : ∀ n, IsStoppingTime 𝔽 (fun ω => (aliveTime G x π (pathOf Y ω) n : WithTop ℝ≥0)) :=
    fun n => Stop_ist_aliveTime P 𝔽 W hW G hG x π hπ Y hY n
  have hAl : ∀ n, MeasurableSet {ω | alive G x π (pathOf Y ω) n} := by
    intro n
    have he : {ω | alive G x π (pathOf Y ω) n} = {ω | aliveTime G x π (pathOf Y ω) n < ⊤} := by
      ext ω; exact alive_iff_lt_top _ n
    rw [he]
    exact measurableSet_lt (meas_of_ist (hA n)) measurable_const
  have heOm : ∀ n O, (IsOpen O ∨ IsClosed O) →
      Measurable (fun ω => eO G x π (pathOf Y ω) n O) := fun n O hO =>
    meas_of_ist (Stop_ist_eO P 𝔽 W hW G x π Y hY n O hO (hA n))

  have hpre : ∀ n, Measurable (fun ω => {ω | alive G x π (pathOf Y ω) n}.indicator
      (fun ω => (stage G x π (pathOf Y ω) n).pre) ω) := by
    intro n
    cases n with
    | zero => exact measurable_const.indicator (hAl 0)
    | succ n =>
      have hm := meas_stopped hrc _ (Y n) (hY.1 n).1 (hY.1 n).2.1
        (fun ω => aliveTime G x π (pathOf Y ω) (n + 1)) (hA (n + 1)) (fun ω hω => by
          have h1 : alive G x π (pathOf Y ω) (n + 1) := (alive_iff_lt_top _ _).2 hω
          have h0 : alive G x π (pathOf Y ω) n := alive_mono G x π _ (Nat.le_succ n) h1
          rw [if_pos h0, aliveTime_of_alive h1]
          exact time_le_succ G x π _ n)
      convert hm using 2 with ω
      by_cases h1 : alive G x π (pathOf Y ω) (n + 1)
      · have hlt := time_lt_top_of_alive h1
        have hlt' : aliveTime G x π (pathOf Y ω) (n + 1) < ⊤ := (alive_iff_lt_top _ _).1 h1
        rw [Set.indicator_of_mem (show ω ∈ {ω | alive G x π (pathOf Y ω) (n + 1)} from h1),
          Set.indicator_of_mem (show ω ∈ {ω | aliveTime G x π (pathOf Y ω) (n + 1) < ⊤} from hlt'),
          aliveTime_of_alive h1, pre_succ]
        refine path_eq_y G x π _ n _ ?_
        rw [ENNReal.coe_toNNReal hlt.ne]
        exact time_le_succ G x π _ n
      · have hnt : ¬ aliveTime G x π (pathOf Y ω) (n + 1) < ⊤ :=
          fun h => h1 ((alive_iff_lt_top _ _).2 h)
        rw [Set.indicator_of_notMem (show ω ∉ {ω | alive G x π (pathOf Y ω) (n + 1)} from h1),
          Set.indicator_of_notMem
            (show ω ∉ {ω | aliveTime G x π (pathOf Y ω) (n + 1) < ⊤} from hnt)]
  have hmov : ∀ n, MeasurableSet {ω | alive G x π (pathOf Y ω) n ∧
      (stage G x π (pathOf Y ω) n).mover = Player.one} := by
    intro n
    cases n with
    | zero =>
      have he : {ω | alive G x π (pathOf Y ω) 0 ∧
          (stage G x π (pathOf Y ω) 0).mover = Player.one} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact ⟨alive_zero G x π _, rfl⟩
      rw [he]; exact MeasurableSet.univ
    | succ n =>
      have he : {ω | alive G x π (pathOf Y ω) (n + 1) ∧
          (stage G x π (pathOf Y ω) (n + 1)).mover = Player.one} =
          {ω | alive G x π (pathOf Y ω) (n + 1)} ∩
            {ω | eO G x π (pathOf Y ω) n (π.C .one) ≤ eO G x π (pathOf Y ω) n (π.C .two)} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
        refine and_congr_right fun h1 => ?_
        have h0 : alive G x π (pathOf Y ω) n := alive_mono G x π _ (Nat.le_succ n) h1
        rw [eO_alive h0, eO_alive h0, mover_succ]
        split_ifs with h
        · simp [h]
        · simp [h]
      rw [he]
      exact (hAl _).inter (measurableSet_le (heOm n _ (Or.inl (hπ .one).1))
        (heOm n _ (Or.inl (hπ .two).1)))
  refine ⟨hAl n, meas_of_ist (hA n), hmov n, hpre n, ?_⟩

  cases n with
  | zero => exact measurable_const.indicator (hAl 0)
  | succ n =>
    have hS : MeasurableSet G.S := hG.2.1.measurableSet
    have hF : ∀ i, Measurable (G.S.piecewise (fun y => G.Γ i y (π.ξ i y)) (fun _ => 0)) := by
      intro i
      refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hS
      exact (hG.2.2.2.1 i).comp (continuousOn_id.prodMk (hπ i).2.2.2)
        (fun y hy => ⟨hy, (hπ i).2.2.1 y hy⟩)
    set E := {ω | alive G x π (pathOf Y ω) (n + 1)} with hE
    set E1 := {ω | alive G x π (pathOf Y ω) (n + 1) ∧
      (stage G x π (pathOf Y ω) (n + 1)).mover = Player.one} with hE1
    set pI := fun ω => E.indicator (fun ω => (stage G x π (pathOf Y ω) (n + 1)).pre) ω with hpI
    have hmeas : Measurable (fun ω =>
        E1.indicator (fun ω => G.S.piecewise (fun y => G.Γ .one y (π.ξ .one y)) (fun _ => 0)
          (pI ω)) ω +
        (E \ E1).indicator (fun ω => G.S.piecewise (fun y => G.Γ .two y (π.ξ .two y))
          (fun _ => 0) (pI ω)) ω) :=
      (((hF .one).comp (hpre (n + 1))).indicator (hmov (n + 1))).add
        (((hF .two).comp (hpre (n + 1))).indicator ((hAl (n + 1)).diff (hmov (n + 1))))
    convert hmeas using 2 with ω
    by_cases h1 : ω ∈ E
    · have hlt := time_lt_top_of_alive (show alive G x π (pathOf Y ω) (n + 1) from h1)
      have hmem := (post_pre_mem G x π (pathOf Y ω) (real_post G x π P 𝔽 W hY ω) hG hx
        (fun i => (hπ i).2.2.1) (n + 1) h1).2 (by omega)
      have hpIω : pI ω = (stage G x π (pathOf Y ω) (n + 1)).pre := by
        simp only [hpI, Set.indicator_of_mem h1]
      rw [Set.indicator_of_mem h1, post_succ, if_pos hlt]
      by_cases hm : (stage G x π (pathOf Y ω) (n + 1)).mover = Player.one
      · have hω1 : ω ∈ E1 := ⟨h1, hm⟩
        have hω2 : ω ∉ E \ E1 := fun h => h.2 hω1
        simp only [Set.indicator_of_mem hω1, Set.indicator_of_notMem hω2, add_zero, hpIω]
        rw [hpIω, Set.piecewise_eq_of_mem _ _ _ hmem, hm]
      · have hm2 : (stage G x π (pathOf Y ω) (n + 1)).mover = Player.two := by
          cases h : (stage G x π (pathOf Y ω) (n + 1)).mover
          · exact absurd h hm
          · rfl
        have hω1 : ω ∉ E1 := fun h => hm h.2
        have hω2 : ω ∈ E \ E1 := ⟨h1, hω1⟩
        simp only [Set.indicator_of_notMem hω1, Set.indicator_of_mem hω2, zero_add, hpIω]
        rw [hpIω, Set.piecewise_eq_of_mem _ _ _ hmem, hm2]
    · have hω1 : ω ∉ E1 := fun h => h1 h.1
      have hω2 : ω ∉ E \ E1 := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hω1,
        Set.indicator_of_notMem hω2, add_zero]

end IG
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

variable {k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

def IsStepCoeff (𝔽 : Filtration ℝ≥0 m) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) : Prop :=
  (∀ j : ℕ, j < 2 ^ n → Measurable[𝔽 ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (a j)) ∧
    ∃ C : ℝ, ∀ j : ℕ, j < 2 ^ n → ∀ ω, |a j ω| ≤ C

abbrev coord (W : ℝ≥0 → Ω → (Fin k → ℝ)) (q : Fin k) : ℝ≥0 → Ω → ℝ := fun s ω => W s ω q

namespace Ito1

variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}

lemma gmom (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ n ∂gaussianReal 0 v = iteratedDeriv n (fun t : ℝ => Real.exp ((v:ℝ) * t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) n
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul, zero_add] at h
  rw [h]; rfl

lemma d1 (v : ℝ) : deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) =
    fun t => v * t * Real.exp (v * t ^ 2 / 2) := by
  funext t
  have : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) (Real.exp (v * t ^ 2 / 2) * (v * (2 * t) / 2)) t := by
    have h1 : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * (2 * t) / 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul v).div_const 2
      simpa using this
    exact h1.exp
  rw [this.deriv]; ring

lemma d2 (v : ℝ) : deriv (fun t : ℝ => v * t * Real.exp (v * t ^ 2 / 2)) =
    fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
  funext t
  have he : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) (v * t * Real.exp (v * t ^ 2 / 2)) t := by
    have h := (d1 v) ▸ (show HasDerivAt _ (deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) t) t from
      (by fun_prop : Differentiable ℝ (fun t : ℝ => Real.exp (v * t ^ 2 / 2))).differentiableAt.hasDerivAt)
    simpa using h
  have : HasDerivAt (fun t : ℝ => v * t * Real.exp (v * t ^ 2 / 2))
      (v * 1 * Real.exp (v * t ^ 2 / 2) + v * t * (v * t * Real.exp (v * t ^ 2 / 2))) t :=
    ((hasDerivAt_id t).const_mul v).mul he
  rw [this.deriv]; ring

lemma d3 (v : ℝ) : deriv (fun t : ℝ => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2)) =
    fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2) := by
  funext t
  have he : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) (v * t * Real.exp (v * t ^ 2 / 2)) t := by
    have h := (d1 v) ▸ (show HasDerivAt _ (deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) t) t from
      (by fun_prop : Differentiable ℝ (fun t : ℝ => Real.exp (v * t ^ 2 / 2))).differentiableAt.hasDerivAt)
    simpa using h
  have hp : HasDerivAt (fun t : ℝ => v + v ^ 2 * t ^ 2) (v ^ 2 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add v
    simpa using this
  have : HasDerivAt (fun t : ℝ => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2))
      (v ^ 2 * (2 * t) * Real.exp (v * t ^ 2 / 2) + (v + v ^ 2 * t ^ 2) * (v * t * Real.exp (v * t ^ 2 / 2))) t :=
    hp.mul he
  rw [this.deriv]; ring

lemma d4 (v : ℝ) : deriv (fun t : ℝ => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2)) =
    fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * Real.exp (v * t ^ 2 / 2) := by
  funext t
  have he : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) (v * t * Real.exp (v * t ^ 2 / 2)) t := by
    have h := (d1 v) ▸ (show HasDerivAt _ (deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) t) t from
      (by fun_prop : Differentiable ℝ (fun t : ℝ => Real.exp (v * t ^ 2 / 2))).differentiableAt.hasDerivAt)
    simpa using h
  have hp : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t + v ^ 3 * t ^ 3) (3 * v ^ 2 + v ^ 3 * (3 * t ^ 2)) t := by
    have h := ((hasDerivAt_id t).const_mul (3 * v ^ 2)).add ((hasDerivAt_pow 3 t).const_mul (v ^ 3))
    have e : 3 * v ^ 2 + v ^ 3 * (3 * t ^ 2) = 3 * v ^ 2 * 1 + v ^ 3 * ((3:ℕ) * t ^ (3 - 1)) := by
      norm_num
    rw [e]; exact h
  have : HasDerivAt (fun t : ℝ => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2))
      ((3 * v ^ 2 + v ^ 3 * (3 * t ^ 2)) * Real.exp (v * t ^ 2 / 2) + (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * (v * t * Real.exp (v * t ^ 2 / 2))) t :=
    hp.mul he
  rw [this.deriv]; ring

lemma gmom1 (v : ℝ≥0) : ∫ x, x ^ 1 ∂gaussianReal 0 v = 0 := by
  rw [gmom, iteratedDeriv_one, d1]; simp
lemma gmom2 (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  rw [gmom, iteratedDeriv_succ, iteratedDeriv_one, d1, d2]; simp
lemma gmom3 (v : ℝ≥0) : ∫ x, x ^ 3 ∂gaussianReal 0 v = 0 := by
  rw [gmom, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]; simp
lemma gmom4 (v : ℝ≥0) : ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v:ℝ) ^ 2 := by
  rw [gmom, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3, d4]
  simp

noncomputable def gp (t : ℝ≥0) (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) * t / (2 : ℝ≥0) ^ n

lemma gp_succ (t : ℝ≥0) (n j : ℕ) :
    ((j : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n = gp t n j + t / (2 : ℝ≥0) ^ n := by
  unfold gp; rw [add_mul, one_mul, add_div]

lemma gp_succ' (t : ℝ≥0) (n j : ℕ) : gp t n j + t / (2 : ℝ≥0) ^ n = gp t n (j + 1) := by
  rw [← gp_succ]; unfold gp; push_cast; rfl

lemma gp_mono (t : ℝ≥0) (n : ℕ) {i j : ℕ} (h : i ≤ j) : gp t n i ≤ gp t n j := by
  unfold gp; gcongr

lemma incr_hasLaw (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (s h : ℝ≥0) :
    HasLaw (fun ω => W (s + h) ω q - W s ω q) (gaussianReal 0 h) P := by
  have := (hW.2.2.brownian q).toIsPreBrownianReal.hasLaw_sub (s + h) s
  convert this using 2
  all_goals first | rfl | (apply NNReal.eq; simp [coe_nndist])

lemma incr_moment (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (s h : ℝ≥0) (p : ℕ) :
    ∫ ω, (W (s + h) ω q - W s ω q) ^ p ∂P = ∫ x, x ^ p ∂gaussianReal 0 h :=
  (incr_hasLaw hW q s h).integral_comp (f := fun x : ℝ => x ^ p)
    (by fun_prop : Measurable fun x : ℝ => x ^ p).aestronglyMeasurable

lemma incr_memLp (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (s h : ℝ≥0) (p : ℝ≥0∞)
    (hp : p ≠ ∞) : MemLp (fun ω => W (s + h) ω q - W s ω q) p P := by
  have hL := incr_hasLaw hW q s h
  have := memLp_id_gaussianReal' (μ := 0) (v := h) p hp
  rw [← hL.map_eq] at this
  exact this.comp_of_map hL.aemeasurable

lemma meas_W (hW : IsBrownianBasis P 𝔽 W) {s u : ℝ≥0} (h : s ≤ u) (q : Fin k) :
    Measurable[𝔽 u] (fun ω => W s ω q) :=
  (measurable_pi_apply q).comp ((hW.2.2.adapted s).mono (𝔽.mono h) le_rfl)

lemma meas_W' (hW : IsBrownianBasis P 𝔽 W) (s : ℝ≥0) : Measurable (W s) :=
  (hW.2.2.adapted s).mono (𝔽.le s) le_rfl

lemma indep_integral (hW : IsBrownianBasis P 𝔽 W) (s h : ℝ≥0) {X : Ω → ℝ}
    (hX : Measurable[𝔽 s] X) {G : (Fin k → ℝ) → ℝ} (hG : Measurable G) :
    ∫ ω, X ω * G (W (s + h) ω - W s ω) ∂P =
      (∫ ω, X ω ∂P) * ∫ ω, G (W (s + h) ω - W s ω) ∂P := by
  have hind : IndepFun X (fun ω => G (W (s + h) ω - W s ω)) P := by
    rw [IndepFun_iff_Indep]
    have h1 := hW.2.2.indep_incr s h
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h1.symm hX.comap_le)
      (hG.comp (comap_measurable _)).comap_le
  have hV : Measurable (fun ω => W (s + h) ω - W s ω) := (meas_W' hW _).sub (meas_W' hW _)
  exact hind.integral_mul_eq_mul_integral (hX.mono (𝔽.le s) le_rfl).aestronglyMeasurable
    (hG.comp hV).aestronglyMeasurable

lemma indep_pow (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (s h : ℝ≥0) {X : Ω → ℝ}
    (hX : Measurable[𝔽 s] X) (p : ℕ) :
    ∫ ω, X ω * (W (s + h) ω q - W s ω q) ^ p ∂P =
      (∫ ω, X ω ∂P) * ∫ x, x ^ p ∂gaussianReal 0 h := by
  rw [← incr_moment hW q s h p]
  exact indep_integral hW s h hX (G := fun v => v q ^ p) (by fun_prop)

lemma incr_cross (hW : IsBrownianBasis P 𝔽 W) (q r : Fin k) (s h : ℝ≥0) :
    ∫ ω, (W (s + h) ω q - W s ω q) * (W (s + h) ω r - W s ω r) ∂P =
      if q = r then (h : ℝ) else 0 := by
  haveI := hW.1
  split_ifs with hqr
  · subst hqr
    have := incr_moment hW q s h 2
    rw [gmom2] at this
    rw [← this]; congr 1; funext ω; ring
  · have hind := (hW.2.2.indep_coord.indepFun hqr).comp
      (φ := fun f : ℝ≥0 → ℝ => f (s + h) - f s) (ψ := fun f : ℝ≥0 → ℝ => f (s + h) - f s)
      (by fun_prop) (by fun_prop)
    have hq : Measurable fun ω => W (s + h) ω q - W s ω q :=
      ((measurable_pi_apply q).comp (meas_W' hW _)).sub ((measurable_pi_apply q).comp (meas_W' hW _))
    have hr : Measurable fun ω => W (s + h) ω r - W s ω r :=
      ((measurable_pi_apply r).comp (meas_W' hW _)).sub ((measurable_pi_apply r).comp (meas_W' hW _))
    have := hind.integral_mul_eq_mul_integral hq.aestronglyMeasurable hr.aestronglyMeasurable
    have h0 := incr_moment hW q s h 1
    rw [gmom1] at h0
    simp only [pow_one] at h0
    have e : (fun ω => W (s + h) ω q - W s ω q) = ((fun f : ℝ≥0 → ℝ => f (s + h) - f s) ∘
        fun ω t => W t ω q) := rfl
    rw [Pi.mul_def] at this
    simp only [Function.comp_apply] at this
    rw [this, h0, zero_mul]

lemma int_pow4 {u : Ω → ℝ} (hu : MemLp u 4 P) : Integrable (fun ω => u ω ^ 4) P := by
  have := (show MemLp u ((4 : ℕ) : ℝ≥0∞) P from by exact_mod_cast hu).integrable_norm_pow
    (by norm_num)
  refine this.congr (ae_of_all _ fun ω => ?_)
  show ‖u ω‖ ^ 4 = u ω ^ 4
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

lemma int4 {f g h l : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) (hh : MemLp h 4 P)
    (hl : MemLp l 4 P) : Integrable (fun ω => f ω * g ω * h ω * l ω) P := by
  refine Integrable.mono' ((((int_pow4 hf).add (int_pow4 hg)).add (int_pow4 hh)).add
    (int_pow4 hl)) (((hf.1.mul hg.1).mul hh.1).mul hl.1) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  have a1 := pow_two_nonneg (f ω ^ 2); have a2 := pow_two_nonneg (g ω ^ 2)
  have a3 := pow_two_nonneg (h ω ^ 2); have a4 := pow_two_nonneg (l ω ^ 2)
  constructor <;> nlinarith [sq_nonneg (f ω * g ω - h ω * l ω), sq_nonneg (f ω * g ω + h ω * l ω),
    sq_nonneg (f ω ^ 2 - g ω ^ 2), sq_nonneg (h ω ^ 2 - l ω ^ 2)]

lemma memLp_one [IsFiniteMeasure P] : MemLp (fun _ : Ω => (1 : ℝ)) 4 P := memLp_const 1

lemma int3 [IsFiniteMeasure P] {f g h : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P)
    (hh : MemLp h 4 P) : Integrable (fun ω => f ω * g ω * h ω) P := by
  simpa using int4 hf hg hh memLp_one

lemma int2 [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    Integrable (fun ω => f ω * g ω) P := by
  simpa using int4 hf hg memLp_one memLp_one

lemma memLp_bdd [IsFiniteMeasure P] {a : Ω → ℝ} (ha : Measurable a) {C : ℝ}
    (hC : ∀ ω, |a ω| ≤ C) : MemLp a 4 P :=
  MemLp.of_bound ha.aestronglyMeasurable C (ae_of_all _ fun ω => by simpa using hC ω)

lemma memLp_bdd_mul {a D : Ω → ℝ} (ha : Measurable a) {C : ℝ}
    (hC : ∀ ω, |a ω| ≤ C) (hD : MemLp D 4 P) : MemLp (fun ω => a ω * D ω) 4 P := by
  refine (hD.const_mul C).of_le (ha.aestronglyMeasurable.mul hD.1) (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_abs_self C)) (abs_nonneg _)

lemma integral_add4 {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 P) (h2 : Integrable f2 P)
    (h3 : Integrable f3 P) (h4 : Integrable f4 P) :
    ∫ ω, f1 ω + f2 ω + f3 ω + f4 ω ∂P =
      (∫ ω, f1 ω ∂P) + (∫ ω, f2 ω ∂P) + (∫ ω, f3 ω ∂P) + ∫ ω, f4 ω ∂P := by
  have e1 := integral_add ((h1.add h2).add h3) h4
  have e2 := integral_add (h1.add h2) h3
  have e3 := integral_add h1 h2
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e1, e2, e3]

noncomputable def psum (W : ℝ≥0 → Ω → (Fin k → ℝ)) (q : Fin k) (t : ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range l, a j ω * (W (gp t n j + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n j) ω q)

lemma itoStepSum_eq (q : Fin k) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) :
    EthierKurtz.itoStepSum (coord W q) t n a = psum W q t n a (2 ^ n) := by
  funext ω; simp only [EthierKurtz.itoStepSum, psum, coord, gp_succ]; rfl

lemma psum_succ (q : Fin k) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    psum W q t n a (l + 1) ω = psum W q t n a l ω +
      a l ω * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) := by
  simp only [psum, Finset.sum_range_succ]

lemma psum_meas (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) {t : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (ha : IsStepCoeff 𝔽 t n a) {l : ℕ} (hl : l ≤ 2 ^ n) :
    Measurable[𝔽 (gp t n l)] (psum W q t n a l) := by
  unfold psum
  refine Finset.measurable_sum _ (fun j hj => ?_)
  have hj' : j < l := Finset.mem_range.1 hj
  refine ((ha.1 j (by omega)).mono (𝔽.mono (gp_mono t n hj'.le)) le_rfl).mul
    ((meas_W hW ?_ q).sub (meas_W hW (gp_mono t n hj'.le) q))
  rw [gp_succ']; exact gp_mono t n hj'

lemma coef_meas {t : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) {j : ℕ}
    (hj : j < 2 ^ n) : Measurable (a j) := (ha.1 j hj).mono (𝔽.le _) le_rfl

lemma incr_memLp4 (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (t : ℝ≥0) (n j : ℕ) :
    MemLp (fun ω => W (gp t n j + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n j) ω q) 4 P :=
  incr_memLp hW q _ _ 4 (by simp)

lemma term_memLp (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) {t : ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) {j : ℕ} (hj : j < 2 ^ n) :
    MemLp (fun ω => a j ω * (W (gp t n j + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n j) ω q)) 4 P := by
  obtain ⟨C, hC⟩ := ha.2
  exact memLp_bdd_mul (coef_meas ha hj) (hC j hj) (incr_memLp4 hW q t n j)

lemma psum_memLp (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) {t : ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) {l : ℕ} (hl : l ≤ 2 ^ n) :
    MemLp (psum W q t n a l) 4 P := by
  unfold psum
  exact memLp_finsetSum _ (fun j hj => term_memLp hW q ha (by
    have := Finset.mem_range.1 hj; omega))

lemma coef_memLp [IsFiniteMeasure P] {t : ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) {j : ℕ} (hj : j < 2 ^ n) : MemLp (a j) 4 P := by
  obtain ⟨C, hC⟩ := ha.2
  exact memLp_bdd (coef_meas ha hj) (hC j hj)

lemma Δcoe (t : ℝ≥0) (n : ℕ) : ((t / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (t : ℝ) / 2 ^ n := by
  push_cast; rfl

lemma psum_cov (hW : IsBrownianBasis P 𝔽 W) (q r : Fin k) {t : ℝ≥0} {n : ℕ}
    {a a' : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) (ha' : IsStepCoeff 𝔽 t n a') :
    ∀ l, l ≤ 2 ^ n → ∫ ω, psum W q t n a l ω * psum W r t n a' l ω ∂P =
      ∑ j ∈ Finset.range l, (∫ ω, a j ω * a' j ω ∂P) * (if q = r then (t : ℝ) / 2 ^ n else 0) := by
  haveI := hW.1
  intro l
  induction l with
  | zero => intro _; simp [psum]
  | succ l ih =>
    intro hl
    have hl' : l < 2 ^ n := by omega
    rw [Finset.sum_range_succ, ← ih hl'.le]
    have hS := psum_memLp hW q ha hl'.le
    have hS' := psum_memLp hW r ha' hl'.le
    have hD := incr_memLp4 hW q t n l
    have hD' := incr_memLp4 hW r t n l
    have hA := coef_memLp (P := P) ha hl'
    have hA' := coef_memLp (P := P) ha' hl'
    have e : (fun ω => psum W q t n a (l + 1) ω * psum W r t n a' (l + 1) ω) =
        fun ω => ((psum W q t n a l ω * psum W r t n a' l ω +
          (psum W q t n a l ω * a' l ω) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω r - W (gp t n l) ω r)) +
          (a l ω * psum W r t n a' l ω) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q)) +
          (a l ω * a' l ω) * ((W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) *
            (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω r - W (gp t n l) ω r)) := by
      funext ω; simp only [psum_succ]; ring
    rw [e, integral_add4 (int2 hS hS') (int3 hS hA' hD') (int3 hA hS' hD)
      (by simpa [mul_assoc] using int4 hA hA' hD hD')]
    have mS := psum_meas hW q ha hl'.le
    have mS' := psum_meas hW r ha' hl'.le
    have mA := ha.1 l hl'
    have mA' := ha'.1 l hl'
    have h1 : ∫ ω, (psum W q t n a l ω * a' l ω) *
        (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω r - W (gp t n l) ω r) ∂P = 0 := by
      have := indep_pow hW r (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => psum W q t n a l ω * a' l ω) (mS.mul mA') 1
      rw [gmom1, mul_zero] at this; simpa using this
    have h2 : ∫ ω, (a l ω * psum W r t n a' l ω) *
        (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ∂P = 0 := by
      have := indep_pow hW q (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => a l ω * psum W r t n a' l ω) (mA.mul mS') 1
      rw [gmom1, mul_zero] at this; simpa using this
    have h3 : ∫ ω, (a l ω * a' l ω) * ((W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) *
            (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω r - W (gp t n l) ω r)) ∂P =
        (∫ ω, a l ω * a' l ω ∂P) * (if q = r then (t : ℝ) / 2 ^ n else 0) := by
      have := indep_integral hW (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => a l ω * a' l ω) (mA.mul mA')
        (G := fun v => v q * v r) (by fun_prop)
      simp only [Pi.sub_apply] at this
      rw [this, incr_cross hW q r, Δcoe]
    rw [h1, h2, h3, add_zero, add_zero]

lemma integral_add5 {f1 f2 f3 f4 f5 : Ω → ℝ} (h1 : Integrable f1 P) (h2 : Integrable f2 P)
    (h3 : Integrable f3 P) (h4 : Integrable f4 P) (h5 : Integrable f5 P) :
    ∫ ω, f1 ω + f2 ω + f3 ω + f4 ω + f5 ω ∂P =
      (∫ ω, f1 ω ∂P) + (∫ ω, f2 ω ∂P) + (∫ ω, f3 ω ∂P) + (∫ ω, f4 ω ∂P) + ∫ ω, f5 ω ∂P := by
  have e0 := integral_add (((h1.add h2).add h3).add h4) h5
  simp only [Pi.add_apply] at e0
  rw [e0, integral_add4 h1 h2 h3 h4]

noncomputable def wcount (j₀ j₁ l : ℕ) : ℕ :=
  ((Finset.range l).filter (fun j => j₀ ≤ j ∧ j < j₁)).card

lemma wcount_succ_in {j₀ j₁ l : ℕ} (h : j₀ ≤ l ∧ l < j₁) :
    wcount j₀ j₁ (l + 1) = wcount j₀ j₁ l + 1 := by
  unfold wcount
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
  simp

lemma wcount_succ_out {j₀ j₁ l : ℕ} (h : ¬ (j₀ ≤ l ∧ l < j₁)) :
    wcount j₀ j₁ (l + 1) = wcount j₀ j₁ l := by
  unfold wcount
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

lemma wcount_le (j₀ j₁ l : ℕ) : wcount j₀ j₁ l ≤ j₁ - j₀ := by
  unfold wcount
  calc _ ≤ (Finset.Ico j₀ j₁).card := Finset.card_le_card (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          simp [Finset.mem_Ico, hj.2.1, hj.2.2])
    _ = j₁ - j₀ := Nat.card_Ico _ _

lemma sq_le_of_abs {x C : ℝ} (h : |x| ≤ C) : x ^ 2 ≤ C ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma pow4_le_of_abs {x C : ℝ} (h : |x| ≤ C) : x ^ 4 ≤ C ^ 4 := by
  have : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) h 4

lemma psum_sq_le (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) {t : ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) (C : ℝ)
    (hC : ∀ j : ℕ, j < 2 ^ n → ∀ ω, |a j ω| ≤ C) (j₀ j₁ : ℕ)
    (hsupp : ∀ j : ℕ, (j < j₀ ∨ j₁ ≤ j) → ∀ ω, a j ω = 0) (l : ℕ) (hl : l ≤ 2 ^ n) :
    ∫ ω, psum W q t n a l ω ^ 2 ∂P ≤ C ^ 2 * ((t : ℝ) / 2 ^ n) * wcount j₀ j₁ l := by
  haveI := hW.1
  have e : (fun ω => psum W q t n a l ω ^ 2) = fun ω => psum W q t n a l ω * psum W q t n a l ω := by
    funext ω; ring
  rw [e, psum_cov hW q q ha ha l hl, if_pos rfl]
  have hΔ : 0 ≤ (t : ℝ) / 2 ^ n := by positivity
  calc _ ≤ ∑ j ∈ Finset.range l, (if j₀ ≤ j ∧ j < j₁ then C ^ 2 * ((t : ℝ) / 2 ^ n) else 0) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj' : j < 2 ^ n := by have := Finset.mem_range.1 hj; omega
        split_ifs with hw
        · refine mul_le_mul_of_nonneg_right ?_ hΔ
          calc ∫ ω, a j ω * a j ω ∂P ≤ ∫ _ω, C ^ 2 ∂P := by
                refine integral_mono (int2 (coef_memLp ha hj') (coef_memLp ha hj'))
                  (integrable_const _) (fun ω => ?_)
                have := sq_le_of_abs (hC j hj' ω); simp only; nlinarith
            _ = C ^ 2 := by simp
        · have h0 : ∀ ω, a j ω = 0 := hsupp j (by omega)
          simp [h0]
    _ = C ^ 2 * ((t : ℝ) / 2 ^ n) * wcount j₀ j₁ l := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        unfold wcount; ring

lemma psum_fourth (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) {t : ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) (C : ℝ)
    (hC : ∀ j : ℕ, j < 2 ^ n → ∀ ω, |a j ω| ≤ C) (j₀ j₁ : ℕ)
    (hsupp : ∀ j : ℕ, (j < j₀ ∨ j₁ ≤ j) → ∀ ω, a j ω = 0) :
    ∀ l, l ≤ 2 ^ n → ∫ ω, psum W q t n a l ω ^ 4 ∂P ≤
      3 * C ^ 4 * ((t : ℝ) / 2 ^ n) ^ 2 * (wcount j₀ j₁ l : ℝ) ^ 2 := by
  haveI := hW.1
  have hΔ : 0 ≤ (t : ℝ) / 2 ^ n := by positivity
  intro l
  induction l with
  | zero => intro _; simp [psum, wcount]
  | succ l ih =>
    intro hl
    have hl' : l < 2 ^ n := by omega
    by_cases hw : j₀ ≤ l ∧ l < j₁
    · rw [wcount_succ_in hw]
      have hS := psum_memLp hW q ha hl'.le (P := P)
      have hY := term_memLp hW q ha hl' (P := P)
      have hA := coef_memLp (P := P) ha hl'
      have mS := psum_meas hW q ha hl'.le
      have mA := ha.1 l hl'
      have e : (fun ω => psum W q t n a (l + 1) ω ^ 4) = fun ω =>
          psum W q t n a l ω ^ 4 + 4 * ((psum W q t n a l ω ^ 3 * a l ω) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 1) + 6 * ((psum W q t n a l ω ^ 2 * a l ω ^ 2) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 2) +
            4 * ((psum W q t n a l ω * a l ω ^ 3) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 3) + a l ω ^ 4 * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 4 := by
        funext ω; simp only [psum_succ]; ring
      have i1 : Integrable (fun ω => psum W q t n a l ω ^ 4) P :=
        (int4 hS hS hS hS).congr (ae_of_all _ fun ω => by dsimp only; ring)
      have i2 : Integrable (fun ω => 4 * ((psum W q t n a l ω ^ 3 * a l ω) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 1)) P :=
        ((int4 hS hS hS hY).const_mul 4).congr (ae_of_all _ fun ω => by dsimp only; ring)
      have i3 : Integrable (fun ω => 6 * ((psum W q t n a l ω ^ 2 * a l ω ^ 2) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 2)) P :=
        ((int4 hS hS hY hY).const_mul 6).congr (ae_of_all _ fun ω => by dsimp only; ring)
      have i4 : Integrable (fun ω => 4 * ((psum W q t n a l ω * a l ω ^ 3) * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 3)) P :=
        ((int4 hS hY hY hY).const_mul 4).congr (ae_of_all _ fun ω => by dsimp only; ring)
      have i5 : Integrable (fun ω => a l ω ^ 4 * (W (gp t n l + t / (2 : ℝ≥0) ^ n) ω q - W (gp t n l) ω q) ^ 4) P :=
        (int4 hY hY hY hY).congr (ae_of_all _ fun ω => by dsimp only; ring)
      rw [e, integral_add5 i1 i2 i3 i4 i5, integral_const_mul, integral_const_mul,
        integral_const_mul]
      have E1 := indep_pow hW q (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => psum W q t n a l ω ^ 3 * a l ω) ((mS.pow_const 3).mul mA) 1
      have E2 := indep_pow hW q (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => psum W q t n a l ω ^ 2 * a l ω ^ 2) ((mS.pow_const 2).mul (mA.pow_const 2)) 2
      have E3 := indep_pow hW q (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => psum W q t n a l ω * a l ω ^ 3) (mS.mul (mA.pow_const 3)) 3
      have E4 := indep_pow hW q (gp t n l) (t / (2 : ℝ≥0) ^ n)
        (X := fun ω => a l ω ^ 4) (mA.pow_const 4) 4
      rw [gmom1] at E1; rw [gmom2, Δcoe] at E2; rw [gmom3] at E3; rw [gmom4, Δcoe] at E4
      rw [E1, E2, E3, E4]
      have b1 := ih hl'.le
      have hsq := psum_sq_le hW q ha C hC j₀ j₁ hsupp l hl'.le (P := P)
      have b2 : ∫ ω, psum W q t n a l ω ^ 2 * a l ω ^ 2 ∂P ≤ C ^ 2 * (C ^ 2 * ((t : ℝ) / 2 ^ n) * wcount j₀ j₁ l) := by
        calc ∫ ω, psum W q t n a l ω ^ 2 * a l ω ^ 2 ∂P ≤ ∫ ω, psum W q t n a l ω ^ 2 * C ^ 2 ∂P := by
              refine integral_mono ((int4 hS hS hA hA).congr (ae_of_all _ fun ω => by dsimp only; ring))
                (((int2 hS hS).congr (ae_of_all _ fun ω => by dsimp only; ring)).mul_const _)
                (fun ω => ?_)
              exact mul_le_mul_of_nonneg_left (sq_le_of_abs (hC l hl' ω)) (sq_nonneg _)
          _ = C ^ 2 * ∫ ω, psum W q t n a l ω ^ 2 ∂P := by rw [integral_mul_const]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      have b3 : ∫ ω, a l ω ^ 4 ∂P ≤ C ^ 4 := by
        calc ∫ ω, a l ω ^ 4 ∂P ≤ ∫ _ω, C ^ 4 ∂P :=
              integral_mono ((int4 hA hA hA hA).congr (ae_of_all _ fun ω => by dsimp only; ring))
                (integrable_const _) (fun ω => pow4_le_of_abs (hC l hl' ω))
          _ = C ^ 4 := by simp
      have c2 := mul_le_mul_of_nonneg_right b2 hΔ
      have c3 := mul_le_mul_of_nonneg_right b3 (by positivity : (0 : ℝ) ≤ 3 * ((t : ℝ) / 2 ^ n) ^ 2)
      push_cast
      nlinarith [c2, c3, b1]
    · rw [wcount_succ_out hw]
      have h0 : ∀ ω, a l ω = 0 := hsupp l (by omega)
      have e : (fun ω => psum W q t n a (l + 1) ω ^ 4) = fun ω => psum W q t n a l ω ^ 4 := by
        funext ω; simp [psum_succ, h0]
      rw [e]; exact ih hl'.le

lemma cell_unique {T u : ℝ} {n j l : ℕ}
    (hj : (j : ℝ) * T / 2 ^ n < u ∧ u ≤ ((j : ℝ) + 1) * T / 2 ^ n)
    (hl : (l : ℝ) * T / 2 ^ n < u ∧ u ≤ ((l : ℝ) + 1) * T / 2 ^ n) : j = l := by
  simp only [mul_div_assoc] at hj hl
  have hΔ : 0 < T / 2 ^ n := by nlinarith [hj.1, hj.2]
  have h1 : (j : ℝ) < l + 1 := lt_of_mul_lt_mul_right (hj.1.trans_le hl.2) hΔ.le
  have h2 : (l : ℝ) < j + 1 := lt_of_mul_lt_mul_right (hl.1.trans_le hj.2) hΔ.le
  have h1' : j < l + 1 := by exact_mod_cast h1
  have h2' : l < j + 1 := by exact_mod_cast h2
  omega

lemma sv_of_mem (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) (j : ℕ) (hj : j < 2 ^ n) (u : ℝ)
    (hu1 : (j : ℝ) * t / 2 ^ n < u) (hu2 : u ≤ ((j : ℝ) + 1) * t / 2 ^ n) :
    EthierKurtz.itoStepValue t n a u ω = a j ω := by
  simp only [EthierKurtz.itoStepValue]
  rw [Finset.sum_eq_single j]
  · split_ifs with hc
    · rfl
    · exact (hc ⟨hu1, hu2⟩).elim
  · intro b _ hbj
    split_ifs with hb
    · exact absurd (cell_unique hb ⟨hu1, hu2⟩) hbj
    · rfl
  · intro hj'; exact absurd (Finset.mem_range.2 hj) hj'

lemma sv_mul (t : ℝ≥0) (n : ℕ) (a a' : ℕ → Ω → ℝ) (ω : Ω) (u : ℝ) :
    EthierKurtz.itoStepValue t n a u ω * EthierKurtz.itoStepValue t n a' u ω =
      ∑ j ∈ Finset.range (2 ^ n), if (j : ℝ) * t / 2 ^ n < u ∧ u ≤ ((j : ℝ) + 1) * t / 2 ^ n
        then a j ω * a' j ω else 0 := by
  by_cases h : ∃ j ∈ Finset.range (2 ^ n),
      (j : ℝ) * t / 2 ^ n < u ∧ u ≤ ((j : ℝ) + 1) * t / 2 ^ n
  · obtain ⟨j, hj, hu⟩ := h
    have hj' := Finset.mem_range.1 hj
    rw [sv_of_mem t n a ω j hj' u hu.1 hu.2, sv_of_mem t n a' ω j hj' u hu.1 hu.2,
      Finset.sum_eq_single j]
    · rw [if_pos hu]
    · intro b _ hbj
      split_ifs with hb
      · exact absurd (cell_unique hb hu) hbj
      · rfl
    · intro h'; exact absurd hj h'
  · push Not at h
    have h0 : ∀ b : ℕ → Ω → ℝ, EthierKurtz.itoStepValue t n b u ω = 0 := by
      intro b
      simp only [EthierKurtz.itoStepValue]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      split_ifs with hc
      · exact absurd hc.2 (not_le.2 (h j hj hc.1))
      · rfl
    rw [h0, h0, zero_mul]
    exact (Finset.sum_eq_zero (fun j hj => if_neg (fun hc => absurd hc.2 (not_le.2 (h j hj hc.1))))).symm

lemma ite_eq_indicator (x y c : ℝ) :
    (fun u : ℝ => if x < u ∧ u ≤ y then c else 0) = Set.indicator (Set.Ioc x y) (fun _ => c) := by
  funext u; simp [Set.indicator, Set.mem_Ioc]

lemma ite_intervalIntegrable (T x y c : ℝ) :
    IntervalIntegrable (fun u : ℝ => if x < u ∧ u ≤ y then c else 0) MeasureTheory.volume 0 T := by
  rw [ite_eq_indicator]
  exact ((integrableOn_const (C := c) isCompact_uIcc.measure_lt_top.ne).indicator measurableSet_Ioc).intervalIntegrable

lemma ite_integral (T x y c : ℝ) (h0 : 0 ≤ x) (hxy : x ≤ y) (hyT : y ≤ T) :
    ∫ u in (0 : ℝ)..T, (if x < u ∧ u ≤ y then c else 0) = c * (y - x) := by
  rw [ite_eq_indicator, intervalIntegral.integral_of_le (h0.trans (hxy.trans hyT)),
    integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc h0 hyT), Real.volume_real_Ioc_of_le hxy, smul_eq_mul]
  ring

noncomputable def trunc (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (δ : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if ∑ i ∈ Finset.range (j + 1), a i ω ^ 2 * ((t : ℝ) / 2 ^ n) < δ then a j ω else 0

lemma trunc_coeff {t : ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (ha : IsStepCoeff 𝔽 t n a) (δ : ℝ) :
    IsStepCoeff 𝔽 t n (trunc t n a δ) := by
  obtain ⟨C, hC⟩ := ha.2
  refine ⟨fun j hj => ?_, |C|, fun j hj ω => ?_⟩
  · unfold trunc
    refine Measurable.ite (measurableSet_lt (Finset.measurable_sum _ (fun i hi => ?_))
      measurable_const) (ha.1 j hj) measurable_const
    have hi' : i ≤ j := by have := Finset.mem_range.1 hi; omega
    exact (((ha.1 i (by omega)).mono (𝔽.mono (gp_mono t n hi')) le_rfl).pow_const 2).mul_const _
  · unfold trunc
    split_ifs
    · exact (hC j hj ω).trans (le_abs_self C)
    · simp

lemma trunc_sum (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) (ω : Ω) :
    ∀ l : ℕ, (∑ j ∈ Finset.range l, trunc t n a δ j ω * trunc t n a δ j ω * ((t : ℝ) / 2 ^ n) ≤ δ) ∧
      (∑ i ∈ Finset.range l, a i ω ^ 2 * ((t : ℝ) / 2 ^ n) < δ →
        ∑ j ∈ Finset.range l, trunc t n a δ j ω * trunc t n a δ j ω * ((t : ℝ) / 2 ^ n) =
          ∑ i ∈ Finset.range l, a i ω ^ 2 * ((t : ℝ) / 2 ^ n)) := by
  have hΔ : 0 ≤ (t : ℝ) / 2 ^ n := by positivity
  intro l
  induction l with
  | zero => simp [hδ.le]
  | succ l ih =>
    by_cases h : ∑ i ∈ Finset.range (l + 1), a i ω ^ 2 * ((t : ℝ) / 2 ^ n) < δ
    · have hc : trunc t n a δ l ω = a l ω := by unfold trunc; rw [if_pos h]
      have hl : ∑ i ∈ Finset.range l, a i ω ^ 2 * ((t : ℝ) / 2 ^ n) < δ := by
        rw [Finset.sum_range_succ] at h
        have : 0 ≤ a l ω ^ 2 * ((t : ℝ) / 2 ^ n) := by positivity
        linarith
      have eq : ∑ j ∈ Finset.range (l + 1), trunc t n a δ j ω * trunc t n a δ j ω * ((t : ℝ) / 2 ^ n) =
          ∑ i ∈ Finset.range (l + 1), a i ω ^ 2 * ((t : ℝ) / 2 ^ n) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.2 hl, hc]; ring
      exact ⟨eq ▸ h.le, fun _ => eq⟩
    · have hc : trunc t n a δ l ω = 0 := by unfold trunc; rw [if_neg h]
      refine ⟨?_, fun h' => absurd h' h⟩
      rw [Finset.sum_range_succ, hc]; simpa using ih.1

lemma trunc_eq (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (δ : ℝ) (ω : Ω)
    (h : ∑ i ∈ Finset.range (2 ^ n), a i ω ^ 2 * ((t : ℝ) / 2 ^ n) < δ) (j : ℕ) (hj : j < 2 ^ n) :
    trunc t n a δ j ω = a j ω := by
  unfold trunc
  rw [if_pos]
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (by omega)) (fun i _ _ => by positivity)) h

end Ito1

open Ito1
variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

theorem step_memLp (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (t : ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (ha : IsStepCoeff 𝔽 t n a) :
    MemLp (EthierKurtz.itoStepSum (coord W q) t n a) 4 P := by
  rw [itoStepSum_eq]; exact psum_memLp hW q ha le_rfl

theorem step_mean_zero (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (t : ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (ha : IsStepCoeff 𝔽 t n a) :
    ∫ ω, EthierKurtz.itoStepSum (coord W q) t n a ω ∂P = 0 := by
  haveI := hW.1
  rw [itoStepSum_eq]
  unfold psum
  rw [integral_finsetSum _ (fun j hj => (term_memLp hW q ha (Finset.mem_range.1 hj)).integrable
    (by norm_num))]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have := indep_pow hW q (gp t n j) (t / (2 : ℝ≥0) ^ n) (X := a j)
    (ha.1 j (Finset.mem_range.1 hj)) 1
  rw [gmom1, mul_zero] at this; simpa using this

theorem step_cov (hW : IsBrownianBasis P 𝔽 W) (q r : Fin k) (t : ℝ≥0) (n : ℕ)
    (a a' : ℕ → Ω → ℝ) (ha : IsStepCoeff 𝔽 t n a) (ha' : IsStepCoeff 𝔽 t n a') :
    ∫ ω, EthierKurtz.itoStepSum (coord W q) t n a ω *
        EthierKurtz.itoStepSum (coord W r) t n a' ω ∂P =
      if q = r then
        ∫ ω, ∑ j ∈ Finset.range (2 ^ n), a j ω * a' j ω * ((t : ℝ) / 2 ^ n) ∂P
      else 0 := by
  haveI := hW.1
  rw [itoStepSum_eq, itoStepSum_eq, psum_cov hW q r ha ha' _ le_rfl]
  split_ifs with h
  · rw [integral_finsetSum _ (fun j hj => (int2 (coef_memLp ha (Finset.mem_range.1 hj))
      (coef_memLp ha' (Finset.mem_range.1 hj))).mul_const _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_mul_const]
  · simp

theorem step_fourth (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (t : ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (ha : IsStepCoeff 𝔽 t n a) (C : ℝ)
    (hC : ∀ j : ℕ, j < 2 ^ n → ∀ ω, |a j ω| ≤ C) (j₀ j₁ : ℕ) (hj : j₀ ≤ j₁)
    (hsupp : ∀ j : ℕ, (j < j₀ ∨ j₁ ≤ j) → ∀ ω, a j ω = 0) :
    ∫ ω, (EthierKurtz.itoStepSum (coord W q) t n a ω) ^ 4 ∂P ≤
      6 * C ^ 4 * (((j₁ : ℝ) - j₀) * t / 2 ^ n) ^ 2 := by
  haveI := hW.1
  rw [itoStepSum_eq]
  have h4 := psum_fourth hW q ha C hC j₀ j₁ hsupp (2 ^ n) le_rfl (P := P)
  have hw : (wcount j₀ j₁ (2 ^ n) : ℝ) ≤ (j₁ : ℝ) - j₀ := by
    have := wcount_le j₀ j₁ (2 ^ n)
    rw [← Nat.cast_sub hj]; exact_mod_cast this
  have hN : (wcount j₀ j₁ (2 ^ n) : ℝ) ^ 2 ≤ ((j₁ : ℝ) - j₀) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2
  have e : ((j₁ : ℝ) - j₀) * t / 2 ^ n = ((j₁ : ℝ) - j₀) * ((t : ℝ) / 2 ^ n) := by ring
  rw [e]
  have hX : 0 ≤ C ^ 4 * ((t : ℝ) / 2 ^ n) ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 3 * C ^ 4 * ((t : ℝ) / 2 ^ n) ^ 2)
  have h6 : 0 ≤ C ^ 4 * ((t : ℝ) / 2 ^ n) ^ 2 * ((j₁ : ℝ) - j₀) ^ 2 := by positivity
  nlinarith [h4, h5, h6]

theorem step_lenglart (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (t : ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (ha : IsStepCoeff 𝔽 t n a) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) t n a ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) +
        P {ω | δ ≤ ∑ j ∈ Finset.range (2 ^ n), a j ω ^ 2 * ((t : ℝ) / 2 ^ n)} := by
  haveI := hW.1
  set c := trunc t n a δ
  have hc : IsStepCoeff 𝔽 t n c := trunc_coeff ha δ
  have hcov := step_cov P 𝔽 W hW q q t n c c hc hc
  rw [if_pos rfl] at hcov
  have hE : ∫ ω, EthierKurtz.itoStepSum (coord W q) t n c ω *
      EthierKurtz.itoStepSum (coord W q) t n c ω ∂P ≤ δ := by
    rw [hcov]
    calc _ ≤ ∫ _ω, δ ∂P := integral_mono_of_nonneg
            (ae_of_all _ fun ω => Finset.sum_nonneg (fun j _ => by
              have : 0 ≤ (t : ℝ) / 2 ^ n := by positivity
              exact mul_nonneg (mul_self_nonneg _) this))
            (integrable_const δ) (ae_of_all _ fun ω => (trunc_sum t n a hδ ω (2 ^ n)).1)
      _ = δ := by simp
  have hSc := step_memLp P 𝔽 W hW q t n c hc
  have hint : Integrable (fun ω => EthierKurtz.itoStepSum (coord W q) t n c ω *
      EthierKurtz.itoStepSum (coord W q) t n c ω) P := int2 hSc hSc
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => mul_self_nonneg _) hint (ε ^ 2)
  have hreal : P.real {ω | ε ^ 2 ≤ EthierKurtz.itoStepSum (coord W q) t n c ω *
      EthierKurtz.itoStepSum (coord W q) t n c ω} ≤ δ / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have key : P {ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) t n c ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) := by
    calc _ ≤ P {ω | ε ^ 2 ≤ EthierKurtz.itoStepSum (coord W q) t n c ω *
          EthierKurtz.itoStepSum (coord W q) t n c ω} := by
          refine measure_mono (fun ω hω => ?_)
          simp only [Set.mem_ofPred_eq] at hω ⊢
          nlinarith [abs_mul_abs_self (EthierKurtz.itoStepSum (coord W q) t n c ω),
            abs_nonneg (EthierKurtz.itoStepSum (coord W q) t n c ω)]
      _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ EthierKurtz.itoStepSum (coord W q) t n c ω *
          EthierKurtz.itoStepSum (coord W q) t n c ω}) := (ofReal_measureReal).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  calc _ ≤ P ({ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) t n c ω|} ∪
        {ω | δ ≤ ∑ j ∈ Finset.range (2 ^ n), a j ω ^ 2 * ((t : ℝ) / 2 ^ n)}) := by
        refine measure_mono (fun ω hω => ?_)
        by_cases hA : δ ≤ ∑ j ∈ Finset.range (2 ^ n), a j ω ^ 2 * ((t : ℝ) / 2 ^ n)
        · exact Or.inr hA
        · left
          have hlt := lt_of_not_ge hA
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have : EthierKurtz.itoStepSum (coord W q) t n c ω =
              EthierKurtz.itoStepSum (coord W q) t n a ω := by
            simp only [EthierKurtz.itoStepSum]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [show c j ω = a j ω from trunc_eq t n a δ ω hlt j (Finset.mem_range.1 hj)]
          rw [this]; exact hω
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add_left key _

theorem stepValue_mul_integral (t : ℝ≥0) (n : ℕ) (a a' : ℕ → Ω → ℝ) (ω : Ω) :
    ∫ u in (0 : ℝ)..t, EthierKurtz.itoStepValue t n a u ω *
        EthierKurtz.itoStepValue t n a' u ω =
      ∑ j ∈ Finset.range (2 ^ n), a j ω * a' j ω * ((t : ℝ) / 2 ^ n) := by
  rw [intervalIntegral.integral_congr (g := fun u => ∑ j ∈ Finset.range (2 ^ n),
      if (j : ℝ) * t / 2 ^ n < u ∧ u ≤ ((j : ℝ) + 1) * t / 2 ^ n then a j ω * a' j ω else 0)
      (fun u _ => sv_mul t n a a' ω u)]
  rw [intervalIntegral.integral_finsetSum (fun j _ => ite_intervalIntegrable _ _ _ _)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : ((j : ℝ) + 1) ≤ 2 ^ n := by
    have := Finset.mem_range.1 hj
    exact_mod_cast this
  have ht : (0 : ℝ) ≤ t := t.2
  rw [ite_integral]
  · ring
  · positivity
  · gcongr; linarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem stepValue_sub (t : ℝ≥0) (n : ℕ) (a a' : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    EthierKurtz.itoStepValue t n a u ω - EthierKurtz.itoStepValue t n a' u ω =
      EthierKurtz.itoStepValue t n (fun j ω => a j ω - a' j ω) u ω := by
  simp only [EthierKurtz.itoStepValue]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

theorem stepValue_of_mem (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) (j : ℕ) (hj : j < 2 ^ n)
    (u : ℝ) (hu1 : (j : ℝ) * t / 2 ^ n < u) (hu2 : u ≤ ((j : ℝ) + 1) * t / 2 ^ n) :
    EthierKurtz.itoStepValue t n a u ω = a j ω := by
  exact Ito1.sv_of_mem t n a ω j hj u hu1 hu2

end IG
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

variable {k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

namespace Ito2

theorem telescope_core (g : ℕ → ℝ) (a : ℕ → ℝ) (r : ℕ) (hr : 0 < r) (Nc : ℕ) :
    ∑ i ∈ Finset.range Nc, a i * (g ((i + 1) * r) - g (i * r)) =
      ∑ k ∈ Finset.range (r * Nc), a (k / r) * (g (k + 1) - g k) := by
  induction Nc with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show r * (N + 1) = r * N + r by ring, Finset.sum_range_add]
    congr 1
    have h4 : ∀ x ∈ Finset.range r, a ((r * N + x) / r) * (g (r * N + x + 1) - g (r * N + x))
        = a N * (g (r * N + (x + 1)) - g (r * N + x)) := by
      intro x hx
      have : (r * N + x) / r = N := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hr,
          Nat.div_eq_of_lt (Finset.mem_range.1 hx), zero_add]
      rw [this, add_assoc]
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum,
      Finset.sum_range_sub (fun x => g (r * N + x))]
    simp only [add_zero]
    congr 2 <;> ring_nf

theorem telescope (g : ℕ → ℝ) (a : ℕ → ℝ) (r Nc Nf : ℕ) (h : r * Nc ≤ Nf) :
    ∑ i ∈ Finset.range Nc, a i * (g ((i + 1) * r) - g (i * r)) =
      ∑ k ∈ Finset.range Nf, (if k < r * Nc then a (k / r) else 0) * (g (k + 1) - g k) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hsplit : Nf = r * Nc + (Nf - r * Nc) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (Nf - r * Nc),
      (if r * Nc + x < r * Nc then a ((r * Nc + x) / r) else 0) *
        (g (r * Nc + x + 1) - g (r * Nc + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x _; simp
  rw [h2, add_zero, telescope_core g a r hr Nc]
  apply Finset.sum_congr rfl; intro k hk
  rw [if_pos (Finset.mem_range.1 hk)]

theorem ite_interval (A B u x : ℝ) (hAB : A ≤ B) :
    (if A < u ∧ u ≤ B then x else 0) =
      x * ((if u ≤ B then (1:ℝ) else 0) - (if u ≤ A then (1:ℝ) else 0)) := by
  by_cases h1 : u ≤ A
  · have : ¬ (A < u ∧ u ≤ B) := fun h => absurd h.1 (not_lt.2 h1)
    rw [if_neg this, if_pos h1, if_pos (h1.trans hAB)]; ring
  · by_cases h2 : u ≤ B
    · rw [if_pos ⟨lt_of_not_ge h1, h2⟩, if_pos h2, if_neg h1]; ring
    · have : ¬ (A < u ∧ u ≤ B) := fun h => h2 h.2
      rw [if_neg this, if_neg h2, if_neg h1]; ring

theorem cell_le (k : ℕ) (T : ℝ≥0) (n : ℕ) :
    (k : ℝ) * T.val / 2 ^ n ≤ ((k : ℝ) + 1) * T.val / 2 ^ n :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) T.2) (by positivity)

theorem stepSum_refine (W : ℝ≥0 → Ω → ℝ) (t T' : ℝ≥0) (n N r : ℕ) (hrN : r * 2 ^ n ≤ 2 ^ N)
    (htime : ∀ i : ℕ, (i : ℝ≥0) * T' / (2 : ℝ≥0) ^ n = ((i * r : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ N)
    (a : ℕ → Ω → ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W T' n a ω =
      EthierKurtz.itoStepSum W t N (fun k ω => if k < r * 2 ^ n then a (k / r) ω else 0) ω := by
  unfold EthierKurtz.itoStepSum
  have := telescope (fun k => W ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ N) ω) (fun i => a i ω) r (2 ^ n)
    (2 ^ N) hrN
  convert this using 2 with i _ k _
  · congr 2
    · have h := htime (i + 1); push_cast at h; rw [h]; push_cast; ring_nf
    · rw [htime i]
  · simp only [Nat.cast_add, Nat.cast_one]

theorem stepValue_refine (t T' : ℝ≥0) (n N r : ℕ) (hrN : r * 2 ^ n ≤ 2 ^ N)
    (htime : ∀ i : ℕ, (i : ℝ) * (T' : ℝ) / 2 ^ n = ((i * r : ℕ) : ℝ) * (t : ℝ) / 2 ^ N)
    (a : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    EthierKurtz.itoStepValue T' n a u ω =
      EthierKurtz.itoStepValue t N (fun k ω => if k < r * 2 ^ n then a (k / r) ω else 0) u ω := by
  unfold EthierKurtz.itoStepValue
  have := telescope (fun k => if u ≤ (k : ℝ) * (t : ℝ) / 2 ^ N then (1:ℝ) else 0)
    (fun i => a i ω) r (2 ^ n) (2 ^ N) hrN
  convert this using 2 with i _ k _
  · have h1 := htime (i + 1); push_cast at h1
    rw [ite_interval _ _ _ _ (cell_le _ _ _), NNReal.val_eq_coe, h1, htime i]
    push_cast; ring_nf
  · rw [ite_interval _ _ _ _ (cell_le _ _ _)]
    simp only [NNReal.val_eq_coe, Nat.cast_add, Nat.cast_one]
    congr

theorem stepValue_measurable (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) :
    Measurable (fun u => EthierKurtz.itoStepValue T n a u ω) := by
  unfold EthierKurtz.itoStepValue
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem stepValue_abs_le (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    |EthierKurtz.itoStepValue T n a u ω| ≤ ∑ k ∈ Finset.range (2 ^ n), |a k ω| := by
  unfold EthierKurtz.itoStepValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp

theorem stepValue_sq_intervalIntegrable (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) (x y : ℝ) :
    IntervalIntegrable (fun u => EthierKurtz.itoStepValue T n a u ω ^ 2) volume x y := by
  refine (intervalIntegrable_const (c := (∑ k ∈ Finset.range (2 ^ n), |a k ω|) ^ 2)).mono_fun'
    ((stepValue_measurable T n a ω).pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have h := stepValue_abs_le T n a u ω
  simp only [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sq_sub_intervalIntegrable (S Hf : ℝ → ℝ) (B T : ℝ)
    (hS : Measurable S) (hB : ∀ u, |S u| ≤ B)
    (hH2 : IntervalIntegrable (fun u => Hf u ^ 2) volume 0 T)
    (hHm : AEStronglyMeasurable Hf (volume.restrict (Set.uIoc 0 T))) :
    IntervalIntegrable (fun u => (S u - Hf u) ^ 2) volume 0 T := by
  have hbound : IntervalIntegrable (fun u => 2 * B ^ 2 + 2 * Hf u ^ 2) volume 0 T :=
    intervalIntegrable_const.add (hH2.const_mul 2)
  refine hbound.mono_fun' ((hS.aestronglyMeasurable.sub hHm).pow 2) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have h1 := hB u
  have h2 : S u ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (S u)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (S u + Hf u)]

theorem stepValue_trunc (t : ℝ≥0) (n M j : ℕ) (hnM : M ≤ n)
    (c : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    EthierKurtz.itoStepValue t n (fun i ω => if i < j * 2 ^ (n - M) then c i ω else 0) u ω =
      if u ≤ (j : ℝ) * t / 2 ^ M then EthierKurtz.itoStepValue t n c u ω else 0 := by
  have hL : ((j * 2 ^ (n - M) : ℕ) : ℝ) * (t : ℝ) / 2 ^ n = (j : ℝ) * t / 2 ^ M := by
    have : (2 : ℝ) ^ n = 2 ^ (n - M) * 2 ^ M := by rw [← pow_add, Nat.sub_add_cancel hnM]
    rw [this]; push_cast; field_simp
  have ht : (0 : ℝ) ≤ t := t.2
  unfold EthierKurtz.itoStepValue
  simp only [NNReal.val_eq_coe]
  split_ifs with hu
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k < j * 2 ^ (n - M)
    · simp only [hk, if_true]
      congr
    · have : ¬ ((k : ℝ) * t / 2 ^ n < u) := by
        push Not
        calc u ≤ (j : ℝ) * t / 2 ^ M := hu
          _ = ((j * 2 ^ (n - M) : ℕ) : ℝ) * (t : ℝ) / 2 ^ n := hL.symm
          _ ≤ (k : ℝ) * t / 2 ^ n := by
            gcongr; exact_mod_cast not_lt.1 hk
      simp [this]
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hk : k < j * 2 ^ (n - M)
    · have : ¬ (u ≤ ((k : ℝ) + 1) * t / 2 ^ n) := by
        push Not
        calc ((k : ℝ) + 1) * t / 2 ^ n ≤ ((j * 2 ^ (n - M) : ℕ) : ℝ) * (t : ℝ) / 2 ^ n := by
              gcongr; exact_mod_cast Nat.succ_le_of_lt hk
          _ = _ := hL
          _ < u := lt_of_not_ge hu
      simp [this]
    · simp [hk]

theorem stepValue_eq_zero_of_gt (T : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω)
    (hu : (T : ℝ) < u) : EthierKurtz.itoStepValue T n a u ω = 0 := by
  have hT : (0 : ℝ) ≤ T := T.2
  unfold EthierKurtz.itoStepValue
  simp only [NNReal.val_eq_coe]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have : ¬ (u ≤ ((k : ℝ) + 1) * T / 2 ^ n) := by
    push Not
    calc ((k : ℝ) + 1) * T / 2 ^ n ≤ (2 ^ n : ℝ) * T / 2 ^ n := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk)
      _ = T := by field_simp
      _ < u := hu
  simp [this]

theorem stepSum_sub (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (a b : ℕ → Ω → ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n a ω - EthierKurtz.itoStepSum W t n b ω =
      EthierKurtz.itoStepSum W t n (fun k ω => a k ω - b k ω) ω := by
  unfold EthierKurtz.itoStepSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem integral_bound (t tj : ℝ) (h0 : 0 ≤ tj) (htj : tj ≤ t) (E F G Hf : ℝ → ℝ)
    (hE : ∀ u, E u = (if u ≤ tj then F u else 0) - G u) (hG : ∀ u, tj < u → G u = 0)
    (hEi : IntervalIntegrable (fun u => E u ^ 2) volume 0 t)
    (hFi : IntervalIntegrable (fun u => (F u - Hf u) ^ 2) volume 0 t)
    (hGi : IntervalIntegrable (fun u => (G u - Hf u) ^ 2) volume 0 tj) :
    ∫ u in (0 : ℝ)..t, E u ^ 2 ≤
      2 * (∫ u in (0 : ℝ)..t, (F u - Hf u) ^ 2) + 2 * ∫ u in (0 : ℝ)..tj, (G u - Hf u) ^ 2 := by
  have hsub1 : Set.uIcc 0 tj ⊆ Set.uIcc 0 t :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le h0 htj)
  have hsub2 : Set.uIcc tj t ⊆ Set.uIcc 0 t :=
    Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le h0 htj) Set.right_mem_uIcc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hEi.mono_set hsub1)
    (hEi.mono_set hsub2)]
  have hzero : ∫ u in tj..t, E u ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le htj] at hu
    rw [hE u, if_neg (not_le.2 hu.1), hG u hu.1]; ring
  rw [hzero, add_zero]
  have hFi' := hFi.mono_set hsub1
  calc ∫ u in (0 : ℝ)..tj, E u ^ 2
      ≤ ∫ u in (0 : ℝ)..tj, (2 * (F u - Hf u) ^ 2 + 2 * (G u - Hf u) ^ 2) := by
        refine intervalIntegral.integral_mono_on h0 (hEi.mono_set hsub1)
          ((hFi'.const_mul 2).add (hGi.const_mul 2)) (fun u hu => ?_)
        rw [hE u, if_pos hu.2]; nlinarith [sq_nonneg (F u + G u - 2 * Hf u)]
    _ = 2 * (∫ u in (0 : ℝ)..tj, (F u - Hf u) ^ 2) + 2 * ∫ u in (0 : ℝ)..tj, (G u - Hf u) ^ 2 := by
        rw [intervalIntegral.integral_add (hFi'.const_mul 2) (hGi.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
        gcongr
        exact intervalIntegral.integral_mono_interval le_rfl h0 htj
          (Filter.Eventually.of_forall fun u => sq_nonneg _) hFi

theorem tendsto_zero_of_bound (f : ℕ → ℝ≥0∞) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ g : ℕ → ℝ≥0∞, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal (δ / ε ^ 2) + g n) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact Filter.Eventually.of_forall (fun _ => le_top)
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
  obtain ⟨g, hg, hfg⟩ := h (ε ^ 2 * (η.toReal / 2)) (by positivity)
  have h1 : ENNReal.ofReal (ε ^ 2 * (η.toReal / 2) / ε ^ 2) = ENNReal.ofReal (η.toReal / 2) := by
    congr 1; field_simp
  have hg' : ∀ᶠ n in atTop, g n ≤ ENNReal.ofReal (η.toReal / 2) :=
    (ENNReal.tendsto_nhds_zero.1 hg) _ (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hfg, hg'] with n hn hgn
  calc f n ≤ _ := hn
    _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := by rw [h1]; gcongr
    _ = η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hηt]

theorem tendstoInMeasure_of_diff {P : Measure Ω} (T S : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hd : ∀ ε > 0, Tendsto (fun n => P {ω | ε ≤ |T n ω - S n ω|}) atTop (𝓝 0))
    (hS : TendstoInMeasure P S atTop L) : TendstoInMeasure P T atTop L := by
  rw [tendstoInMeasure_iff_dist] at hS ⊢
  intro ε hε
  have h1 := hd (ε / 2) (by positivity)
  have h2 := hS (ε / 2) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => bot_le)
    (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := abs_sub_le (T n ω) (S n ω) (L ω)
  linarith [hcon.1, hcon.2]

theorem key_bound (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))
    (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (H : ℝ≥0 → Ω → ℝ)
    (hH2 : ∀ (t : ℝ≥0) ω, IntervalIntegrable (fun u : ℝ => H u.toNNReal ω ^ 2) volume 0 t.val)
    (t : ℝ≥0)
    (hHm : ∀ ω, AEStronglyMeasurable (fun u : ℝ => H u.toNNReal ω)
      (volume.restrict (Set.Ioc 0 (t : ℝ))))
    (M j : ℕ) (hj : j ≤ 2 ^ M) (n : ℕ) (hnM : M ≤ n)
    (cn : ℕ → Ω → ℝ) (hc : IsStepCoeff 𝔽 t n cn) (an : ℕ → Ω → ℝ)
    (ha_meas : ∀ i : ℕ, i < 2 ^ n →
      Measurable[𝔽 ((i : ℝ≥0) * ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ M) / (2 : ℝ≥0) ^ n)] (an i))
    (ha_bdd : ∃ C : ℝ, ∀ i, i < 2 ^ n → ∀ ω, |an i ω| ≤ C)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) t n
          (fun i ω => if i < j * 2 ^ (n - M) then cn i ω else 0) ω -
        EthierKurtz.itoStepSum (coord W q) ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ M) n an ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) +
        (P {ω | δ / 4 ≤ dist (∫ u in (0 : ℝ)..t,
            (EthierKurtz.itoStepValue t n cn u ω - H u.toNNReal ω) ^ 2) 0} +
         P {ω | δ / 4 ≤ dist (∫ u in (0 : ℝ)..(((j : ℝ≥0) * t / (2 : ℝ≥0) ^ M : ℝ≥0) : ℝ),
            (EthierKurtz.itoStepValue ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ M) n an u ω -
              H u.toNNReal ω) ^ 2) 0}) := by
  set tj : ℝ≥0 := (j : ℝ≥0) * t / (2 : ℝ≥0) ^ M with htj
  have htjR : (tj : ℝ) = (j : ℝ) * t / 2 ^ M := by simp [tj]
  have ht0 : (0 : ℝ) ≤ t := t.2
  have htj0 : (0 : ℝ) ≤ tj := tj.2
  have htjle : (tj : ℝ) ≤ t := by
    rw [htjR, div_le_iff₀ (by positivity)]
    have : (j : ℝ) ≤ 2 ^ M := by exact_mod_cast hj
    nlinarith
  set N := M + n with hN
  let trunc : ℕ → Ω → ℝ := fun i ω => if i < j * 2 ^ (n - M) then cn i ω else 0
  let e1 : ℕ → Ω → ℝ := fun k ω => if k < 2 ^ M * 2 ^ n then trunc (k / 2 ^ M) ω else 0
  let e2 : ℕ → Ω → ℝ := fun k ω => if k < j * 2 ^ n then an (k / j) ω else 0
  let e : ℕ → Ω → ℝ := fun k ω => e1 k ω - e2 k ω
  have hrN1 : 2 ^ M * 2 ^ n ≤ 2 ^ N := by rw [hN, pow_add]
  have hrN2 : j * 2 ^ n ≤ 2 ^ N := by rw [hN, pow_add]; exact Nat.mul_le_mul_right _ hj
  have ht1 : ∀ i : ℕ, (i : ℝ≥0) * t / (2 : ℝ≥0) ^ n =
      ((i * 2 ^ M : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ N := by
    intro i; apply NNReal.eq; push_cast; rw [hN, pow_add]; field_simp
  have ht2 : ∀ i : ℕ, (i : ℝ≥0) * tj / (2 : ℝ≥0) ^ n =
      ((i * j : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ N := by
    intro i; apply NNReal.eq; push_cast; rw [htjR, hN, pow_add]; field_simp
  have ht1R : ∀ i : ℕ, (i : ℝ) * (t : ℝ) / 2 ^ n = ((i * 2 ^ M : ℕ) : ℝ) * (t : ℝ) / 2 ^ N := by
    intro i; push_cast; rw [hN, pow_add]; field_simp
  have ht2R : ∀ i : ℕ, (i : ℝ) * (tj : ℝ) / 2 ^ n = ((i * j : ℕ) : ℝ) * (t : ℝ) / 2 ^ N := by
    intro i; push_cast; rw [htjR, hN, pow_add]; field_simp
  have hgrid : ∀ x y : ℕ, x ≤ y → (x : ℝ≥0) * t / (2 : ℝ≥0) ^ N ≤ (y : ℝ≥0) * t / (2 : ℝ≥0) ^ N := by
    intro x y hxy; gcongr
  have hdiv1 : ∀ k, k < 2 ^ M * 2 ^ n → k / 2 ^ M < 2 ^ n := fun k hk =>
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [mul_comm]; exact hk)
  have hdiv2 : ∀ k, k < j * 2 ^ n → k / j < 2 ^ n := by
    intro k hk
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at hk
    · exact (Nat.div_lt_iff_lt_mul hj0).2 (by rw [mul_comm]; exact hk)
  obtain ⟨hcm, Cc, hCc⟩ := hc
  obtain ⟨Ca, hCa⟩ := ha_bdd
  have he1b : ∀ k ω, |e1 k ω| ≤ max Cc 0 := by
    intro k ω
    simp only [e1, trunc]
    split_ifs with h1 h2
    · exact (hCc _ (hdiv1 k h1) ω).trans (le_max_left _ _)
    · simp
    · simp
  have he2b : ∀ k ω, |e2 k ω| ≤ max Ca 0 := by
    intro k ω
    simp only [e2]
    split_ifs with h1
    · exact (hCa _ (hdiv2 k h1) ω).trans (le_max_left _ _)
    · simp
  have he : IsStepCoeff 𝔽 t N e := by
    refine ⟨fun k hk => ?_, ⟨max Cc 0 + max Ca 0, fun k hk ω => ?_⟩⟩
    · refine Measurable.sub ?_ ?_
      · simp only [e1, trunc]
        split_ifs with h1 h2
        · refine (hcm _ (hdiv1 k h1)).mono (𝔽.mono ?_) le_rfl
          rw [ht1]; exact hgrid _ _ (Nat.div_mul_le_self k _)
        · exact measurable_const
        · exact measurable_const
      · simp only [e2]
        split_ifs with h1
        · refine (ha_meas _ (hdiv2 k h1)).mono (𝔽.mono ?_) le_rfl
          rw [ht2]; exact hgrid _ _ (Nat.div_mul_le_self k _)
        · exact measurable_const
    · exact (abs_sub _ _).trans (add_le_add (he1b k ω) (he2b k ω))
  have hT : ∀ ω, EthierKurtz.itoStepSum (coord W q) t n trunc ω -
      EthierKurtz.itoStepSum (coord W q) tj n an ω =
        EthierKurtz.itoStepSum (coord W q) t N e ω := by
    intro ω
    rw [stepSum_refine _ t t n N (2 ^ M) hrN1 ht1 trunc ω,
      stepSum_refine _ t tj n N j hrN2 ht2 an ω]
    exact stepSum_sub _ t N e1 e2 ω
  have hsum : ∀ ω, ∑ k ∈ Finset.range (2 ^ N), e k ω ^ 2 * ((t : ℝ) / 2 ^ N) =
      ∫ u in (0 : ℝ)..t, (EthierKurtz.itoStepValue t N e u ω) ^ 2 := by
    intro ω
    have := stepValue_mul_integral t N e e ω
    simp only [sq]
    exact this.symm
  have hE : ∀ ω u, EthierKurtz.itoStepValue t N e u ω =
      (if u ≤ (tj : ℝ) then EthierKurtz.itoStepValue t n cn u ω else 0) -
        EthierKurtz.itoStepValue tj n an u ω := by
    intro ω u
    have h1 := stepValue_refine t t n N (2 ^ M) hrN1 ht1R trunc u ω
    have h2 := stepValue_refine t tj n N j hrN2 ht2R an u ω
    have h3 := stepValue_sub t N e1 e2 u ω
    have h4 := stepValue_trunc t n M j hnM cn u ω
    rw [htjR, ← h4, h1, h2]
    exact h3.symm
  have hint : ∀ ω, ∫ u in (0 : ℝ)..t, (EthierKurtz.itoStepValue t N e u ω) ^ 2 ≤
      2 * (∫ u in (0 : ℝ)..t, (EthierKurtz.itoStepValue t n cn u ω - H u.toNNReal ω) ^ 2) +
      2 * ∫ u in (0 : ℝ)..tj, (EthierKurtz.itoStepValue tj n an u ω - H u.toNNReal ω) ^ 2 := by
    intro ω
    refine integral_bound t tj htj0 htjle (fun u => EthierKurtz.itoStepValue t N e u ω)
      (fun u => EthierKurtz.itoStepValue t n cn u ω) (fun u => EthierKurtz.itoStepValue tj n an u ω)
      (fun u => H u.toNNReal ω) (hE ω)
      (fun u hu => stepValue_eq_zero_of_gt tj n an u ω hu)
      (stepValue_sq_intervalIntegrable t N e ω 0 t) ?_ ?_
    · refine sq_sub_intervalIntegrable _ _ _ t (stepValue_measurable t n cn ω)
        (fun u => stepValue_abs_le t n cn u ω) (hH2 t ω) ?_
      rw [Set.uIoc_of_le ht0]; exact hHm ω
    · refine sq_sub_intervalIntegrable _ _ _ tj (stepValue_measurable tj n an ω)
        (fun u => stepValue_abs_le tj n an u ω) (hH2 tj ω) ?_
      rw [Set.uIoc_of_le htj0]
      exact (hHm ω).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl htjle) le_rfl)
  have hlen := step_lenglart P 𝔽 W hW q t N e he ε δ hε hδ
  have hset : {ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) t n trunc ω -
      EthierKurtz.itoStepSum (coord W q) tj n an ω|} =
      {ω | ε ≤ |EthierKurtz.itoStepSum (coord W q) t N e ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hT ω]
  rw [hset]
  refine hlen.trans (add_le_add le_rfl ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  rw [hsum ω] at hω
  have h := hint ω
  simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
  by_contra hcon
  push Not at hcon
  have h1 := le_abs_self (∫ u in (0 : ℝ)..t,
    (EthierKurtz.itoStepValue t n cn u ω - H u.toNNReal ω) ^ 2)
  have h2 := le_abs_self (∫ u in (0 : ℝ)..(tj : ℝ),
    (EthierKurtz.itoStepValue tj n an u ω - H u.toNNReal ω) ^ 2)
  linarith [hcon.1, hcon.2]

end Ito2

theorem ito_partial (hW : IsBrownianBasis P 𝔽 W) (q : Fin k) (H J : ℝ≥0 → Ω → ℝ)
    (hJ : EthierKurtz.HasBrownianItoIntegral P 𝔽 (coord W q) H J)
    (t : ℝ≥0)
    (hHm : ∀ ω, AEStronglyMeasurable (fun u : ℝ => H u.toNNReal ω)
      (volume.restrict (Set.Ioc 0 (t : ℝ))))
    (c : ℕ → ℕ → Ω → ℝ) (hc : ∀ n, IsStepCoeff 𝔽 t n (c n))
    (hconv : TendstoInMeasure P
      (fun n ω => ∫ u in (0 : ℝ)..t,
        (EthierKurtz.itoStepValue t n (c n) u ω - H u.toNNReal ω) ^ 2) atTop (fun _ => 0))
    (M j : ℕ) (hj : j ≤ 2 ^ M) :
    TendstoInMeasure P
      (fun n => EthierKurtz.itoStepSum (coord W q) t n
        (fun i ω => if i < j * 2 ^ (n - M) then c n i ω else 0))
      atTop (J ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ M)) := by
  obtain ⟨a, ha_meas, ha_bdd, hXconv, hSconv⟩ := hJ.2 ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ M)
  refine Ito2.tendstoInMeasure_of_diff _ _ _ ?_ hSconv
  intro ε hε
  refine Ito2.tendsto_zero_of_bound _ ε hε (fun δ hδ => ?_)
  have h1 := tendstoInMeasure_iff_dist.1 hconv (δ / 4) (by positivity)
  have h2 := tendstoInMeasure_iff_dist.1 hXconv (δ / 4) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine ⟨_, h3, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop M] with n hn
  exact Ito2.key_bound P 𝔽 W hW q H hJ.1 t hHm M j hj n hn (c n) (hc n) (a n)
    (ha_meas n) (ha_bdd n) ε δ hε hδ

end IG
end


