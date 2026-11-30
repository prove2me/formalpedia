-- Prove2me | Definitions.hex_53.hex_80.Def_CCT_SPC_U20
-- name    : CCT_SPC_U20
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:57.300657+00:00
-- url     : https://prove2.me/theorems/5380a106-85f4-5f02-a68e-cdd6604c5196
-- title:
--   Schedule-and-packing word program, support unit 20
-- statement:
--   Support unit 20 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPC1`, `SPC2`, `SPC3`, `SPC4`, `SPC5`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPC

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

def spcJ (Tf : ℕ → Finset ℕ) (Gp : IntegerInput) (r d : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if 1 < max 1 (d / 2) then Tf (max 1 (d / 2)) ∩ regionS Gp.n r A else regionS Gp.n r A

def spcBt (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L : ℕ) (A J : Finset ℕ) :
    List IntegerQuery × List (ℕ × List ℕ) :=
  if listOf Gp.n J = [] then ([], [])
  else batchGo O (2 * L) Gp.n (msz Gp) ((listOf Gp.n J).length + 1) [bRoot Gp r A (listOf Gp.n J)]

theorem spc_stage_succ (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L f d : ℕ) (A : Finset ℕ) (h1 : regionS Gp.n r A ≠ ∅) (h2 : testPass O Gp r A d L) :
    stageGo O Tf Gp r L (f + 1) d A =
      SOut.app ⟨testQ Gp r A d L :: (spcBt O Gp r L A (spcJ Tf Gp r d A)).1,
        (spcBt O Gp r L A (spcJ Tf Gp r d A)).2, 1,
        if 1 < max 1 (d / 2) then [(L, max 1 (d / 2))] else []⟩
        (if 1 < max 1 (d / 2) then stageGo O Tf Gp r L f (max 1 (d / 2)) (A ∪ spcJ Tf Gp r d A)
          else SOut.nil) := by
  rw [stageGo, if_neg h1, if_neg (not_not.2 h2)]
  rfl

theorem spc_stage_empty (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L f d : ℕ) (A : Finset ℕ) (h1 : regionS Gp.n r A = ∅) :
    stageGo O Tf Gp r L (f + 1) d A = ⟨[], [], 1, []⟩ := by
  rw [stageGo, if_pos h1]

theorem spc_stage_fail (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L f d : ℕ) (A : Finset ℕ) (h1 : regionS Gp.n r A ≠ ∅) (h2 : ¬ testPass O Gp r A d L) :
    stageGo O Tf Gp r L (f + 1) d A = ⟨[testQ Gp r A d L], [], 1, []⟩ := by
  rw [stageGo, if_neg h1, if_pos h2]

theorem spc_prep_arcs {Gp : IntegerInput} {r : ℕ} (h : Prepared Gp.network r) :
    ∀ e ∈ Gp.arcs, e.tail < Gp.n ∧ e.head < Gp.n ∧ e.tail ≠ e.head ∧ e.head ≠ r ∧
      0 < e.capacity := by
  intro e he
  have hm : (⟨e.tail, e.head, (e.capacity : ℝ)⟩ : Arc) ∈ Gp.network.arcs :=
    List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨h1, h2, -⟩ := h.1 _ hm
  obtain ⟨h3, h4, h5⟩ := h.2.2.2.1 _ hm
  simp only [IntegerInput.network, Finset.mem_range] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, by exact_mod_cast h5⟩

theorem spc_prep_n {Gp : IntegerInput} {r : ℕ} (h : Prepared Gp.network r) : 2 ≤ Gp.n ∧ r < Gp.n := by
  have h1 := h.2.2.1
  have h2 := h.2.1
  simp only [IntegerInput.network, Finset.card_range, Finset.mem_range] at h1 h2
  exact ⟨h1, h2⟩

theorem spc_cut_icut (Gp : IntegerInput) (h : ∀ e ∈ Gp.arcs, e.tail < Gp.n) (X : Finset ℕ) :
    cut Gp.network X = (icut Gp.arcs X : ℝ) := by
  unfold cut weight icut
  simp only [IntegerInput.network, List.map_map, Nat.cast_list_sum]
  congr 1
  apply List.map_congr_left
  intro e he
  have ht := h e he
  simp only [Function.comp, Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.tail ∈ X <;> by_cases h2 : e.head ∈ X <;> simp [h1, h2, ht]

theorem spc_icut_le (arcs : List IntegerArc) (X : Finset ℕ) :
    icut arcs X ≤ (arcs.map IntegerArc.capacity).sum := by
  unfold icut
  induction arcs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have : (if a.tail ∉ X ∧ a.head ∈ X then a.capacity else 0) ≤ a.capacity := by
      split_ifs <;> omega
    omega

theorem spc_cap_le_tcap (Gp : IntegerInput) (e : IntegerArc) (he : e ∈ Gp.arcs) :
    e.capacity ≤ tcap Gp := by
  unfold tcap
  exact List.le_sum_of_mem (List.mem_map_of_mem he)

theorem spc_cross {R : ℕ → ℕ → Prop} {r v : ℕ} (h : Relation.ReflTransGen R r v) (X : Finset ℕ)
    (hr : r ∉ X) (hv : v ∈ X) : ∃ a c, R a c ∧ a ∉ X ∧ c ∈ X := by
  induction h with
  | refl => exact absurd hv hr
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ X
    · exact ih hb
    · exact ⟨b, c, hbc, hb, hv⟩

theorem spc_icut_pos {Gp : IntegerInput} {r : ℕ} (hP : Prepared Gp.network r) (X : Finset ℕ)
    (hX : X ⊆ Finset.range Gp.n) (hr : r ∉ X) (v : ℕ) (hv : v ∈ X) : 1 ≤ icut Gp.arcs X := by
  have hreach := hP.2.2.2.2.2 v (by simpa [IntegerInput.network] using hX hv)
  obtain ⟨a, c, ⟨e, he, rfl, rfl, hpos⟩, ha, hc⟩ := spc_cross hreach X hr hv
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  have hcap : 1 ≤ e'.capacity := by
    have : (0 : ℝ) < e'.capacity := hpos
    exact_mod_cast this
  unfold icut
  have hmem : (if e'.tail ∉ X ∧ e'.head ∈ X then e'.capacity else 0) ∈
      Gp.arcs.map (fun e => if e.tail ∉ X ∧ e.head ∈ X then e.capacity else 0) :=
    List.mem_map_of_mem he'
  have := List.le_sum_of_mem hmem
  simp only at ha hc
  rw [if_pos ⟨ha, hc⟩] at this
  omega

theorem spc_probe_opt (O : IntegerQuery → IntegerAnswer) (hO : LawfulWordOracle O)
    {Gp : IntegerInput} {r : ℕ} (hP : Prepared Gp.network r) (p : ℕ) (hp : p < Gp.n)
    (hpr : p ≠ r) : (probeQ Gp r p).Valid ∧
      OptimalPair Gp.network r p (O (probeQ Gp r p)).shore := by
  have hn := spc_prep_n hP
  have hv : (probeQ Gp r p).Valid :=
    ⟨⟨hn.1, fun e he => ⟨(spc_prep_arcs hP e he).1, (spc_prep_arcs hP e he).2.1⟩⟩, hn.2, hp,
      fun h => hpr h.symm⟩
  exact ⟨hv, flowCutAnswer_optimal _ _ _ _ _ (hO _ hv).2⟩

theorem spc_bestOf (P : ℕ × List ℕ → Prop) :
    ∀ (cs : List (ℕ × List ℕ)) (init : ℕ × List ℕ), P init → (∀ c ∈ cs, P c) →
      P (bestOf init cs) ∧ (bestOf init cs).1 ≤ init.1 ∧ ∀ c ∈ cs, (bestOf init cs).1 ≤ c.1 := by
  intro cs
  induction cs with
  | nil => intro init h _; exact ⟨h, le_rfl, by simp⟩
  | cons c cs ih =>
    intro init hi hc
    have hb : bestOf init (c :: cs) = bestOf (if c.1 < init.1 then c else init) cs := rfl
    rw [hb]
    have hP' : P (if c.1 < init.1 then c else init) := by
      split_ifs
      · exact hc c List.mem_cons_self
      · exact hi
    obtain ⟨h1, h2, h3⟩ := ih _ hP' (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    have hle1 : (if c.1 < init.1 then c else init).1 ≤ init.1 := by split_ifs <;> omega
    have hle2 : (if c.1 < init.1 then c else init).1 ≤ c.1 := by split_ifs <;> omega
    refine ⟨h1, le_trans h2 hle1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans h2 hle2
    · exact h3 x hx

theorem spc_foldr_app (l : List SOut) :
    (l.foldr SOut.app SOut.nil).trace = (l.map SOut.trace).flatten ∧
    (l.foldr SOut.app SOut.nil).cands = (l.map SOut.cands).flatten := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.flatten_cons]
    exact ⟨by rw [← ih.1]; rfl, by rw [← ih.2]; rfl⟩

theorem spc_sched_mem (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → ℕ → Finset ℕ)
    (Gp : IntegerInput) (r : ℕ) :
    (∀ Q, Q ∈ (schedAll O Tf Gp r).trace ↔
      ∃ i ≤ nScales Gp, Q ∈ (scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).trace) ∧
    (∀ c, c ∈ (schedAll O Tf Gp r).cands ↔
      ∃ i ≤ nScales Gp, c ∈ (scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).cands) := by
  unfold schedAll
  rw [(spc_foldr_app _).1, (spc_foldr_app _).2]
  constructor
  · intro Q
    simp only [List.mem_flatten, List.map_map, List.mem_map, List.mem_range, Function.comp]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hQ⟩; exact ⟨i, by omega, hQ⟩
    · rintro ⟨i, hi, hQ⟩; exact ⟨_, ⟨i, by omega, rfl⟩, hQ⟩
  · intro c
    simp only [List.mem_flatten, List.map_map, List.mem_map, List.mem_range, Function.comp]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hQ⟩; exact ⟨i, by omega, hQ⟩
    · rintro ⟨i, hi, hQ⟩; exact ⟨_, ⟨i, by omega, rfl⟩, hQ⟩

end ChenCapacityTerminals.Exact.SP.SPC


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPC

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

def QOK (G Gp : IntegerInput) (Q : IntegerQuery) : Prop :=
  Q.Valid ∧ Q.graph.n ≤ 3 * G.n + 4 ∧ Q.graph.arcs.length ≤ 3 * msz Gp ∧
    ∀ e ∈ Q.graph.arcs, e.capacity ≤ capB Gp

def COK (G Gp : IntegerInput) (r : ℕ) (c : ℕ × List ℕ) : Prop :=
  c.1 ≤ (msz Gp + 1) * capB Gp ∧ c.2.length ≤ G.n ∧ (∀ v ∈ c.2, v < G.n) ∧
    r ∉ c.2 ∧ c.2 ≠ [] ∧ (c.1 : ℝ) = cut Gp.network c.2.toFinset

theorem spc_mem_listOf {n x : ℕ} {S : Finset ℕ} : x ∈ listOf n S ↔ x < n ∧ x ∈ S := by
  simp [listOf]

theorem spc_listOf_length (n : ℕ) (S : Finset ℕ) : (listOf n S).length ≤ n := by
  unfold listOf
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem spc_toFinset_listOf {n : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range n) :
    (listOf n S).toFinset = S := by
  ext x
  rw [List.mem_toFinset, spc_mem_listOf]
  constructor
  · exact fun h => h.2
  · intro hx; exact ⟨Finset.mem_range.1 (h hx), hx⟩

theorem spc_pow_clog_le (t : ℕ) : 2 ^ (Nat.clog 2 t) ≤ 2 * t + 1 := by
  rcases Nat.lt_or_ge t 2 with h | h
  · have : Nat.clog 2 t = 0 := Nat.clog_of_right_le_one (by omega) 2
    rw [this]; omega
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < t)
    have h2 : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) (by omega)
    have h3 : 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    rw [h3]; omega

theorem spc_testD_mono (n : ℕ) {d e : ℕ} (h : d ≤ e) : testD n d ≤ testD n e := by
  unfold testD terminalCoefficient
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

theorem spc_testD_pos (n : ℕ) {d : ℕ} (h : 1 ≤ d) : 1 ≤ testD n d := by
  unfold testD terminalCoefficient
  have : 1 ≤ 3 * d := by omega
  have : 1 ≤ 4 * d * (3 + ceilLog₂ n) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

theorem spc_capB_ge (Gp : IntegerInput) (hn : 2 ≤ Gp.n) : 12 * (tcap Gp + 1) ≤ capB Gp := by
  unfold capB
  have : 12 * (tcap Gp + 1) ≤ 4 * (Gp.n + 1) * (tcap Gp + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem spc_ceilSqrt (n : ℕ) (hn : 2 ≤ n) : 1 ≤ ceilSqrt n ∧ ceilSqrt n ≤ n := by
  have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs2 : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  unfold ceilSqrt
  split_ifs with h
  · exact ⟨hs1, hs2⟩
  · have := Nat.sqrt_le n
    have : Nat.sqrt n * Nat.sqrt n < n := lt_of_le_of_ne this h
    have : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.le_mul_of_pos_right _ hs1
    omega

structure ScaleCtx (O : IntegerQuery → IntegerAnswer) (G Gp : IntegerInput) (r L : ℕ) : Prop where
  hO : LawfulWordOracle O
  hP : Prepared Gp.network r
  hr : r < Gp.n
  hn : Gp.n = G.n
  hL1 : 1 ≤ L
  hL2 : L ≤ 2 * tcap Gp + 1

theorem ScaleCtx.n2 {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r L : ℕ}
    (h : ScaleCtx O G Gp r L) : 2 ≤ Gp.n := (spc_prep_n h.hP).1

theorem spc_test_qok (h3 : TestValid) {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput}
    {r L : ℕ} (hc : ScaleCtx O G Gp r L) (A : Finset ℕ) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ Gp.n)
    (hreg : regionS Gp.n r A ≠ ∅) : QOK G Gp (testQ Gp r A d L) := by
  obtain ⟨hv, hn1, hm, hcap⟩ := h3 Gp r A d L ⟨hc.hP, hc.hr⟩ hd1 hreg
  have hn2 := hc.n2
  refine ⟨hv, by rw [← hc.hn]; omega, by omega, fun e he => le_trans (hcap e he) ?_⟩
  have h1 : testD Gp.n d * tcap Gp ≤ testD Gp.n Gp.n * tcap Gp :=
    Nat.mul_le_mul_right _ (spc_testD_mono _ hdn)
  have h2 : L * (Gp.n + 1) ≤ 4 * (Gp.n + 1) * (tcap Gp + 1) := by
    have hL := hc.hL2
    calc L * (Gp.n + 1) ≤ (4 * (tcap Gp + 1)) * (Gp.n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (Gp.n + 1) * (tcap Gp + 1) := by ring
  unfold capB; omega

theorem spc_batch_ok (h1 : TestSound) (h4 : BatchValid) {O : IntegerQuery → IntegerAnswer}
    {G Gp : IntegerInput} {r L : ℕ} (hc : ScaleCtx O G Gp r L) (A J : Finset ℕ) (d : ℕ)
    (hd1 : 1 ≤ d) (hreg : regionS Gp.n r A ≠ ∅) (hpass : testPass O Gp r A d L)
    (hJ : J ⊆ regionS Gp.n r A) :
    (∀ Q ∈ (spcBt O Gp r L A J).1, QOK G Gp Q) ∧ (∀ c ∈ (spcBt O Gp r L A J).2, COK G Gp r c) := by
  unfold spcBt
  split_ifs with hJl
  · simp
  have hne : J.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hJl
    exact ⟨x, (spc_mem_listOf.1 hx).2⟩
  have hcond := h1 O Gp r A d L hc.hO ⟨hc.hP, hc.hr⟩ hd1 hc.hL1 hreg hpass
  have hH : BatchHyp O Gp r A (listOf Gp.n J) L (testD Gp.n d) :=
    ⟨hc.hO, ⟨hc.hP, hc.hr⟩, hc.hL1, spc_testD_pos _ hd1, ⟨J, hne, hJ, rfl⟩, hcond⟩
  obtain ⟨hq, hcs⟩ := h4 _ _ _ _ _ _ _ hH
  have hB := spc_capB_ge Gp hc.n2
  have hL2 := hc.hL2
  have hcapB : 2 * L ≤ capB Gp := by omega
  have hcapB' : capB Gp ≤ (msz Gp + 1) * capB Gp := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · intro Q hQ
    obtain ⟨hv, hn1, hm, hcap⟩ := hq Q hQ
    exact ⟨hv, by rw [← hc.hn]; exact hn1, hm, fun e he => by have := hcap e he; omega⟩
  · intro c hcm
    obtain ⟨hsub, hne', hlen, hval, hlt⟩ := hcs c hcm
    have hmem : ∀ v ∈ c.2, v < Gp.n ∧ v ≠ r := by
      intro v hv
      have := hsub (List.mem_toFinset.2 hv)
      simp only [regionS, Finset.mem_filter, Finset.mem_range] at this
      exact ⟨this.1, this.2.1⟩
    refine ⟨by omega, by rw [← hc.hn]; exact hlen, fun v hv => by rw [← hc.hn]; exact (hmem v hv).1,
      fun hv => (hmem r hv).2 rfl, ?_, hval⟩
    intro hnil
    rw [hnil] at hne'
    simp at hne'

theorem spc_stage_ok (h1 : TestSound) (h3 : TestValid) (h4 : BatchValid)
    {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r L : ℕ} (hc : ScaleCtx O G Gp r L)
    (Tf : ℕ → Finset ℕ) :
    ∀ f d A, 1 ≤ d → d ≤ Gp.n →
      (∀ Q ∈ (stageGo O Tf Gp r L f d A).trace, QOK G Gp Q) ∧
      (∀ c ∈ (stageGo O Tf Gp r L f d A).cands, COK G Gp r c) := by
  intro f
  induction f with
  | zero => intro d A _ _; simp [stageGo, SOut.nil]
  | succ f ih =>
    intro d A hd1 hdn
    by_cases hreg : regionS Gp.n r A = ∅
    · rw [spc_stage_empty _ _ _ _ _ _ _ _ hreg]; simp
    by_cases hpass : testPass O Gp r A d L
    · rw [spc_stage_succ _ _ _ _ _ _ _ _ hreg hpass]
      have hJ : spcJ Tf Gp r d A ⊆ regionS Gp.n r A := by
        unfold spcJ; split_ifs
        · exact Finset.inter_subset_right
        · exact le_rfl
      obtain ⟨hbq, hbc⟩ := spc_batch_ok h1 h4 hc A _ d hd1 hreg hpass hJ
      have hrest : (∀ Q ∈ (if 1 < max 1 (d / 2) then stageGo O Tf Gp r L f (max 1 (d / 2))
            (A ∪ spcJ Tf Gp r d A) else SOut.nil).trace, QOK G Gp Q) ∧
          (∀ c ∈ (if 1 < max 1 (d / 2) then stageGo O Tf Gp r L f (max 1 (d / 2))
            (A ∪ spcJ Tf Gp r d A) else SOut.nil).cands, COK G Gp r c) := by
        split_ifs
        · exact ih _ _ (le_max_left _ _) (by
            have : d / 2 ≤ d := Nat.div_le_self _ _
            exact max_le (by omega) (by omega))
        · simp [SOut.nil]
      have ht := spc_test_qok h3 hc A d hd1 hdn hreg
      constructor
      · intro Q hQ
        simp only [SOut.app, List.mem_append, List.mem_cons] at hQ
        rcases hQ with (rfl | hQ) | hQ
        · exact ht
        · exact hbq Q hQ
        · exact hrest.1 Q hQ
      · intro c hcm
        simp only [SOut.app, List.mem_append] at hcm
        rcases hcm with hcm | hcm
        · exact hbc c hcm
        · exact hrest.2 c hcm
    · rw [spc_stage_fail _ _ _ _ _ _ _ _ hreg hpass]
      have ht := spc_test_qok h3 hc A d hd1 hdn hreg
      constructor
      · intro Q hQ
        simp only [List.mem_singleton] at hQ
        rw [hQ]; exact ht
      · simp

end ChenCapacityTerminals.Exact.SP.SPC


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPC

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spc_scale_trace (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L : ℕ) : (scaleOut O Tf Gp r L).trace =
      (listOf Gp.n (Tf (ceilSqrt Gp.n))).map (probeQ Gp r) ++
        (stageGo O Tf Gp r L (Gp.n + 1) (ceilSqrt Gp.n) (Tf (ceilSqrt Gp.n))).trace := rfl

theorem spc_scale_cands (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L : ℕ) : (scaleOut O Tf Gp r L).cands =
      (listOf Gp.n (Tf (ceilSqrt Gp.n))).map (probeCand O Gp r) ++
        (stageGo O Tf Gp r L (Gp.n + 1) (ceilSqrt Gp.n) (Tf (ceilSqrt Gp.n))).cands := rfl

theorem spc_tcap_le_capB (Gp : IntegerInput) (hn : 2 ≤ Gp.n) :
    tcap Gp ≤ (msz Gp + 1) * capB Gp := by
  have h := spc_capB_ge Gp hn
  have : capB Gp ≤ (msz Gp + 1) * capB Gp := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem spc_probe_ok {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r L : ℕ}
    (hc : ScaleCtx O G Gp r L) (p : ℕ) (hp : p < Gp.n) (hpr : p ≠ r) :
    QOK G Gp (probeQ Gp r p) ∧ COK G Gp r (probeCand O Gp r p) := by
  obtain ⟨hv, hopt⟩ := spc_probe_opt O hc.hO hc.hP p hp hpr
  have hn2 := hc.n2
  have harcs := spc_prep_arcs hc.hP
  have hB := spc_capB_ge Gp hn2
  refine ⟨⟨hv, by show Gp.n ≤ _; rw [← hc.hn]; omega, by show Gp.arcs.length ≤ _; unfold msz; omega,
    fun e he => le_trans (spc_cap_le_tcap Gp e he) (by omega)⟩, ?_⟩
  set S := (O (probeQ Gp r p)).shore with hS
  obtain ⟨⟨⟨hSV, -, hrS⟩, hpS⟩, -⟩ := hopt
  have hSr : S ⊆ Finset.range Gp.n := by simpa [IntegerInput.network] using hSV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show icut Gp.arcs S ≤ _
    exact le_trans (spc_icut_le _ _) (spc_tcap_le_capB Gp hn2)
  · show (listOf Gp.n S).length ≤ G.n
    rw [← hc.hn]; exact spc_listOf_length _ _
  · intro v hv'; rw [← hc.hn]; exact (spc_mem_listOf.1 hv').1
  · intro hr'; exact hrS (spc_mem_listOf.1 hr').2
  · intro hnil
    have : p ∈ listOf Gp.n S := spc_mem_listOf.2 ⟨hp, hpS⟩
    rw [show (probeCand O Gp r p).2 = listOf Gp.n S from rfl, hnil] at *
    simp at this
  · show ((icut Gp.arcs S : ℕ) : ℝ) = cut Gp.network (listOf Gp.n S).toFinset
    rw [spc_toFinset_listOf hSr, spc_cut_icut Gp (fun e he => (harcs e he).1)]

theorem spc_scale_ok (h1 : TestSound) (h3 : TestValid) (h4 : BatchValid)
    {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r L : ℕ} (hc : ScaleCtx O G Gp r L)
    (Tf : ℕ → Finset ℕ) (hTf : Tf (ceilSqrt Gp.n) ⊆ Finset.range Gp.n \ {r}) :
    (∀ Q ∈ (scaleOut O Tf Gp r L).trace, QOK G Gp Q) ∧
    (∀ c ∈ (scaleOut O Tf Gp r L).cands, COK G Gp r c) := by
  obtain ⟨hd1, hdn⟩ := spc_ceilSqrt Gp.n hc.n2
  obtain ⟨hsq, hsc⟩ := spc_stage_ok h1 h3 h4 hc Tf (Gp.n + 1) _ (Tf (ceilSqrt Gp.n)) hd1 hdn
  have hpp : ∀ p ∈ listOf Gp.n (Tf (ceilSqrt Gp.n)), p < Gp.n ∧ p ≠ r := by
    intro p hp
    have := hTf (spc_mem_listOf.1 hp).2
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at this
    exact this
  rw [spc_scale_trace, spc_scale_cands]
  constructor
  · intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ
      exact (spc_probe_ok hc p (hpp p hp).1 (hpp p hp).2).1
    · exact hsq Q hQ
  · intro c hcm
    rcases List.mem_append.1 hcm with hcm | hcm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hcm
      exact (spc_probe_ok hc p (hpp p hp).1 (hpp p hp).2).2
    · exact hsc c hcm

theorem spc_ctx {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r : ℕ}
    (hO : LawfulWordOracle O) (hr : r < G.n) (hP : PrepOK G r Gp) (i : ℕ) (hi : i ≤ nScales Gp) :
    ScaleCtx O G Gp r (2 ^ i) := by
  refine ⟨hO, hP.2.1, by rw [hP.1]; exact hr, hP.1, Nat.one_le_two_pow, ?_⟩
  calc 2 ^ i ≤ 2 ^ nScales Gp := Nat.pow_le_pow_right (by norm_num) hi
    _ ≤ 2 * tcap Gp + 1 := spc_pow_clog_le _

theorem spc_sched_ok (h1 : TestSound) (h3 : TestValid) (h4 : BatchValid)
    {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r : ℕ} {C : ℝ}
    {Tf : ℕ → ℕ → Finset ℕ} (hO : LawfulWordOracle O) (hr : r < G.n) (hP : PrepOK G r Gp)
    (hTf : TfOK Gp r C Tf) :
    (∀ Q ∈ (schedAll O Tf Gp r).trace, QOK G Gp Q) ∧
    (∀ c ∈ (schedAll O Tf Gp r).cands, COK G Gp r c) := by
  obtain ⟨hmt, hmc⟩ := spc_sched_mem O Tf Gp r
  have hsc : ∀ i ≤ nScales Gp, (∀ Q ∈ (scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).trace, QOK G Gp Q) ∧
      (∀ c ∈ (scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).cands, COK G Gp r c) := by
    intro i hi
    have hc := spc_ctx hO hr hP i hi
    obtain ⟨hd1, hdn⟩ := spc_ceilSqrt Gp.n hc.n2
    exact spc_scale_ok h1 h3 h4 hc _ (hTf i hi _ hd1 hdn).1
  constructor
  · intro Q hQ
    obtain ⟨i, hi, hQ⟩ := (hmt Q).1 hQ
    exact (hsc i hi).1 Q hQ
  · intro c hcm
    obtain ⟨i, hi, hcm⟩ := (hmc c).1 hcm
    exact (hsc i hi).2 c hcm

theorem spc_valid_final (h1 : TestSound) (h3 : TestValid) (h4 : BatchValid) : SchedValid := by
  intro O G r Gp C Tf hO hG hr hP hTf
  obtain ⟨hq, hcs⟩ := spc_sched_ok h1 h3 h4 hO hr hP hTf
  exact ⟨fun Q hQ => hq Q hQ, fun c hc => ⟨(hcs c hc).1, (hcs c hc).2.1, (hcs c hc).2.2.1⟩⟩

end ChenCapacityTerminals.Exact.SP.SPC


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPC

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

def sideFam (n r : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter (fun X => X.Nonempty ∧ r ∉ X)

theorem spc_mem_sideFam {n r : ℕ} {X : Finset ℕ} :
    X ∈ sideFam n r ↔ X ⊆ Finset.range n ∧ X.Nonempty ∧ r ∉ X := by
  simp [sideFam]

theorem spc_v0 (r n : ℕ) (hn : 2 ≤ n) : v0 r < n ∧ v0 r ≠ r := by
  unfold v0; split_ifs <;> omega

theorem spc_opt_exists {Gp : IntegerInput} {r : ℕ} (hn : 2 ≤ Gp.n) :
    ∃ S ∈ sideFam Gp.n r, ∀ X ∈ sideFam Gp.n r, icut Gp.arcs S ≤ icut Gp.arcs X := by
  have hne : (sideFam Gp.n r).Nonempty := by
    obtain ⟨h1, h2⟩ := spc_v0 r Gp.n hn
    exact ⟨{v0 r}, spc_mem_sideFam.2 ⟨by simpa using h1, by simp, by simpa using h2.symm⟩⟩
  exact Finset.exists_min_image _ _ hne

theorem spc_stage_cover (h2 : TestComplete) (h5 : BatchCover)
    {O : IntegerQuery → IntegerAnswer} {G Gp : IntegerInput} {r L : ℕ} (hc : ScaleCtx O G Gp r L)
    (Tf : ℕ → Finset ℕ) (S : Finset ℕ) (lam : ℕ)
    (hSf : S ∈ sideFam Gp.n r) (hlam : (lam : ℝ) = cut Gp.network S) (hlt : lam < 2 * L)
    (hTf1 : ∀ d, 1 ≤ d → d ≤ Gp.n → Tf d ⊆ Finset.range Gp.n \ {r})
    (hTf3 : ∀ d, 1 ≤ d → d ≤ Gp.n → ∀ X ⊆ Finset.range Gp.n \ (Tf d ∪ {r}),
        (mass (amass Gp r) X : ℝ) ≤
          (terminalCoefficient Gp.n d : ℝ) * ((3 * d : ℕ) : ℝ) * cut Gp.network X / (L : ℝ)) :
    ∀ f d A, 1 ≤ d → d ≤ Gp.n → d < 2 ^ f → Tf d ⊆ A ∪ {r} → (∀ x ∈ S, x ∉ A) →
      ∃ c ∈ (stageGo O Tf Gp r L f d A).cands, c.1 ≤ lam := by
  obtain ⟨hSsub, hSne, hrS⟩ := spc_mem_sideFam.1 hSf
  have hLpos : (0 : ℝ) < L := by have := hc.hL1; exact_mod_cast (by omega : 0 < L)
  intro f
  induction f with
  | zero => intro d A hd1 _ hdf; simp at hdf; omega
  | succ f ih =>
    intro d A hd1 hdn hdf hTA hSA
    have hSreg : S ⊆ regionS Gp.n r A := by
      intro x hx
      simp only [regionS, Finset.mem_filter]
      exact ⟨hSsub hx, fun h => hrS (h ▸ hx), hSA x hx⟩
    have hreg : regionS Gp.n r A ≠ ∅ := by
      intro h; rw [h] at hSreg
      obtain ⟨x, hx⟩ := hSne
      exact absurd (hSreg hx) (Finset.notMem_empty x)
    have hcond : RegionCond Gp r A L (testD Gp.n d) := by
      intro X hX
      have hX' : X ⊆ Finset.range Gp.n \ (Tf d ∪ {r}) := by
        intro x hx
        have := hX hx
        simp only [regionS, Finset.mem_filter, Finset.mem_range] at this
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
        refine ⟨this.1, fun h => ?_⟩
        rcases h with h | h
        · rcases Finset.mem_union.1 (hTA h) with h' | h'
          · exact this.2.2 h'
          · exact this.2.1 (Finset.mem_singleton.1 h')
        · exact this.2.1 h
      have hm := hTf3 d hd1 hdn X hX'
      rw [le_div_iff₀ hLpos] at hm
      have : ((testD Gp.n d : ℕ) : ℝ) =
          (terminalCoefficient Gp.n d : ℝ) * ((3 * d : ℕ) : ℝ) := by
        unfold testD; push_cast; ring
      rw [this]; push_cast at hm ⊢; linarith
    have hpass := h2 O Gp r A d L hc.hO ⟨hc.hP, hc.hr⟩ hd1 hc.hL1 hreg hcond
    rw [spc_stage_succ _ _ _ _ _ _ _ _ hreg hpass]
    simp only [SOut.app, List.mem_append]
    have hJreg : spcJ Tf Gp r d A ⊆ regionS Gp.n r A := by
      unfold spcJ; split_ifs
      · exact Finset.inter_subset_right
      · exact le_rfl
    by_cases hJS : ∃ t ∈ spcJ Tf Gp r d A, t ∈ S
    · obtain ⟨t, htJ, htS⟩ := hJS
      have htn : t < Gp.n := Finset.mem_range.1 (hSsub htS)
      have hJl : listOf Gp.n (spcJ Tf Gp r d A) ≠ [] := by
        intro h
        have : t ∈ listOf Gp.n (spcJ Tf Gp r d A) := spc_mem_listOf.2 ⟨htn, htJ⟩
        rw [h] at this; simp at this
      have hH : BatchHyp O Gp r A (listOf Gp.n (spcJ Tf Gp r d A)) L (testD Gp.n d) :=
        ⟨hc.hO, ⟨hc.hP, hc.hr⟩, hc.hL1, spc_testD_pos _ hd1, ⟨_, ⟨t, htJ⟩, hJreg, rfl⟩, hcond⟩
      obtain ⟨c, hcm, hcv⟩ := h5 _ _ _ _ _ _ _ hH t (spc_mem_listOf.2 ⟨htn, htJ⟩) S hSreg htS
        (by rw [← hlam]; exact_mod_cast hlt)
      refine ⟨c, Or.inl ?_, ?_⟩
      · unfold spcBt; rw [if_neg hJl]; exact hcm
      · rw [← hlam] at hcv; exact_mod_cast hcv
    · push Not at hJS
      by_cases hg : 1 < max 1 (d / 2)
      · have hJeq : spcJ Tf Gp r d A = Tf (max 1 (d / 2)) ∩ regionS Gp.n r A := by
          unfold spcJ; rw [if_pos hg]
        have hgd : max 1 (d / 2) ≤ d := max_le hd1 (Nat.div_le_self _ _)
        obtain ⟨c, hcm, hcv⟩ := ih (max 1 (d / 2)) (A ∪ spcJ Tf Gp r d A) (le_max_left _ _)
          (le_trans hgd hdn)
          (by
            have : max 1 (d / 2) = d / 2 := by omega
            rw [this, pow_succ] at *; omega)
          (by
            intro x hx
            have hx1 := hTf1 _ (le_max_left _ _) (le_trans hgd hdn) hx
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx1
            by_cases hxA : x ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
            · apply Finset.mem_union_left; apply Finset.mem_union_right
              rw [hJeq]
              refine Finset.mem_inter.2 ⟨hx, ?_⟩
              simp only [regionS, Finset.mem_filter, Finset.mem_range]
              exact ⟨hx1.1, hx1.2, hxA⟩)
          (by
            intro x hx hxAJ
            rcases Finset.mem_union.1 hxAJ with h | h
            · exact hSA x hx h
            · exact hJS x h hx)
        refine ⟨c, Or.inr ?_, hcv⟩
        rw [if_pos hg]; exact hcm
      · exfalso
        have hJeq : spcJ Tf Gp r d A = regionS Gp.n r A := by
          unfold spcJ; rw [if_neg hg]
        obtain ⟨x, hx⟩ := hSne
        exact hJS x (by rw [hJeq]; exact hSreg hx) hx

end ChenCapacityTerminals.Exact.SP.SPC


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPC

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spc_init_ok {G Gp : IntegerInput} {r : ℕ} (hP : PrepOK G r Gp) :
    COK G Gp r (initCand Gp r) := by
  have hn2 := (spc_prep_n hP.2.1).1
  have harcs := spc_prep_arcs hP.2.1
  obtain ⟨hv, hvr⟩ := spc_v0 r Gp.n hn2
  refine ⟨le_trans (spc_icut_le _ _) (spc_tcap_le_capB Gp hn2), ?_, ?_, ?_, by simp [initCand], ?_⟩
  · show 1 ≤ G.n; rw [← hP.1]; omega
  · intro v h; simp only [initCand, List.mem_singleton] at h; rw [h, ← hP.1]; exact hv
  · intro h; simp only [initCand, List.mem_singleton] at h; exact hvr h.symm
  · show ((icut Gp.arcs {v0 r} : ℕ) : ℝ) = cut Gp.network [v0 r].toFinset
    rw [spc_cut_icut Gp (fun e he => (harcs e he).1)]; simp

theorem spc_correct_final (h1 : TestSound) (h2 : TestComplete) (h3 : TestValid) (h4 : BatchValid)
    (h5 : BatchCover) : SchedCorrect := by
  intro O G r Gp C Tf hO hG hr hP hTf
  have hn2 : 2 ≤ Gp.n := (spc_prep_n hP.2.1).1
  have harcs := spc_prep_arcs hP.2.1
  have hcut : ∀ X, cut Gp.network X = (icut Gp.arcs X : ℝ) :=
    spc_cut_icut Gp (fun e he => (harcs e he).1)
  obtain ⟨S, hSf, hSmin⟩ := spc_opt_exists (r := r) hn2
  obtain ⟨hSsub, ⟨v, hv⟩, hrS⟩ := spc_mem_sideFam.1 hSf
  set lam := icut Gp.arcs S with hlamdef
  have hlam1 : 1 ≤ lam := spc_icut_pos hP.2.1 S hSsub hrS v hv
  have hlamT : lam ≤ tcap Gp := spc_icut_le _ _
  set i := Nat.log 2 lam with hidef
  have h2i : 2 ^ i ≤ lam := Nat.pow_log_le_self 2 (by omega)
  have hlt : lam < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) lam
  have hi : i ≤ nScales Gp := by
    have : 2 ^ i ≤ 2 ^ nScales Gp :=
      le_trans h2i (le_trans hlamT (Nat.le_pow_clog (by norm_num) _))
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hRLB : RootLowerBound Gp.network r ((2 ^ i : ℕ) : ℝ) := by
    rintro X ⟨hXV, hXne, hrX⟩
    have hXf : X ∈ sideFam Gp.n r :=
      spc_mem_sideFam.2 ⟨by simpa [IntegerInput.network] using hXV, hXne, hrX⟩
    have := hSmin X hXf
    rw [hcut]
    have : ((2 ^ i : ℕ) : ℝ) ≤ (icut Gp.arcs X : ℝ) := by exact_mod_cast le_trans h2i this
    exact this
  have hc := spc_ctx hO hr hP i hi
  obtain ⟨hd1, hdn⟩ := spc_ceilSqrt Gp.n hn2

  have hcov : ∃ c ∈ (scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).cands, c.1 ≤ lam := by
    rw [spc_scale_cands]
    by_cases hp : ∃ p ∈ Tf (2 ^ i) (ceilSqrt Gp.n), p ∈ S
    · obtain ⟨p, hpT, hpS⟩ := hp
      have hp1 := (hTf i hi _ hd1 hdn).1 hpT
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hp1
      refine ⟨probeCand O Gp r p, List.mem_append_left _
        (List.mem_map.2 ⟨p, spc_mem_listOf.2 ⟨hp1.1, hpT⟩, rfl⟩), ?_⟩
      obtain ⟨-, hopt⟩ := spc_probe_opt O hO hP.2.1 p hp1.1 hp1.2
      have hle := hopt.2 S ⟨⟨by simpa [IntegerInput.network] using hSsub, ⟨v, hv⟩, hrS⟩, hpS⟩
      rw [hcut, hcut] at hle
      show icut Gp.arcs (O (probeQ Gp r p)).shore ≤ lam
      exact_mod_cast hle
    · push Not at hp
      obtain ⟨c, hcm, hcv⟩ := spc_stage_cover h2 h5 hc (Tf (2 ^ i)) S lam hSf
        (by rw [hcut]) (by rw [pow_succ] at hlt; omega)
        (fun d hd1 hdn => (hTf i hi d hd1 hdn).1)
        (fun d hd1 hdn => (hTf i hi d hd1 hdn).2.2 hRLB)
        (Gp.n + 1) (ceilSqrt Gp.n) (Tf (2 ^ i) (ceilSqrt Gp.n)) hd1 hdn
        (lt_of_le_of_lt hdn (lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num)
          (by omega))))
        Finset.subset_union_left (fun x hx hxT => hp x hxT hx)
      exact ⟨c, List.mem_append_right _ hcm, hcv⟩
  obtain ⟨c, hcm, hcv⟩ := hcov
  have hcm' : c ∈ (schedAll O Tf Gp r).cands := ((spc_sched_mem O Tf Gp r).2 c).2 ⟨i, hi, hcm⟩
  obtain ⟨-, hall⟩ := spc_sched_ok h1 h3 h4 hO hr hP hTf
  obtain ⟨hbest, -, hbc⟩ := spc_bestOf (COK G Gp r) _ _ (spc_init_ok hP) hall
  set best := bestOf (initCand Gp r) (schedAll O Tf Gp r).cands with hbdef
  have hbl : best.1 ≤ lam := le_trans (hbc c hcm') hcv
  obtain ⟨-, -, hbv, hbr, hbne, hbval⟩ := hbest
  have hXsub : best.2.toFinset ⊆ Finset.range G.n := by
    intro x hx; exact Finset.mem_range.2 (hbv x (List.mem_toFinset.1 hx))
  have hrX : r ∉ best.2.toFinset := fun h => hbr (List.mem_toFinset.1 h)
  refine ⟨⟨by simpa [IntegerInput.network] using hXsub, ?_, hrX⟩, ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hbne
    exact ⟨x, List.mem_toFinset.2 hx⟩
  · rintro Y ⟨hYV, hYne, hrY⟩
    have hYsub : Y ⊆ Finset.range G.n := by simpa [IntegerInput.network] using hYV
    rw [← hP.2.2.1 _ hXsub hrX, ← hP.2.2.1 _ hYsub hrY, ← hbval, hcut]
    have hYf : Y ∈ sideFam Gp.n r := spc_mem_sideFam.2 ⟨by rw [hP.1]; exact hYsub, hYne, hrY⟩
    have := hSmin Y hYf
    exact_mod_cast le_trans hbl this

end ChenCapacityTerminals.Exact.SP.SPC


end


