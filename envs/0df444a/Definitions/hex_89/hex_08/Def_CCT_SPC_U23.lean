-- Prove2me | Definitions.hex_89.hex_08.Def_CCT_SPC_U23
-- name    : CCT_SPC_U23
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:02:05.798847+00:00
-- url     : https://prove2.me/theorems/89081b55-0cf1-5ed3-83cc-aec14041886e
-- title:
--   Schedule-and-packing word program, support unit 23
-- statement:
--   Support unit 23 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPR11`, `SPR12`, `SPR13`, `SPR14`, `SPR15`, `SPR16` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_ed.hex_ea.Def_CCT_SPC_U22

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

structure SprCoSt (v base : ℕ) (L : List ℕ) (sf : ℕ → ℕ) (B : ISt) : Prop where
  nd : L.Nodup
  mp : B.v qMP = ((base + L.length : ℕ) : ℤ)
  mark : ∀ u, 0 ≤ B.a bMk u ∧ B.a bMk u ≤ ((v + 1 : ℕ) : ℤ) ∧ (B.a bMk u = ((v + 1 : ℕ) : ℤ) ↔ u ∈ L)
  ps : ∀ j < L.length, B.a bPs (L.getD j 0) = ((base + j : ℕ) : ℤ)
  fa : ∀ j < L.length, B.a aPT (base + j) = ((L.getD j 0 : ℕ) : ℤ) ∧ B.a aPH (base + j) = (v : ℤ) ∧
    B.a aPC (base + j) = ((sf (L.getD j 0) : ℕ) : ℤ)

theorem spr_co_old (K : ℕ) (G : IntegerInput) (hK : SprK G K) (B : ISt) (v base : ℕ) (L : List ℕ)
    (sf : ℕ → ℕ) (u c tc : ℕ) (hst : SprCoSt v base L sf B) (hU : B.v qU = u) (hZ : B.v qZ = c)
    (hV1 : B.v qV1 = ((v + 1 : ℕ) : ℤ)) (hTC : B.v qTC = tc) (hu : u < G.n)
    (hmpb : base + L.length ≤ G.arcs.length) (htc : tc + c ≤ tcap G) (hsfu : sf u + c ≤ tcap G)
    (hin : u ∈ L) :
    IRuns K sprKeepB B 300 (fun B' => sprFr [qTC, qW, qX, qY, qMP] [bMk, bPs, aPT, aPH, aPC] B B' ∧
      B'.v qTC = ((tc + c : ℕ) : ℤ) ∧
      (∀ j < base, B'.a aPT j = B.a aPT j ∧ B'.a aPH j = B.a aPH j ∧ B'.a aPC j = B.a aPC j) ∧
      SprCoSt v base L (fun x => sf x + if u = x then c else 0) B') := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hin
  have hgd : L.getD idx 0 = u := by rw [List.getD_eq_getElem _ _ hidx, hget]
  have hps := hst.ps idx hidx
  rw [hgd] at hps
  have hfa := (hst.fa idx hidx).2.2
  rw [hgd] at hfa
  have hmk := ((hst.mark u).2.2).2 hin
  have hw1 := spr_iwin K u (by omega)
  have hw2 := spr_iwin K (base + idx) (by omega)
  apply spr_wp_runs _ _ _ _ spr_U_keep
  have mp := hst.mp
  simp only [wp, sprKeepB, sprOld, sprNew, seqs]
  simp only [qTC, qW, qX, qY, qMP, qU, qZ, qV1, qV, tvONE, bMk, bPs, aPT, aPH, aPC] at hU hZ hV1 hTC hps hfa hmk mp ⊢
  have hbi : ((base : ℤ) + (idx : ℤ)).toNat = base + idx := by omega
  simp [hU, hZ, hV1, hTC, hps, hfa, hmk, hw1, hw2, hbi]
  have hw2' : IWin K ((base : ℤ) + (idx : ℤ)) := by exact_mod_cast hw2
  refine ⟨by rw [abs_le]; constructor <;> omega, hw2', by rw [abs_le]; constructor <;> omega, hw2', ?_,
    fun j hj e => by omega, ?_⟩
  · repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
    exact sprFr_refl _ _ _
  · have hnd := hst.nd
    refine ⟨hnd, by simpa [qMP] using mp, fun x => by simpa [bMk] using hst.mark x,
      fun j hj => by simpa [bPs] using hst.ps j hj, fun j hj => ?_⟩
    obtain ⟨f1, f2, f3⟩ := hst.fa j hj
    simp only [aPT, aPH, aPC] at f1 f2 f3
    by_cases e : j = idx
    · subst e
      have hgd' := hgd
      simp only [List.getD_eq_getElem?_getD] at f1 f2 f3 hgd'
      simp [hgd', f1, f2, hfa, aPT, aPH, aPC]
    · have hne : L.getD j 0 ≠ u := by
        rw [← hgd, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hidx]
        intro h'; exact e ((List.Nodup.getElem_inj_iff hnd).1 h')
      have hne2 : base + j ≠ base + idx := by omega
      simp only [List.getD_eq_getElem?_getD] at f1 f2 f3 hne
      simp [hne2, f1, f2, f3, Ne.symm hne, aPT, aPH, aPC, e]

theorem spr_co_new (K : ℕ) (G : IntegerInput) (hK : SprK G K) (B : ISt) (v base : ℕ) (L : List ℕ)
    (sf : ℕ → ℕ) (u c tc : ℕ) (hst : SprCoSt v base L sf B) (hU : B.v qU = u) (hZ : B.v qZ = c)
    (hV : B.v qV = v) (hV1 : B.v qV1 = ((v + 1 : ℕ) : ℤ)) (hTC : B.v qTC = tc) (hone : B.v tvONE = 1)
    (hu : u < G.n) (hv : v < G.n)
    (hmpb : base + L.length < G.arcs.length) (htc : tc + c ≤ tcap G) (hsf0 : sf u = 0)
    (hin : u ∉ L) :
    IRuns K sprKeepB B 300 (fun B' => sprFr [qTC, qW, qX, qY, qMP] [bMk, bPs, aPT, aPH, aPC] B B' ∧
      B'.v qTC = ((tc + c : ℕ) : ℤ) ∧
      (∀ j < base, B'.a aPT j = B.a aPT j ∧ B'.a aPH j = B.a aPH j ∧ B'.a aPC j = B.a aPC j) ∧
      SprCoSt v base (L ++ [u]) (fun x => sf x + if u = x then c else 0) B') := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  obtain ⟨m0, m1, m2⟩ := hst.mark u
  have hmk : B.a bMk u < ((v + 1 : ℕ) : ℤ) := lt_of_le_of_ne m1 (fun h => hin (m2.1 h))
  simp only [bMk] at m0 m1
  have hw1 := spr_iwin K u (by omega)
  have hw2 := spr_iwin K (base + L.length) (by omega)
  have hw2' : IWin K ((base : ℤ) + (L.length : ℤ)) := by exact_mod_cast hw2
  apply spr_wp_runs _ _ _ _ spr_U_keep
  have mp := hst.mp
  simp only [wp, sprKeepB, sprOld, sprNew, seqs]
  simp only [qTC, qW, qX, qY, qMP, qU, qZ, qV1, qV, tvONE, bMk, bPs, aPT, aPH, aPC] at hU hZ hV hV1 hTC hmk mp hone ⊢
  have hbi : ((base : ℤ) + (L.length : ℤ)).toNat = base + L.length := by omega
  push_cast at hmk hV1 mp
  simp [hU, hZ, hV, hV1, hTC, hmk, hw1, hw2', hbi, mp, hone]
  have hgl : ∀ j < L.length, (L ++ [u]).getD j 0 = L.getD j 0 := fun j hj =>
    List.getD_append _ _ _ _ hj
  have hgu : (L ++ [u]).getD L.length 0 = u := by
    rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
  have hneL : ∀ j < L.length, L.getD j 0 ≠ u := fun j hj e => by
    apply hin; rw [← e, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  refine ⟨by rw [abs_le]; constructor <;> omega, by rw [abs_le]; constructor <;> omega,
    by rw [abs_le]; constructor <;> omega, ?_, fun j hj => ⟨fun e => by omega, fun e => by omega,
    fun e => by omega⟩, ?_⟩
  · repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
    exact sprFr_refl _ _ _
  · refine ⟨?_, ?_, fun x => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [List.nodup_append]; refine ⟨hst.nd, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hin ha
    · simp [qMP]; ring
    · obtain ⟨x0, x1, x2⟩ := hst.mark x
      simp only [bMk] at x0 x1 x2
      by_cases e : x = u
      · subst e; simp [bMk]; omega
      · simp [bMk, e, x0, x1, x2]
        push_cast at x1 x2; exact ⟨x1, x2⟩
    · simp only [List.length_append, List.length_singleton] at hj
      by_cases e : j = L.length
      · subst e; rw [hgu]; simp [bPs]
      · have := hst.ps j (by omega)
        simp only [bPs] at this
        rw [hgl j (by omega)]
        have hn := hneL j (by omega)
        simp only [List.getD_eq_getElem?_getD] at this hn
        simp [bPs, hn, this]
    · simp only [List.length_append, List.length_singleton] at hj
      by_cases e : j = L.length
      · subst e; rw [hgu]; simp [aPT, aPH, aPC, hsf0]
      · obtain ⟨f1, f2, f3⟩ := hst.fa j (by omega)
        simp only [aPT, aPH, aPC] at f1 f2 f3
        rw [hgl j (by omega)]
        have hne2 : base + j ≠ base + L.length := by omega
        have hn := hneL j (by omega)
        simp only [List.getD_eq_getElem?_getD] at f1 f2 f3 hn
        simp [aPT, aPH, aPC, hne2, f1, f2, f3, Ne.symm hn, e]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPR

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SP.SPP
  ChenCapacityTerminals.Exact.HV

def sprCap (l : List IntegerArc) : ℕ := (l.map IntegerArc.capacity).sum

def sprBv (G : IntegerInput) (v : ℕ) : List ℕ := (List.range G.arcs.length).filter (fun i => sprH G i = v)

def sprLk (G : IntegerInput) (r v k : ℕ) : List IntegerArc :=
  (((sprBv G v).take k).map (fun i => G.arcs.getD i default)).filter (sprKeep r v)

theorem spr_ft_len (l : List IntegerArc) : (firstTails l).length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [firstTails]
  | append_singleton l e ih =>
    rw [spr_ft_append]; split_ifs <;> simp <;> omega

theorem spr_cap_append (l : List IntegerArc) (e : IntegerArc) : sprCap (l ++ [e]) = sprCap l + e.capacity := by
  simp [sprCap]

theorem spr_cap_blk (G : IntegerInput) (r v : ℕ) : sprCap (sprBlk G r v) = sprCap (inArcs G r v) := by
  unfold sprCap sprBlk
  rw [← spp_key_sum (inArcs G r v) IntegerArc.tail (firstTails (inArcs G r v)) IntegerArc.capacity
    (spp_ft_nodup _) (fun a ha => (spp_mem_ft _ _).2 ⟨a, ha, rfl⟩)]
  simp [List.map_map, Function.comp_def]

theorem spr_cap_P_succ (G : IntegerInput) (r v : ℕ) :
    sprCap (sprP G r (v + 1)) = sprCap (sprP G r v) + sprCap (inArcs G r v) := by
  rw [spr_P_succ, ← spr_cap_blk]; simp [sprCap]

theorem spr_cap_P_mono (G : IntegerInput) (r : ℕ) {v w : ℕ} (h : v ≤ w) :
    sprCap (sprP G r v) ≤ sprCap (sprP G r w) := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [spr_cap_P_succ]; omega

theorem spr_cap_P_le (G : IntegerInput) (r v : ℕ) (hv : v ≤ G.n) : sprCap (sprP G r v) ≤ tcap G := by
  have := spp_tcap G r
  have e : tcap (prepG G r) = sprCap (sprP G r G.n) := rfl
  have := spr_cap_P_mono G r hv
  omega

theorem spr_cap_sublist {l l' : List IntegerArc} (h : l.Sublist l') : sprCap l ≤ sprCap l' := by
  unfold sprCap; exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem spr_Lk_full (G : IntegerInput) (r v : ℕ) :
    sprLk G r v (sprBv G v).length = inArcs G r v := by
  unfold sprLk; rw [List.take_length]; exact spr_inArcs_eq G r v

theorem spr_Lk_sub (G : IntegerInput) (r v k : ℕ) : (sprLk G r v k).Sublist (inArcs G r v) := by
  rw [← spr_inArcs_eq G r v]
  unfold sprLk
  exact ((List.take_sublist _ _).map _).filter _

theorem spr_Lk_len (G : IntegerInput) (r v k : ℕ) : (sprLk G r v k).length ≤ k := by
  unfold sprLk
  refine (List.length_filter_le _ _).trans ?_
  simp

theorem spr_Lk_succ (G : IntegerInput) (r v k : ℕ) (hk : k < (sprBv G v).length) :
    sprLk G r v (k + 1) = sprLk G r v k ++
      (if sprKeep r v (G.arcs.getD ((sprBv G v).getD k 0) default)
        then [G.arcs.getD ((sprBv G v).getD k 0) default] else []) := by
  unfold sprLk
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, List.filter_append]
  congr 1
  rw [List.getD_eq_getElem _ _ hk]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  by_cases h : sprKeep r v (G.arcs.getD (sprBv G v)[k] default)
  · rw [if_pos (by simpa using h), if_pos h]
  · rw [if_neg (by simpa using h), if_neg h]

theorem spr_S_le_cap (l : List IntegerArc) (u : ℕ) : sprS l u ≤ sprCap l := by
  unfold sprS sprCap
  exact ((List.filter_sublist (p := fun e => decide (e.tail = u)) (l := l)).map _).sum_le_sum
    (fun _ _ => Nat.zero_le _)

theorem spr_inArcs_len (G : IntegerInput) (r v : ℕ) : (inArcs G r v).length ≤ (sprBv G v).length := by
  rw [← spr_inArcs_eq G r v]
  refine (List.length_filter_le _ _).trans ?_
  simp [sprBv, sprH]

theorem spr_Bv_len (G : IntegerInput) (v : ℕ) :
    (sprBv G v).length = csr_cnt (sprH G) G.arcs.length v := rfl

theorem spr_P_len_le (G : IntegerInput) (r v : ℕ) :
    (sprP G r v).length ≤ csr_pre (sprH G) G.arcs.length v := by
  induction v with
  | zero => simp [spr_P_zero]
  | succ v ih =>
    rw [spr_P_succ, List.length_append, csr_pre_succ, spr_blk_len]
    have h1 := spr_ft_len (inArcs G r v)
    have h2 := spr_inArcs_len G r v
    rw [spr_Bv_len] at h2
    omega

end ChenCapacityTerminals.Exact.SP.SPR


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def sprVC : List (Fin NV) := [qI, qU, qZ, qX, qY, qW, qJ, qJE, qCI, qMP, qTC, qV1, qB]
def sprVC2 : List (Fin NV) := [qI, qU, qZ, qX, qY, qW, qJ, qJE, qCI, qMP, qTC, qV1, qB, qV, qCV]
def sprAC : List (Fin NA) := [bMk, bPs, aPT, aPH, aPC, bInd]

structure SprCS (G : IntegerInput) (r : ℕ) (S : ISt) : Prop where
  base : SprBase G r S
  csr : SprCsr (sprH G) G.arcs.length G.n bS2 bO2 S

def sprPre2 (G : IntegerInput) (v : ℕ) : ℕ := csr_pre (sprH G) G.arcs.length v
def sprCnt2 (G : IntegerInput) (v : ℕ) : ℕ := csr_cnt (sprH G) G.arcs.length v

def SprCoIn (G : IntegerInput) (r : ℕ) (S : ISt) (v k : ℕ) (B : ISt) : Prop :=
  sprFr sprVC sprAC S B ∧ B.v qV = v ∧ B.v qV1 = ((v + 1 : ℕ) : ℤ) ∧
  B.v qB = (sprP G r v).length ∧
  B.v qTC = ((sprCap (sprP G r v) + sprCap (sprLk G r v k) : ℕ) : ℤ) ∧
  B.v qJ = ((sprPre2 G v + k : ℕ) : ℤ) ∧ B.v qJE = ((sprPre2 G v + sprCnt2 G v : ℕ) : ℤ) ∧
  B.v qCI = (k : ℤ) - (sprCnt2 G v : ℤ) ∧
  SprCoSt v (sprP G r v).length (firstTails (sprLk G r v k)) (sprS (sprLk G r v k)) B ∧
  (∀ j < (sprP G r v).length, B.a aPT j = ((sprP G r v).getD j default).tail ∧
    B.a aPH j = ((sprP G r v).getD j default).head ∧ B.a aPC j = ((sprP G r v).getD j default).capacity) ∧
  (∀ w < v, B.a bInd w = (sprBlk G r w).length)

theorem SprCoSt.tr {v base : ℕ} {L : List ℕ} {sf : ℕ → ℕ} {B B' : ISt} (h : SprCoSt v base L sf B)
    (hv : B'.v qMP = B.v qMP) (h1 : B'.a bMk = B.a bMk) (h2 : B'.a bPs = B.a bPs)
    (h3 : B'.a aPT = B.a aPT) (h4 : B'.a aPH = B.a aPH) (h5 : B'.a aPC = B.a aPC) :
    SprCoSt v base L sf B' :=
  ⟨h.nd, hv ▸ h.mp, h1 ▸ h.mark, h2 ▸ h.ps, by rw [h3, h4, h5]; exact h.fa⟩

theorem SprCoSt.fr {v base : ℕ} {L : List ℕ} {sf : ℕ → ℕ} {B B' : ISt} {vs : List (Fin NV)}
    {as : List (Fin NA)} (h : SprCoSt v base L sf B) (hf : sprFr vs as B B') (hv : qMP ∉ vs)
    (ha : ∀ t ∈ [bMk, bPs, aPT, aPH, aPC], t ∉ as) : SprCoSt v base L sf B' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha
  exact h.tr (hf.fv _ hv) (hf.fa _ ha.1) (hf.fa _ ha.2.1) (hf.fa _ ha.2.2.1) (hf.fa _ ha.2.2.2.1)
    (hf.fa _ ha.2.2.2.2)

theorem spr_co_step (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (S : ISt) (hS : SprCS G r S) (v : ℕ) (hv : v < G.n) (k : ℕ) (hk : k < sprCnt2 G v) (B : ISt)
    (hB : SprCoIn G r S v k B) :
    IRuns K sprCoIn B 600 (SprCoIn G r S v (k + 1)) := by
  obtain ⟨hf, hV, hV1, hBB, hTC, hJ, hJE, hCI, hst, hPA, hInd⟩ := hB
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  set i0 := (sprBv G v).getD k 0 with hi0
  obtain ⟨hi0m, hhi0⟩ : i0 < G.arcs.length ∧ sprH G i0 = v :=
    spr_csr_mem (sprH G) G.arcs.length v k hk
  have hend := spr_csr_end (sprH G) G.arcs.length v
  have hord : (B.a bO2 (sprPre2 G v + k)).toNat = i0 := by
    rw [hf.fa bO2 (by decide)]
    exact spr_csr_get (sprH G) G.arcs.length G.n bS2 bO2 S hS.csr v hv k hk
  have hbase := hS.base.fr hf (by decide) (by decide)
  obtain ⟨hTa, hHa, hCa⟩ := hbase.harcs i0 hi0m
  have hTn := spr_T_lt G hG i0 hi0m
  have hkB : k < (sprBv G v).length := hk
  have hLs := spr_Lk_succ G r v k hkB
  rw [← hi0] at hLs
  have hPle := spr_P_len_le G r v
  have hLk := spr_Lk_len G r v k
  have hft := spr_ft_len (sprLk G r v k)
  have hcapP := spr_cap_P_le G r (v + 1) (by omega)
  rw [spr_cap_P_succ] at hcapP
  have hsub := spr_cap_sublist (spr_Lk_sub G r v (k + 1))
  have hpre : sprPre2 G v = csr_pre (sprH G) G.arcs.length v := rfl
  have hcnt : sprCnt2 G v = csr_cnt (sprH G) G.arcs.length v := rfl
  refine spr_read_clamp K bO2 sprCoIn2 B (sprPre2 G v + k) i0 563 _ hJ (by omega) hord (by omega) ?_
  have ht := spr_co_test K G hG r hr hK (B.setv qI i0) i0 v hi0m hv (by simp)
    (by simp [hV, show qV ≠ qI by decide]) (by simp [hbase.hr, show qR ≠ qI by decide])
    (by simp [hTa]) (by simp [hCa])
  set P := sprP G r v with hP
  set base := P.length with hbase'
  set e := G.arcs.getD i0 default with he
  have hTe : e.tail = sprT G i0 := rfl
  have hCe : e.capacity = sprC G i0 := rfl
  let Mid : ISt → Prop := fun B3 =>
    sprFr [qI, qU, qZ, qX, qY, qTC, qW, qMP] [bMk, bPs, aPT, aPH, aPC] B B3 ∧
    B3.v qTC = ((sprCap P + sprCap (sprLk G r v (k + 1)) : ℕ) : ℤ) ∧
    (∀ j < base, B3.a aPT j = B.a aPT j ∧ B3.a aPH j = B.a aPH j ∧ B3.a aPC j = B.a aPC j) ∧
    SprCoSt v base (firstTails (sprLk G r v (k + 1))) (sprS (sprLk G r v (k + 1))) B3
  unfold sprCoIn2
  refine (IRuns.seq ht (fun B2 h2 => IRuns.seq (c1 := 305) (c2 := 2) (P1 := Mid) ?_ (fun B3 h3 => ?_))).mono
    (by norm_num) (fun _ h => h)
  · obtain ⟨f2, hU2, hZ2, hkeep⟩ := h2
    have f12 : sprFr [qI, qU, qZ, qX, qY] [] B B2 :=
      sprFr_trans (sprFr_setv qI _ (by decide) (sprFr_refl _ _ _)) (sprFr_mono f2 (by decide) (by decide))
    have hst2 := hst.fr f12 (by decide) (by decide)
    have hV1' : B2.v qV1 = ((v + 1 : ℕ) : ℤ) := by rw [f12.fv qV1 (by decide)]; exact hV1
    have hV' : B2.v qV = v := by rw [f12.fv qV (by decide)]; exact hV
    have hone' : B2.v tvONE = 1 := by rw [f12.fv tvONE (by decide)]; exact hbase.hone
    have hTC' : B2.v qTC = ((sprCap P + sprCap (sprLk G r v k) : ℕ) : ℤ) := by
      rw [f12.fv qTC (by decide)]; exact hTC
    have hPA2 : ∀ j < base, B2.a aPT j = B.a aPT j ∧ B2.a aPH j = B.a aPH j ∧ B2.a aPC j = B.a aPC j :=
      fun j _ => ⟨by rw [f12.fa aPT (by decide)], by rw [f12.fa aPH (by decide)],
        by rw [f12.fa aPC (by decide)]⟩
    refine (IRuns.ite (ca := 300) (cb := 0) (fun hc => ?_) (fun hc => ?_)).mono (by norm_num)
      (fun _ h => h)
    · have hkp := hkeep.1 hc
      rw [if_pos hkp] at hLs
      have hcapl := spr_cap_append (sprLk G r v k) e
      rw [← hLs] at hcapl
      have hSf : sprS (sprLk G r v (k + 1)) =
          fun x => sprS (sprLk G r v k) x + if sprT G i0 = x then sprC G i0 else 0 := by
        funext x; rw [hLs, spr_S_append]; rfl
      have hsfle := spr_S_le_cap (sprLk G r v k) (sprT G i0)
      by_cases hin : sprT G i0 ∈ firstTails (sprLk G r v k)
      · have hFT : firstTails (sprLk G r v (k + 1)) = firstTails (sprLk G r v k) := by
          rw [hLs, spr_ft_append, if_pos (by rw [hTe]; exact hin)]
        refine (spr_co_old K G hK B2 v base _ _ (sprT G i0) (sprC G i0) _ hst2 hU2 hZ2 hV1' hTC'
          (by omega) (by omega) (by omega) (by omega) hin).mono (by norm_num) (fun B3 h3 => ?_)
        obtain ⟨g1, g2, g3, g4⟩ := h3
        refine ⟨sprFr_trans (sprFr_mono f12 (by decide) (by decide)) (sprFr_mono g1 (by decide) (by decide)), ?_, fun j hj => ?_, ?_⟩
        · rw [g2]; congr 1; omega
        · obtain ⟨a1, a2, a3⟩ := g3 j hj; obtain ⟨b1, b2, b3⟩ := hPA2 j hj
          exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
        · rw [hFT, hSf]; exact g4
      · have hFT : firstTails (sprLk G r v (k + 1)) = firstTails (sprLk G r v k) ++ [sprT G i0] := by
          rw [hLs, spr_ft_append, if_neg (by rw [hTe]; exact hin)]; rfl
        refine (spr_co_new K G hK B2 v base _ _ (sprT G i0) (sprC G i0) _ hst2 hU2 hZ2 hV' hV1' hTC'
          hone' (by omega) hv (by omega) (by omega) (spr_S_not _ _ hin) hin).mono (by norm_num)
          (fun B3 h3 => ?_)
        obtain ⟨g1, g2, g3, g4⟩ := h3
        refine ⟨sprFr_trans (sprFr_mono f12 (by decide) (by decide)) (sprFr_mono g1 (by decide) (by decide)), ?_, fun j hj => ?_, ?_⟩
        · rw [g2]; congr 1; omega
        · obtain ⟨a1, a2, a3⟩ := g3 j hj; obtain ⟨b1, b2, b3⟩ := hPA2 j hj
          exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
        · rw [hFT, hSf]; exact g4
    · have hkp : ¬ sprKeep r v e := fun h => hc (hkeep.2 h)
      rw [if_neg hkp, List.append_nil] at hLs
      refine (IRuns.skip _).mono (by norm_num) (fun B3 e3 => ?_)
      subst e3
      exact ⟨sprFr_mono f12 (by decide) (by decide), by rw [hLs]; exact hTC', hPA2,
        by rw [hLs]; exact hst2⟩
  · obtain ⟨g1, g2, g3, g4⟩ := h3
    have hJ3 : B3.v qJ = ((sprPre2 G v + k : ℕ) : ℤ) := by rw [g1.fv qJ (by decide)]; exact hJ
    have hJE3 : B3.v qJE = ((sprPre2 G v + sprCnt2 G v : ℕ) : ℤ) := by
      rw [g1.fv qJE (by decide)]; exact hJE
    have hone3 : B3.v tvONE = 1 := by rw [g1.fv tvONE (by decide)]; exact hbase.hone
    have hf3 : sprFr sprVC sprAC S B3 := sprFr_trans hf (sprFr_mono g1 (by decide) (by decide))
    apply spr_wp_runs _ _ _ _ spr_U_cotail
    simp only [wp, sprCoTail, seqs]
    refine ⟨by rw [hJ3, hone3, abs_le]; constructor <;> push_cast <;> omega,
      by simp only [ISt.setv_v, if_pos, if_neg (show qJE ≠ qJ by decide), if_true, hJ3, hone3, hJE3]
         rw [abs_le]; constructor <;> push_cast <;> omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun w hw => ?_⟩
    · exact sprFr_setv _ _ (by decide) (sprFr_setv _ _ (by decide) hf3)
    · simp only [ISt.setv_v, if_neg (show qV ≠ qCI by decide), if_neg (show qV ≠ qJ by decide)]
      rw [g1.fv qV (by decide)]; exact hV
    · simp only [ISt.setv_v, if_neg (show qV1 ≠ qCI by decide), if_neg (show qV1 ≠ qJ by decide)]
      rw [g1.fv qV1 (by decide)]; exact hV1
    · simp only [ISt.setv_v, if_neg (show qB ≠ qCI by decide), if_neg (show qB ≠ qJ by decide)]
      rw [g1.fv qB (by decide)]; exact hBB
    · simp only [ISt.setv_v, if_neg (show qTC ≠ qCI by decide), if_neg (show qTC ≠ qJ by decide)]
      exact g2
    · simp only [ISt.setv_v, if_neg (show qJ ≠ qCI by decide), if_true, hJ3, hone3]; push_cast; ring
    · simp only [ISt.setv_v, if_neg (show qJE ≠ qCI by decide), if_neg (show qJE ≠ qJ by decide)]
      exact hJE3
    · simp only [ISt.setv_v, if_true, if_neg (show qJE ≠ qJ by decide), hJ3, hone3, hJE3]
      push_cast; ring
    · exact g4.fr (sprFr_setv _ _ (by decide) (sprFr_setv _ _ (by decide) (sprFr_refl [qJ, qCI] [] _)))
        (by decide) (by decide)
    · simp only [ISt.setv_a]
      obtain ⟨a1, a2, a3⟩ := g3 j hj; obtain ⟨b1, b2, b3⟩ := hPA j hj
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · simp only [ISt.setv_a]; rw [g1.fa bInd (by decide)]; exact hInd w hw

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def SprCoOut (G : IntegerInput) (r : ℕ) (S : ISt) (v : ℕ) (B : ISt) : Prop :=
  sprFr sprVC2 sprAC S B ∧ B.v qMP = (sprP G r v).length ∧ B.v qTC = sprCap (sprP G r v) ∧
  (∀ u, 0 ≤ B.a bMk u ∧ B.a bMk u ≤ v) ∧
  (∀ j < (sprP G r v).length, B.a aPT j = ((sprP G r v).getD j default).tail ∧
    B.a aPH j = ((sprP G r v).getD j default).head ∧ B.a aPC j = ((sprP G r v).getD j default).capacity) ∧
  (∀ w < v, B.a bInd w = (sprBlk G r w).length)

theorem SprCS.fr {G : IntegerInput} {r : ℕ} {S B : ISt} (h : SprCS G r S) (hf : sprFr sprVC2 sprAC S B) :
    SprCS G r B :=
  ⟨h.base.fr hf (by decide) (by decide), by
    unfold SprCsr; rw [hf.fa bS2 (by decide), hf.fa bO2 (by decide)]; exact h.csr⟩

theorem spr_U_copre : sprU sprCoPre ≤ 100 := by decide
theorem spr_U_copost : sprU sprCoPost ≤ 40 := by decide

theorem spr_co_block (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (S : ISt) (hS : SprCS G r S) (v : ℕ) (hv : v < G.n) (B : ISt) (hB : SprCoOut G r S v B)
    (hV : B.v qV = v) (hCV : B.v qCV = (v : ℤ) - G.n) (hone : B.v tvONE = 1) :
    IRuns K sprCoBody B (100 + (sprCnt2 G v * (600 + 5) + 5) + 40) (fun B' => SprCoOut G r S (v + 1) B' ∧
      B'.v qV = v ∧ B'.v qCV = (v : ℤ) - G.n ∧ B'.v tvONE = 1) := by
  obtain ⟨hf, hMP, hTC, hMk, hPA, hInd⟩ := hB
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  have hst : ∀ c ≤ G.n, B.a bS2 c = csr_pre (sprH G) G.arcs.length c := by
    intro c hc; rw [hf.fa bS2 (by decide)]; exact hS.csr.1 c hc
  have hst1 := hst v (by omega)
  have hst2 := hst (v + 1) (by omega)
  rw [csr_pre_succ] at hst2
  have hend := spr_csr_end (sprH G) G.arcs.length v
  apply spr_run3' _ _ _ _ _ _ _ _ spr_U_copre spr_U_copost
  have hw1 := spr_iwin K v (by omega)
  have hw2 := spr_iwin K (v + 1) (by omega)
  have hw2' : IWin K ((v : ℤ) + 1) := by exact_mod_cast hw2
  simp only [wp, sprCoPre, seqs]
  simp only [qB, qMP, qV1, qV, tvONE, qJ, qJE, qCI, bS2] at hV hone hst1 hst2 hMP ⊢
  simp [hV, hone, hst1, hst2, hMP, hw1, hw2']
  and_intros
  all_goals first
    | omega
    | (rw [abs_le]; constructor <;> omega)
    | skip
  have hlk0 : sprLk G r v 0 = [] := by simp [sprLk]
  have hSB : SprCS G r B := hS.fr hf
  refine (iloop_count' qCI sprCoIn (sprCnt2 G v) 600 (SprCoIn G r B v)
    (fun k B _ h => h.2.2.2.2.2.2.2.1)
    (fun k hk B' h => spr_co_step K G hG r hr hK B hSB v hv k hk B' h) _ ?_).mono (by norm_num)
    (fun C hC => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun w hw => ?_⟩
    · repeat (apply sprFr_setv _ _ (by decide))
      exact sprFr_refl _ _ _
    · simp [qV]; exact hV
    · simp [qV1]
    · simp [qB]
    · have h0 : sprCap (sprLk G r v 0) = 0 := by simp [hlk0, sprCap]
      rw [h0, add_zero]; simpa [qTC] using hTC
    · simp [qJ, sprPre2]
    · simp [qJE, sprPre2, sprCnt2]
    · simp [qCI, sprCnt2]
    · rw [hlk0]
      refine ⟨List.nodup_nil, by simp [qMP]; exact hMP, fun u => ?_, fun j hj => absurd hj (by simp [firstTails]),
        fun j hj => absurd hj (by simp [firstTails])⟩
      obtain ⟨m0, m1⟩ := hMk u
      simp only [ISt.setv_a]
      refine ⟨m0, by push_cast; omega, ?_⟩
      simp [firstTails]; push_cast; omega
    · simp only [ISt.setv_a]; exact hPA j hj
    · simp only [ISt.setv_a]; exact hInd w hw
  · obtain ⟨cf, cV, cV1, cB, cTC, cJ, cJE, cCI, cst, cPA, cInd⟩ := hC
    have hfull : sprLk G r v (sprCnt2 G v) = inArcs G r v := spr_Lk_full G r v
    rw [hfull] at cTC cst
    have hmp := cst.mp
    have hCV' : C.v qCV = (v : ℤ) - G.n := by rw [cf.fv qCV (by decide)]; exact hCV
    have hone' : C.v tvONE = 1 := by rw [cf.fv tvONE (by decide)]; exact hone
    have hfC : sprFr sprVC2 sprAC S C := sprFr_trans hf (sprFr_mono cf (by decide) (fun _ h => h))
    have hlenP := spr_P_succ G r v
    have hw3 := spr_iwin K v (by omega)
    simp only [wp, sprCoPost, seqs]
    simp only [qX, qMP, qB, qV, bInd, qCV, tvONE] at cV cB hmp hCV' hone' ⊢
    simp [cV, cB, hmp, hw3]
    have hL1 := spr_ft_len (inArcs G r v)
    have hL2 := spr_inArcs_len G r v
    have hL3 : (sprBv G v).length ≤ G.arcs.length := by
      rw [spr_Bv_len]; have := spr_csr_end (sprH G) G.arcs.length v; omega
    refine ⟨by omega, ?_, hCV', hone'⟩
    refine ⟨sprFr_seta _ _ _ (by decide) (sprFr_setv _ _ (by decide) hfC), ?_, ?_, fun u => ?_,
      fun j hj => ?_, fun w hw => ?_⟩
    · simp [qMP, hmp, hlenP, spr_blk_len]
    · simp only [ISt.setv_v, ISt.seta_v, if_neg (show qTC ≠ (22 : Fin NV) by decide)]
      rw [cTC, spr_cap_P_succ]
    · obtain ⟨m0, m1, _⟩ := cst.mark u
      simp only [ISt.seta_a, ISt.setv_a, bMk] at m0 m1 ⊢
      rw [if_neg (fun h => absurd h.1 (by decide))]
      exact ⟨m0, by push_cast at m1; exact m1⟩
    · simp only [ISt.seta_a, ISt.setv_a]
      rw [if_neg (fun h => absurd h.1 (by decide)), if_neg (fun h => absurd h.1 (by decide)),
        if_neg (fun h => absurd h.1 (by decide))]
      rw [hlenP] at hj ⊢
      rw [List.length_append] at hj
      by_cases hjP : j < (sprP G r v).length
      · rw [spr_getD_app_left _ _ _ hjP]; exact cPA j hjP
      · rw [spr_getD_app_right _ _ _ (by omega)]
        rw [spr_blk_len] at hj
        have hj' : j - (sprP G r v).length < (firstTails (inArcs G r v)).length := by omega
        rw [spr_blk_getD G r v _ hj']
        obtain ⟨f1, f2, f3⟩ := cst.fa _ hj'
        rw [show (sprP G r v).length + (j - (sprP G r v).length) = j by omega] at f1 f2 f3
        exact ⟨f1, f2, f3⟩
    · simp only [ISt.seta_a, ISt.setv_a]
      by_cases e : w = v
      · subst e; simp [bInd, spr_blk_len]
      · rw [if_neg (fun h => e h.2)]; exact cInd w (by omega)

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_coal (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (S : ISt) (hS : SprCS G r S) (hmk0 : ∀ u, S.a bMk u = 0) :
    IRuns K sprCoal S (4 + (152 * G.n + 605 * G.arcs.length + 10)) (SprCoOut G r S G.n) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  have hsum := spr_cnt_sum_range (sprH G) G.arcs.length G.n (fun i hi => spr_H_lt G hG i hi)
  have hcost : (∑ k ∈ Finset.range G.n, ((100 + (sprCnt2 G k * (600 + 5) + 5) + 40) + 7)) + 10 =
      152 * G.n + 605 * G.arcs.length + 10 := by
    have : ∀ k, (100 + (sprCnt2 G k * (600 + 5) + 5) + 40) + 7 = 152 + 605 * sprCnt2 G k := fun k => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    rw [show (∑ k ∈ Finset.range G.n, sprCnt2 G k) = G.arcs.length from hsum]; ring
  unfold sprCoal
  refine IRuns.seq (c1 := 4) (P1 := fun A => SprCoOut G r S 0 A) ?_ (fun A hA => ?_)
  · have hb := hS.base
    apply spr_wp_runs _ _ _ _ (by decide)
    simp only [wp, seqs]
    refine ⟨by simp, by simp, ?_⟩
    refine ⟨?_, by simp [qMP, spr_P_zero], by simp [qTC, spr_P_zero, sprCap], fun u => ?_,
      fun j hj => absurd hj (by simp [spr_P_zero]), fun w hw => absurd hw (by omega)⟩
    · exact sprFr_setv _ _ (by decide) (sprFr_setv _ _ (by decide) (sprFr_refl _ _ _))
    · simp [hmk0 u]
  · have hN : A.v qN = G.n := by rw [hA.1.fv qN (by decide)]; exact hS.base.hn
    have hone : A.v tvONE = 1 := by rw [hA.1.fv tvONE (by decide)]; exact hS.base.hone
    rw [← hcost]
    refine ifor_runs qV qCV qN tvONE (by decide) (by decide) (by decide) sprCoBody G.n
      (fun k => 100 + (sprCnt2 G k * (600 + 5) + 5) + 40) (SprCoOut G r S) A hN hone (by decide)
      (by decide) (by omega) ?_ hA ?_
    · intro k B w h
      obtain ⟨f, a1, a2, a3, a4, a5⟩ := h
      exact ⟨⟨sprFr_setv _ _ (by decide) f, by simpa [qMP, qV] using a1, by simpa [qTC, qV] using a2,
        a3, a4, a5⟩, ⟨sprFr_setv _ _ (by decide) f, by simpa [qMP, qCV] using a1,
        by simpa [qTC, qCV] using a2, a3, a4, a5⟩⟩
    · intro k hk B hI hV hCV ho
      exact spr_co_block K G hG r hr hK S hS k hk B hI hV hCV ho

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_U_mapre : sprU sprMaPre ≤ 100 := by decide
theorem spr_U_main : sprU sprMaIn ≤ 3 := by decide
theorem spr_U_mapost : sprU sprMaPost ≤ 40 := by decide

def sprVMI : List (Fin NV) := [qD, qX, qQ, qY, qCI]

def SprMaI (n M d : ℕ) (B0 B : ISt) : Prop :=
  ∃ q : ℕ, sprFr sprVMI [] B0 B ∧ B.v qD = d ∧ B.v qX = ((n * d : ℕ) : ℤ) ∧ B.v qQ = q ∧
    B.v qY = ((q * M : ℕ) : ℤ) ∧ B.v qCI = ((q * M : ℕ) : ℤ) - ((n * d : ℕ) : ℤ) ∧ q ≤ d ∧
    ∀ j < q, j * M < n * d

theorem spr_ma_inner (K n M d : ℕ) (hnM : n ≤ M) (hK1 : d + 1 ≤ K) (hK2 : d * M ≤ K)
    (hK3 : n * d ≤ K) (B0 : ISt) (hone : B0.v tvONE = 1) (hMM : B0.v qMM = M) (B : ISt)
    (hB : SprMaI n M d B0 B) (hc : B.v qCI < 0) :
    IRuns K sprMaIn B 3 (fun B' => SprMaI n M d B0 B' ∧
      d - (B'.v qQ).toNat < d - (B.v qQ).toNat) := by
  obtain ⟨q, hf, hD, hX, hQ, hY, hCI, hqd, hlt⟩ := hB
  have hqM : q * M < n * d := by
    rw [hCI] at hc
    have : ((q * M : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  have hqd' : q < d := by
    by_contra h'
    have : d * M ≤ q * M := Nat.mul_le_mul_right _ (by omega)
    have : n * d ≤ d * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hnM
    omega
  have hone' : B.v tvONE = 1 := by rw [hf.fv tvONE (by decide)]; exact hone
  have hMM' : B.v qMM = M := by rw [hf.fv qMM (by decide)]; exact hMM
  have hb1 : (q + 1) * M ≤ d * M := Nat.mul_le_mul_right _ (by omega)
  apply spr_wp_runs _ _ _ _ spr_U_main
  simp only [wp, sprMaIn, seqs]
  simp only [qQ, qY, qCI, qMM, qX, tvONE] at hQ hY hCI hone' hMM' hX ⊢
  simp [hQ, hone', hMM', hX]
  have hb1' : ((q : ℤ) + 1) * M ≤ d * M := by exact_mod_cast hb1
  refine ⟨by rw [abs_le]; constructor <;> omega, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · refine ⟨⟨q + 1, ?_, by simp [qD]; exact hD, by simp [qX]; exact hX, by simp [qQ], ?_, ?_, by omega, ?_⟩, ?_⟩
    · repeat (apply sprFr_setv _ _ (by decide))
      exact hf
    · simp [qY]
    · simp [qCI]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact hlt j h
      · subst h; exact hqM
    · omega

theorem spr_ma_block (K n M d v : ℕ) (hM : 1 ≤ M) (hnM : n ≤ M) (hK1 : d + 2 ≤ K) (hK2 : d * M ≤ K)
    (hK3 : n * d ≤ K) (hw : 100 + 32 * v + 32 ≤ K) (B : ISt) (hone : B.v tvONE = 1)
    (hMM : B.v qMM = M) (hN : B.v qN = n) (hV : B.v qV = v) (hd : B.a bInd v = d) :
    IRuns K sprMaBody B (100 + (d * (3 + 5) + 5) + 40) (fun B' => sprFr sprVMI [aMA] B B' ∧
      B'.a aMA v = (((n * d + M - 1) / M : ℕ) : ℤ) + 1 ∧ ∀ w, w ≠ v → B'.a aMA w = B.a aMA w) := by
  have hwv := spr_iwin K v hw
  have hw' := iloop_while (K := K) qCI sprMaIn (SprMaI n M d B) (fun B' => d - (B'.v qQ).toNat) 3
    (fun B' hB' hc => spr_ma_inner K n M d hnM (by omega) hK2 hK3 B hone hMM B' hB' hc)
  refine (IRuns.seq (c1 := 100) (c2 := (d * (3 + 5) + 5) + 40)
    (P1 := fun A => SprMaI n M d B A ∧ A.v qQ = 0) ?_ (fun A hA => IRuns.seq (c1 := d * (3 + 5) + 5)
      (c2 := 40) (P1 := fun C => SprMaI n M d B C ∧ ¬ C.v qCI < 0)
      ((hw' A hA.1).mono (by rw [hA.2]; simp) (fun _ h => h)) (fun C hC => ?_))).mono (by omega)
      (fun _ h => h)
  · apply spr_wp_runs _ _ _ _ spr_U_mapre
    simp only [wp, sprMaPre, seqs]
    simp only [qD, qX, qQ, qY, qCI, qN, qV, bInd] at hN hV hd ⊢
    simp [hN, hV, hd, hwv]
    refine ⟨by exact_mod_cast hK3, ?_⟩
    refine ⟨0, ?_, by simp [qD], by simp [qX], by simp [qQ], by simp [qY], by simp [qCI], by omega,
      fun j hj => absurd hj (by omega)⟩
    repeat (apply sprFr_setv _ _ (by decide))
    exact sprFr_refl _ _ _
  · obtain ⟨⟨q, hf, hD, hX, hQ, hY, hCI, hqd, hlt⟩, hnc⟩ := hC
    have hge : n * d ≤ q * M := by
      rw [hCI] at hnc
      have : ((n * d : ℕ) : ℤ) ≤ ((q * M : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    have hq := spr_ceil_least (n * d) M q hM hge hlt
    have hone' : C.v tvONE = 1 := by rw [hf.fv tvONE (by decide)]; exact hone
    have hV' : C.v qV = v := by rw [hf.fv qV (by decide)]; exact hV
    have hfa : C.a aMA = B.a aMA := hf.fa aMA (by simp)
    rw [← hq]
    apply spr_wp_runs _ _ _ _ spr_U_mapost
    simp only [wp, sprMaPost, seqs]
    simp only [qQ, qV, tvONE, aMA] at hQ hV' hone' hfa ⊢
    simp only [hQ, hV', hone', ISt.setv_v, ↓reduceIte, Fin.isValue]
    refine ⟨by rw [abs_le]; constructor <;> omega, ?_, ?_⟩
    · simp [hwv]
    · refine ⟨?_, ?_, fun w hw => ?_⟩
      · apply sprFr_seta _ _ _ (by simp)
        apply sprFr_setv _ _ (by decide)
        exact sprFr_mono hf (fun x hx => hx) (fun t ht => by simp at ht)
      · simp
      · simp [hw, hfa]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def sprVM2 : List (Fin NV) := [qMM, qV, qCV, qD, qX, qQ, qY, qCI]

theorem spr_prep_len (G : IntegerInput) (r : ℕ) : (prepArcs G r).length ≤ G.arcs.length := by
  rw [spr_prep_eq]
  exact (spr_P_len_le G r G.n).trans (csr_pre_le _ _ _)

theorem spr_blk_le (G : IntegerInput) (r v : ℕ) (hv : v < G.n) :
    (sprBlk G r v).length ≤ (prepArcs G r).length := by
  rw [← spr_sum_blk]
  exact Finset.single_le_sum (f := fun w => (sprBlk G r w).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hv)

def SprMaO (G : IntegerInput) (r : ℕ) (A : ISt) (v : ℕ) (B : ISt) : Prop :=
  sprFr sprVM2 [aMA] A B ∧ B.v qMM = ((G.n + (prepArcs G r).length : ℕ) : ℤ) ∧
    ∀ w < v, B.a aMA w = amass (prepG G r) r w

theorem spr_mass (K : ℕ) (G : IntegerInput) (r : ℕ) (hr : r < G.n) (hK : SprK G K) (A : ISt)
    (hN : A.v qN = G.n) (hone : A.v tvONE = 1) (hMP : A.v qMP = (prepArcs G r).length)
    (hind : ∀ w < G.n, A.a bInd w = (sprBlk G r w).length) :
    IRuns K sprMass A (1 + (152 * G.n + 8 * (prepArcs G r).length + 10)) (SprMaO G r A G.n) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  have hpl := spr_prep_len G r
  set S := G.n + G.arcs.length + tcap G + 2 with hS
  have hSS : S ^ 2 = S * S := sq S
  set M := G.n + (prepArcs G r).length with hM
  have hcost : (∑ k ∈ Finset.range G.n, ((100 + ((sprBlk G r k).length * (3 + 5) + 5) + 40) + 7)) + 10 =
      152 * G.n + 8 * (prepArcs G r).length + 10 := by
    have : ∀ k, (100 + ((sprBlk G r k).length * (3 + 5) + 5) + 40) + 7 = 152 + 8 * (sprBlk G r k).length :=
      fun k => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, spr_sum_blk]
    ring
  unfold sprMass
  refine IRuns.seq (c1 := 1) (P1 := fun B => SprMaO G r A 0 B) ?_ (fun B hB => ?_)
  · apply spr_wp_runs _ _ _ _ (by decide)
    simp only [wp]
    simp only [qMM, qN, qMP] at hN hMP ⊢
    simp only [hN, hMP]
    refine ⟨by rw [abs_le]; constructor <;> omega, ?_, by simp [qMM, hM], fun w hw => absurd hw (by omega)⟩
    exact sprFr_setv _ _ (by decide) (sprFr_refl _ _ _)
  · have hN' : B.v qN = G.n := by rw [hB.1.fv qN (by decide)]; exact hN
    have hone' : B.v tvONE = 1 := by rw [hB.1.fv tvONE (by decide)]; exact hone
    rw [← hcost]
    refine ifor_runs qV qCV qN tvONE (by decide) (by decide) (by decide) sprMaBody G.n
      (fun k => 100 + ((sprBlk G r k).length * (3 + 5) + 5) + 40) (SprMaO G r A) B hN' hone'
      (by decide) (by decide) (by omega) ?_ hB ?_
    · intro k C w h
      obtain ⟨f, a1, a2⟩ := h
      exact ⟨⟨sprFr_setv _ _ (by decide) f, by simpa [qMM, qV] using a1, a2⟩,
        ⟨sprFr_setv _ _ (by decide) f, by simpa [qMM, qCV] using a1, a2⟩⟩
    · intro k hk C hC hV hCV ho
      obtain ⟨hf, hMM, hpre⟩ := hC
      have hd := spr_blk_le G r k hk
      have hNC : C.v qN = G.n := by rw [hf.fv qN (by decide)]; exact hN
      have hiC : C.a bInd k = (sprBlk G r k).length := by rw [hf.fa bInd (by decide)]; exact hind k hk
      have hb1 : (sprBlk G r k).length * M ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      have hb2 : G.n * (sprBlk G r k).length ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      refine (spr_ma_block K G.n M (sprBlk G r k).length k (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) C ho (by exact_mod_cast hMM) hNC hV hiC).mono (le_refl _)
        (fun D hD => ?_)
      obtain ⟨hf', hv', hw'⟩ := hD
      have hMMD : D.v qMM = M := by rw [hf'.fv qMM (by decide)]; exact_mod_cast hMM
      refine ⟨⟨sprFr_trans hf (sprFr_mono hf' (fun x hx => by simp [sprVMI, sprVM2] at hx ⊢; omega)
          (fun t ht => ht)), by exact_mod_cast hMMD, fun w hw => ?_⟩,
        by rw [hf'.fv qV (by decide)]; exact hV, by rw [hf'.fv qCV (by decide)]; exact hCV,
        by rw [hf'.fv tvONE (by decide)]; exact ho⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with h | h
      · rw [hw' w (by omega)]; exact hpre w h
      · subst h
        rw [hv', spr_amass G r w hk (by omega), ← hM]
        push_cast; ring

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_U_scin : sprU sprScIn ≤ 3 := by decide
theorem spr_U_scpre : sprU (seqs [.setc qP 1, .setc qK 0, .sub qCI qP qTC]) ≤ 20 := by decide
theorem spr_U_sqin : sprU sprSqIn ≤ 3 := by decide
theorem spr_U_sqpre : sprU (seqs [.setc qS 0, .setc qY 0, .sub qCI qY qN]) ≤ 20 := by decide

def SprScI (tc : ℕ) (A B : ISt) : Prop :=
  ∃ k : ℕ, sprFr [qP, qK, qCI] [] A B ∧ B.v qP = ((2 ^ k : ℕ) : ℤ) ∧ B.v qK = k ∧
    B.v qCI = ((2 ^ k : ℕ) : ℤ) - tc ∧ ∀ j < k, 2 ^ j < tc

theorem spr_sc_step (K tc : ℕ) (hK : 2 * tc + 2 ≤ K) (A : ISt) (hone : A.v tvONE = 1)
    (hTC : A.v qTC = tc) (B : ISt) (hB : SprScI tc A B) (hc : B.v qCI < 0) :
    IRuns K sprScIn B 3 (fun B' => SprScI tc A B' ∧
      Nat.clog 2 tc - (B'.v qK).toNat < Nat.clog 2 tc - (B.v qK).toNat) := by
  obtain ⟨k, hf, hP, hKk, hCI, hlt⟩ := hB
  have hk : 2 ^ k < tc := by
    rw [hCI] at hc
    have : ((2 ^ k : ℕ) : ℤ) < tc := by linarith
    exact_mod_cast this
  have hkc := spr_lt_clog tc k hk
  have hkt : k < tc := (Nat.lt_two_pow_self).trans hk
  have hone' : B.v tvONE = 1 := by rw [hf.fv tvONE (by decide)]; exact hone
  have hTC' : B.v qTC = tc := by rw [hf.fv qTC (by decide)]; exact hTC
  apply spr_wp_runs _ _ _ _ spr_U_scin
  simp only [wp, sprScIn, seqs]
  simp only [qP, qK, qCI, qTC, tvONE] at hP hKk hCI hone' hTC' ⊢
  simp [hP, hKk, hone', hTC']
  have h2 : ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring
  push_cast at h2
  have hk' : (2 : ℤ) ^ k < tc := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ 2 ^ k := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · refine ⟨⟨k + 1, ?_, ?_, by simp [qK], ?_, ?_⟩, ?_⟩
    · repeat (apply sprFr_setv _ _ (by decide))
      exact hf
    · simp [qP]; rw [← h2]
    · simp [qCI]; rw [← h2]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact hlt j h
      · subst h; exact hk
    · omega

theorem spr_scales (K tc : ℕ) (hK : 2 * tc + 2 ≤ K) (A : ISt) (hone : A.v tvONE = 1)
    (hTC : A.v qTC = tc) :
    IRuns K sprScales A (20 + (Nat.clog 2 tc * (3 + 5) + 5))
      (fun B => sprFr [qP, qK, qCI] [] A B ∧ B.v qK = Nat.clog 2 tc) := by
  have hw := iloop_while (K := K) qCI sprScIn (SprScI tc A) (fun B => Nat.clog 2 tc - (B.v qK).toNat) 3
    (fun B hB hc => spr_sc_step K tc hK A hone hTC B hB hc)
  refine IRuns.seq (c1 := 20) (P1 := fun B => SprScI tc A B ∧ B.v qK = 0) ?_ (fun B hB => ?_)
  · apply spr_wp_runs _ _ _ _ spr_U_scpre
    simp only [wp, seqs]
    simp only [qP, qK, qCI, qTC] at hTC ⊢
    simp [hTC]
    refine ⟨by omega, by rw [abs_le]; constructor <;> omega, 0, ?_, by simp [qP], by simp [qK],
      by simp [qCI], fun j hj => absurd hj (by omega)⟩
    repeat (apply sprFr_setv _ _ (by decide))
    exact sprFr_refl _ _ _
  · refine (hw B hB.1).mono (by rw [hB.2]; simp) (fun C hC => ?_)
    obtain ⟨⟨k, hf, hP, hKk, hCI, hlt⟩, hnc⟩ := hC
    have hge : tc ≤ 2 ^ k := by
      rw [hCI] at hnc
      have : (tc : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    exact ⟨hf, by rw [hKk, spr_clog_least tc k hge hlt]⟩

def SprSqI (n : ℕ) (A B : ISt) : Prop :=
  ∃ s : ℕ, sprFr [qS, qY, qCI] [] A B ∧ B.v qS = s ∧ B.v qY = ((s * s : ℕ) : ℤ) ∧
    B.v qCI = ((s * s : ℕ) : ℤ) - n ∧ ∀ j < s, j * j < n

theorem spr_sq_step (K n : ℕ) (hK : n * n + 2 ≤ K) (A : ISt) (hone : A.v tvONE = 1)
    (hN : A.v qN = n) (B : ISt) (hB : SprSqI n A B) (hc : B.v qCI < 0) :
    IRuns K sprSqIn B 3 (fun B' => SprSqI n A B' ∧ n - (B'.v qS).toNat < n - (B.v qS).toNat) := by
  obtain ⟨s, hf, hS, hY, hCI, hlt⟩ := hB
  have hs : s * s < n := by
    rw [hCI] at hc
    have : ((s * s : ℕ) : ℤ) < n := by linarith
    exact_mod_cast this
  have hsn : s < n := by
    rcases Nat.eq_zero_or_pos s with h | h
    · omega
    · exact lt_of_le_of_lt (Nat.le_mul_self s) hs
  have hb : (s + 1) * (s + 1) ≤ n * n := Nat.mul_le_mul hsn hsn
  have hb' : ((s : ℤ) + 1) * ((s : ℤ) + 1) ≤ (n : ℤ) * n := by exact_mod_cast hb
  have hone' : B.v tvONE = 1 := by rw [hf.fv tvONE (by decide)]; exact hone
  have hN' : B.v qN = n := by rw [hf.fv qN (by decide)]; exact hN
  apply spr_wp_runs _ _ _ _ spr_U_sqin
  simp only [wp, sprSqIn, seqs]
  simp only [qS, qY, qCI, qN, tvONE] at hS hY hCI hone' hN' ⊢
  simp [hS, hone', hN']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · refine ⟨⟨s + 1, ?_, by simp [qS], by simp [qY], by simp [qCI], ?_⟩, by omega⟩
    · repeat (apply sprFr_setv _ _ (by decide))
      exact hf
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact hlt j h
      · subst h; exact hs

theorem spr_sqrt (K n : ℕ) (hK : n * n + 2 ≤ K) (A : ISt) (hone : A.v tvONE = 1) (hN : A.v qN = n) :
    IRuns K sprSqrt A (20 + (n * (3 + 5) + 5))
      (fun B => sprFr [qS, qY, qCI] [] A B ∧ B.v qS = ceilSqrt n) := by
  have hw := iloop_while (K := K) qCI sprSqIn (SprSqI n A) (fun B => n - (B.v qS).toNat) 3
    (fun B hB hc => spr_sq_step K n hK A hone hN B hB hc)
  refine IRuns.seq (c1 := 20) (P1 := fun B => SprSqI n A B ∧ B.v qS = 0) ?_ (fun B hB => ?_)
  · apply spr_wp_runs _ _ _ _ spr_U_sqpre
    simp only [wp, seqs]
    simp only [qS, qY, qCI, qN] at hN ⊢
    simp [hN]
    refine ⟨by nlinarith, 0, ?_, by simp [qS], by simp [qY], by simp [qCI],
      fun j hj => absurd hj (by omega)⟩
    repeat (apply sprFr_setv _ _ (by decide))
    exact sprFr_refl _ _ _
  · refine (hw B hB.1).mono (by rw [hB.2]; simp) (fun C hC => ?_)
    obtain ⟨⟨s, hf, hS, hY, hCI, hlt⟩, hnc⟩ := hC
    have hge : n ≤ s * s := by
      rw [hCI] at hnc
      have : (n : ℤ) ≤ ((s * s : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    exact ⟨hf, by rw [hS, spr_ceilSqrt_least n s hge hlt]⟩

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_stores (K : ℕ) (n mp tc k s l0 r : ℕ) (hK : 1000 + n + mp + tc + k + s + l0 + r ≤ K)
    (A : ISt) (hMP : A.v qMP = mp) (hN : A.v qN = n) (hTC : A.v qTC = tc) (hKk : A.v qK = k)
    (hS : A.v qS = s) (hL : A.v qL0 = l0) (hR : A.v qR = r) :
    IRuns K sprStores A 400 (fun B => sprFr [qX, qY, gN, gR] [aG] A B ∧
      B.a aG 0 = mp ∧ B.a aG 1 = ((n + mp : ℕ) : ℤ) ∧ B.a aG 2 = tc ∧ B.a aG 3 = k ∧
      B.a aG 4 = s ∧ B.a aG 5 = l0 ∧ B.v gN = n ∧ B.v gR = r) := by
  have w0 := spr_iwin K 0 (by omega)
  have w1 := spr_iwin K 1 (by omega)
  have w2 := spr_iwin K 2 (by omega)
  have w3 := spr_iwin K 3 (by omega)
  have w4 := spr_iwin K 4 (by omega)
  have w5 := spr_iwin K 5 (by omega)
  push_cast at w0 w1 w2 w3 w4 w5
  apply spr_wp_runs _ _ _ _ spr_U_stores
  simp only [wp, sprStores, seqs]
  simp only [qX, qY, qMP, qN, qTC, qK, qS, qL0, qR, gN, gR, aG] at hMP hN hTC hKk hS hL hR ⊢
  simp [hMP, hN, hTC, hKk, hS, hL, hR, w0, w1, w2, w3, w4, w5]
  and_intros
  all_goals first
    | omega
    | (rw [abs_le]; constructor <;> omega)
    | (repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
       exact sprFr_refl _ _ _)
    | skip

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def sprV8 : List (Fin NV) := [0, 1, 2, 3, 4, 5, 6, 7]

def sprVR : List (Fin NV) := sprV8 ++ sprVC2 ++ sprVM2 ++ [qP, qK, qS, qX, qY, qCI, gN, gR]

def sprAR : List (Fin NA) := [bS2, bO2, bW2, bMk, bPs, aPT, aPH, aPC, bInd, aMA, aG]

theorem spr_clog_le (x : ℕ) : Nat.clog 2 x ≤ x :=
  (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 (Nat.lt_two_pow_self).le

theorem spr_csq_le (n : ℕ) : ceilSqrt n ≤ n := by
  by_contra h
  have := (spr_ceilSqrt_spec n).2 n (by omega)
  have : n ≤ n * n := Nat.le_mul_self n
  omega

theorem spr_tcap_prep (G : IntegerInput) (r : ℕ) : tcap (prepG G r) = sprCap (sprP G r G.n) := by
  rw [← spr_prep_eq]; rfl

theorem spr_reach (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (A : ISt) (hA : SprBase G r A) (hmk : ∀ u, A.a bMk u = 0) :
    IRuns K sprReach A (3000 * (G.n + G.arcs.length + 1) + 8 * Nat.clog 2 (tcap (prepG G r)))
      (fun B => sprFr (gL :: sprVR) sprAR A B ∧ B.v gL = 0 ∧ GpAt B G r) := by
  rw [spr_tcap_prep]
  have hpl := spr_prep_len G r
  have hcost : cC 0 + ((300 * (G.arcs.length + G.n) + 100) +
    ((4 + (152 * G.n + 605 * G.arcs.length + 10)) + ((1 + (152 * G.n + 8 * (prepArcs G r).length + 10)) +
    ((20 + (Nat.clog 2 (sprCap (sprP G r G.n)) * (3 + 5) + 5)) + ((20 + (G.n * (3 + 5) + 5)) +
    (400 + 0)))))) ≤ 3000 * (G.n + G.arcs.length + 1) + 8 * Nat.clog 2 (sprCap (sprP G r G.n)) := by
    rw [cC_0]
    clear hK hA hmk
    generalize Nat.clog 2 (sprCap (sprP G r G.n)) = c at *
    generalize (prepArcs G r).length = p at *
    omega
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  set S := G.n + G.arcs.length + tcap G + 2 with hS
  have hSS : S ^ 2 = S * S := sq S
  have hnn : G.n * G.n ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have htc := spr_cap_P_le G r G.n le_rfl
  have hclog := spr_clog_le (sprCap (sprP G r G.n))
  have hcsq := spr_csq_le G.n
  unfold sprReach
  refine IRuns.mono ?_ hcost (fun _ h => h)

  refine IRuns.seqs_cons (c1 := cC 0) (P1 := (· = A.setv gL 0)) (IRuns.setc gL 0 A (by simp))
    (fun A1 h1 => ?_)
  subst h1
  have hA1 : SprBase G r (A.setv gL 0) :=
    hA.fr (sprFr_setv gL 0 (by simp) (sprFr_refl [gL] [] A)) (by decide) (by decide)

  refine IRuns.seqs_cons (P1 := fun B => sprFr sprV8 [bS2, bO2, bW2] (A.setv gL 0) B ∧
      SprCsr (sprH G) G.arcs.length G.n bS2 bO2 B)
    ((spr_csr K bIH bS2 bO2 bW2 qM qN (by decide) (by decide) (A.setv gL 0) G.arcs.length G.n (sprH G)
      hA1.hm hA1.hn hA1.hone (fun i hi => ⟨(hA1.harcs i hi).2.1, spr_H_lt G hG i hi⟩) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono le_rfl
      (fun B hB => ⟨sprFr_csr hB.1 sprV8 (by decide) [bS2, bO2, bW2] (by simp) (by simp) (by simp),
        hB.2⟩)) (fun B2 h2 => ?_)
  obtain ⟨f2, hcsr⟩ := h2
  have hCS : SprCS G r B2 := ⟨hA1.fr f2 (by decide) (by decide), hcsr⟩
  have hmk2 : ∀ u, B2.a bMk u = 0 := by
    intro u; rw [f2.fa bMk (by decide)]; simpa using hmk u

  refine IRuns.seqs_cons (spr_coal K G hG r hr hK B2 hCS hmk2) (fun B3 h3 => ?_)
  obtain ⟨f3, hMP3, hTC3, -, hPA3, hIND3⟩ := h3
  have hN3 : B3.v qN = G.n := by rw [f3.fv qN (by decide)]; exact hCS.base.hn
  have hone3 : B3.v tvONE = 1 := by rw [f3.fv tvONE (by decide)]; exact hCS.base.hone
  rw [← spr_prep_eq] at hMP3

  refine IRuns.seqs_cons (spr_mass K G r hr hK B3 hN3 hone3 hMP3 hIND3) (fun B4 h4 => ?_)
  obtain ⟨f4, hMM4, hMA4⟩ := h4
  have hN4 : B4.v qN = G.n := by rw [f4.fv qN (by decide)]; exact hN3
  have hone4 : B4.v tvONE = 1 := by rw [f4.fv tvONE (by decide)]; exact hone3
  have hTC4 : B4.v qTC = sprCap (sprP G r G.n) := by rw [f4.fv qTC (by decide)]; exact hTC3

  refine IRuns.seqs_cons (spr_scales K _ (by omega) B4 hone4 hTC4) (fun B5 h5 => ?_)
  obtain ⟨f5, hK5⟩ := h5
  have hN5 : B5.v qN = G.n := by rw [f5.fv qN (by decide)]; exact hN4
  have hone5 : B5.v tvONE = 1 := by rw [f5.fv tvONE (by decide)]; exact hone4

  refine IRuns.seqs_cons (spr_sqrt K G.n (by omega) B5 hone5 hN5) (fun B6 h6 => ?_)
  obtain ⟨f6, hS6⟩ := h6
  have hMP6 : B6.v qMP = (prepArcs G r).length := by
    rw [f6.fv qMP (by decide), f5.fv qMP (by decide), f4.fv qMP (by decide)]; exact hMP3
  have hN6 : B6.v qN = G.n := by rw [f6.fv qN (by decide)]; exact hN5
  have hTC6 : B6.v qTC = sprCap (sprP G r G.n) := by
    rw [f6.fv qTC (by decide), f5.fv qTC (by decide)]; exact hTC4
  have hK6 : B6.v qK = Nat.clog 2 (sprCap (sprP G r G.n)) := by
    rw [f6.fv qK (by decide)]; exact hK5
  have hL6 : B6.v qL0 = 3 + 3 * G.arcs.length := by
    rw [f6.fv qL0 (by decide), f5.fv qL0 (by decide), f4.fv qL0 (by decide), f3.fv qL0 (by decide)]
    exact_mod_cast hCS.base.hl0
  have hR6 : B6.v qR = r := by
    rw [f6.fv qR (by decide), f5.fv qR (by decide), f4.fv qR (by decide), f3.fv qR (by decide)]
    exact hCS.base.hr

  refine IRuns.seqs_cons (spr_stores K G.n (prepArcs G r).length (sprCap (sprP G r G.n))
    (Nat.clog 2 (sprCap (sprP G r G.n))) (ceilSqrt G.n) (3 + 3 * G.arcs.length) r (by omega) B6
    hMP6 hN6 hTC6 hK6 hS6 (by exact_mod_cast hL6) hR6) (fun B7 h7 => ?_)
  obtain ⟨f7, a0, a1, a2, a3, a4, a5, hgN, hgR⟩ := h7
  refine (IRuns.seqs_nil B7).mono le_rfl (fun B8 e => ?_)
  rw [e]
  have f1 : sprFr [gL] [] A (A.setv gL 0) := sprFr_setv gL 0 (by simp) (sprFr_refl [gL] [] A)
  refine ⟨?_, ?_, ?_⟩
  · refine sprFr_trans (sprFr_mono f1 (by decide) (by decide)) (sprFr_trans
      (sprFr_mono f2 (by decide) (by decide)) (sprFr_trans (sprFr_mono f3 (by decide) (by decide))
      (sprFr_trans (sprFr_mono f4 (by decide) (by decide)) (sprFr_trans (sprFr_mono f5 (by decide)
      (by decide)) (sprFr_trans (sprFr_mono f6 (by decide) (by decide))
      (sprFr_mono f7 (by decide) (by decide)))))))
  · rw [f7.fv gL (by decide), f6.fv gL (by decide), f5.fv gL (by decide), f4.fv gL (by decide),
      f3.fv gL (by decide), f2.fv gL (by decide)]
    simp
  · have hPT : ∀ t, t = aPT ∨ t = aPH ∨ t = aPC → B7.a t = B3.a t := by
      intro t ht
      rw [f7.fa t (by rcases ht with h | h | h <;> subst h <;> decide),
        f6.fa t (by simp), f5.fa t (by simp),
        f4.fa t (by rcases ht with h | h | h <;> subst h <;> decide)]
    have hMA : B7.a aMA = B4.a aMA := by
      rw [f7.fa aMA (by decide), f6.fa aMA (by simp), f5.fa aMA (by simp)]
    refine ⟨hgN, hgR, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun v hv => ?_⟩
    · simpa [sM', prepG] using a0
    · simpa [sMS, msz, prepG] using a1
    · simpa [sTC, spr_tcap_prep] using a2
    · simpa [sNS, nScales, spr_tcap_prep] using a3
    · simpa [sD0] using a4
    · simpa [sL0, inLen] using a5
    · have hj' : j < (sprP G r G.n).length := by rw [← spr_prep_eq]; exact hj
      obtain ⟨b1, b2, b3⟩ := hPA3 j hj'
      rw [hPT aPT (Or.inl rfl), hPT aPH (Or.inr (Or.inl rfl)), hPT aPC (Or.inr (Or.inr rfl))]
      have hg : (prepG G r).arcs = sprP G r G.n := spr_prep_eq G r
      rw [hg]
      exact ⟨b1, b2, b3⟩
    · rw [hMA]; exact hMA4 v hv

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def sprZA : List (Fin NA) := [2, 10, bMk, bPs, bInd, bS2, bO2, bW2, aPT, aPH, aPC, aMA, aG]

def SprMid (G : IntegerInput) (r : ℕ) (B : ISt) : Prop :=
  ∃ t : ℕ, SprBase G r B ∧ (∀ s ∈ sprZA, ∀ i, B.a s i = 0) ∧ B.v qT = t ∧
    SprQ G r (B.a bQ) (B.a bVis) t ∧ SprClos G (B.a bQ) t t

theorem spr_pre4 (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (c : ℕ) (Q : ISt → Prop) (hb : ∀ B, SprMid G r B → IRuns K (seqs [sprBranch]) B c Q) :
    IRuns K prepProg (sprA0 G r) (100 + ((G.arcs.length * (200 + 7) + 10) +
      ((300 * (G.arcs.length + G.n) + 100) + ((100 + (500 * (G.n + G.arcs.length) + 5)) + c)))) Q := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  unfold prepProg
  refine IRuns.seqs_cons (spr_hdr K G r hr hK) (fun A1 h1 => ?_)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  refine IRuns.seqs_cons (spr_copy K G hG r hr hK A1 a1 a2 a4 a9) (fun A2 h2 => ?_)
  obtain ⟨f2, harcs⟩ := h2
  have hB2 : SprBase G r A2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, harcs⟩
    · rw [f2.fv _ (by decide)]; exact a1
    · rw [f2.fv _ (by decide)]; exact a2
    · rw [f2.fv _ (by decide)]; exact a3
    · rw [f2.fv _ (by decide)]; exact a4
    · rw [f2.fv _ (by decide)]; exact a5
    · rw [f2.fv _ (by decide)]; exact a6
    · rw [f2.fv _ (by decide)]; exact a7
    · rw [f2.fe]; exact a9
  refine IRuns.seqs_cons (P1 := fun B => sprFr sprV8 [bS1, bO1, bW1] A2 B ∧
      SprCsr (sprT G) G.arcs.length G.n bS1 bO1 B)
    ((spr_csr K bIT bS1 bO1 bW1 qM qN (by decide) (by decide) A2 G.arcs.length G.n (sprT G)
      hB2.hm hB2.hn hB2.hone (fun i hi => ⟨(harcs i hi).1, spr_T_lt G hG i hi⟩) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono le_rfl
      (fun B hB => ⟨sprFr_csr hB.1 sprV8 (by decide) [bS1, bO1, bW1] (by simp) (by simp) (by simp),
        hB.2⟩)) (fun A3 h3 => ?_)
  obtain ⟨f3, hcsr⟩ := h3
  have hS0 : SprS0 G r A3 := ⟨hB2.fr f3 (by decide) (by decide), hcsr⟩
  have hz3 : ∀ s, s ∉ [bIT, bIH, bIC, bS1, bO1, bW1] → ∀ i, A3.a s i = 0 := by
    intro s hs i
    rw [f3.fa s (fun h => hs (by simp at h ⊢; tauto)), f2.fa s (fun h => hs (by simp at h ⊢; tauto)), a8]
    rfl
  refine IRuns.seqs_cons (spr_bfs K G hG r hr hK A3 hS0 (hz3 bVis (by decide))) (fun A4 h4 => ?_)
  obtain ⟨t, f4, hT, hQ, hcl⟩ := h4
  refine hb A4 ⟨t, hS0.base.fr f4 (by decide) (by decide), fun s hs i => ?_, hT, hQ, hcl⟩
  rw [f4.fa s (by revert s; decide)]
  exact hz3 s (by revert s; decide) i

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def SprPost (G : IntegerInput) (r : ℕ) (A : ISt) : Prop :=
  fpOf A = 3 + 3 * G.arcs.length + G.n ∧
    if reachSet G r = Finset.range G.n then
      A.v gL = 0 ∧ GpAt A G r ∧ Fresh A ∧ OutZero A G ∧ DZ A
    else
      A.v gL = 1 ∧ ∀ v < G.n, A.e (inLen G + v) = if v ∈ reachSet G r then 0 else 1

theorem spr_mid_reach (G : IntegerInput) (hG : G.Valid) (r : ℕ) (B : ISt) (t : ℕ)
    (hQ : SprQ G r (B.a bQ) (B.a bVis) t) (hcl : SprClos G (B.a bQ) t t) :
    reachSet G r = sprQS (B.a bQ) t := by
  apply spr_reachSet_eq G hG r
  · intro w hw
    obtain ⟨j, hj, e⟩ := (spr_mem_QS _ _ _).1 hw
    have := (hQ.qlt j hj).2
    simp; omega
  · exact hQ.reach
  · exact (spr_mem_QS _ _ _).2 ⟨0, hQ.tpos, by rw [hQ.q0]; simp⟩
  · intro i hi hT hc
    obtain ⟨j, hj, e⟩ := (spr_mem_QS _ _ _).1 hT
    exact hcl j hj i hi e.symm hc

theorem spr_branch (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (B : ISt) (hB : SprMid G r B) :
    IRuns K (seqs [sprBranch]) B (1 + (max (cC 1 + (G.n * (40 + 7) + 10))
      (3000 * (G.n + G.arcs.length + 1) + 8 * Nat.clog 2 (tcap (prepG G r))) + 5) + 0)
      (SprPost G r) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  obtain ⟨t, hb, hz, hT, hQ, hcl⟩ := hB
  have htn := hQ.tle
  have hRS := spr_mid_reach G hG r B t hQ hcl
  have hcard := hQ.card
  have hsub : sprQS (B.a bQ) t ⊆ Finset.range G.n := by
    intro w hw
    obtain ⟨j, hj, e⟩ := (spr_mem_QS _ _ _).1 hw
    have := (hQ.qlt j hj).2
    simp; omega
  have hfull := spr_reach_full G _ hsub
  refine IRuns.seqs_cons (IRuns.seq (P1 := (· = B.setv qX (B.v qT - B.v qN)))
    (IRuns.sub qX qT qN B (by rw [hT, hb.hn, abs_le]; constructor <;> omega)) (fun B1 h1 => ?_))
    (fun B2 h2 => (IRuns.seqs_nil B2).mono le_rfl (fun _ e => e ▸ h2))
  subst h1
  have f1 : sprFr [qX] [] B (B.setv qX (B.v qT - B.v qN)) := sprFr_setv _ _ (by simp) (sprFr_refl _ _ _)
  have hb1 := hb.fr f1 (by decide) (by decide)
  apply IRuns.ite
  · intro hx
    simp only [ISt.setv_v, ↓reduceIte, hT, hb.hn] at hx
    have hne : reachSet G r ≠ Finset.range G.n := by
      rw [hRS, ne_eq, hfull, hcard]; omega
    refine (spr_unreach K G hK _ (sprQS (B.a bQ) t) hb1.hn hb1.hone hb1.hl0
      (by intro w; rw [f1.fa bVis (by simp)]; exact hQ.vis w)).mono le_rfl (fun B' hB' => ?_)
    obtain ⟨g1, g2, g3⟩ := hB'
    refine ⟨?_, ?_⟩
    · unfold fpOf; rw [g2, hb1.hfp]; first | done | simp | omega
    · rw [if_neg hne, hRS]
      exact ⟨g1, fun v hv => by unfold inLen; exact g3 v hv⟩
  · intro hx
    simp only [ISt.setv_v, ↓reduceIte, hT, hb.hn] at hx
    have heq : reachSet G r = Finset.range G.n := by
      rw [hRS, hfull, hcard]; omega
    refine (spr_reach K G hG r hr hK _ hb1 (by
        intro u; rw [f1.fa bMk (by simp)]; exact hz bMk (by decide) u)).mono le_rfl
      (fun B' hB' => ?_)
    obtain ⟨g1, g2, g3⟩ := hB'
    have hfp : B'.v gFP = 3 + 3 * G.arcs.length + G.n := by
      rw [g1.fv gFP (by decide)]; exact_mod_cast hb1.hfp
    have he : B'.e = (sprA0 G r).e := by rw [g1.fe]; exact hb1.he
    have hfp' : fpOf B' = 3 + 3 * G.arcs.length + G.n := by
      unfold fpOf; rw [hfp]; first | done | simp | omega
    refine ⟨hfp', ?_⟩
    rw [if_pos heq]
    refine ⟨g2, g3, ⟨by rw [hfp]; positivity, fun j hj => ?_⟩, ⟨?_, fun v hv => ?_⟩, ?_, ?_⟩
    · rw [he]; exact spr_iw_zero G r j (by omega)
    · rw [hfp']; unfold inLen; omega
    · rw [he]; exact spr_iw_zero G r _ (by unfold inLen; omega)
    · intro i; rw [g1.fa 2 (by decide), f1.fa 2 (by simp)]; exact hz 2 (by decide) i
    · intro i; rw [g1.fa 10 (by decide), f1.fa 10 (by simp)]; exact hz 10 (by decide) i

end ChenCapacityTerminals.Exact.SPI


end


