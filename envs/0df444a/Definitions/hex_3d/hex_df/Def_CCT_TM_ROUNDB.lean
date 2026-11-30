-- Prove2me | Definitions.hex_3d.hex_df.Def_CCT_TM_ROUNDB
-- name    : CCT_TM_ROUNDB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:50.26895+00:00
-- url     : https://prove2.me/theorems/3ddf3567-d835-4f7b-895f-13d719f48b1f
-- title:
--   Terminal machine: one merge round, part 2
-- statement:
--   Second half of one merge round: strongly connected classes, heavy elements, join parents via search, new sources and the updated partition.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_91.hex_9c.Def_CCT_TM_ROUNDA

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_bfs_inner {K N n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt}
    (cx : RdBfsCtx K N n NE p cf ef et ew B5) (Q0 : List ℕ) (z hd : ℕ) (hz : z < n) (Bh : ISt)
    (hE : rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd 0 Bh) :
    IRuns K (hfor rdI rdCI rdLen vONE rdP5edge) Bh ((rdL NE ef z).length * (273 + 7) + 10)
      (rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd (rdL NE ef z).length) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  have hLl : (rdL NE ef z).length ≤ NE := by
    unfold rdL; exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨Q, hI, -, -, -, -, -, -, -, hlen, -⟩ := id hE
  have hone : Bh.v vONE = 1 := by rw [hI.1.1 vONE (by decide)]; exact cx.vone
  refine rd_for rdI rdCI rdLen rdP5edge (rdL NE ef z).length 273
    (rdBfsE n NE p cf bst cnt ef et ew B5 Q0 z hd) Bh (by decide) (by decide) (by decide)
    (by decide) (by decide) hlen hone (by omega) ?_ hE (by decide) ?_
  · intro k B w h
    exact ⟨rd_bfsE_setv h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) w, rd_bfsE_setv h _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) w⟩
  · intro k hk B hB hi hc ho
    obtain ⟨h1, h2⟩ := rd_bfs_edge cx Q0 z hd hz k hk B hB hi
    refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> rw [rd_run_v _ (by decide) _ _ (by decide)] <;> assumption

theorem rd_card_filter_range (NE : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range NE).filter P).card = ((List.range NE).filter (fun e => decide (P e))).length := by
  induction NE with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.filter_append]
    by_cases h : P k
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]; simp [h]
    · rw [if_neg h, ih]; simp [h]

def rdUnproc (NE : ℕ) (ef : ℕ → ℕ) (T : List ℕ) : Finset ℕ :=
  (Finset.range NE).filter (fun e => ef e ∉ T)

theorem rd_unproc_snoc (NE : ℕ) (ef : ℕ → ℕ) (T : List ℕ) (z : ℕ) (hz : z ∉ T) :
    (rdUnproc NE ef (T ++ [z])).card + (rdL NE ef z).length = (rdUnproc NE ef T).card := by
  have e1 : rdL NE ef z = (List.range NE).filter (fun e => decide (ef e = z)) := rfl
  rw [e1, ← rd_card_filter_range]
  unfold rdUnproc
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.mem_append,
      List.mem_singleton, not_or]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, by rw [h2]; exact hz⟩
    · rintro ⟨h1, h2⟩
      by_cases h : ef e = z
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl ⟨h1, h2, h⟩
  · rw [Finset.disjoint_left]
    rintro e h1 h2
    simp only [Finset.mem_filter, List.mem_append, List.mem_singleton, not_or] at h1 h2
    exact h1.2.2 h2.2

theorem rd_unproc_le (NE : ℕ) (ef : ℕ → ℕ) (T : List ℕ) : (rdUnproc NE ef T).card ≤ NE := by
  unfold rdUnproc
  exact (Finset.card_filter_le _ _).trans (by simp)

noncomputable def rdMu (n NE : ℕ) (ef : ℕ → ℕ) (B : ISt) : ℕ :=
  140 * (n - (B.v rdHd).toNat) +
    280 * (rdUnproc NE ef ((List.range (B.v rdHd).toNat).map (fun i => (B.a aTch i).toNat))).card

theorem rd_range_map_tch {Q : List ℕ} {B : ISt} (hd : ℕ) (hhd : hd ≤ Q.length)
    (htc : ∀ i (hi : i < Q.length), B.a aTch i = Q[i]) :
    (List.range hd).map (fun i => (B.a aTch i).toNat) = Q.take hd := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [htc i (by simp at h1; omega)]; simp

def rdBfsM (n NE : ℕ) (p cf bst cnt ef et ew : ℕ → ℕ) (B5 : ISt) (B : ISt) : Prop :=
  ∃ Q hd, rdBfsI n NE p cf bst cnt ef et ew B5 Q hd B ∧ B.v rdHd = hd ∧
    B.v rdLp = (hd : ℤ) - Q.length

theorem rd_qlen_le {n : ℕ} {Q : List ℕ} (hnd : Q.Nodup) (hQ : ∀ x ∈ Q, x < n) : Q.length ≤ n := by
  have hsub : Q.toFinset ⊆ Finset.range n := by
    intro x hx; simp only [List.mem_toFinset] at hx; simpa using hQ x hx
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this; simpa using this

theorem rd_bfs_step {K N n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt}
    (cx : RdBfsCtx K N n NE p cf ef et ew B5) (B : ISt)
    (hM : rdBfsM n NE p cf bst cnt ef et ew B5 B) (hc : B.v rdLp < 0) :
    ∃ k, IRuns K rdP5body B k (fun B' => rdBfsM n NE p cf bst cnt ef et ew B5 B' ∧
      rdMu n NE ef B' + k + 5 ≤ rdMu n NE ef B) := by
  obtain ⟨Q, hd, hI, hhd, hlp⟩ := hM
  have hI0 := hI
  obtain ⟨hF, htl, hnd, hQ, htc, hfin, hG, hpar, hgp, hhdl, hclo⟩ := hI
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  have hlt : hd < Q.length := by omega
  have hQn : Q.length ≤ n := rd_qlen_le hnd (fun x hx => (hQ x hx).1)
  set z := Q[hd] with hzdef
  have hzQ : z ∈ Q := List.getElem_mem hlt
  obtain ⟨hzn, hpz, hcz2⟩ := hQ z hzQ
  obtain ⟨hcz, hczn⟩ := cx.comp z hzn hpz
  obtain ⟨o1, o2, -⟩ := rd_csr_read' (A := B5) (st := aQS) (ord := aQA) cx.qs cx.qa z hzn
  have hcs := rd_cnt_succ NE ef z
  have hcm := rd_cnt_le NE ef (z + 1)
  set L := rdL NE ef z with hL
  have hBone : B.v vONE = 1 := by rw [hF.1 vONE (by decide)]; exact cx.vone
  have hBt : B.a aTch hd = z := htc hd hlt
  have hBc : B.a aComp z = cf z := by rw [hF.2.1 aComp (by decide)]; exact hcz
  have hBs0 : B.a aQS z = rdCnt NE ef z := by rw [hF.2.1 aQS (by decide)]; exact o1
  have hBs1 : B.a aQS (z + 1) = (rdCnt NE ef z : ℤ) + L.length := by
    rw [hF.2.1 aQS (by decide)]; exact o2
  have hz1 : ((z : ℤ) + 1).toNat = z + 1 := by omega
  have okh : rd_ok K rdP5head B := by
    simp only [rdP5head, seqs, rd_ok, rd_run]
    simp +decide [hhd, hBt, hBc, hBone, hz1, hBs0, hBs1]
    refine ⟨rd_win_nat cx.room (by omega), rd_abs_le (by omega) (by omega),
      rd_win_nat cx.room (by omega), rd_abs_le (by omega) (by omega), rd_win_nat cx.room (by omega),
      by exact_mod_cast rd_win_nat cx.room (i := z + 1) (by omega), by omega⟩
  set Bh := rd_run rdP5head B with hBhdef
  have hBh_a : Bh.a = B.a := by simp only [hBhdef, rdP5head, seqs, rd_run]; simp
  have hBh_v : ∀ x, x ∉ rd_wv rdP5head → Bh.v x = B.v x := fun x hx => rd_run_v _ (by decide) _ _ hx
  have hEh : rdBfsE n NE p cf bst cnt ef et ew B5 Q z hd 0 Bh := by
    refine ⟨Q, ⟨rd_fr_step _ hF (by decide) (by decide) (by decide),
      by rw [hBh_v _ (by decide)]; exact htl, hnd, hQ, fun i hi => by rw [hBh_a]; exact htc i hi,
      fun x hx => by rw [hBh_a]; exact hfin x hx, hG, fun x hx hb => by rw [hBh_a]; exact hpar x hx hb,
      fun x hx h => by rw [hBh_a]; exact hgp x hx h, hhdl, hclo⟩, List.prefix_refl _,
      fun e he => absurd he (by simp), hzQ, hnd.idxOf_getElem hd hlt, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hBhdef, rdP5head, seqs, rd_run] <;>
      simp +decide [hhd, hBt, hBc, hBone, hz1, hBs0, hBs1] <;> rfl
  have hin := rd_bfs_inner cx Q z hd hzn Bh hEh
  refine ⟨123 + ((L.length * (273 + 7) + 10) + (1 + 0)), ?_⟩
  unfold rdP5body
  refine IRuns.seqs_cons (c1 := 123) (P1 := (· = Bh)) (rd_runs_of_run okh (by decide) rfl) ?_
  intro B1 e1; subst B1
  refine IRuns.seqs_cons hin ?_
  intro Be hEe
  obtain ⟨Q', hI', hpre, hclz, -, -, -, -, -, -, hhd'⟩ := hEe
  obtain ⟨hF', htl', hnd', hQ', htc', hfin', hG', hpar', hgp', hhdl', hclo'⟩ := hI'
  have hQ'n : Q'.length ≤ n := rd_qlen_le hnd' (fun x hx => (hQ' x hx).1)
  have hQQ' : Q.length ≤ Q'.length := hpre.length_le
  have hz' : Q'[hd]'(by omega) = z := (hpre.getElem hlt).symm
  have htk : Q'.take hd = Q.take hd := by
    obtain ⟨t, ht⟩ := hpre; rw [← ht, List.take_append_of_le_length (by omega)]
  have htake' : Q'.take (hd + 1) = Q.take hd ++ [z] := by
    rw [rd_take_succ Q' hd (by omega), hz', htk]
  have hzT : z ∉ Q.take hd := by
    intro h
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_take] at hj
    rw [List.getElem_take] at hjz
    have := (hnd.getElem_inj_iff (hi := by omega) (hj := hlt)).mp hjz
    omega
  have hBeHd : Be.v rdHd = (hd : ℤ) + 1 := hhd'
  have habs : |Be.v rdHd - Be.v rdTl| ≤ K := by
    rw [hBeHd, htl', abs_le]; constructor <;> omega
  refine IRuns.seqs_cons (c1 := 1) (c2 := 0) (P1 := (· = Be.setv rdLp (Be.v rdHd - Be.v rdTl)))
    (IRuns.sub _ _ _ Be habs) ?_
  intro B' e; subst e
  refine (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ ⟨⟨Q', hd + 1, ⟨rd_Fr_setv hF' _ (by decide) _,
    by simp +decide [htl'], hnd', hQ', htc', hfin', hG', hpar', hgp', by omega, ?_⟩,
    by simp +decide [hBeHd], by simp +decide [hBeHd, htl']⟩, ?_⟩)
  · intro z' hz' e he h1 h2
    rw [htake'] at hz'
    rcases List.mem_append.mp hz' with h | h
    · rw [← htk] at h; exact hclo' z' h e he h1 h2
    · rw [List.mem_singleton.mp h] at h1 h2
      have heL : e ∈ L := by
        simp only [hL, rdL, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨he, h1⟩
      rw [List.take_length] at hclz
      exact hclz e heL h2
  · have hm1 : (List.range ((Be.setv rdLp (Be.v rdHd - Be.v rdTl)).v rdHd).toNat).map
        (fun i => ((Be.setv rdLp (Be.v rdHd - Be.v rdTl)).a aTch i).toNat) = Q.take hd ++ [z] := by
      simp +decide only [ISt.setv_v, ISt.setv_a, if_false, hBeHd]
      rw [show ((hd : ℤ) + 1).toNat = hd + 1 by omega, rd_range_map_tch (hd + 1) (by omega) htc',
        htake']
    have hm0 : (List.range (B.v rdHd).toNat).map (fun i => (B.a aTch i).toNat) = Q.take hd := by
      rw [hhd, Int.toNat_natCast, rd_range_map_tch hd hhdl htc]
    have hh1 : ((Be.setv rdLp (Be.v rdHd - Be.v rdTl)).v rdHd).toNat = hd + 1 := by
      simp +decide only [ISt.setv_v, if_false, hBeHd]; omega
    unfold rdMu
    rw [hm1, hm0, hh1, hhd, Int.toNat_natCast]
    have := rd_unproc_snoc NE ef (Q.take hd) z hzT
    rw [← hL] at this
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_bfsI_setv' {n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt} {Q : List ℕ} {hd : ℕ}
    {B : ISt} (h : rdBfsI n NE p cf bst cnt ef et ew B5 Q hd B) (x : Fin NV) (hx : x ∈ rdVars)
    (hxt : x ≠ rdTl) (w : ℤ) : rdBfsI n NE p cf bst cnt ef et ew B5 Q hd (B.setv x w) :=
  rd_bfsI_setv h x hx hxt w

theorem rd_p5c {K N n NE : ℕ} {p cf bst cnt ef et ew : ℕ → ℕ} {B5 : ISt}
    (cx : RdBfsCtx K N n NE p cf ef et ew B5) (Q0 : List ℕ)
    (hI0 : rdBfsI n NE p cf bst cnt ef et ew B5 Q0 0 B5) :
    IRuns K rdP5c B5 (2 + (1 + (140 * n + 280 * NE + 5 + 0)))
      (fun B => ∃ Q, rdBfsI n NE p cf bst cnt ef et ew B5 Q Q.length B) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  have hQ0 : Q0.length ≤ n := rd_qlen_le hI0.2.2.1 (fun x hx => (hI0.2.2.2.1 x hx).1)
  unfold rdP5c
  refine IRuns.seqs_cons (c1 := 2) (P1 := (· = B5.setv rdHd 0))
    ((IRuns.setc rdHd 0 B5 (by simp)).mono (by rw [cC_0]) (fun _ h => h)) ?_
  intro B1 e1; subst B1
  have htl : (B5.setv rdHd 0).v rdTl = Q0.length := by simp +decide [hI0.2.1]
  have habs : |(B5.setv rdHd 0).v rdHd - (B5.setv rdHd 0).v rdTl| ≤ K := by
    rw [htl]; simp; omega
  refine IRuns.seqs_cons (c1 := 1)
    (P1 := (· = (B5.setv rdHd 0).setv rdLp ((B5.setv rdHd 0).v rdHd - (B5.setv rdHd 0).v rdTl)))
    (IRuns.sub _ _ _ _ habs) ?_
  intro B2 e2; subst B2
  set B2 := (B5.setv rdHd 0).setv rdLp ((B5.setv rdHd 0).v rdHd - (B5.setv rdHd 0).v rdTl) with hB2
  have hM : rdBfsM n NE p cf bst cnt ef et ew B5 B2 :=
    ⟨Q0, 0, rd_bfsI_setv (rd_bfsI_setv hI0 _ (by decide) (by decide) _) _ (by decide) (by decide) _,
      by simp +decide [hB2], by simp +decide [hB2, hI0.2.1]⟩
  have hmu : rdMu n NE ef B2 ≤ 140 * n + 280 * NE := by
    unfold rdMu
    have := rd_unproc_le NE ef ((List.range (B2.v rdHd).toNat).map (fun i => (B2.a aTch i).toNat))
    have : n - (B2.v rdHd).toNat ≤ n := Nat.sub_le _ _
    omega
  have hloop := iloop_pot (K := K) rdLp rdP5body (rdBfsM n NE p cf bst cnt ef et ew B5) (rdMu n NE ef)
    (fun B hB hc => rd_bfs_step cx B hB hc) B2 hM
  refine IRuns.seqs_cons (c2 := 0) (hloop.mono (by omega) (fun _ h => h)) ?_
  intro B hB
  refine (IRuns.seqs_nil _).mono le_rfl (fun _ e => e ▸ ?_)
  obtain ⟨⟨Q, hd, hI, hhd, hlp⟩, hc⟩ := hB
  have hhdl := hI.2.2.2.2.2.2.2.2.2.1
  have : hd = Q.length := by omega
  subst this
  exact ⟨Q, hI⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rdHeavyDo (S : HS) : HS := seqs [.aget rdT aPart rdU,
  rdNe rdT rdU rdD .skip (seqs [.aget rdY aComp rdU, .aget rdT aX2 rdY, rdNe rdT rdU rdD .skip S])]

theorem rd_heavyDo {K : ℕ} (S : HS) (B : ISt) (k pk ck bk : ℕ) (hu : B.v rdU = k)
    (hP : B.a aPart k = pk) (hC : pk = k → B.a aComp k = ck ∧ B.a aX2 ck = bk)
    (wk : IWin K k) (habs1 : |(pk : ℤ) - k| ≤ K) (wc : pk = k → IWin K ck)
    (habs2 : pk = k → |(bk : ℤ) - k| ≤ K) :
    (¬ (pk = k ∧ bk = k) → rd_ok K (rdHeavyDo S) B ∧ (rd_run (rdHeavyDo S) B).a = B.a ∧
      ∀ x, x ≠ rdT → x ≠ rdD → x ≠ rdY → (rd_run (rdHeavyDo S) B).v x = B.v x) ∧
    (pk = k ∧ bk = k → ∃ C : ISt, C.a = B.a ∧ C.v rdY = ck ∧
      (∀ x, x ≠ rdT → x ≠ rdD → x ≠ rdY → C.v x = B.v x) ∧
      (rd_ok K (rdHeavyDo S) B ↔ rd_ok K S C) ∧ rd_run (rdHeavyDo S) B = rd_run S C) := by
  by_cases hp : pk = k
  · obtain ⟨hc, hb⟩ := hC hp
    have hp' : (pk : ℤ) = k := by exact_mod_cast hp
    by_cases hbk : bk = k
    · have hbk' : (bk : ℤ) = k := by exact_mod_cast hbk
      refine ⟨fun h => absurd ⟨hp, hbk⟩ h, fun _ => ?_⟩
      refine ⟨((((((B.setv rdT pk).setv rdD 0).setv rdY ck).setv rdT bk).setv rdD 0)), by simp,
        by simp +decide, fun x h1 h2 h3 => by simp [h1, h2, h3], ?_, ?_⟩
      · simp only [rdHeavyDo, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
          rd_run_ne rdT rdU rdD (by decide) (by decide)]
        simp +decide [hu, hP, hp', hc, hb, hbk', wk, wc hp]
      · simp only [rdHeavyDo, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)]
        simp +decide [hu, hP, hp', hc, hb, hbk']
    · have hbk' : (bk : ℤ) ≠ k := by exact_mod_cast hbk
      refine ⟨fun _ => ⟨?_, ?_, fun x h1 h2 h3 => ?_⟩, fun h => absurd h.2 hbk⟩
      · simp only [rdHeavyDo, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide),
          rd_run_ne rdT rdU rdD (by decide) (by decide)]
        simp +decide [hu, hP, hp', hc, hb, hbk', wk, wc hp]
        exact habs2 hp
      · simp only [rdHeavyDo, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)]
        simp +decide [hu, hP, hp', hc, hb, hbk']
      · simp only [rdHeavyDo, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)]
        simp +decide [hu, hP, hp', hc, hb, hbk', h1, h2, h3]
  · have hp' : (pk : ℤ) ≠ k := by exact_mod_cast hp
    refine ⟨fun _ => ⟨?_, ?_, fun x h1 h2 h3 => ?_⟩, fun h => absurd h.1 hp⟩
    · simp only [rdHeavyDo, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdU rdD (by decide) (by decide)]
      simp +decide [hu, hP, hp', wk]
      exact habs1
    · simp only [rdHeavyDo, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)]
      simp +decide [hu, hP, hp']
    · simp only [rdHeavyDo, seqs, rd_run, rd_run_ne rdT rdU rdD (by decide) (by decide)]
      simp +decide [hu, hP, hp', h1, h2]

structure RdClsCtx (K N n : ℕ) (p cf bst : ℕ → ℕ) (B0 : ISt) : Prop where
  room : Room K N
  hn : n + 1 ≤ N
  part : ∀ v < n, B0.a aPart v = p v
  pn : ∀ v < n, p v < n
  comp : ∀ v < n, p v = v → B0.a aComp v = cf v ∧ cf v < n ∧ B0.a aX2 (cf v) = bst (cf v) ∧
    bst (cf v) < n

theorem rd_cls_dispatch {K N n : ℕ} {p cf bst : ℕ → ℕ} {B0 : ISt} (cx : RdClsCtx K N n p cf bst B0)
    (as : List (Fin NA)) (has : aPart ∉ as ∧ aComp ∉ as ∧ aX2 ∉ as) (S : HS) (k : ℕ) (hk : k < n)
    (B : ISt) (hF : Fr rdVars as B0 B) (hu : B.v rdU = k) :
    (¬ (p k = k ∧ bst (cf k) = k) → rd_ok K (rdHeavyDo S) B ∧ (rd_run (rdHeavyDo S) B).a = B.a ∧
      ∀ x, x ≠ rdT → x ≠ rdD → x ≠ rdY → (rd_run (rdHeavyDo S) B).v x = B.v x) ∧
    (p k = k ∧ bst (cf k) = k → ∃ C : ISt, C.a = B.a ∧ C.v rdY = cf k ∧
      (∀ x, x ≠ rdT → x ≠ rdD → x ≠ rdY → C.v x = B.v x) ∧
      (rd_ok K (rdHeavyDo S) B ↔ rd_ok K S C) ∧ rd_run (rdHeavyDo S) B = rd_run S C) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  have hpk := cx.pn k hk
  by_cases hp : p k = k
  · obtain ⟨h1, h2, h3, h4⟩ := cx.comp k hk hp
    exact rd_heavyDo S B k (p k) (cf k) (bst (cf k)) hu
      (by rw [hF.2.1 aPart has.1]; exact cx.part k hk)
      (fun _ => ⟨by rw [hF.2.1 aComp has.2.1]; exact h1, by rw [hF.2.1 aX2 has.2.2]; exact h3⟩)
      (rd_win_nat cx.room (by omega)) (by rw [abs_le]; constructor <;> omega)
      (fun _ => rd_win_nat cx.room (by omega)) (fun _ => by rw [abs_le]; constructor <;> omega)
  · exact rd_heavyDo S B k (p k) (cf k) (bst (cf k)) hu (by rw [hF.2.1 aPart has.1]; exact cx.part k hk)
      (fun h => absurd h hp) (rd_win_nat cx.room (by omega)) (by rw [abs_le]; constructor <;> omega)
      (fun h => absurd h hp) (fun h => absurd h hp)

theorem rd_p6a {K N n : ℕ} {p cf bst : ℕ → ℕ} {B0 : ISt} (cx : RdClsCtx K N n p cf bst B0)
    (hn : B0.v vN = n) (hone : B0.v vONE = 1) :
    IRuns K rdP6a B0 (n * (146 + 7) + 10) (fun B => Fr rdVars [aFlag] B0 B ∧
      ∀ x < n, p x = x → bst (cf x) = x → B.a aFlag x = 0) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  refine rd_for rdU rdCU vN (rdHeavyDo (seqs [.setc rdT 0, .aset aFlag rdU rdT])) n 146
    (fun k B => Fr rdVars [aFlag] B0 B ∧ ∀ x < k, p x = x → bst (cf x) = x → B.a aFlag x = 0) B0
    (by decide) (by decide) (by decide) (by decide) (by decide) hn hone (by omega) ?_
    ⟨rd_Fr_refl _ _ _, fun x hx => absurd hx (Nat.not_lt_zero _)⟩ (by decide) ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · intro k hk B ⟨hF, hI⟩ hi hc ho
    have he : rd_noE (rdHeavyDo (seqs [.setc rdT 0, .aset aFlag rdU rdT])) = true := by decide
    have hFr := rd_fr_step _ hF he (by decide) (by decide)
    have hv : ∀ x, x ∉ rd_wv (rdHeavyDo (seqs [.setc rdT 0, .aset aFlag rdU rdT])) →
        (rd_run (rdHeavyDo (seqs [.setc rdT 0, .aset aFlag rdU rdT])) B).v x = B.v x :=
      fun x hx => rd_run_v _ he _ _ hx
    obtain ⟨d1, d2⟩ := rd_cls_dispatch cx [aFlag] (by decide) (seqs [.setc rdT 0, .aset aFlag rdU rdT])
      k hk B hF hi
    by_cases hh : p k = k ∧ bst (cf k) = k
    · obtain ⟨C, c1, c2, c3, c4, c5⟩ := d2 hh
      have cu : C.v rdU = k := by rw [c3 _ (by decide) (by decide) (by decide), hi]
      refine ⟨c4.mpr ?_, ⟨hFr, fun x hx hpx hbx => ?_⟩, by rw [hv _ (by decide), hi],
        by rw [hv _ (by decide), hc], by rw [hv _ (by decide), ho]⟩
      · simp only [seqs, rd_ok, rd_run]; simp +decide [cu, rd_win_nat cx.room (i := k) (by omega)]
      · rw [c5]; simp only [seqs, rd_run]; simp +decide [cu, c1]
        intro hxk; exact hI x (by omega) hpx hbx
    · obtain ⟨o1, o2, o3⟩ := d1 hh
      refine ⟨o1, ⟨hFr, fun x hx hpx hbx => ?_⟩, by rw [hv _ (by decide), hi],
        by rw [hv _ (by decide), hc], by rw [hv _ (by decide), ho]⟩
      rw [o2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
      · exact hI x h hpx hbx
      · subst h; exact absurd ⟨hpx, hbx⟩ hh

theorem rd_p7a {K N n : ℕ} {p cf bst : ℕ → ℕ} {B0 : ISt} (cx : RdClsCtx K N n p cf bst B0)
    (hn : B0.v vN = n) (hone : B0.v vONE = 1) :
    IRuns K rdP7a B0 (n * (174 + 7) + 10) (fun B => Fr rdVars [aCard] B0 B ∧
      ∀ x < n, p x = x → bst (cf x) = x → B.a aCard x = B0.a aPtr (cf x)) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  refine rd_for rdU rdCU vN (rdHeavyDo (seqs [.aget rdT aPtr rdY, .aset aCard rdU rdT])) n 174
    (fun k B => Fr rdVars [aCard] B0 B ∧ ∀ x < k, p x = x → bst (cf x) = x →
      B.a aCard x = B0.a aPtr (cf x)) B0
    (by decide) (by decide) (by decide) (by decide) (by decide) hn hone (by omega) ?_
    ⟨rd_Fr_refl _ _ _, fun x hx => absurd hx (Nat.not_lt_zero _)⟩ (by decide) ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · intro k hk B ⟨hF, hI⟩ hi hc ho
    have he : rd_noE (rdHeavyDo (seqs [.aget rdT aPtr rdY, .aset aCard rdU rdT])) = true := by decide
    have hFr := rd_fr_step _ hF he (by decide) (by decide)
    have hv : ∀ x, x ∉ rd_wv (rdHeavyDo (seqs [.aget rdT aPtr rdY, .aset aCard rdU rdT])) →
        (rd_run (rdHeavyDo (seqs [.aget rdT aPtr rdY, .aset aCard rdU rdT])) B).v x = B.v x :=
      fun x hx => rd_run_v _ he _ _ hx
    obtain ⟨d1, d2⟩ := rd_cls_dispatch cx [aCard] (by decide)
      (seqs [.aget rdT aPtr rdY, .aset aCard rdU rdT]) k hk B hF hi
    by_cases hh : p k = k ∧ bst (cf k) = k
    · obtain ⟨C, c1, c2, c3, c4, c5⟩ := d2 hh
      have cu : C.v rdU = k := by rw [c3 _ (by decide) (by decide) (by decide), hi]
      have hcn := (cx.comp k hk hh.1).2.1
      refine ⟨c4.mpr ?_, ⟨hFr, fun x hx hpx hbx => ?_⟩, by rw [hv _ (by decide), hi],
        by rw [hv _ (by decide), hc], by rw [hv _ (by decide), ho]⟩
      · simp only [seqs, rd_ok, rd_run]
        simp +decide [cu, c2, rd_win_nat cx.room (i := k) (by omega),
          rd_win_nat cx.room (i := cf k) (by omega)]
      · rw [c5]; simp only [seqs, rd_run]; simp +decide [cu, c1, c2]
        have hptr : B.a aPtr (cf k) = B0.a aPtr (cf k) := by rw [hF.2.1 aPtr (by decide)]
        by_cases hxk : x = k
        · subst hxk; simp [hptr]
        · simp [hxk]; exact hI x (by omega) hpx hbx
    · obtain ⟨o1, o2, o3⟩ := d1 hh
      refine ⟨o1, ⟨hFr, fun x hx hpx hbx => ?_⟩, by rw [hv _ (by decide), hi],
        by rw [hv _ (by decide), hc], by rw [hv _ (by decide), ho]⟩
      rw [o2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
      · exact hI x h hpx hbx
      · subst h; exact absurd ⟨hpx, hbx⟩ hh

def rdP7bbody : HS := seqs [.aget rdT aPO rdU, .aget rdT aComp rdT, .aget rdT aX2 rdT,
  .aset aPart rdU rdT]

theorem rd_p7b {K N n : ℕ} {p cf bst : ℕ → ℕ} {B0 : ISt} (cx : RdClsCtx K N n p cf bst B0)
    (hn : B0.v vN = n) (hone : B0.v vONE = 1) (hpo : ∀ v < n, B0.a aPO v = p v)
    (hpp : ∀ v < n, p (p v) = p v) :
    IRuns K rdP7b B0 (n * (120 + 7) + 10) (fun B => Fr rdVars [aPart] B0 B ∧
      ∀ v < n, B.a aPart v = bst (cf (p v))) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  refine rd_for rdU rdCU vN rdP7bbody n 120
    (fun k B => Fr rdVars [aPart] B0 B ∧ ∀ v < k, B.a aPart v = bst (cf (p v))) B0
    (by decide) (by decide) (by decide) (by decide) (by decide) hn hone (by omega) ?_
    ⟨rd_Fr_refl _ _ _, fun x hx => absurd hx (Nat.not_lt_zero _)⟩ (by decide) ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · intro k hk B ⟨hF, hI⟩ hi hc ho
    have hpk := cx.pn k hk
    obtain ⟨c1, c2, c3, c4⟩ := cx.comp (p k) hpk (hpp k hk)
    have hB1 : B.a aPO k = p k := by rw [hF.2.1 aPO (by decide)]; exact hpo k hk
    have hB2 : B.a aComp (p k) = cf (p k) := by rw [hF.2.1 aComp (by decide)]; exact c1
    have hB3 : B.a aX2 (cf (p k)) = bst (cf (p k)) := by rw [hF.2.1 aX2 (by decide)]; exact c3
    have he : rd_noE rdP7bbody = true := by decide
    have w1 : IWin K (k : ℤ) := rd_win_nat cx.room (by omega)
    have w2 : IWin K (p k : ℤ) := rd_win_nat cx.room (by omega)
    have w3 : IWin K (cf (p k) : ℤ) := rd_win_nat cx.room (by omega)
    refine ⟨?_, ⟨rd_fr_step _ hF he (by decide) (by decide), fun v hv => ?_⟩,
      by rw [rd_run_v _ he _ _ (by decide), hi], by rw [rd_run_v _ he _ _ (by decide), hc],
      by rw [rd_run_v _ he _ _ (by decide), ho]⟩
    · simp only [rdP7bbody, seqs, rd_ok, rd_run]
      simp +decide [hi, hB1, hB2, hB3, w1, w2, w3]
    · simp only [rdP7bbody, seqs, rd_run]
      simp +decide [hi, hB1, hB2, hB3]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · rw [if_neg (by omega)]; exact hI v hv
      · subst hv; simp

theorem rd_fl_succ (k : ℕ) (Q : ℕ → Prop) : (∃ e < k + 1, Q e) ↔ (∃ e < k, Q e) ∨ Q k := by
  constructor
  · rintro ⟨e, he, hq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | h
    · exact Or.inl ⟨e, h, hq⟩
    · subst h; exact Or.inr hq
  · rintro (⟨e, he, hq⟩ | hq)
    · exact ⟨e, by omega, hq⟩
    · exact ⟨k, by omega, hq⟩

def rdP6bbody : HS := seqs [.aget rdT aEF rdU, .aget rdT aComp rdT, .aget rdY aET rdU,
  .aget rdY aComp rdY, rdNe rdT rdY rdD (seqs [.aget rdY aX2 rdY, .setc rdT 1, .aset aFlag rdY rdT]) .skip]

theorem rd_p6b {K N n NE : ℕ} {p cf bst ef et : ℕ → ℕ} {B0 : ISt}
    (cx : RdClsCtx K N n p cf bst B0) (hNE : NE + 1 ≤ N)
    (hm : B0.v vNE = NE) (hone : B0.v vONE = 1)
    (hE : ∀ e < NE, B0.a aEF e = ef e ∧ B0.a aET e = et e ∧ ef e < n ∧ et e < n ∧
      p (ef e) = ef e ∧ p (et e) = et e)
    (h0 : ∀ x < n, p x = x → bst (cf x) = x → B0.a aFlag x = 0) :
    IRuns K rdP6b B0 (NE * (196 + 7) + 10) (fun B => Fr rdVars [aFlag] B0 B ∧
      ∀ x < n, p x = x → bst (cf x) = x →
        B.a aFlag x = if (∃ e < NE, cf (ef e) ≠ cf (et e) ∧ bst (cf (et e)) = x) then 1 else 0) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  refine rd_for rdU rdCU vNE rdP6bbody NE 196
    (fun k B => Fr rdVars [aFlag] B0 B ∧ ∀ x < n, p x = x → bst (cf x) = x →
      B.a aFlag x = if (∃ e < k, cf (ef e) ≠ cf (et e) ∧ bst (cf (et e)) = x) then 1 else 0) B0
    (by decide) (by decide) (by decide) (by decide) (by decide) hm hone (by omega) ?_
    ⟨rd_Fr_refl _ _ _, fun x hx h1 h2 => by rw [h0 x hx h1 h2]; simp⟩ (by decide) ?_
  · intro k B w ⟨h1, h2⟩
    exact ⟨⟨rd_Fr_setv h1 _ (by decide) w, h2⟩, ⟨rd_Fr_setv h1 _ (by decide) w, h2⟩⟩
  · intro k hk B ⟨hF, hI⟩ hi hc ho
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hE k hk
    obtain ⟨f1, f2, f3, f4⟩ := cx.comp (ef k) e3 e5
    obtain ⟨g1, g2, g3, g4⟩ := cx.comp (et k) e4 e6
    have hB1 : B.a aEF k = ef k := by rw [hF.2.1 aEF (by decide)]; exact e1
    have hB2 : B.a aET k = et k := by rw [hF.2.1 aET (by decide)]; exact e2
    have hB3 : B.a aComp (ef k) = cf (ef k) := by rw [hF.2.1 aComp (by decide)]; exact f1
    have hB4 : B.a aComp (et k) = cf (et k) := by rw [hF.2.1 aComp (by decide)]; exact g1
    have hB5 : B.a aX2 (cf (et k)) = bst (cf (et k)) := by rw [hF.2.1 aX2 (by decide)]; exact g3
    have he : rd_noE rdP6bbody = true := by decide
    have w1 : IWin K (k : ℤ) := rd_win_nat cx.room (by omega)
    have w2 : IWin K (ef k : ℤ) := rd_win_nat cx.room (by omega)
    have w3 : IWin K (et k : ℤ) := rd_win_nat cx.room (by omega)
    have w4 : IWin K (cf (et k) : ℤ) := rd_win_nat cx.room (by omega)
    have w5 : IWin K (bst (cf (et k)) : ℤ) := rd_win_nat cx.room (by omega)
    have hab : |((cf (ef k) : ℕ) : ℤ) - (cf (et k) : ℕ)| ≤ K := by
      rw [abs_le]; constructor <;> omega
    refine ⟨?_, ⟨rd_fr_step _ hF he (by decide) (by decide), fun x hx hpx hbx => ?_⟩,
      by rw [rd_run_v _ he _ _ (by decide), hi], by rw [rd_run_v _ he _ _ (by decide), hc],
      by rw [rd_run_v _ he _ _ (by decide), ho]⟩
    · simp only [rdP6bbody, seqs, rd_ok, rd_run, rd_ok_ne K rdT rdY rdD (by decide) (by decide),
        rd_run_ne rdT rdY rdD (by decide) (by decide)]
      by_cases hq : cf (ef k) = cf (et k)
      · have hq' : ((cf (ef k) : ℕ) : ℤ) = (cf (et k) : ℕ) := by exact_mod_cast hq
        simp +decide [hi, hB1, hB2, hB3, hB4, hB5, w1, w2, w3, w4, w5, hq', hab]
      · have hq' : ((cf (ef k) : ℕ) : ℤ) ≠ (cf (et k) : ℕ) := by exact_mod_cast hq
        simp +decide [hi, hB1, hB2, hB3, hB4, hB5, w1, w2, w3, w4, w5, hq', hab]
        omega
    · have hIx := hI x hx hpx hbx
      simp only [rd_fl_succ]
      simp only [rdP6bbody, seqs, rd_run, rd_run_ne rdT rdY rdD (by decide) (by decide)]
      by_cases hq : cf (ef k) = cf (et k)
      · have hq' : ((cf (ef k) : ℕ) : ℤ) = (cf (et k) : ℕ) := by exact_mod_cast hq
        simp +decide [hi, hB1, hB2, hB3, hB4, hB5, hq', hIx, hq]
      · have hq' : ((cf (ef k) : ℕ) : ℤ) ≠ (cf (et k) : ℕ) := by exact_mod_cast hq
        simp +decide [hi, hB1, hB2, hB3, hB4, hB5, hq', hq]
        by_cases hxb : x = bst (cf (et k))
        · subst hxb; simp
        · rw [if_neg hxb, hIx]; simp [Ne.symm hxb]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rdNS (p cf bst cnt : ℕ → ℕ) (fl : ℕ → ℤ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun u => p u = u ∧ bst (cf u) = u ∧ 2 ≤ cnt (cf u) ∧ fl u = 0)).card

theorem rd_ns_succ (p cf bst cnt : ℕ → ℕ) (fl : ℕ → ℤ) (k : ℕ) :
    rdNS p cf bst cnt fl (k + 1) = rdNS p cf bst cnt fl k +
      if (p k = k ∧ bst (cf k) = k ∧ 2 ≤ cnt (cf k) ∧ fl k = 0) then 1 else 0 := by
  unfold rdNS
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem rd_ns_le (p cf bst cnt : ℕ → ℕ) (fl : ℕ → ℤ) (k : ℕ) : rdNS p cf bst cnt fl k ≤ k := by
  unfold rdNS; exact (Finset.card_filter_le _ _).trans (by simp)

def rdP6cS : HS := seqs [.aget rdT aStk rdY, rdLt vONE rdT rdD
  (seqs [.aget rdT aFlag rdU, .setc rdW 0, rdNe rdT rdW rdD .skip (.add vNS vNS vONE)]) .skip]

theorem rd_p6c {K N n : ℕ} {p cf bst cnt : ℕ → ℕ} {B0 : ISt} (cx : RdClsCtx K N n p cf bst B0)
    (hn : B0.v vN = n) (hone : B0.v vONE = 1)
    (hstk : ∀ v < n, p v = v → B0.a aStk (cf v) = cnt (cf v) ∧ cnt (cf v) ≤ n)
    (hfl : ∀ x < n, p x = x → bst (cf x) = x → B0.a aFlag x = 0 ∨ B0.a aFlag x = 1) :
    IRuns K rdP6c B0 (2 + (n * (195 + 7) + 10 + 0)) (fun B => Fr rdVars [] B0 B ∧
      B.v vNS = (rdNS p cf bst cnt (B0.a aFlag) n : ℤ)) := by
  have hR := cx.room; unfold Room at hR
  have hN := cx.hn
  have hK : n + 1 ≤ K := by omega
  unfold rdP6c
  refine IRuns.seqs_cons (c1 := 2) (P1 := (· = B0.setv vNS 0))
    ((IRuns.setc vNS 0 B0 (by simp)).mono (by rw [cC_0]) (fun _ h => h)) ?_
  intro B e; subst e
  have hl := rd_for (K := K) rdU rdCU vN (rdHeavyDo rdP6cS) n 195
    (fun k B => Fr rdVars [] B0 B ∧ B.v vNS = (rdNS p cf bst cnt (B0.a aFlag) k : ℤ))
    (B0.setv vNS 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [hn]) (by simp +decide [hone]) hK
    (fun k B w ⟨h1, h2⟩ => ⟨⟨rd_Fr_setv h1 _ (by decide) w, by simp +decide [h2]⟩,
      ⟨rd_Fr_setv h1 _ (by decide) w, by simp +decide [h2]⟩⟩)
    ⟨rd_Fr_setv (rd_Fr_refl _ _ _) _ (by decide) _, by simp [rdNS]⟩ (by decide) ?_
  · refine IRuns.seqs_cons (c2 := 0) hl (fun B hB => (IRuns.seqs_nil _).mono (le_refl _) ?_)
    intro B' e; subst e; exact hB
  intro k hk B ⟨hF, hI⟩ hi hc ho
  have he : rd_noE (rdHeavyDo rdP6cS) = true := by decide
  have hv : ∀ x, x ∉ rd_wv (rdHeavyDo rdP6cS) → (rd_run (rdHeavyDo rdP6cS) B).v x = B.v x :=
    fun x hx => rd_run_v _ he _ _ hx
  have hNSk := rd_ns_le p cf bst cnt (B0.a aFlag) k
  obtain ⟨d1, d2⟩ := rd_cls_dispatch cx [] (by decide) rdP6cS k hk B hF hi
  refine ⟨?_, ⟨rd_fr_step _ hF he (by decide) (by decide), ?_⟩, by rw [hv _ (by decide), hi],
    by rw [hv _ (by decide), hc], by rw [hv _ (by decide), ho]⟩
  · by_cases hh : p k = k ∧ bst (cf k) = k
    · obtain ⟨C, c1, c2, c3, c4, c5⟩ := d2 hh
      refine c4.mpr ?_
      have cu : C.v rdU = k := by rw [c3 _ (by decide) (by decide) (by decide), hi]
      have co : C.v vONE = 1 := by rw [c3 _ (by decide) (by decide) (by decide), ho]
      have cn : C.v vNS = (rdNS p cf bst cnt (B0.a aFlag) k : ℤ) := by
        rw [c3 _ (by decide) (by decide) (by decide), hI]
      obtain ⟨s1, s2⟩ := hstk k hk hh.1
      have hcn := (cx.comp k hk hh.1).2.1
      have cs : C.a aStk (cf k) = cnt (cf k) := by rw [c1, hF.2.1 aStk (by decide)]; exact s1
      have cfl : C.a aFlag k = B0.a aFlag k := by rw [c1, hF.2.1 aFlag (by decide)]
      have wk : IWin K (k : ℤ) := rd_win_nat cx.room (by omega)
      have wc : IWin K (cf k : ℤ) := rd_win_nat cx.room (by omega)
      have hf := hfl k hk hh.1 hh.2
      simp only [rdP6cS, seqs, rd_ok, rd_run, rd_ok_lt, rd_run_lt,
        rd_ok_ne K rdT rdW rdD (by decide) (by decide)]
      simp +decide [cu, co, cn, cs, cfl, c2, wk, wc]
      refine ⟨by rw [abs_le]; constructor <;> omega, fun _ => ⟨?_, fun _ => ?_⟩⟩
      · rcases hf with hf | hf <;> rw [hf] <;> simp <;> omega
      · rw [abs_le]; constructor <;> omega
    · exact (d1 hh).1
  · rw [rd_ns_succ]
    by_cases hh : p k = k ∧ bst (cf k) = k
    · obtain ⟨C, c1, c2, c3, c4, c5⟩ := d2 hh
      have cu : C.v rdU = k := by rw [c3 _ (by decide) (by decide) (by decide), hi]
      have co : C.v vONE = 1 := by rw [c3 _ (by decide) (by decide) (by decide), ho]
      have cn : C.v vNS = (rdNS p cf bst cnt (B0.a aFlag) k : ℤ) := by
        rw [c3 _ (by decide) (by decide) (by decide), hI]
      obtain ⟨s1, s2⟩ := hstk k hk hh.1
      have cs : C.a aStk (cf k) = cnt (cf k) := by rw [c1, hF.2.1 aStk (by decide)]; exact s1
      have cfl : C.a aFlag k = B0.a aFlag k := by rw [c1, hF.2.1 aFlag (by decide)]
      rw [c5]
      simp only [rdP6cS, seqs, rd_run, rd_run_lt, rd_run_ne rdT rdW rdD (by decide) (by decide)]
      by_cases h2 : 2 ≤ cnt (cf k)
      · have h2' : (1 : ℤ) < cnt (cf k) := by omega
        by_cases h3 : B0.a aFlag k = 0
        · simp +decide [cu, co, cn, cs, cfl, c2, h2', h3, hh, h2]
        · simp +decide [cu, co, cn, cs, cfl, c2, h2', h3, hh, h2]
      · have h2' : ¬ (1 : ℤ) < cnt (cf k) := by omega
        simp +decide [cu, co, cn, cs, cfl, c2, h2', hh, h2]
    · obtain ⟨o1, o2, o3⟩ := d1 hh
      rw [o3 _ (by decide) (by decide) (by decide), hI, if_neg (fun h => hh ⟨h.1, h.2.1⟩)]
      simp

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rdEr (NE : ℕ) (ef et : ℕ → ℕ) (x y : ℕ) : Prop := ∃ i < NE, ef i = x ∧ et i = y

structure RdMath (n m NE : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (p ef et ew cf bst cnt : ℕ → ℕ) :
    Prop where
  rep : RepMap n p
  hH : ∀ j < m, H j < n
  thr0 : ∀ w, thr w → 0 < w
  edge : ∀ e < NE, ef e = p (ew e) ∧ ew e < n ∧ IsRep n p (et e) ∧ et e ≠ p (ew e) ∧
    thr (wsum m T H Cp p (ew e) (et e))
  edge' : ∀ u y, u < n → IsRep n p y → y ≠ p u → thr (wsum m T H Cp p u y) →
    ∃ e < NE, ew e = u ∧ et e = y
  cfn : ∀ x, IsRep n p x → cf x < n
  cfE : ∀ x y, IsRep n p x → IsRep n p y → (cf x = cf y ↔
    Relation.ReflTransGen (rdEr NE ef et) x y ∧ Relation.ReflTransGen (rdEr NE ef et) y x)
  best : ∀ c < n, (rdSeen p cf n c).Nonempty → rdBest (bcard n p) (rdSeen p cf n c) (bst c)
  cnt : ∀ c < n, cnt c = (rdSeen p cf n c).card

section

variable {n m NE : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p ef et ew cf bst cnt : ℕ → ℕ}

theorem rd_wsum_pos {u y : ℕ} (h : 0 < wsum m T H Cp p u y) : ∃ j < m, T j = u ∧ p (H j) = y := by
  by_contra hc
  push_neg at hc
  have : wsum m T H Cp p u y = 0 := by
    unfold wsum
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hc j (Finset.mem_range.mp hj) h1 h2
  omega

theorem rd_rep_p (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {v : ℕ} (hv : v < n) :
    IsRep n p (p v) := ⟨(M.rep v hv).1, (M.rep v hv).2⟩

theorem rd_qe_iff (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) (x y : ℕ) :
    QE n m T H Cp thr p x y ↔ rdEr NE ef et x y := by
  constructor
  · rintro ⟨hxy, u, hu, hpu, ht⟩
    obtain ⟨j, hj, -, hjy⟩ := rd_wsum_pos (M.thr0 _ ht)
    have hy : IsRep n p y := by rw [← hjy]; exact rd_rep_p M (M.hH j hj)
    obtain ⟨e, he, h1, h2⟩ := M.edge' u y hu hy (by rw [hpu]; exact Ne.symm hxy) ht
    exact ⟨e, he, by rw [(M.edge e he).1, h1, hpu], h2⟩
  · rintro ⟨e, he, rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := M.edge e he
    exact ⟨by rw [h1]; exact Ne.symm h4, ew e, h2, h1.symm, h5⟩

theorem rd_mr_iff (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) (x y : ℕ) :
    MR n m T H Cp thr p x y ↔
      Relation.ReflTransGen (rdEr NE ef et) x y ∧ Relation.ReflTransGen (rdEr NE ef et) y x := by
  have : QE n m T H Cp thr p = rdEr NE ef et := by
    funext x y; exact propext (rd_qe_iff M x y)
  unfold MR; rw [this]

theorem rd_cf_iff (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x y : ℕ}
    (hx : IsRep n p x) (hy : IsRep n p y) : cf x = cf y ↔ MR n m T H Cp thr p x y := by
  rw [rd_mr_iff M]; exact M.cfE x y hx hy

theorem rd_seen_mem (c y : ℕ) : y ∈ rdSeen p cf n c ↔ IsRep n p y ∧ cf y = c := by
  simp [rdSeen, IsRep, and_assoc]

theorem rd_bst_best (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x : ℕ} (hx : IsRep n p x) :
    rdBest (bcard n p) (rdSeen p cf n (cf x)) (bst (cf x)) :=
  M.best (cf x) (M.cfn x hx) ⟨x, (rd_seen_mem _ _).2 ⟨hx, rfl⟩⟩

theorem rd_bst_rep (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x : ℕ} (hx : IsRep n p x) :
    IsRep n p (bst (cf x)) ∧ cf (bst (cf x)) = cf x :=
  (rd_seen_mem _ _).1 (rd_bst_best M hx).1

theorem rd_heavy_bst (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x : ℕ} (hx : IsRep n p x) :
    Heavy n m T H Cp thr p x (bst (cf x)) := by
  obtain ⟨hb, hcf⟩ := rd_bst_rep M hx
  refine ⟨hb, (rd_cf_iff M hx hb).1 hcf.symm, fun y hy hmr => ?_⟩
  exact (rd_bst_best M hx).2 y ((rd_seen_mem _ _).2 ⟨hy, ((rd_cf_iff M hx hy).2 hmr).symm⟩)

theorem rd_heavy_uniq (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x h : ℕ}
    (hx : IsRep n p x) (hH : Heavy n m T H Cp thr p x h) : h = bst (cf x) := by
  obtain ⟨hh, hmr, hmax⟩ := hH
  obtain ⟨hb, hcf⟩ := rd_bst_rep M hx
  have h1 := hmax (bst (cf x)) hb ((rd_cf_iff M hx hb).1 hcf.symm)
  have h2 := (rd_bst_best M hx).2 h ((rd_seen_mem _ _).2 ⟨hh, ((rd_cf_iff M hx hh).2 hmr).symm⟩)
  omega

theorem rd_fix (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x : ℕ} (hx : x < n) :
    bst (cf (p x)) = x ↔ p x = x ∧ bst (cf x) = x := by
  constructor
  · intro h
    have hb := (rd_bst_rep M (rd_rep_p M hx)).1
    rw [h] at hb
    exact ⟨hb.2, by rwa [hb.2] at h⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem rd_repmap' (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) :
    RepMap n (fun v => bst (cf (p v))) := by
  intro v hv
  obtain ⟨hb, hcf⟩ := rd_bst_rep M (rd_rep_p M hv)
  refine ⟨hb.1, ?_⟩
  show bst (cf (p (bst (cf (p v))))) = bst (cf (p v))
  rw [hb.2, hcf]

theorem rd_mergemap (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) :
    MergeMap n m T H Cp thr p (fun v => bst (cf (p v))) :=
  fun v hv => rd_heavy_bst M (rd_rep_p M hv)

theorem rd_heavy_self (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {h : ℕ}
    (hh : IsRep n p h) : Heavy n m T H Cp thr p h h ↔ bst (cf h) = h := by
  constructor
  · intro hH; exact (rd_heavy_uniq M hh hH).symm
  · intro hb; have := rd_heavy_bst M hh; rwa [hb] at this

theorem rd_genuine (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {h : ℕ}
    (hh : IsRep n p h) : GenuineAt n m T H Cp thr p h ↔ 2 ≤ cnt (cf h) := by
  rw [M.cnt (cf h) (M.cfn h hh)]
  have hmem : h ∈ rdSeen p cf n (cf h) := (rd_seen_mem _ _).2 ⟨hh, rfl⟩
  constructor
  · rintro ⟨y, hy, hyh, hmr⟩
    have : 1 < (rdSeen p cf n (cf h)).card := Finset.one_lt_card.mpr
      ⟨y, (rd_seen_mem _ _).2 ⟨hy, ((rd_cf_iff M hh hy).2 hmr).symm⟩, h, hmem, hyh⟩
    omega
  · intro h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (rdSeen p cf n (cf h)).card by omega)
    have pick : ∀ y ∈ rdSeen p cf n (cf h), y ≠ h → GenuineAt n m T H Cp thr p h := by
      intro y hy hyh
      obtain ⟨hy1, hy2⟩ := (rd_seen_mem _ _).1 hy
      exact ⟨y, hy1, hyh, (rd_cf_iff M hh hy1).1 hy2.symm⟩
    by_cases hah : a = h
    · exact pick b hb (by rw [← hah]; exact Ne.symm hab)
    · exact pick a ha hah

theorem rd_source (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {h : ℕ}
    (hh : IsRep n p h) (hb : bst (cf h) = h) :
    SourceAt n m T H Cp thr p h ↔ ¬ ∃ e < NE, cf (ef e) ≠ cf (et e) ∧ bst (cf (et e)) = h := by
  constructor
  · rintro hs ⟨e, he, hne, hbe⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := M.edge e he
    have hy : IsRep n p (ef e) := by rw [h1]; exact rd_rep_p M h2
    have hz := rd_bst_rep M h3
    rw [hbe] at hz
    have hmz : MR n m T H Cp thr p h (et e) := (rd_cf_iff M hh h3).1 hz.2
    have hq : QE n m T H Cp thr p (ef e) (et e) := (rd_qe_iff M _ _).2 ⟨e, he, rfl, rfl⟩
    have hmy := (rd_cf_iff M hh hy).2 (hs _ _ hy h3 hmz hq)
    exact hne (hmy.symm.trans hz.2)
  · intro hno y z hy hz hmz hq
    obtain ⟨e, he, rfl, rfl⟩ := (rd_qe_iff M _ _).1 hq
    have hcz := (rd_cf_iff M hh hz).2 hmz
    by_cases hc : cf (ef e) = cf (et e)
    · exact (rd_cf_iff M hh hy).1 (hcz.trans hc.symm)
    · exact absurd ⟨e, he, hc, by rw [← hcz, hb]⟩ hno

theorem rd_newsrc_card (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) (fl : ℕ → ℤ)
    (hfl : ∀ x < n, p x = x → bst (cf x) = x →
      (fl x = 0 ↔ ¬ ∃ e < NE, cf (ef e) ≠ cf (et e) ∧ bst (cf (et e)) = x)) :
    (newSrc n m T H Cp thr p).card = rdNS p cf bst cnt fl n := by
  classical
  unfold newSrc rdNS
  congr 1
  apply Finset.filter_congr
  intro u hu
  have hun := Finset.mem_range.mp hu
  constructor
  · rintro ⟨hr, hH, hg, hs⟩
    have hb := (rd_heavy_self M hr).1 hH
    exact ⟨hr.2, hb, (rd_genuine M hr).1 hg, (hfl u hun hr.2 hb).2 ((rd_source M hr hb).1 hs)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hr : IsRep n p u := ⟨hun, h1⟩
    exact ⟨hr, (rd_heavy_self M hr).2 h2, (rd_genuine M hr).2 h3,
      (rd_source M hr h2).2 ((hfl u hun h1 h2).1 h4)⟩

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section

variable {n m NE : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p ef et ew cf bst cnt : ℕ → ℕ}

theorem rd_hsum (n : ℕ) (p : ℕ → ℕ) (S : Finset ℕ) : ∑ y ∈ S, bcard n p y ≤ n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := p) (s := (Finset.range n).filter (fun v => p v ∈ S))
    (t := S) (fun v hv => (Finset.mem_filter.mp hv).2)
  have e : ∀ y ∈ S, bcard n p y =
      (((Finset.range n).filter (fun v => p v ∈ S)).filter (fun v => p v = y)).card := by
    intro y hy
    unfold bcard
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro v _
    constructor
    · intro h; exact ⟨by rw [h]; exact hy, h⟩
    · exact fun h => h.2
  rw [Finset.sum_congr rfl e, ← h]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem rd_bcard' (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {x : ℕ} (hx : x < n)
    (hfx : p x = x ∧ bst (cf x) = x) :
    bcard n (fun v => bst (cf (p v))) x = ∑ y ∈ rdSeen p cf n (cf x), bcard n p y := by
  have hxr : IsRep n p x := ⟨hx, hfx.1⟩
  have e1 : bcard n (fun v => bst (cf (p v))) x =
      ((Finset.range n).filter (fun v => cf (p v) = cf x)).card := by
    unfold bcard
    congr 1
    apply Finset.filter_congr
    intro v hv
    have hvr := rd_rep_p M (Finset.mem_range.mp hv)
    constructor
    · intro h
      have := (rd_bst_rep M hvr).2
      simp only at h; rw [h] at this; exact this.symm
    · intro h; show bst (cf (p v)) = x; rw [h, hfx.2]
  have h := Finset.card_eq_sum_card_fiberwise (f := p)
    (s := (Finset.range n).filter (fun v => cf (p v) = cf x)) (t := rdSeen p cf n (cf x))
    (fun v hv => by
      have hv' := Finset.mem_filter.mp hv
      exact (rd_seen_mem _ _).2 ⟨rd_rep_p M (Finset.mem_range.mp hv'.1), hv'.2⟩)
  rw [e1, h]
  apply Finset.sum_congr rfl
  intro y hy
  have hy' := (rd_seen_mem _ _).1 hy
  unfold bcard
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [h]; exact hy'.2, h⟩

theorem rd_count (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) :
    ((Finset.range n).filter (fun x => bst (cf (p x)) = x)).card +
      (newSrc n m T H Cp thr p).card ≤ ((Finset.range n).filter (fun x => p x = x)).card := by
  classical
  set R := (Finset.range n).filter (fun x => p x = x) with hR
  set Hv := (Finset.range n).filter (fun x => p x = x ∧ bst (cf x) = x) with hHv
  set G := (Finset.range n).filter (fun x => p x = x ∧ bst (cf x) = x ∧ 2 ≤ cnt (cf x)) with hG
  have e1 : (Finset.range n).filter (fun x => bst (cf (p x)) = x) = Hv := by
    apply Finset.filter_congr
    intro x hx; exact rd_fix M (Finset.mem_range.mp hx)
  have hsub : Hv ⊆ R := fun x hx => by
    simp only [hHv, hR, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
  have hNG : (newSrc n m T H Cp thr p).card ≤ G.card := by
    apply Finset.card_le_card
    intro x hx
    unfold newSrc at hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hxn, hr, hH, hg, -⟩ := hx
    have hb := (rd_heavy_self M hr).1 hH
    simp only [hG, Finset.mem_filter]
    exact ⟨hxn, hr.2, hb, (rd_genuine M hr).1 hg⟩

  have hGc : G.card ≤ (R \ Hv).card := by
    let f : ℕ → ℕ := fun h =>
      if hs : 1 < (rdSeen p cf n (cf h)).card then
        Classical.choose (Finset.exists_mem_ne hs h) else 0
    have hf : ∀ h ∈ G, f h ∈ rdSeen p cf n (cf h) ∧ f h ≠ h := by
      intro h hh
      simp only [hG, Finset.mem_filter] at hh
      have hs : 1 < (rdSeen p cf n (cf h)).card := by
        rw [← M.cnt (cf h) (M.cfn h ⟨Finset.mem_range.mp hh.1, hh.2.1⟩)]; omega
      simp only [f, dif_pos hs]
      exact Classical.choose_spec (Finset.exists_mem_ne hs h)
    apply Finset.card_le_card_of_injOn f
    · intro h hh
      obtain ⟨h1, h2⟩ := hf h hh
      obtain ⟨hy, hcy⟩ := (rd_seen_mem _ _).1 h1
      simp only [hG, Finset.coe_filter, Set.mem_ofPred_eq] at hh
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, hR, hHv, Finset.mem_filter,
        Finset.mem_range]
      refine ⟨⟨hy.1, hy.2⟩, fun hc => h2 ?_⟩
      rw [← hc.2.2, hcy, hh.2.2.1]
    · intro a ha b hb hab
      obtain ⟨a1, -⟩ := hf a ha
      obtain ⟨b1, -⟩ := hf b hb
      have ca := ((rd_seen_mem _ _).1 a1).2
      have cb := ((rd_seen_mem _ _).1 b1).2
      simp only [hG, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      rw [hab] at ca
      rw [← ha.2.2.1, ← hb.2.2.1, ← ca, cb]
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [e1]
  omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section

variable {n m NE : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p ef et ew cf bst cnt : ℕ → ℕ}

theorem rd_inQ (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {B5 B : ISt} {Q : List ℕ}
    (hI : rdBfsI n NE p cf bst cnt ef et ew B5 Q Q.length B) {x : ℕ} (hx : IsRep n p x)
    (hbx : bst (cf x) ≠ x) : x ∈ Q := by
  obtain ⟨-, -, -, -, -, -, hG, -, -, -, hcl⟩ := hI
  rw [List.take_length] at hcl
  obtain ⟨hh, hch⟩ := rd_bst_rep M hx
  set h := bst (cf x) with hhdef
  have h2 : 2 ≤ cnt (cf h) := by
    rw [hch, M.cnt (cf x) (M.cfn x hx)]
    have : 1 < (rdSeen p cf n (cf x)).card := Finset.one_lt_card.mpr
      ⟨x, (rd_seen_mem _ _).2 ⟨hx, rfl⟩, h, (rd_seen_mem _ _).2 ⟨hh, hch⟩, Ne.symm hbx⟩
    omega
  have hQh : h ∈ Q := hG h hh.1 ⟨hh.2, by rw [hch], h2⟩
  obtain ⟨hhx, hxh⟩ := (M.cfE h x hh hx).1 hch
  have key : ∀ w, Relation.ReflTransGen (rdEr NE ef et) h w →
      Relation.ReflTransGen (rdEr NE ef et) w x → w ∈ Q := by
    intro w hw
    induction hw with
    | refl => intro _; exact hQh
    | @tail b c hb hbc ih =>
      intro hcx
      obtain ⟨e, he, rfl, rfl⟩ := hbc
      have hbx : Relation.ReflTransGen (rdEr NE ef et) (ef e) x :=
        Relation.ReflTransGen.head ⟨e, he, rfl, rfl⟩ hcx
      have hbQ := ih hbx
      obtain ⟨e1, e2, e3, -, -⟩ := M.edge e he
      have hbr : IsRep n p (ef e) := by rw [e1]; exact rd_rep_p M e2
      have hxb : Relation.ReflTransGen (rdEr NE ef et) x (ef e) := hxh.trans hb
      have hxc : Relation.ReflTransGen (rdEr NE ef et) x (et e) :=
        hxb.tail ⟨e, he, rfl, rfl⟩
      have c1 := (M.cfE _ _ hbr hx).2 ⟨hbx, hxb⟩
      have c2 := (M.cfE _ _ e3 hx).2 ⟨hcx, hxc⟩
      exact hcl (ef e) hbQ e he rfl (c2.trans c1.symm)
  exact key x hhx Relation.ReflTransGen.refl

theorem rd_join (M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt) {B5 B : ISt} {Q : List ℕ}
    (hI : rdBfsI n NE p cf bst cnt ef et ew B5 Q Q.length B) :
    JoinParents n m T H Cp thr p (fun v => bst (cf (p v))) (B.a aGP) ∧
      ∀ x < n, ¬ (IsRep n p x ∧ bst (cf (p x)) ≠ x) → B.a aGP x = B5.a aGP x := by
  classical
  have hpar := hI.2.2.2.2.2.2.2.1
  have hun := hI.2.2.2.2.2.2.2.2.1
  have hmem := hI.2.2.2.1
  let P : ℕ → ℕ → Prop := fun x e => e < NE ∧ B.a aGP x = ew e ∧ et e = x ∧ ef e ∈ Q ∧
    Q.idxOf (ef e) < Q.idxOf x ∧ cf (ef e) = cf x
  let par : ℕ → ℕ := fun x => if h : ∃ e, P x e then ef (Classical.choose h) else 0
  refine ⟨⟨par, fun x => Q.idxOf x, fun x hx hpx => ?_⟩, fun x hx hn => ?_⟩
  · have hpx' : bst (cf x) ≠ x := by
      intro h; apply hpx; show bst (cf (p x)) = x; rw [hx.2, h]
    have hxQ := rd_inQ M hI hx hpx'
    obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := hpar x hxQ hpx'
    have hex : ∃ e, P x e := ⟨e, he, h1, h2, h3, h4, h5⟩
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Classical.choose_spec hex
    set e0 := Classical.choose hex
    have hp : par x = ef e0 := by simp only [par, dif_pos hex]; rfl
    obtain ⟨g1, g2, g3, g4, g5⟩ := M.edge e0 f1
    have hr : IsRep n p (ef e0) := by rw [g1]; exact rd_rep_p M g2
    refine ⟨ew e0, g2, f2, by rw [hp, g1], by rw [hp]; exact hr, ?_, ?_, ?_, Or.inr (by rw [hp]; exact f5),
      fun _ => by rw [hp]; exact f5⟩
    · rw [hp, g1, ← f3]; exact Ne.symm g4
    · rw [hp]; exact (rd_cf_iff M hx hr).1 f6.symm
    · rw [← f3]; exact g5
  · apply hun x hx
    by_cases hp : p x = x
    · right
      by_contra hb
      exact hn ⟨⟨hx, hp⟩, by rw [hp]; exact hb⟩
    · left
      intro hq; exact hp (hmem x hq).2.1

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def rd_wvA : HS → List (Fin NV)
  | .setc x _ => [x]
  | .mov x _ => [x]
  | .add x _ _ => [x]
  | .sub x _ _ => [x]
  | .mul x _ _ => [x]
  | .aget x _ _ => [x]
  | .eget x _ => [x]
  | .seq a b => rd_wvA a ++ rd_wvA b
  | .ite _ a b => rd_wvA a ++ rd_wvA b
  | .loop _ b => rd_wvA b
  | _ => []

def rd_waA : HS → List (Fin NA)
  | .aset t _ _ => [t]
  | .seq a b => rd_waA a ++ rd_waA b
  | .ite _ a b => rd_waA a ++ rd_waA b
  | .loop _ b => rd_waA b
  | _ => []

def rd_noEA : HS → Bool
  | .eset _ _ => false
  | .seq a b => rd_noEA a && rd_noEA b
  | .ite _ a b => rd_noEA a && rd_noEA b
  | .loop _ b => rd_noEA b
  | _ => true

theorem rd_exec_fr {K : ℕ} {s : HS} {A A' : ISt} {t : ℕ} (h : IExec K s A t A')
    (he : rd_noEA s = true) : Fr (rd_wvA s) (rd_waA s) A A' := by
  induction h with
  | skip A => exact rd_Fr_refl _ _ _
  | setc x c A _ => exact rd_Fr_setv1 x _ A
  | mov x y A => exact rd_Fr_setv1 x _ A
  | add x y z A _ => exact rd_Fr_setv1 x _ A
  | sub x y z A _ => exact rd_Fr_setv1 x _ A
  | mul x y z A _ => exact rd_Fr_setv1 x _ A
  | aget x t i A _ => exact rd_Fr_setv1 x _ A
  | aset t i y A _ =>
    refine ⟨fun _ _ => rfl, fun s hs => ?_, rfl⟩
    funext l
    show (A.seta t (A.v i).toNat (A.v y)).a s l = A.a s l
    simp only [ISt.seta_a]; rw [if_neg (fun e => hs (by simp [rd_waA, e.1]))]
  | eget x p A _ => exact rd_Fr_setv1 x _ A
  | eset p y A _ => simp [rd_noEA] at he
  | seq a b A A1 A2 t1 t2 _ _ iha ihb =>
    simp only [rd_noEA, Bool.and_eq_true] at he
    simp only [rd_wvA, rd_waA]
    exact rd_Fr_trans (rd_Fr_mono (iha he.1) (fun x hx => by simp [hx]) (fun x hx => by simp [hx]))
      (rd_Fr_mono (ihb he.2) (fun x hx => by simp [hx]) (fun x hx => by simp [hx]))
  | iteT c a b A A' t _ _ iha =>
    simp only [rd_noEA, Bool.and_eq_true] at he
    simp only [rd_wvA, rd_waA]
    exact rd_Fr_mono (iha he.1) (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
  | iteF c a b A A' t _ _ ihb =>
    simp only [rd_noEA, Bool.and_eq_true] at he
    simp only [rd_wvA, rd_waA]
    exact rd_Fr_mono (ihb he.2) (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
  | loopF c body A _ => exact rd_Fr_refl _ _ _
  | loopT c body A A1 A2 t1 t2 _ _ _ ihb ihr =>
    have h1 := ihb (by simpa [rd_noEA] using he)
    exact rd_Fr_trans (by simpa [rd_wvA, rd_waA] using h1) (ihr he)

theorem rd_keep {K : ℕ} {s : HS} {A : ISt} {c : ℕ} {P : ISt → Prop} (h : IRuns K s A c P)
    (he : rd_noEA s = true) : IRuns K s A c (fun B => P B ∧ Fr (rd_wvA s) (rd_waA s) A B) := by
  obtain ⟨t, A', hE, hP, ht⟩ := h
  exact ⟨t, A', hE, ⟨hP, rd_exec_fr hE he⟩, ht⟩

theorem rd_cls_fr {K N n : ℕ} {p cf bst : ℕ → ℕ} {B B' : ISt} (cx : RdClsCtx K N n p cf bst B)
    {vs : List (Fin NV)} {as : List (Fin NA)} (hF : Fr vs as B B')
    (has : aPart ∉ as ∧ aComp ∉ as ∧ aX2 ∉ as) : RdClsCtx K N n p cf bst B' :=
  ⟨cx.room, cx.hn, fun v hv => by rw [hF.2.1 aPart has.1]; exact cx.part v hv, cx.pn,
    fun v hv hp => by
      rw [hF.2.1 aComp has.2.1, hF.2.1 aX2 has.2.2]; exact cx.comp v hv hp⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

structure RdCtx2 (K n m NE : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (p ef et ew cf bst cnt : ℕ → ℕ)
    (B : ISt) : Prop where
  M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt
  cls : RdClsCtx K (8 * (n + m) + 16) n p cf bst B
  hNE : NE ≤ m
  vn : B.v vN = n
  vone : B.v vONE = 1
  vne : B.v vNE = NE
  edges : ∀ e < NE, B.a aEF e = ef e ∧ B.a aET e = et e
  stk : ∀ v < n, p v = v → B.a aStk (cf v) = cnt (cf v) ∧ cnt (cf v) ≤ n
  ptr : ∀ x < n, p x = x → B.a aPtr (cf x) = ∑ y ∈ rdSeen p cf n (cf x), (bcard n p y : ℤ)
  po : ∀ v < n, B.a aPO v = p v

def rdPost2 (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (p cf bst : ℕ → ℕ) (B B' : ISt) : Prop :=
  Fr rdVars [aFlag, aCard, aPart] B B' ∧ (∀ v < n, B'.a aPart v = bst (cf (p v))) ∧
    (∀ x < n, bst (cf (p x)) = x → B'.a aCard x = bcard n (fun v => bst (cf (p v))) x) ∧
    B'.v vNS = ((newSrc n m T H Cp thr p).card : ℤ) ∧
    (∀ x < n, bst (cf (p x)) = x → (B'.a aFlag x = 0 ∨ B'.a aFlag x = 1) ∧
      (B'.a aFlag x = 0 ↔ SourceAt n m T H Cp thr p x))

theorem rd_tail2 {K n m NE : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p ef et ew cf bst cnt : ℕ → ℕ}
    {B : ISt} (cx : RdCtx2 K n m NE T H Cp thr p ef et ew cf bst cnt B) :
    IRuns K (seqs [rdP6a, rdP6b, rdP6c, rdP7a, rdP7b]) B
      (n * (146 + 7) + 10 + (NE * (196 + 7) + 10 + ((2 + (n * (195 + 7) + 10 + 0)) +
        (n * (174 + 7) + 10 + (n * (120 + 7) + 10 + 0)))))
      (rdPost2 n m T H Cp thr p cf bst B) := by
  have M := cx.M
  have cls0 := cx.cls
  have hNE := cx.hNE
  refine IRuns.seqs_cons (rd_keep (rd_p6a cls0 cx.vn cx.vone) (by decide)) ?_
  rintro B1 ⟨⟨hF1, h1⟩, hK1⟩
  have cls1 := rd_cls_fr cls0 hF1 (by decide)
  have v1n : B1.v vN = n := by rw [hK1.1 _ (by decide)]; exact cx.vn
  have v1o : B1.v vONE = 1 := by rw [hK1.1 _ (by decide)]; exact cx.vone
  have v1e : B1.v vNE = NE := by rw [hK1.1 _ (by decide)]; exact cx.vne
  have hE : ∀ e < NE, B1.a aEF e = ef e ∧ B1.a aET e = et e ∧ ef e < n ∧ et e < n ∧
      p (ef e) = ef e ∧ p (et e) = et e := by
    intro e he
    obtain ⟨g1, g2, g3, -, -⟩ := M.edge e he
    have hr := rd_rep_p M g2
    rw [← g1] at hr
    exact ⟨by rw [hF1.2.1 aEF (by decide)]; exact (cx.edges e he).1,
      by rw [hF1.2.1 aET (by decide)]; exact (cx.edges e he).2, hr.1, g3.1, hr.2, g3.2⟩
  refine IRuns.seqs_cons (rd_keep (rd_p6b cls1 (by omega) v1e v1o hE h1) (by decide)) ?_
  rintro B2 ⟨⟨hF2, h2⟩, hK2⟩
  have cls2 := rd_cls_fr cls1 hF2 (by decide)
  have v2n : B2.v vN = n := by rw [hK2.1 _ (by decide)]; exact v1n
  have v2o : B2.v vONE = 1 := by rw [hK2.1 _ (by decide)]; exact v1o
  have hstk : ∀ v < n, p v = v → B2.a aStk (cf v) = cnt (cf v) ∧ cnt (cf v) ≤ n := by
    intro v hv hp
    rw [hF2.2.1 aStk (by decide), hF1.2.1 aStk (by decide)]; exact cx.stk v hv hp
  have hfl : ∀ x < n, p x = x → bst (cf x) = x → B2.a aFlag x = 0 ∨ B2.a aFlag x = 1 := by
    intro x hx h1 h2'; rw [h2 x hx h1 h2']; split_ifs <;> simp
  refine IRuns.seqs_cons (rd_keep (rd_p6c cls2 v2n v2o hstk hfl) (by decide)) ?_
  rintro B3 ⟨⟨hF3, h3⟩, hK3⟩
  have cls3 := rd_cls_fr cls2 hF3 (by decide)
  have v3n : B3.v vN = n := by rw [hK3.1 _ (by decide)]; exact v2n
  have v3o : B3.v vONE = 1 := by rw [hK3.1 _ (by decide)]; exact v2o
  refine IRuns.seqs_cons (rd_keep (rd_p7a cls3 v3n v3o) (by decide)) ?_
  rintro B4 ⟨⟨hF4, h4⟩, hK4⟩
  have cls4 := rd_cls_fr cls3 hF4 (by decide)
  have v4n : B4.v vN = n := by rw [hK4.1 _ (by decide)]; exact v3n
  have v4o : B4.v vONE = 1 := by rw [hK4.1 _ (by decide)]; exact v3o
  have hpo : ∀ v < n, B4.a aPO v = p v := by
    intro v hv
    rw [hF4.2.1 aPO (by decide), hF3.2.1 aPO (by decide), hF2.2.1 aPO (by decide),
      hF1.2.1 aPO (by decide)]; exact cx.po v hv
  refine IRuns.seqs_cons (c2 := 0) (rd_keep (rd_p7b cls4 v4n v4o hpo (fun v hv => (M.rep v hv).2))
    (by decide)) ?_
  rintro B5 ⟨⟨hF5, h5⟩, hK5⟩
  refine (IRuns.seqs_nil _).mono (le_refl _) ?_
  intro B' hB'
  rw [hB']
  have hflag : ∀ x, B5.a aFlag x = B2.a aFlag x := by
    intro x; rw [hF5.2.1 aFlag (by decide), hF4.2.1 aFlag (by decide), hF3.2.1 aFlag (by decide)]
  refine ⟨?_, h5, fun x hx hfx => ?_, ?_, fun x hx hfx => ?_⟩
  · refine rd_Fr_trans (rd_Fr_mono hF1 (by decide) (by decide)) (rd_Fr_trans
      (rd_Fr_mono hF2 (by decide) (by decide)) (rd_Fr_trans (rd_Fr_mono hF3 (by decide) (by decide))
      (rd_Fr_trans (rd_Fr_mono hF4 (by decide) (by decide)) (rd_Fr_mono hF5 (by decide) (by decide)))))
  · obtain ⟨hp, hb⟩ := (rd_fix M hx).1 hfx
    rw [hF5.2.1 aCard (by decide), h4 x hx hp hb, hF3.2.1 aPtr (by decide), hF2.2.1 aPtr (by decide),
      hF1.2.1 aPtr (by decide), cx.ptr x hx hp, rd_bcard' M hx ⟨hp, hb⟩]
    push_cast; rfl
  · rw [hK5.1 _ (by decide), hK4.1 _ (by decide), h3]
    congr 1
    refine (rd_newsrc_card M (B2.a aFlag) (fun x hx hp hb => ?_)).symm
    rw [h2 x hx hp hb]; split_ifs with h <;> simp [h]
  · obtain ⟨hp, hb⟩ := (rd_fix M hx).1 hfx
    rw [hflag, h2 x hx hp hb, rd_source M ⟨hx, hp⟩ hb]
    split_ifs with h <;> simp [h]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

structure RdCtx1 (K n m NE : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (p ef et ew : ℕ → ℕ)
    (B : ISt) : Prop where
  room : Room K (8 * (n + m) + 16)
  hNE : NE ≤ m
  vn : B.v vN = n
  vone : B.v vONE = 1
  vne : B.v vNE = NE
  part : ∀ v < n, B.a aPart v = p v
  card : ∀ x < n, p x = x → B.a aCard x = bcard n p x
  po : ∀ v < n, B.a aPO v = p v
  edges : ∀ e < NE, B.a aEF e = ef e ∧ B.a aET e = et e ∧ B.a aEW e = ew e
  qs : ∀ c ≤ n, B.a aQS c = ((rdCnt NE ef c : ℕ) : ℤ)
  qa : ∀ c < n, (List.range' (B.a aQS c).toNat ((B.a aQS (c + 1)).toNat - (B.a aQS c).toNat)).map
      (fun j => (B.a aQA j).toNat) = rdL NE ef c
  rep : RepMap n p
  hH : ∀ j < m, H j < n
  thr0 : ∀ w, thr w → 0 < w
  edge : ∀ e < NE, ef e = p (ew e) ∧ ew e < n ∧ IsRep n p (et e) ∧ et e ≠ p (ew e) ∧
    thr (wsum m T H Cp p (ew e) (et e))
  edge' : ∀ u y, u < n → IsRep n p y → y ≠ p u → thr (wsum m T H Cp p u y) →
    ∃ e < NE, ew e = u ∧ et e = y
  comp : ∀ x < n, p x = x → ∃ c : ℕ, B.a aComp x = c ∧ c < n
  compE : ∀ x y, IsRep n p x → IsRep n p y → (B.a aComp x = B.a aComp y ↔
    Relation.ReflTransGen (rdEr NE ef et) x y ∧ Relation.ReflTransGen (rdEr NE ef et) y x)

def rdTailArrs : List (Fin NA) := [aCol, aX2, aStk, aPtr, aFin, aTch, aGP, aFlag, aCard, aPart]

def rdPostT (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (p : ℕ → ℕ) (Bs B : ISt) : Prop :=
  Fr rdVars rdTailArrs Bs B ∧ ∃ p' : ℕ → ℕ, RepMap n p' ∧ MergeMap n m T H Cp thr p p' ∧
    (∀ v < n, B.a aPart v = p' v) ∧ (∀ x < n, p' x = x → B.a aCard x = bcard n p' x) ∧
    JoinParents n m T H Cp thr p p' (B.a aGP) ∧
    (∀ x < n, ¬ (IsRep n p x ∧ p' x ≠ x) → B.a aGP x = Bs.a aGP x) ∧
    B.v vNS = ((newSrc n m T H Cp thr p).card : ℤ) ∧
    ((Finset.range n).filter (fun x => p' x = x)).card + (newSrc n m T H Cp thr p).card ≤
      ((Finset.range n).filter (fun x => p x = x)).card ∧
    (∀ x < n, p' x = x → (B.a aFlag x = 0 ∨ B.a aFlag x = 1) ∧
      (B.a aFlag x = 0 ↔ SourceAt n m T H Cp thr p x))

theorem rd_tail1 {K n m NE : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p ef et ew : ℕ → ℕ}
    {Bs : ISt} (cx : RdCtx1 K n m NE T H Cp thr p ef et ew Bs) :
    IRuns K (seqs [rdP4a, rdP4b, rdP5a, rdP5b, rdP5c, rdP6a, rdP6b, rdP6c, rdP7a, rdP7b]) Bs
      (2000 * (n + m + 1)) (rdPostT n m T H Cp thr p Bs) := by
  have room := cx.room
  have hNE := cx.hNE
  have hR := room; unfold Room at hR
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℕ, cf = fun x => (Bs.a aComp x).toNat := ⟨_, rfl⟩
  have hcomp : ∀ x < n, p x = x → Bs.a aComp x = (cf x : ℤ) ∧ cf x < n := by
    intro x hx hp
    obtain ⟨c, h1, h2⟩ := cx.comp x hx hp
    have : cf x = c := by rw [hcf]; simp [h1]
    rw [this]; exact ⟨h1, h2⟩
  refine IRuns.mono (c := (n * 39 + 10) + ((n * (388 + 7) + 10) + ((n * 39 + 10) +
    ((2 + (n * (215 + 7) + 10 + 0)) + ((2 + (1 + (140 * n + 280 * NE + 5 + 0))) +
    (n * (146 + 7) + 10 + (NE * (196 + 7) + 10 + ((2 + (n * (195 + 7) + 10 + 0)) +
    (n * (174 + 7) + 10 + (n * (120 + 7) + 10 + 0)))))))))) ?_ (by omega) (fun _ h => h)
  · refine IRuns.seqs_cons (rd_keep (rd_clear aCol Bs room cx.vn cx.vone) (by decide)) ?_
    rintro B1 ⟨⟨hF1, h1⟩, hK1⟩
    have v1n : B1.v vN = n := by rw [hK1.1 _ (by decide)]; exact cx.vn
    have v1o : B1.v vONE = 1 := by rw [hK1.1 _ (by decide)]; exact cx.vone
    have hP4 := rd_p4b (K := K) (n := n) (m := m) p cf (bcard n p) B1 room v1n v1o
      (fun v hv => by rw [hF1.2.1 aPart (by decide)]; exact cx.part v hv)
      (fun v hv => (cx.rep v hv).1)
      (fun v hv hp => ⟨by rw [hF1.2.1 aComp (by decide)]; exact (hcomp v hv hp).1, (hcomp v hv hp).2,
        by rw [hF1.2.1 aCard (by decide)]; exact cx.card v hv hp⟩)
      (fun _ _ c => rd_hsum n p _) h1
    refine IRuns.seqs_cons (rd_keep hP4 (by decide)) ?_
    rintro B2 ⟨hI4, hK2⟩
    have hF2 := hI4.1
    have v2n : B2.v vN = n := by rw [hK2.1 _ (by decide)]; exact v1n
    have v2o : B2.v vONE = 1 := by rw [hK2.1 _ (by decide)]; exact v1o
    obtain ⟨bst, hbst⟩ : ∃ bst : ℕ → ℕ, bst = fun c => (B2.a aX2 c).toNat := ⟨_, rfl⟩
    obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℕ → ℕ, cnt = fun c => (rdSeen p cf n c).card := ⟨_, rfl⟩
    have hbest : ∀ c < n, (rdSeen p cf n c).Nonempty →
        B2.a aX2 c = (bst c : ℤ) ∧ rdBest (bcard n p) (rdSeen p cf n c) (bst c) ∧
        B2.a aStk c = (cnt c : ℤ) ∧ B2.a aPtr c = ∑ y ∈ rdSeen p cf n c, (bcard n p y : ℤ) := by
      intro c hc hne
      obtain ⟨⟨h, hx, hb⟩, hs, hp⟩ := (hI4.2 c hc).2 hne
      refine ⟨?_, ?_, by rw [hs, hcnt], by rw [hp]; push_cast; rfl⟩
      · rw [hbst]; simp [hx]
      · rw [hbst]; simp only [hx, Int.toNat_natCast]; exact hb
    have M : RdMath n m NE T H Cp thr p ef et ew cf bst cnt :=
      { rep := cx.rep, hH := cx.hH, thr0 := cx.thr0, edge := cx.edge, edge' := cx.edge',
        cfn := fun x hx => (hcomp x hx.1 hx.2).2,
        cfE := fun x y hx hy => by
          rw [← cx.compE x y hx hy, (hcomp x hx.1 hx.2).1, (hcomp y hy.1 hy.2).1]
          exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩,
        best := fun c hc hne => (hbest c hc hne).2.1,
        cnt := fun c _ => by rw [hcnt] }
    have hseen : ∀ v < n, p v = v → v ∈ rdSeen p cf n (cf v) := fun v hv hp => by
      simp [rdSeen, hv, hp]
    have hrepf : ∀ v < n, p v = v → B2.a aX2 (cf v) = (bst (cf v) : ℤ) ∧ bst (cf v) < n ∧
        B2.a aStk (cf v) = (cnt (cf v) : ℤ) ∧ cnt (cf v) ≤ n ∧
        B2.a aPtr (cf v) = ∑ y ∈ rdSeen p cf n (cf v), (bcard n p y : ℤ) := by
      intro v hv hp
      obtain ⟨a1, a2, a3, a4⟩ := hbest (cf v) (hcomp v hv hp).2 ⟨v, hseen v hv hp⟩
      refine ⟨a1, ?_, a3, ?_, a4⟩
      · have := a2.1; simp only [rdSeen, Finset.mem_filter, Finset.mem_range] at this; exact this.1
      · rw [hcnt]; exact (Finset.card_filter_le _ _).trans (by simp)

    refine IRuns.seqs_cons (rd_keep (rd_clear aFin B2 room v2n v2o) (by decide)) ?_
    rintro B3 ⟨⟨hF3, h3⟩, hK3⟩
    have v3n : B3.v vN = n := by rw [hK3.1 _ (by decide)]; exact v2n
    have v3o : B3.v vONE = 1 := by rw [hK3.1 _ (by decide)]; exact v2o
    have a3 : ∀ t, t ∉ [aCol, aX2, aStk, aPtr, aFin] → B3.a t = Bs.a t := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      rw [hF3.2.1 t (by simp [ht.2.2.2.2]), hF2.2.1 t (by simp [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1]),
        hF1.2.1 t (by simp [ht.1])]

    have hP5 := rd_p5b (K := K) (n := n) (m := m) p cf bst cnt B3 room v3n v3o
      (fun v hv => by rw [a3 aPart (by decide)]; exact cx.part v hv) (fun v hv => (cx.rep v hv).1)
      (fun v hv hp => by
        obtain ⟨b1, b2, b3, b4, -⟩ := hrepf v hv hp
        exact ⟨by rw [a3 aComp (by decide)]; exact (hcomp v hv hp).1, (hcomp v hv hp).2,
          by rw [hF3.2.1 aX2 (by decide)]; exact b1, by rw [hF3.2.1 aStk (by decide)]; exact b3, b2, b4⟩)
      h3
    refine IRuns.seqs_cons (rd_keep hP5 (by decide)) ?_
    rintro B4 ⟨⟨hF4, h4tl, h4tch, h4fin⟩, hK4⟩
    have v4o : B4.v vONE = 1 := by rw [hK4.1 _ (by decide)]; exact v3o
    have a4 : ∀ t, t ∉ [aCol, aX2, aStk, aPtr, aFin, aTch] → B4.a t = Bs.a t := by
      intro t ht
      rw [hF4.2.1 t (fun h => ht (by simp only [List.mem_cons, List.not_mem_nil] at h ⊢; tauto)),
        a3 t (fun h => ht (by simp only [List.mem_cons, List.not_mem_nil] at h ⊢; tauto))]
    have bcx : RdBfsCtx K (8 * (n + m) + 16) n NE p cf ef et ew B4 := by
      refine ⟨room, by omega, v4o, fun c hc => by rw [a4 aQS (by decide)]; exact cx.qs c hc,
        fun c hc => by rw [a4 aQS (by decide), a4 aQA (by decide)]; exact cx.qa c hc,
        fun e he => ?_, fun x hx hp => ⟨by rw [a4 aComp (by decide)]; exact (hcomp x hx hp).1,
          (hcomp x hx hp).2⟩⟩
      obtain ⟨g1, g2, g3, -, -⟩ := cx.edge e he
      exact ⟨by rw [a4 aET (by decide)]; exact (cx.edges e he).2.1,
        by rw [a4 aEW (by decide)]; exact (cx.edges e he).2.2, by rw [g1]; exact (cx.rep _ g2).1,
        g3.1, g3.2⟩
    have hI0 : rdBfsI n NE p cf bst cnt ef et ew B4 (rdQ0 p cf bst cnt n) 0 B4 := by
      refine ⟨rd_Fr_refl _ _ _, h4tl, List.nodup_range.filter _, fun x hx => ?_, h4tch, h4fin,
        fun x hx hg => (rd_q0_mem p cf bst cnt n x).2 ⟨hx, hg⟩,
        fun x hx hb => absurd ((rd_q0_mem p cf bst cnt n x).1 hx).2.2.1 hb, fun _ _ _ => rfl,
        Nat.zero_le _, by simp⟩
      obtain ⟨h1, h2, -, h4⟩ := (rd_q0_mem p cf bst cnt n x).1 hx
      exact ⟨h1, h2, h4⟩

    refine IRuns.seqs_cons (rd_keep (rd_p5c bcx _ hI0) (by decide)) ?_
    rintro B5 ⟨⟨Q, hQ⟩, hK5⟩
    have hF5 := hQ.1
    have b5 : ∀ t, t ∉ [aFin, aTch, aGP] → B5.a t = B2.a t := by
      intro t ht
      rw [hF5.2.1 t ht, hF4.2.1 t (fun h => ht (by simp only [List.mem_cons, List.not_mem_nil] at h ⊢; tauto)),
        hF3.2.1 t (fun h => ht (by simp only [List.mem_cons, List.not_mem_nil] at h ⊢; tauto))]
    have a5 : ∀ t, t ∉ [aCol, aX2, aStk, aPtr, aFin, aTch, aGP] → B5.a t = Bs.a t := by
      intro t ht
      rw [hF5.2.1 t (fun h => ht (by simp only [List.mem_cons, List.not_mem_nil] at h ⊢; tauto)),
        a4 t (fun h => ht (by simp only [List.mem_cons, List.not_mem_nil] at h ⊢; tauto))]
    have vv : ∀ x, x ∈ [vN, vONE, vNE] → B5.v x = Bs.v x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
      · rw [hK5.1 _ (by decide), hK4.1 _ (by decide), hK3.1 _ (by decide), hK2.1 _ (by decide),
          hK1.1 _ (by decide)]
    have cx2 : RdCtx2 K n m NE T H Cp thr p ef et ew cf bst cnt B5 := by
      refine ⟨M, ⟨room, by omega, fun v hv => by rw [a5 aPart (by decide)]; exact cx.part v hv,
        fun v hv => (cx.rep v hv).1, fun v hv hp => ?_⟩, hNE,
        by rw [vv _ (by simp)]; exact cx.vn, by rw [vv _ (by simp)]; exact cx.vone,
        by rw [vv _ (by simp)]; exact cx.vne,
        fun e he => ⟨by rw [a5 aEF (by decide)]; exact (cx.edges e he).1,
          by rw [a5 aET (by decide)]; exact (cx.edges e he).2.1⟩,
        fun v hv hp => ⟨by rw [b5 aStk (by decide)]; exact (hrepf v hv hp).2.2.1,
          (hrepf v hv hp).2.2.2.1⟩,
        fun x hx hp => by rw [b5 aPtr (by decide)]; exact (hrepf x hx hp).2.2.2.2,
        fun v hv => by rw [a5 aPO (by decide)]; exact cx.po v hv⟩
      exact ⟨by rw [a5 aComp (by decide)]; exact (hcomp v hv hp).1, (hcomp v hv hp).2,
        by rw [b5 aX2 (by decide)]; exact (hrepf v hv hp).1, (hrepf v hv hp).2.1⟩
    refine (rd_tail2 cx2).mono (le_refl _) ?_
    rintro B' ⟨hF6, hpart, hcard, hns, hflag⟩
    have hgp6 : B'.a aGP = B5.a aGP := hF6.2.1 aGP (by decide)
    refine ⟨?_, fun v => bst (cf (p v)), rd_repmap' M, rd_mergemap M, hpart, hcard, ?_, ?_, hns,
      rd_count M, hflag⟩
    · exact rd_Fr_trans (rd_Fr_mono hF1 (fun x hx => hx) (by decide)) (rd_Fr_trans
        (rd_Fr_mono hF2 (fun x hx => hx) (by decide)) (rd_Fr_trans
        (rd_Fr_mono hF3 (fun x hx => hx) (by decide)) (rd_Fr_trans
        (rd_Fr_mono hF4 (fun x hx => hx) (by decide)) (rd_Fr_trans
        (rd_Fr_mono hF5 (fun x hx => hx) (by decide)) (rd_Fr_mono hF6 (fun x hx => hx) (by decide))))))
    · rw [hgp6]; exact (rd_join M hQ).1
    · intro x hx hn
      rw [hgp6, (rd_join M hQ).2 x hx hn, a4 aGP (by decide)]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_records {n m : ℕ} {T H Cp p : ℕ → ℕ} {R : List (ℕ × ℕ)} {B : ISt}
    (hRA : rdRecArr m T H Cp p R B) (hRn : R.Nodup)
    (hRm : ∀ u y, (u, y) ∈ R ↔ u < n ∧ IsRep n p y ∧ y ≠ p u ∧ 0 < wsum m T H Cp p u y) :
    RecordsOK n m T H Cp p R.length (fun i => (B.a aRU i).toNat) (fun i => (B.a aRC i).toNat)
      (fun i => (B.a aRW i).toNat) ∧
    ∀ i < R.length, 0 ≤ B.a aRU i ∧ 0 ≤ B.a aRC i ∧ 0 ≤ B.a aRW i := by
  have hmap : (List.range R.length).map (fun i => ((B.a aRU i).toNat, (B.a aRC i).toNat)) = R := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨a1, a2, -⟩ := hRA i h2
    rw [a1, a2]; simp
  refine ⟨⟨by rw [hmap]; exact hRn, fun i hi => ?_, fun u y => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hRA i hi
    simp only [a1, a2, a3, Int.toNat_natCast]
  · rw [← hRm u y, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨a1, a2, -⟩ := hRA i hi
      refine ⟨i, hi, ?_, ?_⟩ <;> simp [a1, a2, he]
    · rintro ⟨i, hi, h1, h2⟩
      obtain ⟨a1, a2, -⟩ := hRA i hi
      refine ⟨i, hi, ?_⟩
      simp only [a1, a2, Int.toNat_natCast] at h1 h2
      rw [← h1, ← h2]
  · obtain ⟨a1, a2, a3⟩ := hRA i hi
    rw [a1, a2, a3]; simp

def rdEW (E : List (ℕ × ℕ)) (i : ℕ) : ℕ := (E.getD i (0, 0)).1
def rdET (E : List (ℕ × ℕ)) (i : ℕ) : ℕ := (E.getD i (0, 0)).2
def rdEF (p : ℕ → ℕ) (E : List (ℕ × ℕ)) (i : ℕ) : ℕ := p (rdEW E i)

theorem rd_edges {n m : ℕ} {T H Cp p : ℕ → ℕ} {thr : ℕ → Prop} {E : List (ℕ × ℕ)} {B : ISt}
    (hEA : rdEdgArr p E B)
    (hEm : ∀ u y, (u, y) ∈ E ↔ u < n ∧ IsRep n p y ∧ y ≠ p u ∧ thr (wsum m T H Cp p u y)) :
    (∀ e < E.length, B.a aEF e = rdEF p E e ∧ B.a aET e = rdET E e ∧ B.a aEW e = rdEW E e) ∧
    (∀ e < E.length, rdEF p E e = p (rdEW E e) ∧ rdEW E e < n ∧ IsRep n p (rdET E e) ∧
      rdET E e ≠ p (rdEW E e) ∧ thr (wsum m T H Cp p (rdEW E e) (rdET E e))) ∧
    (∀ u y, u < n → IsRep n p y → y ≠ p u → thr (wsum m T H Cp p u y) →
      ∃ e < E.length, rdEW E e = u ∧ rdET E e = y) := by
  have hg : ∀ e (he : e < E.length), E.getD e (0, 0) = E[e] := fun e he => by
    rw [List.getD_eq_getElem _ _ he]
  refine ⟨fun e he => ?_, fun e he => ?_, fun u y hu hy hyu ht => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hEA e he
    simp only [rdEF, rdET, rdEW, hg e he]; exact ⟨a1, a2, a3⟩
  · have hm : (E[e].1, E[e].2) ∈ E := by simp
    obtain ⟨h1, h2, h3, h4⟩ := (hEm _ _).1 hm
    simp only [rdEF, rdET, rdEW, hg e he]; exact ⟨trivial, h1, h2, h3, h4⟩
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((hEm u y).2 ⟨hu, hy, hyu, ht⟩)
    exact ⟨i, hi, by rw [rdEW, hg i hi, he], by rw [rdET, hg i hi, he]⟩

theorem rd_thr0 (LN LD d : ℕ) : ∀ w, thrOf LN LD d w → 0 < w := by
  intro w hw
  unfold thrOf at hw
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; simp at hw; omega
  · exact h

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem rd_r1ctx {K n m d LN LD : ℕ} {T H Cp p : ℕ → ℕ} {A B1 : ISt}
    (hA : ArcsIn A n m d LN LD T H Cp) (hRR : RoundRoom K n m d LN LD Cp) (hrep : RepMap n p)
    (hpart : ∀ v < n, A.a aPart v = p v) (hF1 : Fr rdVars [aPO, aX1] A B1) :
    RdR1Ctx K n m d LN LD T H Cp p B1 := by
  have big := hRR.2
  have hS : (∑ j ∈ Finset.range m, Cp j) + 1 ≤ (n + 1) * ((∑ j ∈ Finset.range m, Cp j) + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by rw [hF1.1 vN (by decide)]; exact hA.vn, by rw [hF1.1 vONE (by decide)]; exact hA.vone,
    by rw [hF1.1 vTH (by decide)]; exact hA.vth, by rw [hF1.1 vLN (by decide)]; exact hA.vln,
    fun j hj => ?_, fun c hc => by rw [hF1.2.1 aOS (by decide)]; exact hA.csr.1 c hc,
    fun c hc => by rw [hF1.2.1 aOS (by decide), hF1.2.1 aOA (by decide)]; exact hA.csr.2 c hc,
    fun v hv => by rw [hF1.2.1 aPart (by decide)]; exact hpart v hv, hrep, hRR.1, by omega⟩
  obtain ⟨-, a2, a3, a4, a5⟩ := hA.arcs j hj
  exact ⟨by rw [hF1.2.1 aH (by decide)]; exact a2, by rw [hF1.2.1 aC (by decide)]; exact a3, a4, a5⟩

def rdFrontArrs : List (Fin NA) :=
  [aPO, aX1, aTch, aAcc, aRU, aRC, aRW, aEF, aET, aEW, aQS, aQA, aTmp, aRS, aRA, aComp, aCol, aStk,
    aPtr, aFin]

theorem rd_sv8 : ∀ x ∈ scratchV 8, x ∈ rdVars := by decide
theorem rd_sccv : ∀ x ∈ (scratchV 20).filter (fun x => 8 ≤ x.val), x ∈ rdVars := by decide

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem round_ok (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (scc : HS)
    (hc : CSRSpec csr) (hs : SCCSpec scc) : RoundSpec (roundProg csr scc) := by
  intro K n m d LN LD T H Cp A p hA hRR hd hn1 hrep hpart hcard
  have room := hRR.1
  unfold roundProg
  refine IRuns.mono (c := (n * 99 + 10) + ((121 * n + 607 * m + 20) + (500 * (m + n + 1) +
    (500 * (m + n + 1) + (5000 * (n + m + 1) + 2000 * (n + m + 1)))))) ?_ (by omega) (fun _ h => h)

  refine IRuns.seqs_cons (rd_p0 (K := K) (n := n) (m := m) A p room hA.vn hA.vone hpart) ?_
  rintro B1 ⟨hF1, h1⟩

  refine IRuns.seqs_cons (rd_p1 (rd_r1ctx hA hRR hrep hpart hF1) (fun j hj => (hA.arcs j hj).2.2.2.1)
    (fun y hy => (h1 y hy).2)) ?_
  rintro B2 ⟨hF2, R, E, hNR, hNE, hRA, hEA, hRn, hRl, hEl, hRm, hEm, -⟩
  obtain ⟨eA, eM, eM'⟩ := rd_edges (thr := thrOf LN LD d) hEA hEm
  have hNEm : E.length ≤ m := hEl.trans (rd_cnt_le m T n)
  have v2n : B2.v vN = n := by rw [hF2.1 vN (by decide), hF1.1 vN (by decide)]; exact hA.vn
  have v2o : B2.v vONE = 1 := by rw [hF2.1 vONE (by decide), hF1.1 vONE (by decide)]; exact hA.vone
  have hefn : ∀ i < E.length, rdEF p E i < n := fun i hi => by
    rw [(eM i hi).1]; exact (hrep _ (eM i hi).2.1).1

  refine IRuns.seqs_cons ((hc K aEF aQS aQA aTmp vNE vN (by decide) (by decide) (by decide) B2 E.length
    n (rdEF p E) hNE v2n v2o (fun i hi => ⟨(eA i hi).1, hefn i hi⟩)
    (rd_room_mono room (by omega))).mono (by omega) (fun _ h => h)) ?_
  rintro B3 ⟨hF3, q1, q2⟩
  have v3n : B3.v vN = n := by rw [hF3.1 vN (by decide)]; exact v2n
  have v3o : B3.v vONE = 1 := by rw [hF3.1 vONE (by decide)]; exact v2o
  have v3e : B3.v vNE = E.length := by rw [hF3.1 vNE (by decide)]; exact hNE

  refine IRuns.seqs_cons ((hc K aET aRS aRA aTmp vNE vN (by decide) (by decide) (by decide) B3 E.length
    n (rdET E) v3e v3n v3o
    (fun i hi => ⟨by rw [hF3.2.1 aET (by decide)]; exact (eA i hi).2.1, (eM i hi).2.2.1.1⟩)
    (rd_room_mono room (by omega))).mono (by omega) (fun _ h => h)) ?_
  rintro B4 ⟨hF4, r1, r2⟩
  have v4n : B4.v vN = n := by rw [hF4.1 vN (by decide)]; exact v3n
  have v4o : B4.v vONE = 1 := by rw [hF4.1 vONE (by decide)]; exact v3o
  have v4e : B4.v vNE = E.length := by rw [hF4.1 vNE (by decide)]; exact v3e

  refine IRuns.seqs_cons ((hs K n E.length B4 (fun x => p x = x) (rdEF p E) (rdET E) v4n v4e v4o
    (rd_room_mono room (by omega))
    (fun x hx => by
      rw [hF4.2.1 aPart (by decide), hF3.2.1 aPart (by decide), hF2.2.1 aPart (by decide),
        hF1.2.1 aPart (by decide), hpart x hx]; exact Nat.cast_inj)
    (fun i hi => ⟨by rw [hF4.2.1 aEF (by decide), hF3.2.1 aEF (by decide)]; exact (eA i hi).1,
      by rw [hF4.2.1 aET (by decide), hF3.2.1 aET (by decide)]; exact (eA i hi).2.1, hefn i hi,
      (eM i hi).2.2.1.1, by show p (rdEF p E i) = rdEF p E i; rw [(eM i hi).1]; exact (hrep _ (eM i hi).2.1).2,
      (eM i hi).2.2.1.2⟩)
    (fun c hc => by rw [hF4.2.1 aQS (by decide)]; exact q1 c hc)
    (fun c hc => by rw [hF4.2.1 aQS (by decide), hF4.2.1 aQA (by decide)]; exact q2 c hc)
    r1 r2).mono (by omega) (fun _ h => h)) ?_
  rintro B5 ⟨hF5, hS⟩
  have hF25 : Fr rdVars [aQS, aQA, aTmp, aRS, aRA, aComp, aCol, aStk, aPtr, aFin] B2 B5 :=
    rd_Fr_trans (rd_Fr_mono hF3 rd_sv8 (by decide)) (rd_Fr_trans (rd_Fr_mono hF4 rd_sv8 (by decide))
      (rd_Fr_mono hF5 rd_sccv (by decide)))
  have hF15 : Fr rdVars [aX1, aTch, aAcc, aRU, aRC, aRW, aEF, aET, aEW, aQS, aQA, aTmp, aRS, aRA,
      aComp, aCol, aStk, aPtr, aFin] B1 B5 :=
    rd_Fr_trans (rd_Fr_mono hF2 (fun x hx => hx) (by decide)) (rd_Fr_mono hF25 (fun x hx => hx) (by decide))
  have hFA5 : Fr rdVars rdFrontArrs A B5 :=
    rd_Fr_trans (rd_Fr_mono hF1 (fun x hx => hx) (by decide)) (rd_Fr_mono hF15 (fun x hx => hx) (by decide))
  have cx1 : RdCtx1 K n m E.length T H Cp (thrOf LN LD d) p (rdEF p E) (rdET E) (rdEW E) B5 :=
    { room := room, hNE := hNEm,
      vn := by rw [hFA5.1 vN (by decide)]; exact hA.vn,
      vone := by rw [hFA5.1 vONE (by decide)]; exact hA.vone,
      vne := by rw [hF5.1 vNE (by decide)]; exact v4e,
      part := fun v hv => by rw [hFA5.2.1 aPart (by decide)]; exact hpart v hv,
      card := fun x hx hp => by rw [hFA5.2.1 aCard (by decide)]; exact hcard x hx hp,
      po := fun v hv => by rw [hF15.2.1 aPO (by decide)]; exact (h1 v hv).1,
      edges := fun e he => by
        rw [hF25.2.1 aEF (by decide), hF25.2.1 aET (by decide), hF25.2.1 aEW (by decide)]; exact eA e he,
      qs := fun c hc => by rw [hF5.2.1 aQS (by decide), hF4.2.1 aQS (by decide)]; exact q1 c hc,
      qa := fun c hc => by
        rw [hF5.2.1 aQS (by decide), hF4.2.1 aQS (by decide), hF5.2.1 aQA (by decide),
          hF4.2.1 aQA (by decide)]; exact q2 c hc,
      rep := hrep, hH := fun j hj => (hA.arcs j hj).2.2.2.2, thr0 := rd_thr0 LN LD d,
      edge := eM, edge' := eM',
      comp := fun x hx hp => by
        obtain ⟨⟨c, c1, c2, -⟩, -⟩ := hS x hx hp
        exact ⟨c, c1, c2⟩,
      compE := fun x y hx hy => (hS x hx.1 hx.2).2 y hy.1 hy.2 }
  refine (rd_keep (rd_tail1 cx1) (by decide)).mono (le_refl _) ?_
  rintro B ⟨⟨hFT, p', hRM, hMM, hPart, hCard, hJ, hGP, hNS, hCnt, hFl⟩, hKT⟩
  have eRU : B.a aRU = B2.a aRU := by rw [hFT.2.1 aRU (by decide), hF25.2.1 aRU (by decide)]
  have eRC : B.a aRC = B2.a aRC := by rw [hFT.2.1 aRC (by decide), hF25.2.1 aRC (by decide)]
  have eRW : B.a aRW = B2.a aRW := by rw [hFT.2.1 aRW (by decide), hF25.2.1 aRW (by decide)]
  obtain ⟨hrec, hnn⟩ := rd_records hRA hRn hRm
  refine ⟨rd_Fr_trans (rd_Fr_mono hFA5 (fun x hx => hx) (by decide))
      (rd_Fr_mono hFT (fun x hx => hx) (by decide)), p', hRM, hMM, hPart, fun v hv => ?_, hCard, hJ,
    fun x hx hn => ?_, hNS, hCnt, ⟨R.length, ?_, hRl.trans (rd_cnt_le m T n), ?_, ?_⟩, hFl⟩
  · rw [hFT.2.1 aPO (by decide), hF15.2.1 aPO (by decide)]; exact (h1 v hv).1
  · rw [hGP x hx hn, hFA5.2.1 aGP (by decide)]
  · rw [hKT.1 vNR (by decide), hF5.1 vNR (by decide), hF4.1 vNR (by decide), hF3.1 vNR (by decide)]
    exact hNR
  · rw [eRU, eRC, eRW]; exact hrec
  · rw [eRU, eRC, eRW]; exact hnn

end ChenCapacityTerminals.Exact.HV

end


