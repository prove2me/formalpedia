-- Prove2me | Definitions.hex_e3.hex_2a.Def_LinearSetReconciliation327_Main_ZR_PhC3
-- name    : LinearSetReconciliation327_Main_ZR_PhC3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:55:24.616768+00:00
-- url     : https://prove2.me/theorems/e32a9bd2-ff2a-52a6-b1a1-9b9b57153a0e
-- title:
--   Theorem 6.5 library chunk PhC3
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_98.hex_40.Def_LinearSetReconciliation327_Main_ZR_PhC2

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
section PhOut
theorem pco_listAt_congr {m m' : ℕ → ℕ} {b k : ℕ} (h : ∀ j < k, m (b + j) = m' (b + j)) :
    listAt m b k = listAt m' b k := by
  unfold listAt; exact List.map_congr_left (fun j hj => h j (List.mem_range.1 hj))
theorem pco_count_snoc (l : List ℕ) (u v : ℕ) :
    (l ++ [u]).count v = l.count v + if u = v then 1 else 0 := by
  rw [List.count_append]; by_cases h : u = v <;> simp [h]
theorem pco_count_nodup (l : List ℕ) (hl : l.Nodup) (v : ℕ) :
    l.count v = if v ∈ l then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem hl h
  · exact List.count_eq_zero_of_not_mem h
theorem pco_xor1 (b : ℕ) (hb : b ≤ 1) : b ^^^ 1 = 1 - b := by
  interval_cases b <;> rfl
def pcoStep (st : List ℕ × (ℕ → ℕ)) (u : ℕ) : List ℕ × (ℕ → ℕ) :=
  if st.2 u ≠ 0 then (st.1 ++ [u], Function.update st.2 u 0) else st
def pcoRun (S : List ℕ) (g : ℕ → ℕ) (L : List ℕ) : List ℕ × (ℕ → ℕ) := L.foldl pcoStep (S, g)
theorem pco_run_snoc (S : List ℕ) (g : ℕ → ℕ) (L : List ℕ) (u : ℕ) :
    pcoRun S g (L ++ [u]) = pcoStep (pcoRun S g L) u := by
  simp [pcoRun, List.foldl_append]
theorem pco_run_append (S : List ℕ) (g : ℕ → ℕ) (L1 L2 : List ℕ) :
    pcoRun S g (L1 ++ L2) = pcoRun (pcoRun S g L1).1 (pcoRun S g L1).2 L2 := by
  simp [pcoRun, List.foldl_append]
theorem pco_run_spec (L : List ℕ) : ∀ (S0 : List ℕ) (g : ℕ → ℕ), ∃ S : List ℕ,
    (pcoRun S0 g L).1 = S0 ++ S ∧ S.Nodup ∧ S.length ≤ L.length ∧
    (∀ v, v ∈ S ↔ v ∈ L ∧ g v ≠ 0) ∧ ∀ v, (pcoRun S0 g L).2 v = if v ∈ L then 0 else g v := by
  induction L with
  | nil => intro S0 g; exact ⟨[], by simp [pcoRun], List.nodup_nil, by simp, by simp, by simp [pcoRun]⟩
  | cons u L ih =>
    intro S0 g
    by_cases hg : g u ≠ 0
    · have e : pcoRun S0 g (u :: L) = pcoRun (S0 ++ [u]) (Function.update g u 0) L := by
        simp only [pcoRun, List.foldl_cons, pcoStep, if_pos hg]
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := ih (S0 ++ [u]) (Function.update g u 0)
      refine ⟨u :: S, by rw [e, h1]; simp, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun hu => ?_, h2⟩
        have := ((h4 u).1 hu).2; simp at this
      · simp; omega
      · intro v
        rw [List.mem_cons, h4, List.mem_cons]
        by_cases hv : v = u
        · subst hv; simp [hg]
        · simp [hv]
      · intro v; rw [e, h5]
        by_cases hv : v = u
        · subst hv; simp
        · simp [hv]
    · have hg0 : g u = 0 := by simpa using hg
      have e : pcoRun S0 g (u :: L) = pcoRun S0 g L := by
        simp only [pcoRun, List.foldl_cons, pcoStep, if_neg hg]
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := ih S0 g
      refine ⟨S, by rw [e, h1], h2, by simp; omega, ?_, ?_⟩
      · intro v; rw [h4, List.mem_cons]
        by_cases hv : v = u
        · subst hv; simp [hg0]
        · simp [hv]
      · intro v; rw [e, h5]
        by_cases hv : v = u
        · subst hv; simp [hg0]
        · simp [hv]
theorem pco_parity (x xh : Finset ℕ) (LX LE : List ℕ) (hX : LX.Nodup) (hXm : ∀ v, v ∈ LX ↔ v ∈ xh)
    (hE : LE.Nodup) (hEm : ∀ v, v ∈ LE ↔ v ∈ symmDiff x xh) (v : ℕ) :
    (LX.count v % 2 + LE.count v) % 2 ≠ 0 ↔ v ∈ x := by
  simp only [pco_count_nodup LX hX, pco_count_nodup LE hE, hXm, hEm, Finset.mem_symmDiff]
  by_cases h1 : v ∈ x <;> by_cases h2 : v ∈ xh <;> simp [h1, h2]
theorem pco_tog {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : LenOK G) (h8 : 8 ≤ E.W)
    {m : ℕ → ℕ} {OB n base len : ℕ}
    (hV : E.det dVB + 4096 ≤ OB) (hOBn : OB + n < 2 ^ E.W)
    (h6 : m (E.det dVB + 6) = OB) (h10 : m (E.det dVB + 10) = base)
    (h11 : m (E.det dVB + 11) = len) (hbase : E.det dVB + 128 ≤ base) (hbl : base + len ≤ OB)
    (hL : ∀ i < len, m (base + i) < n) (hOBv : ∀ v < n, m (OB + v) ≤ 1)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ 100 * len + 100 →
      (∀ x, x ≠ E.det dVB + 7 → (x < OB ∨ OB + n ≤ x) → m' x = m x) →
      (∀ v < n, m' (OB + v) = (m (OB + v) + (listAt m base len).count v) % 2) → Q c m') :
    WP G progs E pcoTogLoop m Q := by
  have h256 := pco_256 h8
  have hVl : E.det dVB + 4096 < 2 ^ E.W := by omega
  have sc : ∀ (m2 : ℕ → ℕ) (k : ℕ), k < 4096 → (scalE k).eval E m2 = E.det dVB + k :=
    fun m2 k hk => pco_ev_scal h8 hVl hk
  have rd : ∀ (m2 : ℕ → ℕ) (k v : ℕ), k < 4096 → m2 (E.det dVB + k) = v → v < 2 ^ E.W →
      (pcRd k).eval E m2 = v := fun m2 k v hk h hv => by
    rw [pco_ev_rd h8 hVl hk (by rw [h]; exact hv), h]
  have hce : ∀ (m2 : ℕ → ℕ) (i : ℕ), m2 (E.det dVB + 7) = i → i ≤ len →
      m2 (E.det dVB + 11) = len → pcoCond.eval E m2 = if i < len then 1 else 0 :=
    fun m2 i h7 hi h11' => pc_ev_lt (rd m2 7 i (by norm_num) h7 (by omega))
      (rd m2 11 len (by norm_num) h11' (by omega)) (by omega)
  unfold pcoTogLoop
  refine wp_seq (pco_wp_st (by decide) (by decide) (sc m 7 (by norm_num)) (pc_ev_c (by omega)) ?_)
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun i m2 acc =>
    m2 (E.det dVB + 7) = i ∧ i ≤ len ∧ acc ≤ 100 * i ∧
    (∀ x, x ≠ E.det dVB + 7 → (x < OB ∨ OB + n ≤ x) → m2 x = m x) ∧
    (∀ v < n, m2 (OB + v) = (m (OB + v) + (listAt m base i).count v) % 2)
  refine wp_mono (pc_loop hG (by decide) len I
    (fun c m' => c ≤ 100 * len + 20 ∧
      (∀ x, x ≠ E.det dVB + 7 → (x < OB ∨ OB + n ≤ x) → m' x = m x) ∧
      (∀ v < n, m' (OB + v) = (m (OB + v) + (listAt m base len).count v) % 2)) ?_ ?_ ?_ 0 _ 0 ?_) ?_
  · rintro i m2 acc ⟨h7, hi, hacc, hfr, hv⟩ hc
    rw [hce m2 i h7 hi (by rw [hfr _ (by omega) (Or.inl (by omega))]; exact h11)] at hc
    have hil : i = len := by
      by_contra hne; rw [if_pos (by omega)] at hc; exact one_ne_zero hc
    subst hil
    refine ⟨?_, hfr, hv⟩
    simp only [pcoCond, pcRd, scalE, Ex.size]; omega
  · rintro i m2 acc ⟨h7, hi, hacc, hfr, hv⟩ hc
    rw [hce m2 i h7 hi (by rw [hfr _ (by omega) (Or.inl (by omega))]; exact h11)] at hc
    by_contra hne; rw [if_neg hne] at hc; exact hc rfl
  · rintro i m2 acc ⟨h7, hi, hacc, hfr, hv⟩ hc
    rw [hce m2 i h7 hi (by rw [hfr _ (by omega) (Or.inl (by omega))]; exact h11)] at hc
    have hil : i < len := by
      by_contra hne; rw [if_neg hne] at hc; exact hc rfl
    have hu := hL i hil
    obtain ⟨u, hu'⟩ : ∃ u, u = m (base + i) := ⟨_, rfl⟩
    rw [← hu'] at hu
    have hmu : m2 (base + i) = u := by rw [hfr _ (by omega) (Or.inl (by omega))]; exact hu'.symm
    have h6' : m2 (E.det dVB + 6) = OB := by rw [hfr _ (by omega) (Or.inl (by omega))]; exact h6
    have h10' : m2 (E.det dVB + 10) = base := by
      rw [hfr _ (by omega) (Or.inl (by omega))]; exact h10
    have hel : pcoElem.eval E m2 = u :=
      (pc_ev_m (pc_ev_add (rd m2 10 base (by norm_num) h10' (by omega))
        (rd m2 7 i (by norm_num) h7 (by omega)) (by omega)) (by rw [hmu]; omega)).trans hmu
    have hadr : pcoAddr.eval E m2 = OB + u :=
      pc_ev_add (rd m2 6 OB (by norm_num) h6' (by omega)) hel (by omega)
    have hb := hv u hu
    have hb1 : m2 (OB + u) ≤ 1 := by rw [hb]; omega
    unfold pcoTogBody pcoInc
    refine wp_seq (pco_wp_st (by decide) (by decide) hadr
      (pc_ev_bxor (pc_ev_m hadr (by omega)) (pc_ev_c (by omega))
        (by rw [pco_xor1 _ hb1]; omega)) ?_)
    rw [pco_xor1 _ hb1]
    have h7' : Function.update m2 (OB + u) (1 - m2 (OB + u)) (E.det dVB + 7) = i := by
      rw [Function.update_of_ne (by omega)]; exact h7
    refine pco_wp_st (by decide) (by decide) (sc _ 7 (by norm_num))
      (pc_ev_add (rd _ 7 i (by norm_num) h7' (by omega)) (pc_ev_c (by omega)) (by omega)) ?_
    refine ⟨by simp, by omega, ?_, ?_, ?_⟩
    · simp only [pcoCond, pcoAddr, pcoElem, pcRd, scalE, Ex.size]; omega
    · intro x hx1 hx2
      rw [Function.update_of_ne hx1, Function.update_of_ne (by omega)]; exact hfr x hx1 hx2
    · intro v hvn
      rw [Function.update_of_ne (by omega), pco_listAt_succ, pco_count_snoc, ← hu']
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self, hb, if_pos rfl]; omega
      · rw [Function.update_of_ne (by omega), hv v hvn, if_neg huv, Nat.add_zero]
  · refine ⟨by simp, by omega, by omega, ?_, ?_⟩
    · intro x hx1 _; rw [Function.update_of_ne hx1]
    · intro v hvn
      rw [Function.update_of_ne (by omega), pco_listAt_zero]
      have := hOBv v hvn
      simp; omega
  · rintro c m' ⟨hc, hfr, hv⟩
    refine hQ _ m' ?_ hfr hv
    simp only [Ex.size, scalE]; omega
def pcoG (m : ℕ → ℕ) (OB n : ℕ) : ℕ → ℕ := fun v => if v < n then m (OB + v) else 0
theorem pco_scan {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : LenOK G) (h8 : 8 ≤ E.W)
    {m : ℕ → ℕ} {OB OUT n base len cnt : ℕ}
    (hV : E.det dVB + 4096 ≤ OB) (hOBOUT : OB + n ≤ OUT) (hOUT : OUT + cnt + len < 2 ^ E.W)
    (h6 : m (E.det dVB + 6) = OB) (h8m : m (E.det dVB + 8) = OUT) (h9 : m (E.det dVB + 9) = cnt)
    (h10 : m (E.det dVB + 10) = base)
    (h11 : m (E.det dVB + 11) = len) (hbase : E.det dVB + 128 ≤ base) (hbl : base + len ≤ OB)
    (hL : ∀ i < len, m (base + i) < n) (hOBv : ∀ v < n, m (OB + v) ≤ 1)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ 200 * len + 200 →
      (∀ x, x ≠ E.det dVB + 7 → x ≠ E.det dVB + 9 → x < OB → m' x = m x) →
      listAt m' OUT (m' (E.det dVB + 9)) =
        (pcoRun (listAt m OUT cnt) (pcoG m OB n) (listAt m base len)).1 →
      (∀ v < n, m' (OB + v) = (pcoRun (listAt m OUT cnt) (pcoG m OB n) (listAt m base len)).2 v) →
      Q c m') :
    WP G progs E pcoScanLoop m Q := by
  have h256 := pco_256 h8
  have hVl : E.det dVB + 4096 < 2 ^ E.W := by omega
  have sc : ∀ (m2 : ℕ → ℕ) (k : ℕ), k < 4096 → (scalE k).eval E m2 = E.det dVB + k :=
    fun m2 k hk => pco_ev_scal h8 hVl hk
  have rd : ∀ (m2 : ℕ → ℕ) (k v : ℕ), k < 4096 → m2 (E.det dVB + k) = v → v < 2 ^ E.W →
      (pcRd k).eval E m2 = v := fun m2 k v hk h hv => by
    rw [pco_ev_rd h8 hVl hk (by rw [h]; exact hv), h]
  have hce : ∀ (m2 : ℕ → ℕ) (i : ℕ), m2 (E.det dVB + 7) = i → i ≤ len →
      m2 (E.det dVB + 11) = len → pcoCond.eval E m2 = if i < len then 1 else 0 :=
    fun m2 i h7 hi h11' => pc_ev_lt (rd m2 7 i (by norm_num) h7 (by omega))
      (rd m2 11 len (by norm_num) h11' (by omega)) (by omega)
  set S0 := listAt m OUT cnt with hS0
  set g0 := pcoG m OB n with hg0
  unfold pcoScanLoop
  refine wp_seq (pco_wp_st (by decide) (by decide) (sc m 7 (by norm_num)) (pc_ev_c (by omega)) ?_)
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun i m2 acc =>
    m2 (E.det dVB + 7) = i ∧ i ≤ len ∧ acc ≤ 200 * i ∧
    (∀ x, x ≠ E.det dVB + 7 → x ≠ E.det dVB + 9 → x < OB → m2 x = m x) ∧
    m2 (E.det dVB + 9) = (pcoRun S0 g0 (listAt m base i)).1.length ∧
    listAt m2 OUT (pcoRun S0 g0 (listAt m base i)).1.length = (pcoRun S0 g0 (listAt m base i)).1 ∧
    (∀ v < n, m2 (OB + v) = (pcoRun S0 g0 (listAt m base i)).2 v) ∧
    (pcoRun S0 g0 (listAt m base i)).1.length ≤ cnt + i ∧ (∀ v < n, m2 (OB + v) ≤ 1)
  refine wp_mono (pc_loop hG (by decide) len I
    (fun c m' => c ≤ 200 * len + 20 ∧
      (∀ x, x ≠ E.det dVB + 7 → x ≠ E.det dVB + 9 → x < OB → m' x = m x) ∧
      listAt m' OUT (m' (E.det dVB + 9)) = (pcoRun S0 g0 (listAt m base len)).1 ∧
      (∀ v < n, m' (OB + v) = (pcoRun S0 g0 (listAt m base len)).2 v)) ?_ ?_ ?_ 0 _ 0 ?_) ?_
  · rintro i m2 acc ⟨h7, hi, hacc, hfr, h9', hlst, hv, hlen, hv1⟩ hc
    rw [hce m2 i h7 hi (by rw [hfr _ (by omega) (by omega) (by omega)]; exact h11)] at hc
    have hil : i = len := by
      by_contra hne; rw [if_pos (by omega)] at hc; exact one_ne_zero hc
    subst hil
    refine ⟨?_, hfr, by rw [h9']; exact hlst, hv⟩
    simp only [pcoCond, pcRd, scalE, Ex.size]; omega
  · rintro i m2 acc ⟨h7, hi, hacc, hfr, -⟩ hc
    rw [hce m2 i h7 hi (by rw [hfr _ (by omega) (by omega) (by omega)]; exact h11)] at hc
    by_contra hne; rw [if_neg hne] at hc; exact hc rfl
  · rintro i m2 acc ⟨h7, hi, hacc, hfr, h9', hlst, hv, hlen, hv1⟩ hc
    rw [hce m2 i h7 hi (by rw [hfr _ (by omega) (by omega) (by omega)]; exact h11)] at hc
    have hil : i < len := by
      by_contra hne; rw [if_neg hne] at hc; exact hc rfl
    have hu := hL i hil
    obtain ⟨u, hu'⟩ : ∃ u, u = m (base + i) := ⟨_, rfl⟩
    rw [← hu'] at hu
    have hmu : m2 (base + i) = u := by
      rw [hfr _ (by omega) (by omega) (by omega)]; exact hu'.symm
    have h6' : m2 (E.det dVB + 6) = OB := by
      rw [hfr _ (by omega) (by omega) (by omega)]; exact h6
    have h8' : m2 (E.det dVB + 8) = OUT := by
      rw [hfr _ (by omega) (by omega) (by omega)]; exact h8m
    have h10' : m2 (E.det dVB + 10) = base := by
      rw [hfr _ (by omega) (by omega) (by omega)]; exact h10
    obtain ⟨st, hst⟩ : ∃ st, st = pcoRun S0 g0 (listAt m base i) := ⟨_, rfl⟩
    rw [← hst] at h9' hlst hv hlen
    have hsucc : pcoRun S0 g0 (listAt m base (i + 1)) = pcoStep st u := by
      rw [pco_listAt_succ, pco_run_snoc, ← hst, ← hu']
    set K := st.1.length with hK
    have hel : ∀ m3 : ℕ → ℕ, m3 (E.det dVB + 10) = base → m3 (E.det dVB + 7) = i →
        m3 (base + i) = u → pcoElem.eval E m3 = u := fun m3 a b c =>
      (pc_ev_m (pc_ev_add (rd m3 10 base (by norm_num) a (by omega))
        (rd m3 7 i (by norm_num) b (by omega)) (by omega)) (by rw [c]; omega)).trans c
    have hadr : ∀ m3 : ℕ → ℕ, m3 (E.det dVB + 6) = OB → m3 (E.det dVB + 10) = base →
        m3 (E.det dVB + 7) = i → m3 (base + i) = u → pcoAddr.eval E m3 = OB + u :=
      fun m3 a b c d => pc_ev_add (rd m3 6 OB (by norm_num) a (by omega)) (hel m3 b c d) (by omega)
    have hbv := hv u hu
    have hb1 := hv1 u hu
    unfold pcoScanBody pcoInc
    refine wp_seq (wp_ite (by decide) (fun hb => ?_) (fun hb => ?_))
    · 
      rw [pc_ev_m (hadr m2 h6' h10' h7 hmu) (by omega)] at hb
      have hstep : pcoStep st u = (st.1 ++ [u], Function.update st.2 u 0) := by
        unfold pcoStep; rw [if_pos (by rw [← hbv]; exact hb)]
      refine wp_seq (pco_wp_st (by decide) (by decide)
        (pc_ev_add (rd m2 8 OUT (by norm_num) h8' (by omega)) (rd m2 9 K (by norm_num) h9' (by omega))
          (by omega)) (hel m2 h10' h7 hmu) ?_)
      set m3 := Function.update m2 (OUT + K) u with hm3
      have h9'' : m3 (E.det dVB + 9) = K := by rw [hm3, Function.update_of_ne (by omega)]; exact h9'
      refine wp_seq (pco_wp_st (by decide) (by decide) (sc m3 9 (by norm_num))
        (pc_ev_add (rd m3 9 K (by norm_num) h9'' (by omega)) (pc_ev_c (by omega)) (by omega)) ?_)
      set m4 := Function.update m3 (E.det dVB + 9) (K + 1) with hm4
      have e4 : ∀ x, x ≠ E.det dVB + 9 → x ≠ OUT + K → m4 x = m2 x := fun x a b => by
        rw [hm4, Function.update_of_ne a, hm3, Function.update_of_ne b]
      refine pco_wp_st (by decide) (by decide)
        (hadr m4 (by rw [e4 _ (by omega) (by omega)]; exact h6')
          (by rw [e4 _ (by omega) (by omega)]; exact h10') (by rw [e4 _ (by omega) (by omega)]; exact h7)
          (by rw [e4 _ (by omega) (by omega)]; exact hmu)) (pc_ev_c (by omega)) ?_
      set m5 := Function.update m4 (OB + u) 0 with hm5
      have e5 : ∀ x, x ≠ E.det dVB + 9 → x ≠ OUT + K → x ≠ OB + u → m5 x = m2 x := fun x a b c => by
        rw [hm5, Function.update_of_ne c, e4 x a b]
      refine pco_wp_st (by decide) (by decide) (sc m5 7 (by norm_num))
        (pc_ev_add (rd m5 7 i (by norm_num) (by rw [e5 _ (by omega) (by omega) (by omega)]; exact h7)
          (by omega)) (pc_ev_c (by omega)) (by omega)) ?_
      simp only [I]; rw [hsucc, hstep]
      refine ⟨by simp, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pcoCond, pcoAddr, pcoElem, pcRd, scalE, Ex.size]; omega
      · intro x hx7 hx9 hxO
        rw [Function.update_of_ne hx7, e5 x hx9 (by omega) (by omega)]; exact hfr x hx7 hx9 hxO
      · rw [Function.update_of_ne (by omega), hm5, Function.update_of_ne (by omega), hm4,
          Function.update_self, List.length_append, List.length_singleton]
      · rw [List.length_append, List.length_singleton, pco_listAt_succ, ← hK]
        have hlast : Function.update m5 (E.det dVB + 7) (i + 1) (OUT + K) = u := by
          rw [Function.update_of_ne (by omega), hm5, Function.update_of_ne (by omega), hm4,
            Function.update_of_ne (by omega), hm3, Function.update_self]
        rw [hlast]
        congr 1
        refine (pco_listAt_congr ?_).trans hlst
        intro j hj
        rw [Function.update_of_ne (by omega), e5 _ (by omega) (by omega) (by omega)]
      · intro v hvn
        rw [Function.update_of_ne (by omega)]
        by_cases huv : v = u
        · subst huv; rw [hm5, Function.update_self]
          show 0 = Function.update st.2 v 0 v
          rw [Function.update_self]
        · show _ = Function.update st.2 u 0 v
          rw [e5 _ (by omega) (by omega) (by omega), Function.update_of_ne huv, hv v hvn]
      · simp only [List.length_append, List.length_singleton]; omega
      · intro v hvn
        rw [Function.update_of_ne (by omega)]
        by_cases huv : v = u
        · subst huv; rw [hm5, Function.update_self]; omega
        · rw [e5 _ (by omega) (by omega) (by omega)]; exact hv1 v hvn
    · 
      rw [pc_ev_m (hadr m2 h6' h10' h7 hmu) (by omega)] at hb
      have hstep : pcoStep st u = st := by
        unfold pcoStep; rw [if_neg (by rw [← hbv, hb]; simp)]
      refine wp_skip (pco_wp_st (by decide) (by decide) (sc m2 7 (by norm_num))
        (pc_ev_add (rd m2 7 i (by norm_num) h7 (by omega)) (pc_ev_c (by omega)) (by omega)) ?_)
      simp only [I]; rw [hsucc, hstep]
      refine ⟨by simp, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pcoCond, pcoAddr, pcoElem, pcRd, scalE, Ex.size]; omega
      · intro x hx7 hx9 hxO
        rw [Function.update_of_ne hx7]; exact hfr x hx7 hx9 hxO
      · rw [Function.update_of_ne (by omega)]; exact h9'
      · refine (pco_listAt_congr ?_).trans hlst; intro j hj
        rw [Function.update_of_ne (by omega)]
      · intro v hvn; rw [Function.update_of_ne (by omega)]; exact hv v hvn
      · omega
      · intro v hvn; rw [Function.update_of_ne (by omega)]; exact hv1 v hvn
  · have e0 : pcoRun S0 g0 (listAt m base 0) = (S0, g0) := by
      rw [pco_listAt_zero]; rfl
    refine ⟨by simp, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx1 _ _; rw [Function.update_of_ne hx1]
    · rw [e0, Function.update_of_ne (by omega), hS0, pco_listAt_length]; exact h9
    · rw [e0, hS0, pco_listAt_length]; apply pco_listAt_congr; intro j hj
      rw [Function.update_of_ne (by omega)]
    · intro v hvn; rw [e0, Function.update_of_ne (by omega)]; simp [hg0, pcoG, hvn]
    · rw [e0, hS0, pco_listAt_length]; omega
    · intro v hvn; rw [Function.update_of_ne (by omega)]; exact hOBv v hvn
  · rintro c m' ⟨hc, hfr, hlst, hv⟩
    refine hQ _ m' ?_ hfr hlst hv
    simp only [Ex.size, scalE]; omega
theorem pco_final (n : ℕ) (x xh : Finset ℕ) (LX LE : List ℕ) (g : ℕ → ℕ)
    (hXn : ∀ v ∈ LX, v < n) (hEn : ∀ v ∈ LE, v < n)
    (hX : LX.Nodup) (hXm : ∀ v, v ∈ LX ↔ v ∈ xh) (hE : LE.Nodup)
    (hEm : ∀ v, v ∈ LE ↔ v ∈ symmDiff x xh)
    (hg : ∀ v < n, g v = (LX.count v % 2 + LE.count v) % 2) (S : List ℕ)
    (hS : ∀ v, v ∈ S ↔ v ∈ LX ++ LE ∧ g v ≠ 0) :
    ∀ v, v ∈ S ↔ ∃ i : Fin n, i.val = v ∧ vecOf n x i = 1 := by
  intro v
  rw [hS]
  constructor
  · rintro ⟨hmem, hg0⟩
    have hvn : v < n := by
      rcases List.mem_append.1 hmem with h | h
      · exact hXn v h
      · exact hEn v h
    rw [hg v hvn, pco_parity x xh LX LE hX hXm hE hEm] at hg0
    refine ⟨⟨v, hvn⟩, rfl, ?_⟩
    show (if v ∈ x then 1 else 0 : ZMod 2) = 1
    rw [if_pos hg0]
  · rintro ⟨i, rfl, hi⟩
    have hix : i.val ∈ x := by
      by_contra hc
      have : vecOf n x i = 0 := by show (if i.val ∈ x then 1 else 0 : ZMod 2) = 0; rw [if_neg hc]
      rw [this] at hi; exact absurd hi (by decide)
    have hpar := (pco_parity x xh LX LE hX hXm hE hEm i.val).2 hix
    refine ⟨?_, by rw [hg _ i.isLt]; exact hpar⟩
    by_contra hnm
    rw [List.mem_append, not_or] at hnm
    apply hpar
    rw [List.count_eq_zero_of_not_mem hnm.1, List.count_eq_zero_of_not_mem hnm.2]
end PhOut
section PhOutMain
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem wp_phOut_impl (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h : ℕ}
    (hb : Base2 E D m h) (hx : XLB E D m) (he : ELB E D m)
    (hroom : h + D.P.n + D.P.d * D.P.B + D.P.resid ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ cK * (D.P.d * D.P.B + D.P.resid + 1) →
      (∀ x, x ⊆ range D.P.n → XLOK E D x m → ELOK E D x m →
        OutputsSupport (outState m' (vbOf E)) (vecOf D.P.n x)) →
      Q c m') :
    WP G progs E phOutImpl m Q := by
  have hG' : LenOK G := hG.1
  have hf := pc_facts hM hR
  have h8 := hf.W8
  have h256 := pco_256 h8
  have hcap := hf.cap
  have hwork := hf.work
  have hfree := hf.free
  obtain ⟨_, hlo, hhi, hfresh⟩ := hb
  have hfpc : fpCell E = E.det dVB + 2 := by unfold fpCell; rw [hf.vb]
  rw [hfpc] at hlo hhi hfresh
  have hsX : scal E sNX = E.det dVB + 4 := by unfold scal sNX; rw [hf.vb]
  have hsE : scal E sNE = E.det dVB + 5 := by unfold scal sNE; rw [hf.vb]
  obtain ⟨hnX, hXv⟩ := hx
  obtain ⟨hnE, hEv⟩ := he
  rw [hsX] at hnX hXv
  rw [hsE] at hnE hEv
  have hXL := pc_lay_XL E
  have hEL := pc_lay_EL E
  have htop := pc_lay_top E
  rw [hM.hd, hM.hell] at hXL
  rw [hM.hd, hM.hB] at hEL
  rw [hM.ht] at htop
  set VB := E.det dVB with hVB
  set fp := m (VB + 2) with hfp
  set nX := m (VB + 4) with hnXd
  set nE := m (VB + 5) with hnEd
  set XL := (lay E).XL with hXLd
  set EL := (lay E).EL with hELd
  set n := D.P.n with hnd
  have hVl : VB + 4096 < 2 ^ E.W := by omega
  have sc : ∀ (m2 : ℕ → ℕ) (k : ℕ), k < 4096 → (scalE k).eval E m2 = VB + k :=
    fun m2 k hk => pco_ev_scal h8 hVl hk
  have rd : ∀ (m2 : ℕ → ℕ) (k v : ℕ), k < 4096 → m2 (VB + k) = v → v < 2 ^ E.W →
      (pcRd k).eval E m2 = v := fun m2 k v hk h hv => by
    rw [pco_ev_rd h8 hVl hk (by rw [h]; exact hv), h]
  have eD : ∀ m2 : ℕ → ℕ, (pcD dD).eval E m2 = D.P.d := fun m2 =>
    (pc_ev_D (by simp only [dD]; omega) (by rw [hM.hd]; omega)).trans hM.hd
  have eL : ∀ m2 : ℕ → ℕ, (pcD dEll).eval E m2 = D.P.ell := fun m2 =>
    (pc_ev_D (by simp only [dEll]; omega) (by rw [hM.hell]; omega)).trans hM.hell
  have eB : ∀ m2 : ℕ → ℕ, (pcD dB).eval E m2 = D.P.B := fun m2 => by
    have hB1 := hM.B_pos
    have hdB : D.P.B ≤ D.P.d * D.P.B := Nat.le_mul_of_pos_left _ hM.d_pos
    exact (pc_ev_D (by simp only [dB]; omega) (by rw [hM.hB]; omega)).trans hM.hB
  have eN : ∀ m2 : ℕ → ℕ, (pcD dN).eval E m2 = n := fun m2 =>
    (pc_ev_D (by simp only [dN]; omega) (by rw [hM.hn]; omega)).trans hM.hn
  have eF : ∀ m2 : ℕ → ℕ, (pcD dFree).eval E m2 = E.det dFree := fun m2 =>
    pc_ev_D (by simp only [dFree]; omega) (by omega)
  have evXL : ∀ m2 : ℕ → ℕ, pcoXLE.eval E m2 = XL := fun m2 =>
    (pc_ev_add (pc_ev_add (pc_ev_add (eF m2) (pc_ev_mul (eD m2) (eL m2) (by omega)) (by omega))
      (pc_ev_mul (pc_ev_c (by omega)) (eD m2) (by omega)) (by omega))
      (pc_ev_add (eL m2) (pc_ev_c (by omega)) (by omega)) (by omega)).trans (by omega)
  have evEL : ∀ m2 : ℕ → ℕ, pcoELE.eval E m2 = EL := fun m2 =>
    (pc_ev_add (evXL m2) (pc_ev_mul (eD m2) (eB m2) (by omega)) (by omega)).trans (by omega)
  have hupd : ∀ (f : ℕ → ℕ) (a v x : ℕ), x ≠ a → Function.update f a v x = f x :=
    fun f a v x h => Function.update_of_ne h _ _
  unfold phOutImpl pcoP2 pcoSet
  refine wp_seq (pco_wp_st (by decide) (by decide) (sc m 6 (by norm_num))
    (rd m 2 fp (by norm_num) rfl (by omega)) ?_)
  refine wp_seq (pco_wp_st (by decide) (by decide) (sc _ 8 (by norm_num))
    (pc_ev_add (rd _ 2 fp (by norm_num) (by rw [hupd _ _ _ _ (by omega)]) (by omega)) (eN _)
      (by omega)) ?_)
  refine wp_seq (pco_wp_st (by decide) (by decide) (sc _ 9 (by norm_num)) (pc_ev_c (by omega)) ?_)
  set m3 := Function.update (Function.update (Function.update m (VB + 6) fp) (VB + 8) (fp + n))
    (VB + 9) 0 with hm3
  have e3 : ∀ x, x ≠ VB + 6 → x ≠ VB + 8 → x ≠ VB + 9 → m3 x = m x := fun x a b c => by
    rw [hm3, hupd _ _ _ _ c, hupd _ _ _ _ b, hupd _ _ _ _ a]
  refine wp_seq (wp_seq (pco_wp_st (by decide) (by decide) (sc m3 10 (by norm_num)) (evXL m3)
    (pco_wp_st (by decide) (by decide) (sc _ 11 (by norm_num))
      (rd _ 4 nX (by norm_num) (by rw [hupd _ _ _ _ (by omega), e3 _ (by omega) (by omega) (by omega)])
        (by omega)) ?_)))
  set m5 := Function.update (Function.update m3 (VB + 10) XL) (VB + 11) nX with hm5
  have e5 : ∀ x, x < VB + 6 ∨ VB + 12 ≤ x → m5 x = m x := fun x hx => by
    rw [hm5, hupd _ _ _ _ (by omega), hupd _ _ _ _ (by omega), e3 _ (by omega) (by omega) (by omega)]
  have h56 : m5 (VB + 6) = fp := by
    rw [hm5, hupd _ _ _ _ (by omega), hupd _ _ _ _ (by omega), hm3, hupd _ _ _ _ (by omega),
      hupd _ _ _ _ (by omega), Function.update_self]
  have h58 : m5 (VB + 8) = fp + n := by
    rw [hm5, hupd _ _ _ _ (by omega), hupd _ _ _ _ (by omega), hm3, hupd _ _ _ _ (by omega),
      Function.update_self]
  have h59 : m5 (VB + 9) = 0 := by
    rw [hm5, hupd _ _ _ _ (by omega), hupd _ _ _ _ (by omega), hm3, Function.update_self]
  have h510 : m5 (VB + 10) = XL := by
    rw [hm5, hupd _ _ _ _ (by omega), Function.update_self]
  have h511 : m5 (VB + 11) = nX := by rw [hm5, Function.update_self]
  refine wp_seq (pco_tog hG' h8 (OB := fp) (n := n) (base := XL) (len := nX) (by omega) (by omega)
    h56 h510 h511 (by omega) (by omega) (fun i hi => by rw [e5 _ (by omega)]; exact hXv i hi)
    (fun v hv => by rw [e5 _ (by omega), hfresh _ (by omega)]; omega) ?_)
  intro c1 m6 hc1 hfr6 hv6
  have F6 : ∀ x, x < fp → (x < VB + 6 ∨ VB + 12 ≤ x) → m6 x = m x := fun x a b => by
    rw [hfr6 x (by omega) (Or.inl a), e5 x b]
  have h66 : m6 (VB + 6) = fp := by rw [hfr6 _ (by omega) (Or.inl (by omega))]; exact h56
  have h68 : m6 (VB + 8) = fp + n := by rw [hfr6 _ (by omega) (Or.inl (by omega))]; exact h58
  have h69 : m6 (VB + 9) = 0 := by rw [hfr6 _ (by omega) (Or.inl (by omega))]; exact h59
  unfold pcoP3 pcoSet
  refine wp_seq (wp_seq (pco_wp_st (by decide) (by decide) (sc m6 10 (by norm_num)) (evEL m6)
    (pco_wp_st (by decide) (by decide) (sc _ 11 (by norm_num))
      (rd _ 5 nE (by norm_num) (by rw [hupd _ _ _ _ (by omega), F6 _ (by omega) (by omega)])
        (by omega)) ?_)))
  set m8 := Function.update (Function.update m6 (VB + 10) EL) (VB + 11) nE with hm8
  have e8 : ∀ x, x ≠ VB + 10 → x ≠ VB + 11 → m8 x = m6 x := fun x a b => by
    rw [hm8, hupd _ _ _ _ b, hupd _ _ _ _ a]
  have h810 : m8 (VB + 10) = EL := by rw [hm8, hupd _ _ _ _ (by omega), Function.update_self]
  have h811 : m8 (VB + 11) = nE := by rw [hm8, Function.update_self]
  refine wp_seq (pco_tog hG' h8 (OB := fp) (n := n) (base := EL) (len := nE) (by omega) (by omega)
    (by rw [e8 _ (by omega) (by omega)]; exact h66) h810 h811 (by omega) (by omega)
    (fun i hi => by rw [e8 _ (by omega) (by omega), F6 _ (by omega) (by omega)]; exact hEv i hi)
    (fun v hv => by rw [e8 _ (by omega) (by omega), hv6 v hv]; omega) ?_)
  intro c2 m9 hc2 hfr9 hv9
  have F9 : ∀ x, x < fp → (x < VB + 6 ∨ VB + 12 ≤ x) → m9 x = m x := fun x a b => by
    rw [hfr9 x (by omega) (Or.inl a), e8 x (by omega) (by omega), F6 x a b]
  have h96 : m9 (VB + 6) = fp := by
    rw [hfr9 _ (by omega) (Or.inl (by omega)), e8 _ (by omega) (by omega)]; exact h66
  have h98 : m9 (VB + 8) = fp + n := by
    rw [hfr9 _ (by omega) (Or.inl (by omega)), e8 _ (by omega) (by omega)]; exact h68
  have h99 : m9 (VB + 9) = 0 := by
    rw [hfr9 _ (by omega) (Or.inl (by omega)), e8 _ (by omega) (by omega)]; exact h69
  unfold pcoP4 pcoSet
  refine wp_seq (wp_seq (pco_wp_st (by decide) (by decide) (sc m9 10 (by norm_num)) (evXL m9)
    (pco_wp_st (by decide) (by decide) (sc _ 11 (by norm_num))
      (rd _ 4 nX (by norm_num) (by rw [hupd _ _ _ _ (by omega), F9 _ (by omega) (by omega)])
        (by omega)) ?_)))
  set m11 := Function.update (Function.update m9 (VB + 10) XL) (VB + 11) nX with hm11
  have e11 : ∀ x, x ≠ VB + 10 → x ≠ VB + 11 → m11 x = m9 x := fun x a b => by
    rw [hm11, hupd _ _ _ _ b, hupd _ _ _ _ a]
  have h1110 : m11 (VB + 10) = XL := by rw [hm11, hupd _ _ _ _ (by omega), Function.update_self]
  have h1111 : m11 (VB + 11) = nX := by rw [hm11, Function.update_self]
  have hv11 : ∀ v < n, m11 (fp + v) ≤ 1 := fun v hv => by
    rw [e11 _ (by omega) (by omega), hv9 v hv]; omega
  refine wp_seq (pco_scan hG' h8 (OB := fp) (OUT := fp + n) (n := n) (base := XL) (len := nX)
    (cnt := 0) (by omega) le_rfl (by omega)
    (by rw [e11 _ (by omega) (by omega)]; exact h96) (by rw [e11 _ (by omega) (by omega)]; exact h98)
    (by rw [e11 _ (by omega) (by omega)]; exact h99) h1110 h1111 (by omega) (by omega)
    (fun i hi => by rw [e11 _ (by omega) (by omega), F9 _ (by omega) (by omega)]; exact hXv i hi)
    hv11 ?_)
  intro c3 m12 hc3 hfr12 hl12 hv12
  set K1 := m12 (VB + 9) with hK1d
  set run1 := pcoRun (listAt m11 (fp + n) 0) (pcoG m11 fp n) (listAt m11 XL nX) with hrun1
  obtain ⟨S1, hS1a, -, hS1l, -, hS1g⟩ :=
    pco_run_spec (listAt m11 XL nX) (listAt m11 (fp + n) 0) (pcoG m11 fp n)
  have hK1 : K1 = run1.1.length := by
    have := congrArg List.length hl12; rwa [pco_listAt_length] at this
  have hK1b : K1 ≤ nX := by
    rw [hK1, hS1a, List.length_append, pco_listAt_length]
    rw [pco_listAt_length] at hS1l; omega
  have F12 : ∀ x, x < fp → (x < VB + 6 ∨ VB + 12 ≤ x) → m12 x = m x := fun x a b => by
    rw [hfr12 x (by omega) (by omega) a, e11 x (by omega) (by omega), F9 x a b]
  have h126 : m12 (VB + 6) = fp := by
    rw [hfr12 _ (by omega) (by omega) (by omega), e11 _ (by omega) (by omega)]; exact h96
  have h128 : m12 (VB + 8) = fp + n := by
    rw [hfr12 _ (by omega) (by omega) (by omega), e11 _ (by omega) (by omega)]; exact h98
  unfold pcoP5 pcoSet
  refine wp_seq (wp_seq (pco_wp_st (by decide) (by decide) (sc m12 10 (by norm_num)) (evEL m12)
    (pco_wp_st (by decide) (by decide) (sc _ 11 (by norm_num))
      (rd _ 5 nE (by norm_num) (by rw [hupd _ _ _ _ (by omega), F12 _ (by omega) (by omega)])
        (by omega)) ?_)))
  set m14 := Function.update (Function.update m12 (VB + 10) EL) (VB + 11) nE with hm14
  have e14 : ∀ x, x ≠ VB + 10 → x ≠ VB + 11 → m14 x = m12 x := fun x a b => by
    rw [hm14, hupd _ _ _ _ b, hupd _ _ _ _ a]
  have h1410 : m14 (VB + 10) = EL := by rw [hm14, hupd _ _ _ _ (by omega), Function.update_self]
  have h1411 : m14 (VB + 11) = nE := by rw [hm14, Function.update_self]
  have hv14 : ∀ v < n, m14 (fp + v) ≤ 1 := fun v hv => by
    rw [e14 _ (by omega) (by omega), hv12 v hv, hS1g v]
    split_ifs
    · omega
    · simp only [pcoG, if_pos hv]; exact hv11 v hv
  refine wp_seq (pco_scan hG' h8 (OB := fp) (OUT := fp + n) (n := n) (base := EL) (len := nE)
    (cnt := K1) (by omega) le_rfl (by omega)
    (by rw [e14 _ (by omega) (by omega)]; exact h126) (by rw [e14 _ (by omega) (by omega)]; exact h128)
    (by rw [e14 _ (by omega) (by omega)]) h1410 h1411 (by omega) (by omega)
    (fun i hi => by rw [e14 _ (by omega) (by omega), F12 _ (by omega) (by omega)]; exact hEv i hi)
    hv14 ?_)
  intro c4 m15 hc4 hfr15 hl15 hv15
  set K2 := m15 (VB + 9) with hK2d
  set run2 := pcoRun (listAt m14 (fp + n) K1) (pcoG m14 fp n) (listAt m14 EL nE) with hrun2
  obtain ⟨S2, hS2a, -, hS2l, -, -⟩ :=
    pco_run_spec (listAt m14 EL nE) (listAt m14 (fp + n) K1) (pcoG m14 fp n)
  have hK2 : K2 = run2.1.length := by
    have := congrArg List.length hl15; rwa [pco_listAt_length] at this
  have hK2b : K2 ≤ nX + nE := by
    rw [hK2, hS2a, List.length_append, pco_listAt_length]
    rw [pco_listAt_length] at hS2l; omega
  have h158 : m15 (VB + 8) = fp + n := by
    rw [hfr15 _ (by omega) (by omega) (by omega), e14 _ (by omega) (by omega)]; exact h128
  unfold pcoFin
  refine wp_seq (pco_wp_st (by decide) (by decide) (sc m15 0 (by norm_num))
    (rd m15 8 (fp + n) (by norm_num) h158 (by omega)) ?_)
  refine pco_wp_st (by decide) (by decide) (sc _ 1 (by norm_num))
    (rd _ 9 K2 (by norm_num) (by rw [hupd _ _ _ _ (by omega)]) (by omega)) ?_
  set m17 := Function.update (Function.update m15 (VB + 0) (fp + n)) (VB + 1) K2 with hm17
  refine hQ _ m17 ?_ ?_
  · simp only [Ex.size, scalE, pcRd, pcD, pcoXLE, pcoELE, cK, Nat.reduceAdd]
    omega
  intro x hxs hXO hEO
  obtain ⟨hXn, hXm⟩ := hXO
  obtain ⟨hEn, hEm⟩ := hEO
  rw [hsX] at hXn hXm
  rw [hsE] at hEn hEm
  have hLX5 : listAt m5 XL nX = listAt m XL nX :=
    pco_listAt_congr (fun j hj => e5 _ (by omega))
  have hLE8 : listAt m8 EL nE = listAt m EL nE :=
    pco_listAt_congr (fun j hj => by rw [e8 _ (by omega) (by omega), F6 _ (by omega) (by omega)])
  have hLX11 : listAt m11 XL nX = listAt m XL nX :=
    pco_listAt_congr (fun j hj => by rw [e11 _ (by omega) (by omega), F9 _ (by omega) (by omega)])
  have hLE14 : listAt m14 EL nE = listAt m EL nE :=
    pco_listAt_congr (fun j hj => by rw [e14 _ (by omega) (by omega), F12 _ (by omega) (by omega)])
  have hO14 : listAt m14 (fp + n) K1 = run1.1 := by
    rw [← hl12]
    exact pco_listAt_congr (fun j hj => by rw [e14 _ (by omega) (by omega)])
  have hG14 : pcoG m14 fp n = run1.2 := by
    funext v
    by_cases hv : v < n
    · simp only [pcoG, if_pos hv]
      rw [e14 _ (by omega) (by omega), hv12 v hv]
    · simp only [pcoG, if_neg hv]
      rw [hS1g v]
      simp only [pcoG, if_neg hv]
      split_ifs <;> rfl
  have hrun : run2 = pcoRun [] (pcoG m11 fp n) (listAt m XL nX ++ listAt m EL nE) := by
    rw [hrun2, hO14, hG14, hLE14, hrun1, hLX11, pco_listAt_zero, ← pco_run_append]
  obtain ⟨S, hSa, hSn, -, hSm, -⟩ :=
    pco_run_spec (listAt m XL nX ++ listAt m EL nE) [] (pcoG m11 fp n)
  have hout : outList (outState m17 (vbOf E)) = S := by
    rw [hf.vb]
    have e1 : outList (outState m17 VB) = listAt m17 (m17 VB) (m17 (VB + 1)) := rfl
    have e2 : m17 VB = fp + n := by
      rw [hm17, hupd _ _ _ _ (by omega)]; exact Function.update_self _ _ _
    have e3 : m17 (VB + 1) = K2 := by rw [hm17, Function.update_self]
    rw [e1, e2, e3]
    have e4 : listAt m17 (fp + n) K2 = listAt m15 (fp + n) K2 :=
      pco_listAt_congr (fun j hj => by rw [hm17, hupd _ _ _ _ (by omega), hupd _ _ _ _ (by omega)])
    rw [e4, hl15, hrun, hSa, List.nil_append]
  have hg : ∀ v < n, pcoG m11 fp n v =
      ((listAt m XL nX).count v % 2 + (listAt m EL nE).count v) % 2 := fun v hv => by
    simp only [pcoG, if_pos hv]
    rw [e11 _ (by omega) (by omega), hv9 v hv, e8 _ (by omega) (by omega), hv6 v hv, hLE8, hLX5,
      e5 _ (by omega), hfresh _ (by omega), Nat.zero_add]
  have hXb : ∀ v ∈ listAt m XL nX, v < n := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := pco_mem_listAt hv; exact hXv j hj
  have hEb : ∀ v ∈ listAt m EL nE, v < n := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := pco_mem_listAt hv; exact hEv j hj
  rw [OutputsSupport, hout]
  exact ⟨hSn, pco_final n x (D.xhat x) _ _ _ hXb hEb hXn hXm hEn hEm hg S hSm⟩
end PhOutMain
end LinearSetReconciliation327.Main.Z

end


