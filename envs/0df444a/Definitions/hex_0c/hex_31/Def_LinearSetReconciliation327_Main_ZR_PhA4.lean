-- Prove2me | Definitions.hex_0c.hex_31.Def_LinearSetReconciliation327_Main_ZR_PhA4
-- name    : LinearSetReconciliation327_Main_ZR_PhA4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:04:21.404734+00:00
-- url     : https://prove2.me/theorems/0c319e19-cb0e-54fb-bc95-45048fbcb4d0
-- title:
--   Theorem 6.5 library chunk PhA4
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_9d.hex_a5.Def_LinearSetReconciliation327_Main_ZR_PhA3

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
section Word
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_rowW (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (hF : PaF E D)
    (hE : PaE E D) (hinv : InvRoom E D) {m mm : ℕ → ℕ} {h a : ℕ} {j : Fin D.P.d}
    (hI : PaInv E D m mm j.val a) (hb : Base2 E D m h) (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    (ha : a < D.P.B) (h6 : mm (vbOf E + 6) = j.val) :
    WP G progs E paRowW mm (fun c m' => c ≤ paCoreC E D a + 300 ∧
      PaInv E D m m' (j.val + 1) a ∧ m' (vbOf E + 6) = j.val + 1 ∧
      (∀ j' : Fin D.P.d, j'.val ≠ j.val → m' ((lay E).CW + j'.val) = mm ((lay E).CW + j'.val) ∧
        m' ((lay E).CF + j'.val) = mm ((lay E).CF + j'.val) ∧
        m' ((lay E).MM + j'.val) = mm ((lay E).MM + j'.val)) ∧
      ∀ x, x ⊆ range D.P.n → ZOK E D x mm (a * D.P.w) → PaWRow E D x m' a j) := by
  have hLen : LenOK G := hG.1
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have harr := hF.arr
  have hwk := hF.work
  unfold paArr at harr
  have hcw := hE.lCW; have hcf := hE.lCF; have hmm := hE.lMM; have hpr := hE.lPR
  have hsyn := hE.lSYN; have hxl := hE.lXL; have htop := hE.lTop
  have hfl := hb.fp_lo
  have hIfl := hI.fp_lo
  have hj := j.isLt
  have hdB : D.P.B ≤ D.P.d * D.P.B := Nat.le_mul_of_pos_left _ hF.d_pos
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  set mm1 := Function.update mm (vbOf E + 4) 0 with hmm1
  have hI1 : PaInv E D m mm1 j.val a :=
    hI.upd hF hE (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold fpCell; omega)
      (by omega) (by omega)
  have h6' : mm1 (vbOf E + 6) = j.val := by rw [hmm1, Function.update_of_ne (by omega)]; exact h6
  have hr := hI1.row hF hE hb hroom hj ha.le h6' (by rw [hmm1, Function.update_self]; omega)
  have hfp1 : mm1 (fpCell E) = mm (fpCell E) := by
    rw [hmm1, Function.update_of_ne (by unfold fpCell; omega)]
  refine wp_seq (wp_mono (pa_core hG hM hR hF hE hinv hr) ?_)
  rintro c2 m2 ⟨hc2, hfr2, hfp2, hRS, hfresh2, -, h15, -, hgd⟩
  have hI2 := hI1.core hF hE hfr2 hfp2 hRS hfresh2 (by omega)
  have g2 : ∀ x, x < (lay E).SYN → vbOf E + 192 ≤ x → m2 x = mm1 x := fun x h1 h2 =>
    hfr2 x (by omega) (pa_notW_mid hF hE h2 h1) (by omega) (by unfold fpCell; omega)
  have h6'' : m2 (vbOf E + 6) = j.val := by
    rw [hfr2 _ (by omega) (pa_notW_low hF hE (by omega)) (by omega) (by unfold fpCell; omega)]
    exact h6'
  refine wp_mono (pa_tailW hLen hM hF hE h6'' hI2.c7 h15) ?_
  rintro c3 m3 ⟨hc3, V, rfl, hV⟩
  have hlt : ∀ q, q < D.P.d → (lay E).MM + q < m (fpCell E) := fun q hq => by omega
  refine ⟨?_, ?_, Function.update_self _ _ _, fun j' hj' => ?_, fun x hx hz => ?_⟩
  · simp only [Ex.size, paC, scalE] at hc2 hc3 ⊢; omega
  · have hfpe : ∀ q, q < D.P.d → (lay E).CW + q ≠ fpCell E := fun q hq => by unfold fpCell; omega
    refine PaInv.upd hF hE (PaInv.upd hF hE (PaInv.upd hF hE (PaInv.upd hF hE hI2
      (by omega) (by omega) (by omega) (by omega) (by omega) (hfpe _ hj) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold fpCell; omega) (by omega)
        (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold fpCell; omega) (by omega)
        (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold fpCell; omega) (by omega)
        (by omega)
  · have hj'd := j'.isLt
    have ne : j'.val ≠ j.val := hj'
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        g2 _ (by omega) (by omega), hmm1, Function.update_of_ne (by omega)]
  · have hz1 : ZOK E D x mm1 (a * D.P.w) := fun j' s' h1 h2 => by
      have : j'.val * D.P.ell + s' < D.P.d * D.P.ell := pa_jl j'.isLt h2
      rw [hmm1, Function.update_of_ne (by omega)]; exact hz j' s' h1 h2
    obtain ⟨hn, hs⟩ := hgd x ⟨hx, hz1⟩
    have eCF : Function.update (Function.update (Function.update (Function.update m2
        ((lay E).CW + j.val) V) ((lay E).CF + j.val) (m2 (vbOf E + 15))) ((lay E).MM + j.val) 0)
        (vbOf E + 6) (j.val + 1) ((lay E).CF + j.val) = m2 (vbOf E + 15) := by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    refine ⟨fun h0 => by rw [eCF]; exact hn h0, fun C hC => ?_⟩
    obtain ⟨o1, o2, -⟩ := hs C hC
    refine ⟨by rw [eCF]; exact o1, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      exact hV C ha (o2 ha)
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact ⟨fun _ k' hk' => absurd hk' (Nat.not_lt_zero _), fun _ => rfl⟩
end Word
open LinearSetReconciliation327.Main Finset
section PhWord
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_cost (hF : PaF E D) {a acc : ℕ} (ha : a ≤ D.P.B)
    (hacc : acc ≤ D.P.d * (paCoreC E D a + 400) + 300) :
    acc ≤ cK * (D.P.d * ((tplAt E.det (kapPin D.P.ell a)).fuelDec + D.P.ell + D.P.B + 1)) := by
  set Y := (tplAt E.det (kapPin D.P.ell a)).fuelDec + D.P.ell + D.P.B + 1 with hY
  have h1 : paCoreC E D a + 400 ≤ 10000 * Y := by
    unfold paCoreC callK
    have : (5000 + 400) * a ≤ 5400 * D.P.B := by omega
    omega
  have h2 : D.P.d * (paCoreC E D a + 400) ≤ 10000 * (D.P.d * Y) := by
    calc D.P.d * (paCoreC E D a + 400) ≤ D.P.d * (10000 * Y) := Nat.mul_le_mul_left _ h1
      _ = 10000 * (D.P.d * Y) := by ring
  have h3 : 1 ≤ D.P.d * Y := Nat.mul_pos hF.d_pos (by omega)
  unfold cK
  omega
theorem wp_phWord_impl (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D)
    (hinv : InvRoom E D) {m : ℕ → ℕ} {h s : ℕ}
    (hs : s < D.P.ell) (hsw : s % D.P.w = 0) (hb : Base2 E D m h) (hsc : m (scal E sCol) = s)
    (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * D.P.d) → m' (scal E sCol) = s →
      (∀ y', PayOK E D m y' → PayOK E D m' y') →
      c ≤ cK * (D.P.d * ((tplAt E.det (kapPin D.P.ell (s / D.P.w))).fuelDec + D.P.ell + D.P.B + 1)) →
      (∀ x, x ⊆ range D.P.n → ZOK E D x m s → ZOK E D x m' s ∧ WordOK E D x m' (s / D.P.w) 0) →
      Q c m') :
    WP G progs E phWordImpl m Q := by
  have hLen : LenOK G := hG.1
  have hF := paF_of hM hR
  have hE := paE_of hM hF hinv
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have harr := hF.arr
  have hwk := hF.work
  unfold paArr at harr
  have hcw := hE.lCW; have hcf := hE.lCF; have hmm := hE.lMM; have hpr := hE.lPR
  have hsyn := hE.lSYN; have hxl := hE.lXL; have htop := hE.lTop
  have hfl := hb.fp_lo
  have hpay := hF.pay
  have hw1 := hF.w_pos
  set a := s / D.P.w with ha
  have hell : D.P.ell = D.P.B * D.P.w := hF.ell
  have haB : a < D.P.B := by
    rw [ha, Nat.div_lt_iff_lt_mul (by omega)]; rw [hell] at hs; exact hs
  have hsa : a * D.P.w = s := by
    have := Nat.div_add_mod s D.P.w
    rw [hsw, Nat.add_zero] at this; rw [ha, Nat.mul_comm]; exact this
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have e3 : (paR 3).eval E m = s := pa_R hF (by norm_num) hsc (by omega)
  rw [pa_C hF (by norm_num), pe_div e3 (hE.eW m) (by omega)]
  set m0 := Function.update m (vbOf E + 7) a with hm0
  refine wp_seq (wp_mono (pa_pre hLen hM hF hE (m := m0) (a := a)
    (by rw [hm0, Function.update_self]) haB.le) ?_)
  rintro c1 m1 ⟨hc1, rfl⟩
  have g1 : ∀ x, x ≠ vbOf E + 6 → x ≠ vbOf E + 7 → x ≠ vbOf E + 8 → x ≠ vbOf E + 9 →
      Function.update (Function.update (Function.update m0 (vbOf E + 8) (D.Wp a)) (vbOf E + 9)
        (wordsOf (D.Wp a) (a * D.P.w))) (vbOf E + 6) 0 x = m x := fun x h6 h7 h8 h9 => by
    rw [Function.update_of_ne h6, Function.update_of_ne h9, Function.update_of_ne h8, hm0,
      Function.update_of_ne h7]
  set m1 := Function.update (Function.update (Function.update m0 (vbOf E + 8) (D.Wp a))
    (vbOf E + 9) (wordsOf (D.Wp a) (a * D.P.w))) (vbOf E + 6) 0 with hm1
  have hfp1 : m1 (fpCell E) = m (fpCell E) := g1 _ (by unfold fpCell; omega)
    (by unfold fpCell; omega) (by unfold fpCell; omega) (by unfold fpCell; omega)
  have hI0 : PaInv E D m m1 0 a :=
    { c7 := by rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hm0, Function.update_self]
      c8 := by rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      c9 := by rw [hm1, Function.update_of_ne (by omega), Function.update_self]
      low := fun x hx => g1 x (by omega) (by omega) (by omega) (by omega)
      c3 := g1 _ (by omega) (by omega) (by omega) (by omega)
      pr := fun q hq => g1 _ (by omega) (by omega) (by omega) (by omega)
      fp_lo := by rw [hfp1]
      fp_hi := by rw [hfp1]; omega
      fresh := fun x hx => by
        rw [hfp1] at hx
        rw [g1 x (by omega) (by omega) (by omega) (by omega)]; exact hb.fresh x hx }
  have h60 : m1 (vbOf E + 6) = 0 := by rw [hm1, Function.update_self]
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun k mm acc => k ≤ D.P.d ∧ mm (vbOf E + 6) = k ∧
    PaInv E D m mm k a ∧ acc ≤ k * (paCoreC E D a + 400) ∧
    ∀ x, x ⊆ range D.P.n → ZOK E D x m s → ∀ j : Fin D.P.d, j.val < k → PaWRow E D x mm a j
  have r6 : ∀ k mm, mm (vbOf E + 6) = k → k ≤ D.P.d → (paR 6).eval E mm = k :=
    fun k mm h hk => pa_R hF (by norm_num) h (by omega)
  refine wp_mono (pa_loop (E := E) (progs := progs) hLen (by decide) D.P.d I
    (fun c mm => c ≤ D.P.d * (paCoreC E D a + 400) + 20 ∧ PaInv E D m mm D.P.d a ∧
      ∀ x, x ⊆ range D.P.n → ZOK E D x m s → ∀ j : Fin D.P.d, PaWRow E D x mm a j)
    ?_ ?_ ?_ 0 m1 0 ⟨by omega, h60, hI0, by omega, fun x _ _ j hj => absurd hj (by omega)⟩) ?_
  · rintro k mm acc ⟨hk, h6, hI, hacc, hrows⟩ hc
    have := pa_lt_eq (r6 k mm h6 hk) (hE.eD mm) (by omega) hc
    have hkd : k = D.P.d := by omega
    subst hkd
    refine ⟨?_, hI, fun x hx hz j => hrows x hx hz j j.isLt⟩
    simp only [Ex.size, paRowCond, paR, paD, scalE]; omega
  · rintro k mm acc ⟨hk, h6, hI, hacc, hrows⟩ hc
    exact pa_lt_ne (r6 k mm h6 hk) (hE.eD mm) (by omega) hc
  · rintro k mm acc ⟨hk, h6, hI, hacc, hrows⟩ hc
    have hkd := pa_lt_ne (r6 k mm h6 hk) (hE.eD mm) (by omega) hc
    refine wp_mono (pa_rowW hG hM hR hF hE hinv (j := ⟨k, hkd⟩) hI hb hroom haB h6) ?_
    rintro c2 m2 ⟨hc2, hI2, h62, hoth, hnew⟩
    refine ⟨by omega, h62, hI2, ?_, fun x hx hz j hj => ?_⟩
    · rw [Nat.succ_mul]; simp only [Ex.size, paRowCond, paR, paD, scalE]; omega
    · have hz' : ZOK E D x mm (a * D.P.w) := fun j' s' h1 h2 => by
        have : j'.val * D.P.ell + s' < D.P.d * D.P.ell := pa_jl j'.isLt h2
        rw [Nat.add_assoc, hI.pr _ (by omega), ← Nat.add_assoc]; exact hz j' s' (by omega) h2
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · obtain ⟨o1, o2, o3⟩ := hoth j (show j.val ≠ k by omega)
        exact (hrows x hx hz j hj').frame o1 o2 o3
      · have hjj : j = ⟨k, hkd⟩ := Fin.ext hj'
        rw [hjj]; exact hnew x hx hz'
  · rintro c mm ⟨hc, hI, hrows⟩
    have hfpm := hI.fp_hi
    have hfpl := hI.fp_lo
    refine hQ _ mm ⟨?_, by omega, ?_, hI.fresh⟩ ?_ ?_ ?_ ?_
    · obtain ⟨y', hy'⟩ := hb.pay
      exact ⟨y', fun b hb' => by rw [hI.low b (by omega)]; exact hy' b hb'⟩
    · rw [Nat.mul_comm] at hfpm; have := hb.fp_hi; omega
    · show mm (vbOf E + 3) = s
      rw [hI.c3]; exact hsc
    · intro y' hy' b hb'
      rw [hI.low b (by omega)]; exact hy' b hb'
    · apply pa_cost hF haB.le
      simp only [Ex.size, paC, paR, paD, scalE] at hc1 hc ⊢; omega
    · intro x hx hz
      refine ⟨fun j s' h1 h2 => ?_, fun j => hrows x hx hz j⟩
      have : j.val * D.P.ell + s' < D.P.d * D.P.ell := pa_jl j.isLt h2
      rw [Nat.add_assoc, hI.pr _ (by omega), ← Nat.add_assoc]; exact hz j s' h1 h2
end PhWord
open LinearSetReconciliation327.Main Finset
section Final
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_listAt_add (m : ℕ → ℕ) (b n k : ℕ) :
    listAt m b (n + k) = listAt m b n ++ (List.range k).map (fun i => m (b + (n + i))) := by
  unfold listAt; rw [List.range_add, List.map_append, List.map_map]; rfl
theorem pa_listAt_congr {m m' : ℕ → ℕ} {b n : ℕ} (h : ∀ i < n, m' (b + i) = m (b + i)) :
    listAt m' b n = listAt m b n := by
  unfold listAt
  apply List.map_congr_left
  intro i hi; exact h i (List.mem_range.1 hi)
def PaXMem (D : M2 F) (x : Finset ℕ) (k u : ℕ) : Prop :=
  ∃ j : Fin D.P.d, j.val < k ∧ ∃ (v : ℕ) (h : v * D.P.d + j.val < D.P.n),
    v ∈ (D.candA x j D.P.B).getD ∅ ∧ u = (D.lr.1.symm ⟨v * D.P.d + j.val, h⟩).val
theorem pa_mod_row {v j d : ℕ} (hj : j < d) : (v * d + j) % d = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem pa_list_step {x : Finset ℕ} {k : ℕ} (hk : k < D.P.d) {old R : List ℕ}
    (hold : old.Nodup ∧ ∀ u, u ∈ old ↔ PaXMem D x k u)
    (hR : R.Nodup ∧ ∀ u, u ∈ R ↔ ∃ v ∈ (D.candA x ⟨k, hk⟩ D.P.B).getD ∅,
      ∃ h : v * D.P.d + k < D.P.n, u = (D.lr.1.symm ⟨v * D.P.d + k, h⟩).val) :
    (old ++ R).Nodup ∧ ∀ u, u ∈ old ++ R ↔ PaXMem D x (k + 1) u := by
  refine ⟨hold.1.append hR.1 ?_, fun u => ?_⟩
  · intro u h1 h2
    obtain ⟨j, hj, v, h, -, rfl⟩ := (hold.2 _).1 h1
    obtain ⟨v', -, h', he⟩ := (hR.2 _).1 h2
    have := D.lr.1.symm.injective (Fin.ext he)
    have h3 : v * D.P.d + j.val = v' * D.P.d + k := congrArg Fin.val this
    have h4 : (v * D.P.d + j.val) % D.P.d = (v' * D.P.d + k) % D.P.d := by rw [h3]
    rw [pa_mod_row j.isLt, pa_mod_row hk] at h4
    omega
  · rw [List.mem_append, hold.2, hR.2]
    constructor
    · rintro (⟨j, hj, v, h, hv, rfl⟩ | ⟨v, hv, h, rfl⟩)
      · exact ⟨j, by omega, v, h, hv, rfl⟩
      · exact ⟨⟨k, hk⟩, by simp, v, h, hv, rfl⟩
    · rintro ⟨j, hj, v, h, hv, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · exact Or.inl ⟨j, hj', v, h, hv, rfl⟩
      · have hjj : j = ⟨k, hk⟩ := Fin.ext hj'
        subst hjj
        exact Or.inr ⟨v, hv, h, rfl⟩
theorem pa_rowF (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (hF : PaF E D)
    (hE : PaE E D) (hinv : InvRoom E D) {m mm : ℕ → ℕ} {h : ℕ} {j : Fin D.P.d}
    (hI : PaInv E D m mm j.val D.P.B) (hb : Base2 E D m h) (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    (h6 : mm (vbOf E + 6) = j.val) (hnx : mm (vbOf E + 4) ≤ j.val * D.P.B) :
    WP G progs E paRowF mm (fun c m' => c ≤ paCoreC E D D.P.B + 300 ∧
      PaInv E D m m' (j.val + 1) D.P.B ∧ m' (vbOf E + 6) = j.val + 1 ∧
      m' (vbOf E + 4) ≤ (j.val + 1) * D.P.B ∧
      (∀ i < mm (vbOf E + 4), m' ((lay E).XL + i) = mm ((lay E).XL + i)) ∧
      (∀ i, mm (vbOf E + 4) ≤ i → i < m' (vbOf E + 4) → m' ((lay E).XL + i) < D.P.n) ∧
      ∀ x, x ⊆ range D.P.n → ZOK E D x mm (D.P.B * D.P.w) → ∃ R : List ℕ,
        listAt m' (lay E).XL (m' (vbOf E + 4)) = listAt mm (lay E).XL (mm (vbOf E + 4)) ++ R ∧
        R.Nodup ∧ ∀ u, u ∈ R ↔ ∃ v ∈ (D.candA x j D.P.B).getD ∅,
          ∃ h : v * D.P.d + j.val < D.P.n, u = (D.lr.1.symm ⟨v * D.P.d + j.val, h⟩).val) := by
  have hLen : LenOK G := hG.1
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have harr := hF.arr
  have hwk := hF.work
  unfold paArr at harr
  have hpr := hE.lPR
  have hsyn := hE.lSYN; have hxl := hE.lXL; have htop := hE.lTop
  have hfl := hb.fp_lo
  have hIfl := hI.fp_lo
  have hj := j.isLt
  have hjB : (j.val + 1) * D.P.B ≤ D.P.d * D.P.B := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hjB
  have hr := hI.row hF hE hb hroom hj le_rfl h6 (by omega)
  refine wp_seq (wp_mono (pa_core hG hM hR hF hE hinv hr) ?_)
  rintro c2 m2 ⟨hc2, hfr2, hfp2, hRS, hfresh2, hxq, h15, hok, hgd⟩
  have hI2 := hI.core hF hE hfr2 hfp2 hRS hfresh2 (by omega)
  have glow : ∀ k, k < 10 → k ≠ 2 → m2 (vbOf E + k) = mm (vbOf E + k) := fun k hk hk2 =>
    hfr2 _ (by omega) (pa_notW_low hF hE (by omega)) (by omega) (by unfold fpCell; omega)
  have h6' : m2 (vbOf E + 6) = j.val := by rw [glow 6 (by norm_num) (by norm_num)]; exact h6
  have h4' : m2 (vbOf E + 4) = mm (vbOf E + 4) := glow 4 (by norm_num) (by norm_num)
  have hokL : m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W) ≤ D.P.B := by
    rcases h15 with h0 | h1
    · rw [h0, zero_mul]; omega
    · rw [h1, one_mul]; exact (hok h1).1
  refine wp_mono (pa_tailF hLen hF h6' hj h15 (by rw [h4']; omega)) ?_
  rintro c3 m3 ⟨hc3, rfl⟩
  have gx : ∀ i, Function.update (Function.update m2 (vbOf E + 4) (m2 (vbOf E + 4) + m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W)))
      (vbOf E + 6) (j.val + 1) ((lay E).XL + i) = m2 ((lay E).XL + i) := fun i => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have e4 : Function.update (Function.update m2 (vbOf E + 4) (m2 (vbOf E + 4) + m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W)))
      (vbOf E + 6) (j.val + 1) (vbOf E + 4) = mm (vbOf E + 4) + m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W) := by
    rw [Function.update_of_ne (by omega), Function.update_self, h4']
  refine ⟨?_, ?_, Function.update_self _ _ _, by rw [e4, Nat.succ_mul]; omega, fun i hi => ?_,
    fun i hi1 hi2 => ?_, fun x hx hz => ?_⟩
  · omega
  · exact PaInv.upd hF hE (PaInv.upd hF hE hI2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by unfold fpCell; omega) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold fpCell; omega) (by omega)
      (by omega)
  · rw [gx]; exact hxq i hi
  · rw [e4] at hi2
    rw [gx]
    rcases h15 with h0 | h1
    · rw [h0, zero_mul] at hi2; omega
    · rw [h1, one_mul] at hi2
      have := (hok h1).2 (i - mm (vbOf E + 4)) (by omega)
      rwa [show mm (vbOf E + 4) + (i - mm (vbOf E + 4)) = i by omega] at this
  · obtain ⟨hn, hs⟩ := hgd x ⟨hx, hz⟩
    rw [e4]
    have hpre : listAt (Function.update (Function.update m2 (vbOf E + 4)
        (m2 (vbOf E + 4) + m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W))) (vbOf E + 6) (j.val + 1)) (lay E).XL (mm (vbOf E + 4)) =
        listAt mm (lay E).XL (mm (vbOf E + 4)) :=
      pa_listAt_congr (fun i hi => by rw [gx]; exact hxq i hi)
    rcases hc : D.candA x j D.P.B with _ | C
    · have h0 : m2 (vbOf E + 15) = 0 := hn hc
      refine ⟨[], ?_, List.nodup_nil, fun u => ?_⟩
      · have hlen : mm (vbOf E + 4) + m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W) =
            mm (vbOf E + 4) := by rw [h0, zero_mul, Nat.add_zero]
        rw [hlen, hpre, List.append_nil]
      · simp
    · obtain ⟨h1, -, hnd, hmem⟩ := hs C hc
      refine ⟨(List.range (m2 (vbOf E + 145) % 2 ^ E.W)).map (fun i => m2 ((lay E).XL + (mm (vbOf E + 4) + i))), ?_, hnd,
        fun u => by rw [hmem u]; simp⟩
      have hlen : mm (vbOf E + 4) + m2 (vbOf E + 15) * (m2 (vbOf E + 145) % 2 ^ E.W) =
          mm (vbOf E + 4) + m2 (vbOf E + 145) % 2 ^ E.W := by rw [h1, one_mul]
      rw [hlen, pa_listAt_add, hpre]
      congr 1
      apply List.map_congr_left
      intro i _; exact gx _
theorem wp_phFinal_impl (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D)
    (hinv : InvRoom E D) {m : ℕ → ℕ} {h : ℕ}
    (hb : Base2 E D m h) (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * D.P.d) → (∀ y', PayOK E D m y' → PayOK E D m' y') →
      XLB E D m' →
      c ≤ cK * (D.P.d * ((tplAt E.det (kapPin D.P.ell D.P.B)).fuelDec + D.P.ell + D.P.B + 1)) →
      (∀ x, x ⊆ range D.P.n → ZOK E D x m D.P.ell → XLOK E D x m') →
      Q c m') :
    WP G progs E phFinalImpl m Q := by
  have hLen : LenOK G := hG.1
  have hF := paF_of hM hR
  have hE := paE_of hM hF hinv
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have harr := hF.arr
  have hwk := hF.work
  unfold paArr at harr
  have hpr := hE.lPR
  have hsyn := hE.lSYN; have hxl := hE.lXL; have htop := hE.lTop
  have hfl := hb.fp_lo
  have hpay := hF.pay
  have hell : D.P.ell = D.P.B * D.P.w := hF.ell
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), hE.eB]
  set m0 := Function.update (Function.update m (vbOf E + 4) 0) (vbOf E + 7) D.P.B with hm0
  refine wp_seq (wp_mono (pa_pre hLen hM hF hE (m := m0) (a := D.P.B)
    (by rw [hm0, Function.update_self]) le_rfl) ?_)
  rintro c1 m1 ⟨hc1, rfl⟩
  have g1 : ∀ x, x ≠ vbOf E + 4 → x ≠ vbOf E + 6 → x ≠ vbOf E + 7 → x ≠ vbOf E + 8 →
      x ≠ vbOf E + 9 →
      Function.update (Function.update (Function.update m0 (vbOf E + 8) (D.Wp D.P.B))
        (vbOf E + 9) (wordsOf (D.Wp D.P.B) (D.P.B * D.P.w))) (vbOf E + 6) 0 x = m x :=
    fun x h4 h6 h7 h8 h9 => by
      rw [Function.update_of_ne h6, Function.update_of_ne h9, Function.update_of_ne h8, hm0,
        Function.update_of_ne h7, Function.update_of_ne h4]
  set m1 := Function.update (Function.update (Function.update m0 (vbOf E + 8) (D.Wp D.P.B))
    (vbOf E + 9) (wordsOf (D.Wp D.P.B) (D.P.B * D.P.w))) (vbOf E + 6) 0 with hm1
  have hfp1 : m1 (fpCell E) = m (fpCell E) := g1 _ (by unfold fpCell; omega)
    (by unfold fpCell; omega) (by unfold fpCell; omega) (by unfold fpCell; omega)
    (by unfold fpCell; omega)
  have hI0 : PaInv E D m m1 0 D.P.B :=
    { c7 := by rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hm0, Function.update_self]
      c8 := by rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      c9 := by rw [hm1, Function.update_of_ne (by omega), Function.update_self]
      low := fun x hx => g1 x (by omega) (by omega) (by omega) (by omega) (by omega)
      c3 := g1 _ (by omega) (by omega) (by omega) (by omega) (by omega)
      pr := fun q hq => g1 _ (by omega) (by omega) (by omega) (by omega) (by omega)
      fp_lo := by rw [hfp1]
      fp_hi := by rw [hfp1]; omega
      fresh := fun x hx => by
        rw [hfp1] at hx
        rw [g1 x (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hb.fresh x hx }
  have h60 : m1 (vbOf E + 6) = 0 := by rw [hm1, Function.update_self]
  have h40 : m1 (vbOf E + 4) = 0 := by
    rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hm0, Function.update_of_ne (by omega), Function.update_self]
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun k mm acc => k ≤ D.P.d ∧ mm (vbOf E + 6) = k ∧
    PaInv E D m mm k D.P.B ∧ acc ≤ k * (paCoreC E D D.P.B + 400) ∧
    mm (vbOf E + 4) ≤ k * D.P.B ∧ (∀ i < mm (vbOf E + 4), mm ((lay E).XL + i) < D.P.n) ∧
    ∀ x, x ⊆ range D.P.n → ZOK E D x m D.P.ell →
      (listAt mm (lay E).XL (mm (vbOf E + 4))).Nodup ∧
      ∀ u, u ∈ listAt mm (lay E).XL (mm (vbOf E + 4)) ↔ PaXMem D x k u
  have r6 : ∀ k mm, mm (vbOf E + 6) = k → k ≤ D.P.d → (paR 6).eval E mm = k :=
    fun k mm h hk => pa_R hF (by norm_num) h (by omega)
  refine wp_mono (pa_loop (E := E) (progs := progs) hLen (by decide) D.P.d I
    (fun c mm => c ≤ D.P.d * (paCoreC E D D.P.B + 400) + 20 ∧ PaInv E D m mm D.P.d D.P.B ∧
      mm (vbOf E + 4) ≤ D.P.d * D.P.B ∧ (∀ i < mm (vbOf E + 4), mm ((lay E).XL + i) < D.P.n) ∧
      ∀ x, x ⊆ range D.P.n → ZOK E D x m D.P.ell →
        (listAt mm (lay E).XL (mm (vbOf E + 4))).Nodup ∧
        ∀ u, u ∈ listAt mm (lay E).XL (mm (vbOf E + 4)) ↔ PaXMem D x D.P.d u)
    ?_ ?_ ?_ 0 m1 0 ⟨by omega, h60, hI0, by omega, by rw [h40]; omega,
      fun i hi => by rw [h40] at hi; omega, fun x _ _ => by
        rw [h40]
        refine ⟨List.nodup_nil, fun u => ?_⟩
        simp only [listAt, List.range_zero, List.map_nil, List.not_mem_nil, false_iff]
        rintro ⟨j, hj, -⟩; omega⟩) ?_
  · rintro k mm acc ⟨hk, h6, hI, hacc, hnx, hxlt, hlist⟩ hc
    have := pa_lt_eq (r6 k mm h6 hk) (hE.eD mm) (by omega) hc
    have hkd : k = D.P.d := by omega
    subst hkd
    refine ⟨?_, hI, hnx, hxlt, hlist⟩
    simp only [Ex.size, paRowCond, paR, paD, scalE]; omega
  · rintro k mm acc ⟨hk, h6, hI, hacc, hnx, hxlt, hlist⟩ hc
    exact pa_lt_ne (r6 k mm h6 hk) (hE.eD mm) (by omega) hc
  · rintro k mm acc ⟨hk, h6, hI, hacc, hnx, hxlt, hlist⟩ hc
    have hkd := pa_lt_ne (r6 k mm h6 hk) (hE.eD mm) (by omega) hc
    refine wp_mono (pa_rowF hG hM hR hF hE hinv (j := ⟨k, hkd⟩) hI hb hroom h6 hnx) ?_
    rintro c2 m2 ⟨hc2, hI2, h62, hnx2, hpre2, hnew2, hrow2⟩
    refine ⟨by omega, h62, hI2, ?_, hnx2, fun i hi => ?_, fun x hx hz => ?_⟩
    · rw [Nat.succ_mul]; simp only [Ex.size, paRowCond, paR, paD, scalE]; omega
    · by_cases hi' : i < mm (vbOf E + 4)
      · rw [hpre2 i hi']; exact hxlt i hi'
      · exact hnew2 i (by omega) hi
    · have hz' : ZOK E D x mm (D.P.B * D.P.w) := fun j' s' h1 h2 => by
        have : j'.val * D.P.ell + s' < D.P.d * D.P.ell := pa_jl j'.isLt h2
        rw [Nat.add_assoc, hI.pr _ (by omega), ← Nat.add_assoc]
        exact hz j' s' (by omega) h2
      obtain ⟨R, hR1, hR2, hR3⟩ := hrow2 x hx hz'
      rw [hR1]
      exact pa_list_step hkd (hlist x hx hz) ⟨hR2, hR3⟩
  · rintro c mm ⟨hc, hI, hnx, hxlt, hlist⟩
    have hfpm := hI.fp_hi
    have hfpl := hI.fp_lo
    refine hQ _ mm ⟨?_, by omega, ?_, hI.fresh⟩ ?_ ⟨hnx, hxlt⟩ ?_ ?_
    · obtain ⟨y', hy'⟩ := hb.pay
      exact ⟨y', fun b hb' => by rw [hI.low b (by omega)]; exact hy' b hb'⟩
    · rw [Nat.mul_comm] at hfpm; have := hb.fp_hi; omega
    · intro y' hy' b hb'
      rw [hI.low b (by omega)]; exact hy' b hb'
    · apply pa_cost hF le_rfl
      simp only [Ex.size, paC, paR, paD, scalE] at hc1 hc ⊢; omega
    · intro x hx hz
      obtain ⟨hnd, hmem⟩ := hlist x hx hz
      refine ⟨hnd, fun v => (hmem v).trans ?_⟩
      rw [mem_xhat_iff D hF.d_pos]
      constructor
      · rintro ⟨j, -, v', h', hv, rfl⟩; exact ⟨j, v', h', hv, rfl⟩
      · rintro ⟨j, v', h', hv, rfl⟩; exact ⟨j, j.isLt, v', h', hv, rfl⟩
end Final
end LinearSetReconciliation327.Main.Z

end


