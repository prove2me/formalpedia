-- Prove2me | Definitions.hex_9d.hex_a5.Def_LinearSetReconciliation327_Main_ZR_PhA3
-- name    : LinearSetReconciliation327_Main_ZR_PhA3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:55:12.61243+00:00
-- url     : https://prove2.me/theorems/9da55c7d-a9bf-559b-a96d-7bff7dd99f7d
-- title:
--   Theorem 6.5 library chunk PhA3
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_09.hex_c7.Def_LinearSetReconciliation327_Main_ZR_PhA2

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
section ValidAll
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem paAcc_succ (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) (a i : ℕ) :
    paAcc E D m a (i + 1) =
      paAcc E D m a i ^^^ (E.det (E.det dPow + paEntV E m i * D.P.B + a) % 2 ^ E.W) := by
  unfold paAcc; rw [List.range_succ, List.foldl_append]; rfl
theorem pa_valid (hG : EmuOK G) (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D)
    {m2 : ℕ → ℕ} {j : Fin D.P.d} {a fp0 : ℕ} (hv : PaV E D m2 j a fp0) :
    WP G progs E (.seq paOk0 paEnt) m2 (fun c m3 => c ≤ (callK + 400) * a + 200 ∧
      FrV E D m3 m2 ∧ (m3 (vbOf E + 15) = 0 ∨ m3 (vbOf E + 15) = 1) ∧
      (paCond E D m2 j.val a → m3 (vbOf E + 15) = 1) ∧
      (m3 (vbOf E + 15) = 1 → paCond E D m2 j.val a ∧
        (∀ i < m2 (vbOf E + 145) % 2 ^ E.W, m3 ((lay E).XL + (m2 (vbOf E + 4) + i)) =
          E.permInv 0 (paEntV E m2 i * D.P.d + j.val) % 2 ^ E.W) ∧
        (a < D.P.B → m3 (vbOf E + 16) = paAcc E D m2 a (m2 (vbOf E + 145) % 2 ^ E.W))) ∧
      (∀ q < m2 (vbOf E + 4), m3 ((lay E).XL + q) = m2 ((lay E).XL + q))) := by
  have hLen : LenOK G := hG.1
  have hxl0 := hE.lXL
  have hwk0 := hF.work
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have haB := hv.a_le
  set P := 2 ^ E.W with hP
  have hP1 : 1 < P := Nat.one_lt_two_pow (by omega)
  set L := m2 (vbOf E + 145) % P with hL
  set r2 := m2 (vbOf E + 146) % P with hr2
  set RL := rowLen D.P.n D.P.d j.val with hRL
  set ok0 := if r2 ≠ 0 ∧ L ≤ a then 1 else 0 with hok0
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have e0 : (Ex.mul (.lt (.c 0) (paR 146)) (.lt (paR 145) (.add (paR 7) (.c 1)))).eval E m2 =
      ok0 := by
    rw [pe_mul (pe_lt (pe_c (by omega)) (pa_R' hF (by norm_num)) (by omega))
      (pe_lt (pa_R' hF (by norm_num)) (pe_add (pa_R hF (by norm_num) hv.c7 (by omega))
        (pe_c (by omega)) (by omega)) (by omega)) (by split_ifs <;> omega)]
    rw [hok0]; simp only [← hP]; split_ifs <;> omega
  rw [pa_C hF (by norm_num), e0]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  set m5 := Function.update (Function.update m2 (vbOf E + 15) ok0) (vbOf E + 16) 0 with hm5
  have f5 : FrV E D m5 m2 := fun x a1 a2 a3 _ _ _ => by
    rw [hm5, Function.update_of_ne a3, Function.update_of_ne a2]
  have h15 : m5 (vbOf E + 15) = ok0 := by
    rw [hm5, Function.update_of_ne (by omega), Function.update_self]
  have hcs : ∀ c, c ≤ (callK + 330) * L + 120 → L ≤ a → c ≤ (callK + 400) * a + 120 := by
    intro c hc hLa
    have : (callK + 330) * L ≤ (callK + 400) * a := Nat.mul_le_mul (by omega) hLa
    omega
  refine wp_ite (by decide) (fun hok => ?_) (fun hok => ?_)
  · rw [pa_R hF (by norm_num) h15 (by rw [hok0]; split_ifs <;> omega)] at hok
    have hc0 : r2 ≠ 0 ∧ L ≤ a := by
      by_contra h; rw [hok0, if_neg h] at hok; exact hok rfl
    have hok1 : ok0 = 1 := by rw [hok0, if_pos hc0]
    refine wp_seq (wp_store (by decide) (by decide) ?_)
    rw [pa_C hF (by norm_num), pe_c (by omega)]
    set m6 := Function.update m5 (vbOf E + 10) 0 with hm6
    let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun i m acc => m (vbOf E + 10) = i ∧ i ≤ L ∧
      FrV E D m m2 ∧
      m (vbOf E + 15) = (if ∀ i' < i, paEntV E m2 i' < RL then 1 else 0) ∧
      m (vbOf E + 16) < P ∧
      ((∀ i' < i, paEntV E m2 i' < RL) → a < D.P.B → m (vbOf E + 16) = paAcc E D m2 a i) ∧
      (∀ i' < i, paEntV E m2 i' < RL → m ((lay E).XL + (m2 (vbOf E + 4) + i')) =
        E.permInv 0 (paEntV E m2 i' * D.P.d + j.val) % P) ∧ acc ≤ (callK + 330) * i ∧
      (∀ q < m2 (vbOf E + 4), m ((lay E).XL + q) = m2 ((lay E).XL + q))
    have r145 : ∀ m : ℕ → ℕ, FrV E D m m2 → (paR 145).eval E m = L := fun m hm => by
      rw [pa_R' hF (by norm_num), pa_FrV_low hF hE hm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have r10 : ∀ m : ℕ → ℕ, ∀ i, m (vbOf E + 10) = i → i ≤ L → (paR 10).eval E m = i :=
      fun m i h hi => pa_R hF (by norm_num) h (by omega)
    refine wp_mono (pa_loop (E := E) (progs := progs) hLen (by decide) L I
      (fun c m' => c ≤ (callK + 330) * L + 20 ∧ FrV E D m' m2 ∧
        m' (vbOf E + 15) = (if ∀ i' < L, paEntV E m2 i' < RL then 1 else 0) ∧
        ((∀ i' < L, paEntV E m2 i' < RL) → a < D.P.B → m' (vbOf E + 16) = paAcc E D m2 a L) ∧
        (∀ i' < L, paEntV E m2 i' < RL → m' ((lay E).XL + (m2 (vbOf E + 4) + i')) =
          E.permInv 0 (paEntV E m2 i' * D.P.d + j.val) % P) ∧
        (∀ q < m2 (vbOf E + 4), m' ((lay E).XL + q) = m2 ((lay E).XL + q))) ?_ ?_ ?_ 0 m6 0
        ⟨by rw [hm6, Function.update_self], by omega,
          fun x a1 a2 a3 a4 a5 a6 => by rw [hm6, Function.update_of_ne a1]; exact f5 x a1 a2 a3 a4 a5 a6,
          by rw [hm6, Function.update_of_ne (by omega), h15, hok1, if_pos (fun _ h => absurd h (by omega))],
          by rw [hm6, Function.update_of_ne (by omega), hm5, Function.update_self]; omega,
          fun _ _ => by rw [hm6, Function.update_of_ne (by omega), hm5, Function.update_self]; rfl,
          fun i' h => absurd h (by omega), le_refl _, fun q hq => by
            rw [hm6, Function.update_of_ne (by omega), hm5, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]⟩) ?_
    · rintro i m acc ⟨h10, hi, hfr, h15', h16', hacc', hxl, hacc, hxq⟩ hc
      have := pa_lt_eq (r10 m i h10 hi) (r145 m hfr) (by omega) hc
      have hiL : i = L := by omega
      subst hiL
      exact ⟨by simp only [Ex.size, paR, scalE]; omega, hfr, h15', hacc', hxl, hxq⟩
    · rintro i m acc ⟨h10, hi, hfr, h15', h16', hacc', hxl, hacc, hxq⟩ hc
      exact pa_lt_ne (r10 m i h10 hi) (r145 m hfr) (by omega) hc
    · rintro i m acc ⟨h10, hi, hfr, h15', h16', hacc', hxl, hacc, hxq⟩ hc
      have hiL := pa_lt_ne (r10 m i h10 hi) (r145 m hfr) (by omega) hc
      refine wp_mono (pa_entbody hG hM hF hE hv hfr h10 (by omega) (by rw [h15']; split_ifs <;> omega)
        h16') ?_
      rintro c1 m1 ⟨hc1, hfr1, h10', h15'', h16'', hacc1, hxl1, hoth⟩
      refine ⟨h10', by omega, hfr1, ?_, h16'', fun hall haB' => ?_, fun i' hi' hv' => ?_, ?_,
        fun q hq => by rw [hoth q (by omega)]; exact hxq q hq⟩
      · rw [h15'', h15']
        by_cases hT : paEntV E m2 i < RL
        · rw [if_pos hT]
          by_cases hall : ∀ i' < i, paEntV E m2 i' < RL
          · rw [if_pos hall, if_pos (fun i' hi' => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
              · exact hall i' h
              · rw [h]; exact hT)]
          · rw [if_neg hall, if_neg (fun h => hall (fun i' hi' => h i' (by omega)))]
        · rw [if_neg hT, if_neg (fun h => hT (h i (by omega)))]
      · rw [hacc1 (hall i (by omega)) haB', hacc' (fun i' hi' => hall i' (by omega)) haB',
          paAcc_succ]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · rw [hoth _ (by omega)]; exact hxl i' h hv'
        · subst h; exact hxl1 hv'
      · rw [Nat.mul_succ]; simp only [Ex.size, paR, scalE] at hc1 ⊢; omega
    · rintro c m' ⟨hc, hfr, h15', hacc', hxl, hxq⟩
      refine ⟨?_, hfr, by rw [h15']; split_ifs <;> simp, fun hcond => ?_, fun h1 => ?_, hxq⟩
      · have := hcs _ (le_refl _) hc0.2
        simp only [Ex.size, paR, paC, scalE] at hc ⊢; omega
      · rw [h15', if_pos hcond.2.2]
      · have hall : ∀ i' < L, paEntV E m2 i' < RL := by
          by_contra h; rw [h15', if_neg h] at h1; exact zero_ne_one h1
        exact ⟨⟨hc0.1, hc0.2, hall⟩, fun i hi => hxl i hi (hall i hi), hacc' hall⟩
  · rw [pa_R hF (by norm_num) h15 (by rw [hok0]; split_ifs <;> omega)] at hok
    refine wp_skip ⟨?_, f5, Or.inl (by rw [h15, hok]), fun hcond => ?_, fun h1 => ?_, fun q hq => by
      rw [hm5, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
    · simp only [Ex.size, paR, paC, scalE]; omega
    · exfalso; rw [hok0, if_pos ⟨hcond.1, hcond.2.1⟩] at hok; exact one_ne_zero hok
    · rw [h15, hok] at h1; exact absurd h1 zero_ne_one
end ValidAll
open LinearSetReconciliation327.Main Finset
theorem pa_foldl_congr (L : List ℕ) (f g : ℕ → ℕ) (h : ∀ v ∈ L, f v = g v) (acc : ℕ) :
    L.foldl (fun a v => a ^^^ f v) acc = L.foldl (fun a v => a ^^^ g v) acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons v L ih =>
    simp only [List.foldl_cons]
    rw [h v (by simp)]
    exact ih (fun u hu => h u (by simp [hu])) _
section Core
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_suppV_card {N : ℕ} (v : Fin N → ZMod 2) :
    (suppV v).card ≤ (univ.filter fun i => v i = 1).card := by
  unfold suppV; exact card_image_le
theorem pa_cand_math (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D) {x : Finset ℕ}
    {j : Fin D.P.d} {a fp0 : ℕ} {m2 : ℕ → ℕ} (hv : PaV E D m2 j a fp0)
    (hout : PaOut E D x j a m2) :
    (D.candA x j a = none → ¬ paCond E D m2 j.val a) ∧
    ∀ C, D.candA x j a = some C → paCond E D m2 j.val a ∧
      ((List.range (m2 (vbOf E + 145) % 2 ^ E.W)).map (paEntV E m2)).Nodup ∧
      ∀ u, u ∈ (List.range (m2 (vbOf E + 145) % 2 ^ E.W)).map (paEntV E m2) ↔ u ∈ C := by
  obtain ⟨s', hregs, hVV, hmem0, hrb, hpos, hzero⟩ := hout
  have hW := hF.W8
  have haB := hv.a_le
  obtain ⟨hWp1, hWp2, -⟩ := hF.Wp a haB
  set P := 2 ^ E.W with hP
  have hP4 : 4 * 2 ^ D.Wp a ≤ P := by
    rw [hP, show E.W = 2 + (E.W - 2) by omega, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg0 : 1 ≤ 2 ^ D.Wp a := Nat.one_le_two_pow
  have hc := hF.cfg
  have er : ∀ r : Fin 16, m2 (vbOf E + 144 + r.val) = s'.regs r := fun r => by
    rw [show vbOf E + 144 + r.val = cfgOf E + 16 + r.val by rw [hc]]; exact hregs r
  have e0 : m2 (vbOf E + 144) % P = s'.regs 0 := by
    have := er 0; simp only [Fin.val_zero, Nat.add_zero] at this
    rw [this, Nat.mod_eq_of_lt (by have := hrb 0; omega)]
  have e1 : m2 (vbOf E + 145) % P = s'.regs 1 := by
    have := er 1; simp only [Fin.val_one] at this
    rw [this, Nat.mod_eq_of_lt (by have := hrb 1; omega)]
  have e2 : m2 (vbOf E + 146) % P = s'.regs 2 := by
    have := er 2; simp only [Fin.val_two] at this
    rw [this, Nat.mod_eq_of_lt (by have := hrb 2; omega)]
  have hvs : m2 (vbOf E + 139) % P = (tplAt E.det (kapPin D.P.ell a)).vsize := by
    have := congrArg Cfg.vsize hv.cfg
    simp only [readCfg, tplCfg] at this
    rw [hc] at this; rw [show vbOf E + 139 = vbOf E + 128 + 11 by omega, this]
    apply Nat.mod_eq_of_lt
    have := hv.t_vs; have := hv.fp_hi; have := hF.cap; unfold rsM at *; omega
  have hent : ∀ i, i < s'.regs 1 → paEntV E m2 i = s'.mem (s'.regs 0 + i) % P := fun i hi => by
    have h0 := hrb 0; have h1 := hrb 1
    unfold paEntV
    rw [e0, Nat.mod_eq_of_lt (by omega), hvs]
    split_ifs with h
    · rw [hVV _ h]
    · rw [hmem0 _ (by omega), Nat.zero_mod]
  set L := m2 (vbOf E + 145) % P with hL
  set RL := rowLen D.P.n D.P.d j.val with hRL
  have key : ∀ v : Fin D.P.N → ZMod 2, OutputsSupport s' v →
      (List.range L).map (paEntV E m2) = outList s' := fun v hos => by
    unfold outList
    rw [e1]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [hent i hi]
    have hm : s'.mem (s'.regs 0 + i) ∈ outList s' := by
      unfold outList; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    obtain ⟨u, hu, -⟩ := (hos.2 _).1 hm
    have := hF.big; have := hF.cap
    have : u.val < P := by have := u.isLt; omega
    rw [Nat.mod_eq_of_lt (by rw [← hu]; exact this)]
  have hd1 := hM.d_pos
  have hι := hM.addr
  refine ⟨fun hnone hcond => ?_, fun C hC => ?_⟩
  · have hc1 : s'.regs 2 ≠ 0 := by rw [← e2]; exact hcond.1
    obtain ⟨v, hcard, hsyn, hos⟩ := hpos hc1
    have hk := key v hos
    obtain ⟨-, hmem⟩ := outputsSupport_supp _ v s' hos
    have := candA_of_pin D hd1 hι x j a haB v hcard hsyn
    rw [hnone, if_pos] at this
    · exact absurd this (by simp)
    · intro u hu
      rw [← hmem, ← hk] at hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
      exact Finset.mem_range.2 (hcond.2.2 i (List.mem_range.1 hi))
  · have hr2 : s'.regs 2 ≠ 0 := by
      intro h0
      have := candA_none_of_pin D hd1 hι x j a haB (hzero h0)
      rw [hC] at this; exact absurd this (by simp)
    obtain ⟨v, hcard, hsyn, hos⟩ := hpos hr2
    have hk := key v hos
    obtain ⟨hnd, hmem⟩ := outputsSupport_supp _ v s' hos
    have hcp := candA_of_pin D hd1 hι x j a haB v hcard hsyn
    rw [hC] at hcp
    split_ifs at hcp with hsub
    · have hCv : C = suppV v := (Option.some_inj.1 hcp)
      rw [hk]
      refine ⟨⟨by show m2 (vbOf E + 146) % P ≠ 0; rw [e2]; exact hr2, ?_, fun i hi => ?_⟩, hnd, fun u => by rw [hmem, hCv]⟩
      · have hlen : (outList s').length = L := by rw [← hk]; simp
        have htf : (outList s').toFinset = suppV v := by
          ext u; rw [List.mem_toFinset, hmem]
        have hcardL : (suppV v).card = L := by
          rw [← htf, List.toFinset_card_of_nodup hnd, hlen]
        have := pa_suppV_card v
        show L ≤ a
        omega
      · have hm : paEntV E m2 i ∈ outList s' := by
          rw [← hk]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
        rw [hmem] at hm
        exact Finset.mem_range.1 (hsub hm)
theorem pa_acc_math (hM : M2OK progs E D) (hF : PaF E D) {m2 : ℕ → ℕ} {j : Fin D.P.d} {a L : ℕ}
    (haB : a < D.P.B) (C : Finset ℕ)
    (hnd : ((List.range L).map (paEntV E m2)).Nodup)
    (hmem : ∀ u, u ∈ (List.range L).map (paEntV E m2) ↔ u ∈ C)
    (hlt : ∀ i < L, paEntV E m2 i < rowLen D.P.n D.P.d j.val) :
    paAcc E D m2 a L = encF D.b (TopParams.power D.ι (2 * a + 1) C) := by
  set lst := (List.range L).map (paEntV E m2) with hlst
  have hW := hF.W8
  have hwW := hF.wW
  have hpw : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨-, -, hpow⟩ := hM.field
  have e1 : paAcc E D m2 a L =
      lst.foldl (fun acc v => acc ^^^ (E.det (E.det dPow + v * D.P.B + a) % 2 ^ E.W)) 0 := by
    unfold paAcc; rw [hlst, List.foldl_map]
  have e2 : lst.foldl (fun acc v => acc ^^^ (E.det (E.det dPow + v * D.P.B + a) % 2 ^ E.W)) 0 =
      lst.foldl (fun acc v => acc ^^^ encF D.b (D.ι v ^ (2 * a + 1))) 0 := by
    apply pa_foldl_congr
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have hN : paEntV E m2 i < D.P.N :=
      lt_of_lt_of_le (hlt i (List.mem_range.1 hi)) (pa_rowLen_le_N D.P hM.d_pos j.val)
    rw [hpow _ hN a haB, Nat.mod_eq_of_lt (lt_of_lt_of_le (encF_lt D _) hpw)]
  rw [e1, e2, ← encF_list_sum D lst (fun v => D.ι v ^ (2 * a + 1))]
  congr 1
  unfold TopParams.power
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext u; rw [List.mem_toFinset, hmem]
theorem pa_xl_math (hM : M2OK progs E D) (hF : PaF E D) {m2 m3 : ℕ → ℕ} {j : Fin D.P.d}
    {L nx : ℕ} {C : Finset ℕ}
    (hnd : ((List.range L).map (paEntV E m2)).Nodup)
    (hmem : ∀ u, u ∈ (List.range L).map (paEntV E m2) ↔ u ∈ C)
    (hlt : ∀ i < L, paEntV E m2 i < rowLen D.P.n D.P.d j.val)
    (hxl : ∀ i < L, m3 ((lay E).XL + (nx + i)) =
      E.permInv 0 (paEntV E m2 i * D.P.d + j.val) % 2 ^ E.W) :
    ((List.range L).map (fun i => m3 ((lay E).XL + (nx + i)))).Nodup ∧
    ∀ u, u ∈ (List.range L).map (fun i => m3 ((lay E).XL + (nx + i))) ↔
      ∃ v ∈ C, ∃ h : v * D.P.d + j.val < D.P.n, u = (D.lr.1.symm ⟨v * D.P.d + j.val, h⟩).val := by
  have hbig := hF.big; have hcap := hF.cap
  have hsd := hM.seed.2.1
  have hrow : ∀ t, t < rowLen D.P.n D.P.d j.val → t * D.P.d + j.val < D.P.n := fun t ht =>
    lt_of_lt_rowLen D.P.n D.P.d j.val t j.isLt ht
  have hg : ∀ t (ht : t * D.P.d + j.val < D.P.n), E.permInv 0 (t * D.P.d + j.val) % 2 ^ E.W =
      (D.lr.1.symm ⟨t * D.P.d + j.val, ht⟩).val := fun t ht => by
    rw [hsd ⟨_, ht⟩]
    apply Nat.mod_eq_of_lt
    have := (D.lr.1.symm ⟨t * D.P.d + j.val, ht⟩).isLt
    have := pa_fpCap_lt hF
    omega
  have hC : ∀ t ∈ C, t < rowLen D.P.n D.P.d j.val := fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ((hmem t).2 ht)
    exact hlt i (List.mem_range.1 hi)
  have heq : (List.range L).map (fun i => m3 ((lay E).XL + (nx + i))) =
      ((List.range L).map (paEntV E m2)).map
        (fun t => E.permInv 0 (t * D.P.d + j.val) % 2 ^ E.W) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact hxl i (List.mem_range.1 hi)
  rw [heq]
  refine ⟨hnd.map_on ?_, fun u => ?_⟩
  · intro t1 h1 t2 h2 he
    have r1 := hC t1 ((hmem t1).1 h1)
    have r2 := hC t2 ((hmem t2).1 h2)
    rw [hg t1 (hrow t1 r1), hg t2 (hrow t2 r2)] at he
    have := D.lr.1.symm.injective (Fin.ext he)
    have h3 : t1 * D.P.d + j.val = t2 * D.P.d + j.val := congrArg Fin.val this
    have h4 : t1 * D.P.d = t2 * D.P.d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by have := hM.d_pos; omega) h4
  · constructor
    · intro hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
      have htC := (hmem t).1 ht
      exact ⟨t, htC, hrow t (hC t htC), hg t _⟩
    · rintro ⟨v, hv, h, rfl⟩
      exact List.mem_map.2 ⟨v, (hmem v).2 hv, hg v h⟩
theorem pa_xl_lt (hM : M2OK progs E D) (hF : PaF E D) {j : Fin D.P.d} {t : ℕ}
    (ht : t < rowLen D.P.n D.P.d j.val) :
    E.permInv 0 (t * D.P.d + j.val) % 2 ^ E.W < D.P.n := by
  have h := lt_of_lt_rowLen D.P.n D.P.d j.val t j.isLt ht
  rw [hM.seed.2.1 ⟨_, h⟩]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (D.lr.1.symm ⟨_, h⟩).isLt
noncomputable def paCoreC (E : RAMEnv) (D : M2 F) (a : ℕ) : ℕ :=
  callK * ((tplAt E.det (kapPin D.P.ell a)).fuelDec + D.P.ell + 1) + (callK + 400) * a +
    550 * D.P.ell + 500 * D.P.B + 350
theorem pa_core (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (hF : PaF E D)
    (hE : PaE E D) (hinv : InvRoom E D) {m : ℕ → ℕ} {j : Fin D.P.d} {a : ℕ}
    (hr : PaRow E D m j a) :
    WP G progs E paCore m (fun c m' => c ≤ paCoreC E D a ∧
      (∀ x, x < m (fpCell E) → ¬ paW E D x → ¬ ((lay E).XL ≤ x ∧ x < (lay E).XL + D.P.d * D.P.B) →
        x ≠ fpCell E → m' x = m x) ∧
      m' (fpCell E) = m (fpCell E) + (tplAt E.det (kapPin D.P.ell a)).RS ∧
      (tplAt E.det (kapPin D.P.ell a)).RS ≤ rsM E ∧
      Fresh m' (m (fpCell E) + (tplAt E.det (kapPin D.P.ell a)).RS) ∧
      (∀ q < m (vbOf E + 4), m' ((lay E).XL + q) = m ((lay E).XL + q)) ∧
      (m' (vbOf E + 15) = 0 ∨ m' (vbOf E + 15) = 1) ∧
      (m' (vbOf E + 15) = 1 → m' (vbOf E + 145) % 2 ^ E.W ≤ a ∧
        ∀ i < m' (vbOf E + 145) % 2 ^ E.W, m' ((lay E).XL + (m (vbOf E + 4) + i)) < D.P.n) ∧
      ∀ x, Gd E D x m a →
        (D.candA x j a = none → m' (vbOf E + 15) = 0) ∧
        ∀ C, D.candA x j a = some C → m' (vbOf E + 15) = 1 ∧
          (a < D.P.B → m' (vbOf E + 16) = encF D.b (TopParams.power D.ι (2 * a + 1) C)) ∧
          ((List.range (m' (vbOf E + 145) % 2 ^ E.W)).map
            (fun i => m' ((lay E).XL + (m (vbOf E + 4) + i)))).Nodup ∧
          ∀ u, u ∈ (List.range (m' (vbOf E + 145) % 2 ^ E.W)).map
              (fun i => m' ((lay E).XL + (m (vbOf E + 4) + i))) ↔
            ∃ v ∈ C, ∃ h : v * D.P.d + j.val < D.P.n,
              u = (D.lr.1.symm ⟨v * D.P.d + j.val, h⟩).val) := by
  have hLen : LenOK G := hG.1
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hc := hF.cfg
  have hwk := hF.work
  have hxl := hE.lXL
  have htop := hE.lTop
  have hpay := hF.pay
  have haB := hr.a_le
  have hfplo := hr.fplo
  have hfphi := hr.fphi
  obtain ⟨tl1, tl2, tl3, tl4, tl5, tl6, tl7, tl8⟩ := hR.tpl_lt (kapPin D.P.ell a)
    (by unfold kapPin kapCR; omega)
  have hRS : (tplAt E.det (kapPin D.P.ell a)).RS ≤ rsM E := tl8
  have tWc := (hM.tplP a haB).1
  have hWp := (hF.Wp a haB).1
  refine wp_seq (wp_mono (pa_clr hLen hF hE hr) ?_)
  rintro c1 m1 ⟨hc1, hf1, hz1⟩
  have hr1 := hr.frame hF hE hf1
  refine wp_seq (wp_mono (pa_syn hLen hM hF hE hinv hr1 hz1) ?_)
  rintro c2 m2 ⟨hc2, hf2, hs2, hslt2⟩
  have hr2 := hr1.frame hF hE hf2
  have hf12 : ∀ x, ¬ paW E D x → m2 x = m x := fun x hx => (hf2 x hx).trans (hf1 x hx)
  have hfp2 : m2 (fpCell E) = m (fpCell E) := hf12 _ (pa_notW_low hF hE (by unfold fpCell; omega))
  refine wp_seq (wp_mono (pa_call hG hM hR hF hE hr2 (fun x hx => hs2 x
    (Gd.frame hF hE hx (fun y hy => (hf2 y hy).symm))) hslt2) ?_)
  rintro c3 m3 ⟨hc3, hf3, hfp3, hfr3, hcfg3, hout3⟩
  have g3 : ∀ k, k < 128 → k ≠ 2 → m3 (vbOf E + k) = m2 (vbOf E + k) := fun k hk hk2 =>
    hf3 _ (by have := hr2.fplo; omega) (Or.inl (by omega)) (by unfold fpCell; omega)
  have hv : PaV E D m3 j a (m2 (fpCell E)) :=
    { c6 := by rw [g3 6 (by norm_num) (by norm_num)]; exact hr2.c6
      c7 := by rw [g3 7 (by norm_num) (by norm_num)]; exact hr2.c7
      a_le := haB
      nx := by rw [g3 4 (by norm_num) (by norm_num)]; exact hr2.nx
      cfg := hcfg3
      fp_lo := hr2.fplo
      fp_hi := hr2.fphi
      t_pw := (hM.tplP a haB).2.1
      t_bo := (hM.tplP a haB).2.2.2.1
      t_Wc := by rw [tWc]; exact hWp
      t_vs := by unfold rsM; omega
      t_Mb := (hM.tplP a haB).2.2.1 }
  refine wp_mono (pa_valid hG hM hF hE hv) ?_
  rintro c4 m4 ⟨hc4, hfr4, h15, hcond, hok, hxq⟩
  have hWin : ∀ x, vbOf E + 10 ≤ x → x < vbOf E + 192 → paW E D x := fun x h1 h2 => Or.inl ⟨h1, h2⟩
  have e4 : m3 (vbOf E + 4) = m (vbOf E + 4) :=
    (g3 4 (by norm_num) (by norm_num)).trans (hf12 _ (pa_notW_low hF hE (by omega)))
  have e145 : m4 (vbOf E + 145) = m3 (vbOf E + 145) :=
    pa_FrV_low hF hE hfr4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnx := hr.nx
  refine ⟨?_, fun x hx hnW hnXL hne => ?_, ?_, hRS, fun x hx => ?_, fun q hq => ?_, h15,
    fun h1 => ?_, fun x hx => ?_⟩
  · unfold paCoreC; omega
  · have h34 : ¬ (cfgOf E + 34 ≤ x ∧ x < cfgOf E + 64) := fun h =>
      hnW (hWin _ (by omega) (by omega))
    rw [hfr4 x (by rintro rfl; exact hnW (hWin _ (by omega) (by omega)))
      (by rintro rfl; exact hnW (hWin _ (by omega) (by omega)))
      (by rintro rfl; exact hnW (hWin _ (by omega) (by omega)))
      (by rintro rfl; exact hnW (hWin _ (by omega) (by omega))) hnXL h34]
    rw [hf3 x (by omega) (by
      by_contra h
      exact hnW (hWin _ (by omega) (by omega))) hne]
    exact hf12 x hnW
  · have : m4 (fpCell E) = m3 (fpCell E) :=
      hfr4 _ (by unfold fpCell; omega) (by unfold fpCell; omega) (by unfold fpCell; omega)
        (by unfold fpCell; omega) (by unfold fpCell; omega) (by unfold fpCell; omega)
    rw [this, hfp3, hfp2]
  · rw [hfr4 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hfr3 x (by rw [hfp2]; exact hx)
  · rw [hxq q (by rw [e4]; exact hq)]
    rw [hf3 _ (by omega) (Or.inr (by omega)) (by unfold fpCell; omega)]
    exact hf12 _ (pa_notW_xl hF hE (by omega))
  · obtain ⟨⟨-, hLa, hall⟩, hxlv, -⟩ := hok h1
    rw [e145]
    refine ⟨hLa, fun i hi => ?_⟩
    rw [← e4, hxlv i hi]
    exact pa_xl_lt hM hF (hall i hi)
  · have hx2 : Gd E D x m2 a := Gd.frame hF hE hx (fun y hy => hf12 y hy)
    have hcm := pa_cand_math hM hF hE hv (hout3 x hx2)
    refine ⟨fun hn => ?_, fun C hC => ?_⟩
    · rcases h15 with h0 | h1
      · exact h0
      · exact absurd (hok h1).1 (hcm.1 hn)
    · obtain ⟨hpc, hnd, hmem⟩ := hcm.2 C hC
      have h1 := hcond hpc
      obtain ⟨-, hxlv, hacc⟩ := hok h1
      rw [e145]
      have hxlv' : ∀ i < m3 (vbOf E + 145) % 2 ^ E.W, m4 ((lay E).XL + (m (vbOf E + 4) + i)) =
          E.permInv 0 (paEntV E m3 i * D.P.d + j.val) % 2 ^ E.W := fun i hi => by
        rw [← e4]; exact hxlv i hi
      refine ⟨h1, fun haB' => ?_, pa_xl_math hM hF hnd hmem hpc.2.2 hxlv'⟩
      rw [hacc haB']
      exact pa_acc_math hM hF haB' C hnd hmem hpc.2.2
end Core
open LinearSetReconciliation327.Main Finset
section Tail
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_2W (W : ℕ) (hW : 1 ≤ W) : 2 * W ≤ 2 ^ W := by
  have h1 : W - 1 < 2 ^ (W - 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega
theorem pa_ell2 (E : RAMEnv) (D : M2 F) : 2 * D.P.ell ≤ fpCap E D := by
  obtain ⟨X, hX⟩ : ∃ X, X = (D.P.d + 2) * (D.P.ell + D.P.B + 2) *
      (D.P.n + D.P.resid + E.det dRSmax + 2) := ⟨_, rfl⟩
  have e : fpCap E D = E.det dFree + 2 ^ 19 * X := by unfold fpCap; rw [hX]; ring
  have h1 : D.P.ell + D.P.B + 2 ≤ (D.P.d + 2) * (D.P.ell + D.P.B + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (D.P.d + 2) * (D.P.ell + D.P.B + 2) ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [e]
  have : (2 : ℕ) ^ 19 = 524288 := by norm_num
  rw [this]; omega
theorem pa_wc (hM : M2OK progs E D) {a : ℕ} (ha : a ≤ D.P.B) :
    E.det (E.det dTpl + 16 * (D.P.ell + a)) = D.Wp a := by
  have := (hM.tplP a ha).1
  simp only [tplAt, tWc, kapPin, Nat.add_zero] at this
  exact this
theorem pa_pre (hG : LenOK G) (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ}
    {a : ℕ} (hm7 : m (vbOf E + 7) = a) (ha : a ≤ D.P.B) :
    WP G progs E paPre m (fun c m' => c ≤ 100 ∧
      m' = Function.update (Function.update (Function.update m (vbOf E + 8) (D.Wp a))
        (vbOf E + 9) (wordsOf (D.Wp a) (a * D.P.w))) (vbOf E + 6) 0) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have htpl := hF.tplB
  have hWp := (hF.Wp a ha).1
  have hWp1 := (hF.Wp a ha).2.1
  have hWl : D.Wp a < 2 ^ E.W := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (by omega))
  have haw : a * D.P.w ≤ D.P.ell := by rw [hF.ell]; exact Nat.mul_le_mul_right _ ha
  have r7 : (paR 7).eval E m = a := pa_R hF (by norm_num) hm7 (by omega)
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have e8 : (Ex.det (.add (paD dTpl) (.mul (.c 16) paKap))).eval E m = D.Wp a := by
    have hk : paKap.eval E m = D.P.ell + a := pe_add (hE.eEll m) r7 (by omega)
    rw [pe_det (pe_add (hE.eTpl m) (pe_mul (pe_c (by omega)) hk (by omega)) (by omega))
      (by rw [pa_wc hM ha]; exact hWl), pa_wc hM ha]
  rw [pa_C hF (by norm_num), e8]
  set m1 := Function.update m (vbOf E + 8) (D.Wp a) with hm1
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have m17 : m1 (vbOf E + 7) = a := by rw [hm1, Function.update_of_ne (by omega)]; exact hm7
  have m18 : m1 (vbOf E + 8) = D.Wp a := by rw [hm1, Function.update_self]
  have r7' : (paR 7).eval E m1 = a := pa_R hF (by norm_num) m17 (by omega)
  have r8' : (paR 8).eval E m1 = D.Wp a := pa_R hF (by norm_num) m18 hWl
  have e9 : (Ex.div (.sub (.add (.mul (paR 7) (paD dW)) (paR 8)) (.c 1)) (paR 8)).eval E m1 =
      wordsOf (D.Wp a) (a * D.P.w) := by
    have hWl2 := pa_2W E.W (by omega)
    have hl2 := pa_ell2 E D
    have b1 : a * D.P.w < 2 ^ E.W := by omega
    have b2 : a * D.P.w + D.Wp a < 2 ^ E.W := by omega
    rw [pe_div (pe_sub (pe_add (pe_mul r7' (hE.eW m1) b1) r8' b2) (pe_c (by omega))
      (by omega) b2) r8' (by omega)]
    rfl
  rw [pa_C hF (by norm_num), e9]
  refine wp_store (by decide) (by decide) ?_
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  exact ⟨by simp only [Ex.size, paC, paR, paD, paKap, scalE]; omega, rfl⟩
theorem pa_cw_val (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ}
    {j : Fin D.P.d} {a : ℕ} (hm6 : m (vbOf E + 6) = j.val) (hm7 : m (vbOf E + 7) = a)
    (haB : a < D.P.B) (C : Finset ℕ)
    (h16 : m (vbOf E + 16) = encF D.b (TopParams.power D.ι (2 * a + 1) C)) :
    paCWEx.eval E m = D.cwA j a C := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hmul := hF.mulB
  have hwW := hF.wW
  have hpw : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
  set α := ((D.lr.2 j ⟨a, haB⟩ : Fˣ) : F) with hα
  set Pw := TopParams.power D.ι (2 * a + 1) C with hPw
  have hs : E.coeff 0 (j.val * D.P.B + a) + 1 = encF D.b α := hM.seed.2.2 j ⟨a, haB⟩
  have hA := encF_lt D α
  have hP := encF_lt D Pw
  have hjB : j.val * D.P.B + a < D.P.d * D.P.B := pa_jl j.isLt haB
  have e6 : (paR 6).eval E m = j.val := pa_R hF (by norm_num) hm6 (by omega)
  have e7 : (paR 7).eval E m = a := pa_R hF (by norm_num) hm7 (by omega)
  have e16 : (paR 16).eval E m = encF D.b Pw := pa_R hF (by norm_num) h16 (by omega)
  have ec : (Ex.coeff (.c 0) (.add (.mul (paR 6) (paD dB)) (paR 7))).eval E m =
      E.coeff 0 (j.val * D.P.B + a) :=
    pe_coeff (pe_c (by omega)) (pe_add (pe_mul e6 (hE.eB m) (by omega)) e7 (by omega))
      (by omega)
  have ec1 : (Ex.add (.coeff (.c 0) (.add (.mul (paR 6) (paD dB)) (paR 7))) (.c 1)).eval E m =
      encF D.b α := by
    rw [pe_add ec (pe_c (by omega)) (by omega)]; exact hs
  have hQ : encF D.b α * 2 ^ D.P.w + 2 ^ D.P.w ≤ 2 ^ D.P.w * 2 ^ D.P.w := by
    have := Nat.mul_le_mul_right (2 ^ D.P.w) (show encF D.b α + 1 ≤ 2 ^ D.P.w by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have esh := pe_shl (m := m) ec1 (hE.eW m) (by omega)
  have hsum : E.det dMul + encF D.b α * 2 ^ D.P.w + encF D.b Pw < 2 ^ E.W := by omega
  unfold paCWEx
  rw [pe_det (pe_add (pe_add (hE.eMul m) esh (by omega)) e16 hsum)
    (by rw [hM.field.1]; exact lt_of_lt_of_le (encF_lt D _) hpw), hM.field.1]
  unfold M2.cwA; rw [dif_pos haB]
theorem pa_tailW (hG : LenOK G) (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D)
    {m : ℕ → ℕ} {j : Fin D.P.d} {a : ℕ} (hm6 : m (vbOf E + 6) = j.val) (hm7 : m (vbOf E + 7) = a)
    (h15 : m (vbOf E + 15) = 0 ∨ m (vbOf E + 15) = 1) :
    WP G progs E paTailW m (fun c m' => c ≤ 200 ∧ ∃ V,
      m' = Function.update (Function.update (Function.update (Function.update m
        ((lay E).CW + j.val) V) ((lay E).CF + j.val) (m (vbOf E + 15))) ((lay E).MM + j.val) 0)
        (vbOf E + 6) (j.val + 1) ∧
      ∀ C, a < D.P.B → m (vbOf E + 16) = encF D.b (TopParams.power D.ι (2 * a + 1) C) →
        V = D.cwA j a C) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have harr := hF.arr
  have hwk := hF.work
  have hcw := hE.lCW; have hcf := hE.lCF; have hmm := hE.lMM
  unfold paArr at harr
  have hj := j.isLt
  have e6 : (paR 6).eval E m = j.val := pa_R hF (by norm_num) hm6 (by omega)
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pe_add (pa_eCW hF hE) e6 (by omega)]
  set V := paCWEx.eval E m with hV
  set m1 := Function.update m ((lay E).CW + j.val) V with hm1
  have g1 : ∀ k, k < 4096 → m1 (vbOf E + k) = m (vbOf E + k) := fun k hk => by
    rw [hm1, Function.update_of_ne (by omega)]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have e6' : (paR 6).eval E m1 = j.val := pa_R hF (by norm_num) (by rw [g1 6 (by norm_num)]; exact hm6)
    (by omega)
  have e15 : (paR 15).eval E m1 = m (vbOf E + 15) :=
    pa_R hF (by norm_num) (g1 15 (by norm_num)) (by rcases h15 with h | h <;> rw [h] <;> omega)
  rw [pe_add (pa_eCF hF hE) e6' (by omega), e15]
  set m2 := Function.update m1 ((lay E).CF + j.val) (m (vbOf E + 15)) with hm2
  have g2 : ∀ k, k < 4096 → m2 (vbOf E + k) = m (vbOf E + k) := fun k hk => by
    rw [hm2, Function.update_of_ne (by omega)]; exact g1 k hk
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have e6'' : (paR 6).eval E m2 = j.val := pa_R hF (by norm_num) (by rw [g2 6 (by norm_num)]; exact hm6)
    (by omega)
  rw [pe_add (pa_eMM hF hE) e6'' (by omega), pe_c (by omega)]
  set m3 := Function.update m2 ((lay E).MM + j.val) 0 with hm3
  have g3 : ∀ k, k < 4096 → m3 (vbOf E + k) = m (vbOf E + k) := fun k hk => by
    rw [hm3, Function.update_of_ne (by omega)]; exact g2 k hk
  refine wp_store (by decide) (by decide) ?_
  have e6''' : (paR 6).eval E m3 = j.val :=
    pa_R hF (by norm_num) (by rw [g3 6 (by norm_num)]; exact hm6) (by omega)
  rw [pa_C hF (by norm_num), pe_add e6''' (pe_c (by omega)) (by omega)]
  refine ⟨?_, V, rfl, fun C haB h16 => ?_⟩
  · simp only [Ex.size, paC, paR, paD, paCW, paCF, paMM, paPR, paCWEx, scalE]; omega
  · rw [hV]; exact pa_cw_val hM hF hE hm6 hm7 haB C h16
theorem pa_tailF (hG : LenOK G) (hF : PaF E D) {m : ℕ → ℕ} {j : ℕ}
    (hm6 : m (vbOf E + 6) = j) (hj : j < D.P.d)
    (h15 : m (vbOf E + 15) = 0 ∨ m (vbOf E + 15) = 1)
    (hb : m (vbOf E + 4) + m (vbOf E + 15) * (m (vbOf E + 145) % 2 ^ E.W) ≤ D.P.d * D.P.B) :
    WP G progs E paTailF m (fun c m' => c ≤ 100 ∧
      m' = Function.update (Function.update m (vbOf E + 4)
        (m (vbOf E + 4) + m (vbOf E + 15) * (m (vbOf E + 145) % 2 ^ E.W))) (vbOf E + 6) (j + 1)) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hok : m (vbOf E + 15) ≤ 1 := by omega
  have e4 : (paR 4).eval E m = m (vbOf E + 4) := pa_R hF (by norm_num) rfl (by
    have := Nat.le_add_right (m (vbOf E + 4)) (m (vbOf E + 15) * (m (vbOf E + 145) % 2 ^ E.W))
    omega)
  have e15 : (paR 15).eval E m = m (vbOf E + 15) := pa_R hF (by norm_num) rfl (by omega)
  have e145 : (paR 145).eval E m = m (vbOf E + 145) % 2 ^ E.W := pa_R' hF (by norm_num)
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_add e4 (pe_mul e15 e145 (by
    rcases h15 with h | h <;> rw [h]
    · simp only [zero_mul]; omega
    · rw [one_mul]; exact Nat.mod_lt _ (by positivity))) (by omega)]
  refine wp_store (by decide) (by decide) ?_
  have e6 : (paR 6).eval E (Function.update m (vbOf E + 4)
      (m (vbOf E + 4) + m (vbOf E + 15) * (m (vbOf E + 145) % 2 ^ E.W))) = j :=
    pa_R hF (by norm_num) (by rw [Function.update_of_ne (by omega)]; exact hm6) (by omega)
  rw [pa_C hF (by norm_num), pe_add e6 (pe_c (by omega)) (by omega)]
  exact ⟨by simp only [Ex.size, paC, paR, scalE]; omega, rfl⟩
end Tail
open LinearSetReconciliation327.Main Finset
section Inv
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
structure PaInv (E : RAMEnv) (D : M2 F) (m mm : ℕ → ℕ) (k a : ℕ) : Prop where
  c7 : mm (vbOf E + 7) = a
  c8 : mm (vbOf E + 8) = D.Wp a
  c9 : mm (vbOf E + 9) = wordsOf (D.Wp a) (a * D.P.w)
  low : ∀ x, x < vbOf E → mm x = m x
  c3 : mm (vbOf E + 3) = m (vbOf E + 3)
  pr : ∀ q < D.P.d * D.P.ell, mm ((lay E).PR + q) = m ((lay E).PR + q)
  fp_lo : m (fpCell E) ≤ mm (fpCell E)
  fp_hi : mm (fpCell E) ≤ m (fpCell E) + k * rsM E
  fresh : Fresh mm (mm (fpCell E))
theorem PaInv.row (hF : PaF E D) (hE : PaE E D) {m mm : ℕ → ℕ} {k a h : ℕ}
    (hI : PaInv E D m mm k a) (hb : Base2 E D m h) (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    (hk : k < D.P.d) (ha : a ≤ D.P.B) {j : Fin D.P.d} (h6 : mm (vbOf E + 6) = j.val)
    (hnx : mm (vbOf E + 4) + a ≤ D.P.d * D.P.B) : PaRow E D mm j a := by
  have hk1 : (k + 1) * rsM E ≤ D.P.d * rsM E := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at hk1
  have hcomm : rsM E * D.P.d = D.P.d * rsM E := Nat.mul_comm _ _
  have := hI.fp_hi; have := hI.fp_lo; have := hb.fp_hi; have := hb.fp_lo
  have hpay := hF.pay
  refine ⟨ha, h6, hI.c7, hI.c8, hI.c9, hnx, by omega, by omega, hI.fresh, ?_⟩
  obtain ⟨y', hy'⟩ := hb.pay
  exact ⟨y', fun b hb' => by rw [hI.low b (by omega)]; exact hy' b hb'⟩
theorem PaInv.upd (hF : PaF E D) (hE : PaE E D) {m mm : ℕ → ℕ} {k a : ℕ}
    (hI : PaInv E D m mm k a) {x v : ℕ} (h1 : vbOf E ≤ x) (h3 : x ≠ vbOf E + 3)
    (h7 : x ≠ vbOf E + 7) (h8 : x ≠ vbOf E + 8) (h9 : x ≠ vbOf E + 9) (hfp : x ≠ fpCell E)
    (hpr : ¬ ((lay E).PR ≤ x ∧ x < (lay E).PR + D.P.d * D.P.ell)) (hlt : x < m (fpCell E)) :
    PaInv E D m (Function.update mm x v) k a := by
  have efp : Function.update mm x v (fpCell E) = mm (fpCell E) := Function.update_of_ne hfp.symm _ _
  refine ⟨by rw [Function.update_of_ne h7.symm]; exact hI.c7,
    by rw [Function.update_of_ne h8.symm]; exact hI.c8,
    by rw [Function.update_of_ne h9.symm]; exact hI.c9,
    fun y hy => by rw [Function.update_of_ne (by omega)]; exact hI.low y hy,
    by rw [Function.update_of_ne h3.symm]; exact hI.c3,
    fun q hq => by rw [Function.update_of_ne (fun h => hpr (by rw [← h]; omega))]; exact hI.pr q hq,
    by rw [efp]; exact hI.fp_lo, by rw [efp]; exact hI.fp_hi, ?_⟩
  rw [efp]; intro y hy
  have := hI.fp_lo
  rw [Function.update_of_ne (by omega)]; exact hI.fresh y hy
theorem PaInv.core (hF : PaF E D) (hE : PaE E D) {m mm m2 : ℕ → ℕ} {k a RS : ℕ}
    (hI : PaInv E D m mm k a)
    (hfr : ∀ x, x < mm (fpCell E) → ¬ paW E D x →
      ¬ ((lay E).XL ≤ x ∧ x < (lay E).XL + D.P.d * D.P.B) → x ≠ fpCell E → m2 x = mm x)
    (hfp : m2 (fpCell E) = mm (fpCell E) + RS) (hRS : RS ≤ rsM E)
    (hfresh : Fresh m2 (mm (fpCell E) + RS)) (hlo : (lay E).top ≤ mm (fpCell E)) :
    PaInv E D m m2 (k + 1) a := by
  have hwk := hF.work; have hxl := hE.lXL; have htop := hE.lTop; have hpr := hE.lPR
  have hsyn := hE.lSYN
  have g : ∀ q, q < 10 → q ≠ 2 → m2 (vbOf E + q) = mm (vbOf E + q) := fun q hq hq2 =>
    hfr _ (by omega) (pa_notW_low hF hE (by omega)) (by omega) (by unfold fpCell; omega)
  have hpay := hF.pay
  refine ⟨by rw [g 7 (by norm_num) (by norm_num)]; exact hI.c7,
    by rw [g 8 (by norm_num) (by norm_num)]; exact hI.c8,
    by rw [g 9 (by norm_num) (by norm_num)]; exact hI.c9,
    fun y hy => by
      rw [hfr y (by omega) (pa_notW_low hF hE (by omega)) (by omega) (by unfold fpCell; omega)]
      exact hI.low y hy,
    by rw [g 3 (by norm_num) (by norm_num)]; exact hI.c3,
    fun q hq => by
      rw [hfr _ (by omega) (pa_notW_mid hF hE (by omega) (by omega)) (by omega)
        (by unfold fpCell; omega)]
      exact hI.pr q hq,
    by rw [hfp]; have := hI.fp_lo; omega,
    by rw [hfp, Nat.succ_mul]; have := hI.fp_hi; omega,
    by rw [hfp]; exact hfresh⟩
end Inv
open LinearSetReconciliation327.Main Finset
section Word
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
def PaWRow (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (m : ℕ → ℕ) (a : ℕ) (j : Fin D.P.d) : Prop :=
  (D.candA x j a = none → m ((lay E).CF + j.val) = 0) ∧
    ∀ C, D.candA x j a = some C →
      m ((lay E).CF + j.val) = 1 ∧ m ((lay E).CW + j.val) = D.cwA j a C ∧
      (m ((lay E).MM + j.val) = 0 ↔
        ∀ k' < 0, ((D.cwA j a C / 2 ^ k' % 2 : ℕ) : ZMod 2) = D.cbitN x j (a * D.P.w + k'))
theorem PaWRow.frame {x : Finset ℕ} {m m' : ℕ → ℕ} {a : ℕ} {j : Fin D.P.d}
    (hw : PaWRow E D x m a j) (h1 : m' ((lay E).CW + j.val) = m ((lay E).CW + j.val))
    (h2 : m' ((lay E).CF + j.val) = m ((lay E).CF + j.val))
    (h3 : m' ((lay E).MM + j.val) = m ((lay E).MM + j.val)) : PaWRow E D x m' a j := by
  refine ⟨fun hn => by rw [h2]; exact hw.1 hn, fun C hC => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hw.2 C hC
  exact ⟨by rw [h2]; exact a1, by rw [h1]; exact a2, by rw [h3]; exact a3⟩
end Word
end LinearSetReconciliation327.Main.Z
end


