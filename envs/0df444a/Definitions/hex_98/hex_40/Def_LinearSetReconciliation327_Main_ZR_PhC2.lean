-- Prove2me | Definitions.hex_98.hex_40.Def_LinearSetReconciliation327_Main_ZR_PhC2
-- name    : LinearSetReconciliation327_Main_ZR_PhC2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:30.446807+00:00
-- url     : https://prove2.me/theorems/98401102-86e1-5b72-9631-26a07bc3b4ac
-- title:
--   Theorem 6.5 library chunk PhC2
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_5d.hex_96.Def_LinearSetReconciliation327_Main_ZR_PhC1

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
section TogLoop
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pc_togLoop_ok (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (hf : PcRF E D)
    {m1 : ℕ → ℕ} {h fp0 nX : ℕ} (y1 : Fin D.Mtot → ZMod 2)
    (hy1 : PayOK E D m1 y1) (hfp : m1 (fpCell E) = fp0) (hfr : Fresh m1 fp0)
    (htop : (lay E).top ≤ fp0) (hfph : fp0 ≤ h)
    (hroom : h + rsM E * (D.P.d * D.P.B + 1) ≤ fpCap E D)
    (h6 : m1 (E.det dVB + 6) = (lay E).XL) (h7 : m1 (E.det dVB + 7) = 0)
    (hnX : m1 (E.det dVB + sNX) = nX) (hnXB : nX ≤ D.P.d * D.P.B)
    (hent : ∀ i < nX, m1 ((lay E).XL + i) < D.P.n) :
    WP G progs E pcTogLoop m1 (fun c m2 =>
      c ≤ (callK * ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) + 100) * nX + 100 ∧
      m2 (fpCell E) = fp0 + (tplAt E.det (kapCR D.P.ell D.P.B)).RS * nX ∧
      Fresh m2 (fp0 + (tplAt E.det (kapCR D.P.ell D.P.B)).RS * nX) ∧
      (∀ x, wordsOf E.W D.Mtot ≤ x → x < fp0 → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) →
        x ≠ fpCell E → x ≠ E.det dVB + 7 → m2 x = m1 x) ∧
      PayOK E D m2 (y1 + embedBlock D.boCR (D.Hcr (pcSum D.P.n (listAt m1 (lay E).XL nX))))) := by
  have hG' : LenOK G := hG.1
  set tp := tplAt E.det (kapCR D.P.ell D.P.B) with htp
  set VB := E.det dVB with hVB
  set P := 2 ^ E.W with hP
  set XL := (lay E).XL with hXLd
  have hF := hf.F
  have hW8 := hF.W8
  have hcap := hF.cap
  have hwk := hF.work
  have hpay := hF.pay
  have hcfg := hF.cfg
  have hvb := hF.vb
  have hfpc : fpCell E = VB + 2 := by unfold fpCell; rw [hvb]
  have hbig := hF.big
  have hfree := hF.free
  have h1P : 1 < P := by have : (2 : ℕ) ^ 1 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega); simp at this; omega
  have hXLtop : XL + D.P.d * D.P.B ≤ (lay E).top := by rw [hf.htop, hf.hEL]; omega
  have hfreeXL : E.det dFree ≤ XL := by rw [hXLd, hf.hXL]; omega
  obtain ⟨tWc, tpw, tbo, tMb, tvs, tag, tEcW⟩ := hM.tplR
  obtain ⟨tl1, tl2, tl3, tl4, tl5, tl6, tl7, tl8⟩ := hR.tpl_lt _ le_rfl
  have hwc := hR.Wcr_le
  have hnW := hf.nW
  have hRSle : tp.RS ≤ rsM E := tl8
  have hRSmul : ∀ i ≤ D.P.d * D.P.B, tp.RS * (i + 1) ≤ rsM E * (D.P.d * D.P.B + 1) :=
    fun i hi => Nat.mul_le_mul hRSle (by omega)
  have ev : ∀ (m : ℕ → ℕ) (k : ℕ), k < 4096 → (pcRd k).eval E m = m (VB + k) % P :=
    fun m k hk => pc_ev_m' (hf.eScal m k hk)
  let A := callK * (tp.fuelUp + 1) + 100
  let FR : (ℕ → ℕ) → Prop := fun m => ∀ x, wordsOf E.W D.Mtot ≤ x → x < fp0 →
    (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E → x ≠ VB + 7 → m x = m1 x
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun i m acc => i ≤ nX ∧ m (VB + 7) = i ∧
    m (fpCell E) = fp0 + tp.RS * i ∧ Fresh m (fp0 + tp.RS * i) ∧ FR m ∧
    PayOK E D m (y1 + embedBlock D.boCR (D.Hcr (pcSum D.P.n (listAt m1 XL i)))) ∧ acc ≤ A * i
  have hnXP : nX < P := by omega
  have hcond : ∀ i m acc, I i m acc → (Ex.lt (pcRd 7) (pcRd sNX)).eval E m =
      if i < nX then 1 else 0 := by
    rintro i m acc ⟨hi, h7', -, -, hfr', -⟩
    rw [pc_ev_lt (ev m 7 (by decide)) (ev m sNX (by decide)) h1P, h7',
      hfr' _ (by simp only [sNX]; omega) (by simp only [sNX]; omega)
        (by rw [hcfg]; simp only [sNX]; omega) (by rw [hfpc]; simp only [sNX]; omega)
        (by simp only [sNX]; omega), hnX, Nat.mod_eq_of_lt (by omega : i < P), Nat.mod_eq_of_lt hnXP]
  have hloop := pc_loop (G := G) (progs := progs) (E := E) hG' (c := .lt (pcRd 7) (pcRd sNX))
    (s := pcTogBody) (by simp [Ex.depth, pcRd, scalE]) nX I
    (fun c m2 => c ≤ A * nX + 100 ∧
      m2 (fpCell E) = fp0 + tp.RS * nX ∧ Fresh m2 (fp0 + tp.RS * nX) ∧ FR m2 ∧
      PayOK E D m2 (y1 + embedBlock D.boCR (D.Hcr (pcSum D.P.n (listAt m1 XL nX))))) ?exit ?cond ?body
  case exit =>
    rintro i m acc hI hc
    rw [hcond i m acc hI] at hc
    obtain ⟨hi, -, hfp', hfr', hFR, hpay', hacc⟩ := hI
    have hin : i = nX := by by_contra h'; rw [if_pos (by omega)] at hc; exact one_ne_zero hc
    subst hin
    have : (Ex.lt (pcRd 7) (pcRd sNX)).size + 1 ≤ 100 := by decide
    exact ⟨by omega, hfp', hfr', hFR, hpay'⟩
  case cond =>
    rintro i m acc hI hc
    rw [hcond i m acc hI] at hc
    by_contra h'; rw [if_neg h'] at hc; exact hc rfl
  case body =>
    rintro i m acc hI hc
    have hI' := hI
    rw [hcond i m acc hI] at hc
    obtain ⟨hi, h7', hfp', hfr', hFR, hpay', hacc⟩ := hI
    have hin : i < nX := by by_contra h'; rw [if_neg h'] at hc; exact hc rfl
    have hiP : i < P := by omega
    have hent_i := hent i hin
    have hfp0 : (lay E).top ≤ m (fpCell E) := by rw [hfp']; omega
    have hXLi : m (XL + i) = m1 (XL + i) :=
      hFR _ (by omega) (by omega) (by rw [hcfg]; omega) (by rw [hfpc]; omega) (by omega)
    have h6m : m (VB + 6) = XL := by
      rw [hFR _ (by omega) (by omega) (by rw [hcfg]; omega) (by rw [hfpc]; omega) (by omega)]; exact h6
    have hrow : (Ex.m (.add (pcRd 6) (pcRd 7))).eval E m = m1 (XL + i) := by
      rw [pc_ev_m (pc_ev_add (by rw [ev m 6 (by decide), h6m, Nat.mod_eq_of_lt (by omega)])
        (by rw [ev m 7 (by decide), h7', Nat.mod_eq_of_lt hiP]) (by omega)) (by rw [hXLi]; omega), hXLi]
    have hctx : CallCtx E D.Mtot m :=
      ⟨hW8, by rw [hcfg, hvb], by rw [hvb]; exact hpay, by rw [hvb]; omega,
        by rw [hfp']; exact hfr', hF.Mt, hf.hTW⟩
    have hRSi := hRSmul i (by omega)
    have eRS : tp.RS * (i + 1) = tp.RS * i + tp.RS := by ring
    have htpl : TplOK E D.Mtot m tp :=
      ⟨by rw [tWc]; exact hwc.2.1, by rw [tWc]; exact hwc.1, by rw [tvs, tWc], tl6,
        by rw [hfp']; omega, ⟨tl1, tl2⟩, tl3, tl4, tl5, tl7, by rw [tpw, tWc, tMb],
        by rw [tbo, tMb]; exact le_refl _⟩
    have hcs : (Ex.lt (pcRd 7) (pcRd sNX)).size + 2 + ((scalE 7).size + (Ex.add (pcRd 7) (.c 1)).size + 1)
        ≤ 100 := by decide
    refine wp_seq (pc_togCall hG (by decide) (by decide) hctx _ hpay' tp (by rw [hf.eKap]) htpl D.Ecr
      tag (by rw [tWc]; exact tEcW) tMb.symm D.Hcr hM.togR ⟨m1 (XL + i), hent_i⟩ hrow (by rw [tWc]; omega)
      (fun _ _ => rfl) (by decide) (by rw [hf.eKap]; have := hR.tplBase; omega) ?_)
    intro c m' hpayc hfpc' hfrc hframe hcost
    have hm'7 : m' (VB + 7) = i := by
      rw [hframe _ (by omega) (by omega) (by rw [hcfg]; omega) (by rw [hfpc]; omega), h7']
    refine wp_store (by decide) (by decide) ?_
    rw [hf.eScal m' 7 (by decide), pc_ev_add (by rw [ev m' 7 (by decide), hm'7, Nat.mod_eq_of_lt hiP])
      (pc_ev_c (by omega)) (by omega)]
    refine ⟨by omega, by simp [hVB], ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by rw [hfpc]; omega), hfpc', hfp']; ring
    · intro x hx
      rw [Function.update_of_ne (by omega)]
      exact hfrc x (by rw [hfp']; omega)
    · intro x h1 h2 h3 h4 h5
      rw [Function.update_of_ne h5, hframe x h1 (by rw [hfp']; omega) h3 h4]
      exact hFR x h1 h2 h3 h4 h5
    · intro a ha
      rw [Function.update_of_ne (by omega), hpayc a ha, tbo, pc_listAt_succ, pc_sum_append,
        map_add, embedBlock_add, pc_single_eq, add_assoc]
    · have e : A * (i + 1) = A * i + A := by ring
      simp only [A] at e hacc ⊢
      omega
  refine wp_mono (hloop 0 m1 0 ⟨by omega, h7, by rw [hfp]; ring, by rw [Nat.mul_zero, Nat.add_zero]; exact hfr,
    fun x _ _ _ _ _ => rfl, ?_, by omega⟩) ?_
  · have : pcSum D.P.n (listAt m1 XL 0) = 0 := by simp [pcSum, listAt]
    rw [this, map_zero]
    have : (embedBlock D.boCR (0 : Fin D.R → ZMod 2) : Fin D.Mtot → ZMod 2) = 0 := by
      funext p; simp [embedBlock]
    rw [this, add_zero]; exact hy1
  rintro c m2 ⟨hc, hfp2, hfr2, hFR2, hpay2⟩
  exact ⟨by simpa using hc, hfp2, hfr2, hFR2, hpay2⟩
end TogLoop
section Tail
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pc_tail_ok (hG : EmuOK G) (hf : PcRF E D) (VB EL : ℕ) (hVB : E.det dVB = VB)
    (hEL : (lay E).EL = EL) {m4 : ℕ → ℕ} (g : Cfg)
    (hrc : readCfg m4 (VB + 128) = g)
    (hs1 : g.Wc + 2 ≤ E.W) (hs2 : g.bo + g.pw * g.Wc < 2 ^ E.W) (hs3 : g.top < 2 ^ E.W)
    (hs4 : (g.bo + g.pw * g.Wc) / E.W + 2 ≤ VB + 128)
    (hcong : g.bo + g.Mb ≤ VB * E.W) (hELS : EL + D.P.resid ≤ g.S)
    (h6 : m4 (VB + 6) = (lay E).XL) (hNE : m4 (VB + sNE) = 0)
    (hgMb : g.Mb < 2 ^ E.W)
    (hgfl : m4 (VB + 160) % 2 ^ E.W ≠ 0 → ∀ a < g.pw, m4 (g.flag a) < 2 ^ E.W) :
    WP G progs E pcTail m4 (fun c m5 =>
      c ≤ (callK + 300) * D.P.resid + 500 ∧
      (∀ x, x ≠ VB + 7 → x ≠ VB + 8 → x ≠ VB + 9 → x ≠ VB + sNE → (x < EL ∨ EL + D.P.resid ≤ x) →
        (x < VB + 162 ∨ VB + 192 ≤ x) → m5 x = m4 x) ∧
      m5 (VB + sNE) ≤ D.P.resid ∧ (∀ i < m5 (VB + sNE), m5 (EL + i) < D.P.n) ∧
      (m4 (VB + 160) % 2 ^ E.W ≠ 0 → m4 (VB + 145) % 2 ^ E.W ≤ D.P.resid →
        (∀ j < m4 (VB + 145) % 2 ^ E.W,
          (if (m4 (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W < m4 (VB + 139) % 2 ^ E.W then
            VV E.W m4 g ((m4 (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W) % 2 ^ E.W else 0) < D.P.n) →
        m5 (VB + sNE) = m4 (VB + 145) % 2 ^ E.W ∧ ∀ j < m4 (VB + 145) % 2 ^ E.W, m5 (EL + j) =
          (if (m4 (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W < m4 (VB + 139) % 2 ^ E.W then
            VV E.W m4 g ((m4 (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W) % 2 ^ E.W else 0))) := by
  have hG' : LenOK G := hG.1
  have hF := hf.F
  have hW8 := hF.W8
  have hcap := hF.cap
  have hwk := hF.work
  have hbig := hF.big
  have hfree := hF.free
  have htopc := hf.topcap
  have hcfg : cfgOf E = VB + 128 := by rw [hF.cfg, hVB]
  have hELv : EL = (lay E).XL + D.P.d * D.P.B := by rw [← hEL, hf.hEL]
  have hXLv := hf.hXL
  have htop : (lay E).top = EL + D.P.resid := by rw [hf.htop, hEL]
  set P := 2 ^ E.W with hP
  have h1P : 1 < P := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at this; omega
  have hW0 : 0 < E.W := by omega
  rw [hVB] at hwk
  have hV : VB + 4096 < P := by omega
  have ev : ∀ (m : ℕ → ℕ) (k : ℕ), k < 4096 → (pcRd k).eval E m = m (VB + k) % P :=
    fun m k hk => pc_ev_m' (by rw [hf.eScal m k hk, hVB])
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k < 4096 → (scalE k).eval E m = VB + k :=
    fun m k hk => by rw [hf.eScal m k hk, hVB]
  set ρ1 := m4 (VB + 145) % P with hρ1
  set ρ0 := m4 (VB + 144) % P with hρ0
  set vs := m4 (VB + 139) % P with hvs
  have hcs : (pcRd 160).size + 1 + ((Ex.lt (pcRd 145) (.add (pcD dT) (.c 1))).size + 1 + 1) + 1 ≤ 100 := by
    decide
  refine wp_ite (by decide) (fun hst => ?_) (fun hst => ?_)
  swap
  · 
    refine wp_skip ⟨by omega, fun x _ _ _ _ _ _ => rfl, by omega, by rw [hNE]; intro i hi; omega, ?_⟩
    intro h0; rw [ev m4 160 (by decide)] at hst; exact absurd hst h0
  have hgfl' := hgfl (by rw [ev m4 160 (by decide)] at hst; exact hst)
  have hlt : (Ex.lt (pcRd 145) (.add (pcD dT) (.c 1))).eval E m4 = if ρ1 < D.P.resid + 1 then 1 else 0 :=
    pc_ev_lt (ev m4 145 (by decide)) (hf.eT m4) h1P
  refine wp_ite (by decide) (fun hb => ?_) (fun hb => ?_)
  swap
  · rw [hlt] at hb
    have : ¬ ρ1 < D.P.resid + 1 := by intro h'; rw [if_pos h'] at hb; exact one_ne_zero hb
    refine wp_skip ⟨by omega, fun x _ _ _ _ _ _ => rfl, by omega, by rw [hNE]; intro i hi; omega, ?_⟩
    intro _ h2; omega
  rw [hlt] at hb
  have hρt : ρ1 ≤ D.P.resid := by
    by_contra h'; rw [if_neg (by omega)] at hb; exact hb rfl
  have hgS : EL + D.P.resid ≤ g.S := hELS
  have hELb : E.det dFree ≤ EL := by rw [hELv, hXLv]; omega
  have hELP : EL + D.P.resid < P := by omega
  have hnP : D.P.n < P := by omega
  have hvsz : g.vsize = m4 (VB + 139) := by
    rw [← hrc]; show m4 (VB + 128 + 11) = _; rw [show VB + 128 + 11 = VB + 139 by omega]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [cell m4 8 (by decide), pc_ev_add (by rw [ev m4 6 (by decide), h6, Nat.mod_eq_of_lt (by omega)])
    (hf.edB m4) (by omega), ← hELv]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [cell _ 9 (by decide), pc_ev_c (by omega)]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [cell _ 7 (by decide), pc_ev_c (by omega)]
  obtain ⟨mA, hmAd⟩ : ∃ mA, mA = Function.update (Function.update (Function.update m4 (VB + 8) EL)
      (VB + 9) 1) (VB + 7) 0 := ⟨_, rfl⟩
  rw [← hmAd]
  have hmA : ∀ x, x ≠ VB + 7 → x ≠ VB + 8 → x ≠ VB + 9 → mA x = m4 x := by
    intro x h1 h2 h3
    rw [hmAd, Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]
  have h8 : mA (VB + 8) = EL := by rw [hmAd]; simp
  have h9 : mA (VB + 9) = 1 := by rw [hmAd]; simp
  have h7 : mA (VB + 7) = 0 := by rw [hmAd]; simp
  have hrcA : readCfg mA (VB + 128) = g := by
    rw [← hrc]; unfold readCfg
    congr 1 <;> exact hmA _ (by omega) (by omega) (by omega)
  have e145 : mA (VB + 145) = m4 (VB + 145) := hmA _ (by omega) (by omega) (by omega)
  have e144 : mA (VB + 144) = m4 (VB + 144) := hmA _ (by omega) (by omega) (by omega)
  have e139 : mA (VB + 139) = m4 (VB + 139) := hmA _ (by omega) (by omega) (by omega)
  have hNE' : mA (VB + sNE) = 0 := by rw [hmA _ (by simp [sNE]) (by simp [sNE]) (by simp [sNE]), hNE]
  refine wp_seq (wp_mono (pc_copyLoop_ok hG E VB EL D.P.n mA g hW8 hVB hV hcfg hf.hTW hf.eN hnP hrcA
    hs1 hs2 hs3 hs4 (by omega) hcong (by omega) (by rw [e145, ← hP, ← hρ1]; omega) h8 h7 h9 hgMb
    (fun a ha => by rw [hmA _ (by unfold Cfg.flag; omega) (by unfold Cfg.flag; omega)
      (by unfold Cfg.flag; omega)]; exact hgfl' a ha)) ?_)
  rintro c m' ⟨hc, hfr, hv, hfl⟩
  rw [e145] at hc hfr hv hfl
  rw [e144, e139] at hv
  rw [← hP, ← hρ1] at hc hfl hfr
  have hv' : ∀ j < ρ1, m' (EL + j) = (if (ρ0 + j) % P < vs then
      VV E.W m4 g ((ρ0 + j) % P) % P else 0) := by
    intro j hj
    rw [hv j hj]
    split_ifs with hcj
    · rw [pc_VV_congr E.W hW0 mA m4 g VB hcong (fun x hx => hmA x (by omega) (by omega) (by omega)) _
        (by rw [hvsz]; exact lt_of_lt_of_le hcj (Nat.mod_le _ _))]
    · rfl
  have hm'145 : m' (VB + 145) = m4 (VB + 145) := by
    rw [hfr _ (by omega) (by omega) (by omega) (by omega), e145]
  have hm'NE : m' (VB + sNE) = 0 := by
    rw [hfr _ (by simp [sNE]) (by simp [sNE]) (by simp only [sNE]; omega) (by simp only [sNE]; omega), hNE']
  have hmul : (callK + 200) * ρ1 ≤ (callK + 300) * D.P.resid := Nat.mul_le_mul (by omega) hρt
  have hcs2 : (pcRd 9).size + 1 + ((scalE sNE).size + (pcRd 145).size + 1) + 1 +
      ((scalE 8).size + (Ex.add (pcRd 6) (.mul (pcD dD) (pcD dB))).size + 1) +
      ((scalE 9).size + (Ex.c 1).size + 1) + ((scalE 7).size + (Ex.c 0).size + 1) ≤ 200 := by decide
  refine wp_ite (by decide) (fun hb => ?_) (fun hb => ?_)
  · rw [ev m' 9 (by decide), hfl] at hb
    have hall : ∀ j < ρ1, m' (EL + j) < D.P.n := by
      by_contra h'; rw [if_neg h'] at hb; exact hb (Nat.zero_mod _)
    refine wp_store (by decide) (by decide) ?_
    rw [cell m' sNE (by decide), ev m' 145 (by decide), hm'145]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro x h7' h8' h9' hNE'' hx1 hx2
      rw [Function.update_of_ne hNE'', hfr x h7' h9' (by omega) hx2]
      exact hmA x h7' h8' h9'
    · simp only [Function.update_self]; omega
    · simp only [Function.update_self]
      intro i hi
      rw [Function.update_of_ne (by simp only [sNE]; omega)]
      exact hall i hi
    · intro _ _ _
      refine ⟨by rw [Function.update_self], fun j hj => ?_⟩
      rw [Function.update_of_ne (by simp only [sNE]; omega)]
      exact hv' j hj
  · refine wp_skip ⟨by omega, ?_, by rw [hm'NE]; omega, by rw [hm'NE]; intro i hi; omega, ?_⟩
    · intro x h7' h8' h9' _ hx1 hx2
      rw [hfr x h7' h9' (by omega) hx2]
      exact hmA x h7' h8' h9'
    · intro _ _ hval
      exfalso
      rw [ev m' 9 (by decide), hfl, if_pos (fun j hj => by rw [hv' j hj]; exact hval j hj)] at hb
      exact one_ne_zero ((Nat.mod_eq_of_lt h1P).symm.trans hb)
end Tail
theorem pc_c0_eq {M : ℕ} (tp : Tpl) (Wc R : ℕ) (y2 : Fin M → ZMod 2) (v : Fin R → ZMod 2)
    (hWc : tp.Wc = Wc) (hpw : tp.pw = wordsOf Wc R) (hMb : tp.Mb = R)
    (hblk : blockOf y2 tp.bo R = v) :
    pcC0 tp tp.pw 0 y2 [] = decoderStart Wc v [] := by
  have hpk : packMem tp.Wc (blockOf y2 tp.bo tp.Mb) = packMem Wc v := by
    rw [packMem_blockOf_congr tp.Wc y2 tp.bo hMb, hblk, hWc]
  unfold pcC0 decoderStart initState hintMem
  congr 1
  · funext r
    by_cases h1 : r = 1
    · subst h1; simp [hpw]
    · have h1' : r.val ≠ 1 := fun e => h1 (Fin.ext e)
      simp [h1, h1']
  · funext a
    rw [hpk, hpw]
section Main
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
set_option maxRecDepth 10000 in
theorem wp_phResid_impl (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h : ℕ}
    (hb : Base2 E D m h) (hx : XLB E D m) (hroom : h + rsM E * (D.P.d * D.P.B + 1) ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * (D.P.d * D.P.B + 1)) →
      m' (scal E sNX) = m (scal E sNX) →
      (∀ i < m (scal E sNX), m' ((lay E).XL + i) = m ((lay E).XL + i)) → ELB E D m' →
      c ≤ cK * (D.P.d * D.P.B * ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) +
        (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec + D.P.resid + 1) →
      (∀ x y, x ⊆ range D.P.n → BlocksOK D x y → PayOK E D m (D.yAt y x D.P.ell) →
        XLOK E D x m → CRGood progs E D x → (symmDiff x (D.xhat x)).card ≤ D.P.resid →
        ELOK E D x m') →
      Q c m') :
    WP G progs E phResidImpl m Q := by
  have hG' : LenOK G := hG.1
  have hf := pc_rfacts hM hR
  have hF := hf.F
  obtain ⟨VB, hVB⟩ : ∃ VB, E.det dVB = VB := ⟨_, rfl⟩
  obtain ⟨XL, hXLd⟩ : ∃ XL, (lay E).XL = XL := ⟨_, rfl⟩
  obtain ⟨EL, hELd⟩ : ∃ EL, (lay E).EL = EL := ⟨_, rfl⟩
  obtain ⟨tp, htp⟩ : ∃ tp, tplAt E.det (kapCR D.P.ell D.P.B) = tp := ⟨_, rfl⟩
  rw [htp] at hQ
  have hW8 := hF.W8
  have hcap := hF.cap
  have hwk := hF.work
  have hpay := hF.pay
  have hbig := hF.big
  have hfree := hF.free
  have htopc := hf.topcap
  have ht4 := hf.t4
  have hwcr4 := hf.wcr4
  have hnW := hf.nW
  rw [hVB] at hwk hpay
  have hvb : vbOf E = VB := by rw [hF.vb, hVB]
  have hcfg : cfgOf E = VB + 128 := by rw [hF.cfg, hVB]
  have hfpc : fpCell E = VB + 2 := by unfold fpCell; rw [hvb]
  have hscal : ∀ k, scal E k = VB + k := fun k => by unfold scal; rw [hvb]
  have hEL : EL = XL + D.P.d * D.P.B := by rw [← hELd, hf.hEL, hXLd]
  have htop : (lay E).top = EL + D.P.resid := by rw [hf.htop, hELd]
  have hXLv : XL = E.det dFree + D.P.d * D.P.ell + 7 * D.P.d + D.P.ell + 1 := by rw [← hXLd, hf.hXL]
  set P := 2 ^ E.W with hP
  have h1P : 1 < P := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at this; omega
  have hW0 : 0 < E.W := by omega
  have ev : ∀ (m : ℕ → ℕ) (k : ℕ), k < 4096 → (pcRd k).eval E m = m (VB + k) % P :=
    fun m k hk => pc_ev_m' (by rw [hf.eScal m k hk, hVB])
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k < 4096 → (scalE k).eval E m = VB + k :=
    fun m k hk => by rw [hf.eScal m k hk, hVB]
  have hRt := hM.tplR
  have hLt := hR.tpl_lt _ le_rfl
  rw [htp] at hRt hLt
  obtain ⟨tWc, tpw, tbo, tMb, tvs, tag, tEcW⟩ := hRt
  obtain ⟨tl1, tl2, tl3, tl4, tl5, tl6, tl7, tl8⟩ := hLt
  have hwc := hR.Wcr_le
  have hpwR := hR.pwR_le
  obtain ⟨y1, hy1⟩ := hb.pay
  obtain ⟨fp0, hfp0⟩ : ∃ fp0, m (fpCell E) = fp0 := ⟨_, rfl⟩
  have hfp0lo : (lay E).top ≤ fp0 := hfp0 ▸ hb.fp_lo
  have hfp0hi : fp0 ≤ h := hfp0 ▸ hb.fp_hi
  have hfr0 : Fresh m fp0 := hfp0 ▸ hb.fresh
  obtain ⟨nX, hnXd⟩ : ∃ nX, m (VB + sNX) = nX := ⟨_, rfl⟩
  have hnXB : nX ≤ D.P.d * D.P.B := by have := hx.1; rw [hscal, hnXd] at this; exact this
  have hent : ∀ i < nX, m (XL + i) < D.P.n := by
    intro i hi; have := hx.2 i (by rw [hscal, hnXd]; exact hi); rwa [hXLd] at this
  have hRS1 : tp.RS * (nX + 1) ≤ rsM E * (D.P.d * D.P.B + 1) := Nat.mul_le_mul tl8 (by omega)
  have eRS : tp.RS * (nX + 1) = tp.RS * nX + tp.RS := by ring
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [cell m 6 (by decide), hf.eXL m, hXLd]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [cell _ 7 (by decide), pc_ev_c (by omega)]
  obtain ⟨m1, hm1d⟩ : ∃ m1, m1 = Function.update (Function.update m (VB + 6) XL) (VB + 7) 0 :=
    ⟨_, rfl⟩
  rw [← hm1d]
  have hm1 : ∀ x, x ≠ VB + 6 → x ≠ VB + 7 → m1 x = m x := by
    intro x h1 h2; rw [hm1d, Function.update_of_ne h2, Function.update_of_ne h1]
  have hy1' : PayOK E D m1 y1 := fun a ha => by rw [hm1 a (by omega) (by omega)]; exact hy1 a ha
  have hfp1 : m1 (fpCell E) = fp0 := by rw [hfpc, hm1 _ (by omega) (by omega), ← hfpc, hfp0]
  have hfr1 : Fresh m1 fp0 := fun x hx' => by
    rw [hm1 x (by omega) (by omega)]; exact hfr0 x hx'
  have h6 : m1 (VB + 6) = XL := by rw [hm1d, Function.update_of_ne (by omega)]; simp
  have h7 : m1 (VB + 7) = 0 := by rw [hm1d]; simp
  have hnX1 : m1 (VB + sNX) = nX := by rw [hm1 _ (by simp [sNX]) (by simp [sNX]), hnXd]
  have hXLm1 : ∀ i, m1 (XL + i) = m (XL + i) := fun i => hm1 _ (by omega) (by omega)
  have hent1 : ∀ i < nX, m1 (XL + i) < D.P.n := fun i hi => by rw [hXLm1]; exact hent i hi
  refine wp_seq (wp_mono (pc_togLoop_ok hG hM hR hf y1 hy1' hfp1 hfr1 hfp0lo hfp0hi hroom
    (by rw [hVB, hXLd]; exact h6) (by rw [hVB]; exact h7) (by rw [hVB]; exact hnX1) hnXB
    (by rw [hXLd]; exact hent1)) ?_)
  rintro c2 m2 ⟨hc2, hfp2, hfr2, hFR2, hpay2⟩
  rw [htp] at hc2 hfp2 hfr2
  rw [hVB] at hFR2
  rw [hXLd] at hpay2
  obtain ⟨fp2, hfp2d⟩ : ∃ fp2, fp0 + tp.RS * nX = fp2 := ⟨_, rfl⟩
  rw [hfp2d] at hfp2 hfr2
  set y2 := y1 + embedBlock D.boCR (D.Hcr (pcSum D.P.n (listAt m1 XL nX))) with hy2
  have hctx : CallCtx E D.Mtot m2 :=
    ⟨hW8, by rw [hcfg, hvb], by rw [hvb]; exact hpay, by rw [hvb, hfp2]; omega,
      by rw [hfp2]; exact hfr2, hF.Mt, hf.hTW⟩
  have htpl : TplOK E D.Mtot m2 tp :=
    ⟨by rw [tWc]; exact hwc.2.1, by rw [tWc]; exact hwc.1, by rw [tvs, tWc], tl6,
      by rw [hfp2]; omega, ⟨tl1, tl2⟩, tl3, tl4, tl5, tl7, by rw [tpw, tWc, tMb],
      by rw [tbo, tMb]; exact le_refl _⟩
  have hc0e : (Ex.c 0).eval E m2 = 0 := pc_ev_c (by omega)
  refine wp_seq (pc_decCall hG (κ := pcKapE) (lst := .c 0) (len := .c 0) (v1 := pcPwE) (v2 := .c 0)
    (k := kCdec) (by decide) (by decide) (by decide) (by decide) (by decide) hctx y2 hpay2 tp
    (by rw [hf.eKap, htp]) htpl D.Ecr tag (by rw [tWc]; exact tEcW) [] (by rw [hc0e]; rfl)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (by simpa using tl7)
    (by rw [hf.ePw, htp, tpw, tWc]; exact hpwR) (by rw [hc0e]; exact Nat.zero_le _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
    (by rw [hf.eKap]; have := hR.tplBase; omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_)
  intro c3 m3 hfr3 hfp3 hfresh3 hrc3 hcase
  rw [hfp2] at hfr3 hfp3 hfresh3 hrc3 hcase
  have hc3 : c3 ≤ callK * (tp.fuelDec + 1) := by
    rcases hcase with ⟨kk, hkk, -, -, -, -, -, -, -, hc⟩ | ⟨-, -, hc⟩
    · exact le_trans hc (Nat.mul_le_mul_left _ (by simp; omega))
    · simpa using hc
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [cell _ sNE (by decide), pc_ev_c (by omega)]
  obtain ⟨m4, hm4d⟩ : ∃ m4, m4 = Function.update m3 (VB + sNE) 0 := ⟨_, rfl⟩
  rw [← hm4d]
  have hm4 : ∀ x, x ≠ VB + sNE → m4 x = m3 x := fun x hx' => by rw [hm4d, Function.update_of_ne hx']
  set g := tplCfg tp fp2 tp.fuelDec with hg
  have hrc4 : readCfg m4 (VB + 128) = g := by
    rw [← hrc3, hcfg]; unfold readCfg
    congr 1 <;> exact hm4 _ (by simp only [sNE]; omega)
  have hfr14 : ∀ x, wordsOf E.W D.Mtot ≤ x → x < fp0 → (x < VB + 128 ∨ VB + 192 ≤ x) → x ≠ VB + 2 →
      x ≠ VB + 7 → x ≠ VB + sNE → m4 x = m1 x := by
    intro x h1 h2 h3 h4 h5 h6'
    rw [hm4 x h6', hfr3 x (by omega) (by rw [hcfg]; omega) (by rw [hfpc]; exact h4),
      hFR2 x h1 h2 (by rw [hcfg]; omega) (by rw [hfpc]; exact h4) h5]
  have hpwW : wordsOf D.Wcr D.R * D.Wcr ≤ D.R + D.Wcr - 1 := by
    unfold wordsOf; exact Nat.div_mul_le_self _ _
  have hMt : D.Mtot = D.boCR + D.R := rfl
  have hMtW := hF.Mt
  have hwW : D.Mtot ≤ wordsOf E.W D.Mtot * E.W := pc_le_mul_wordsOf _ _ hW0
  have hle : D.boCR + wordsOf D.Wcr D.R * D.Wcr ≤ D.Mtot + E.W - 1 := by omega
  have hwds : (D.boCR + wordsOf D.Wcr D.R * D.Wcr) / E.W ≤ wordsOf E.W D.Mtot :=
    Nat.div_le_div_right hle
  have hwVB : wordsOf E.W D.Mtot * E.W ≤ VB * E.W := Nat.mul_le_mul_right _ (by omega)
  refine wp_mono (pc_tail_ok hG hf VB EL hVB hELd g hrc4 (by simp only [hg, tplCfg]; rw [tWc]; omega)
    (by simp only [hg, tplCfg]; rw [tbo, tpw, tWc]; omega)
    (by simp only [hg, tplCfg, Cfg.top]; omega)
    (by simp only [hg, tplCfg]; rw [tbo, tpw, tWc]; omega)
    (by simp only [hg, tplCfg]; rw [tbo, tMb]; omega)
    (by simp only [hg, tplCfg]; omega)
    (by rw [hfr14 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by simp [sNE]), h6, hXLd])
    (by rw [hm4d]; simp) (by simp only [hg, tplCfg]; rw [tMb]; omega) ?_) ?_
  · intro hst a ha
    have hfa : g.flag a = fp2 + tp.vsize + a := by simp only [hg, tplCfg, Cfg.flag]
    rw [hfa, hm4 _ (by simp only [sNE]; omega)]
    rcases hcase with ⟨kk, hkk, -, -, hst1, -, -, -, hflg, -⟩ | ⟨-, hst0, -⟩
    · have := hflg a (by simpa [hg, tplCfg] using ha)
      have hfa' : (tplCfg tp fp2 tp.fuelDec).flag a = fp2 + tp.vsize + a := by
        simp only [tplCfg, Cfg.flag]
      rw [hfa'] at this
      have : (2 : ℕ) ≤ 2 ^ E.W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW0)
      omega
    · exfalso
      rw [hm4 _ (by simp only [sNE]; omega), show VB + 160 = cfgOf E + 32 by rw [hcfg], hst0] at hst
      exact hst (Nat.zero_mod _)
  rintro c5 m5 ⟨hc5, hfr5, hsNE, hent5, hcorr⟩
  have hfr5m : ∀ x, wordsOf E.W D.Mtot ≤ x → x < XL + D.P.d * D.P.B → x ≠ VB + 2 → x ≠ VB + 5 →
      x ≠ VB + 6 → x ≠ VB + 7 → x ≠ VB + 8 → x ≠ VB + 9 → (x < VB + 128 ∨ VB + 192 ≤ x) →
      m5 x = m x := by
    intro x h1 h2 h3 h4 h5 h6' h7' h8' h9'
    rw [hfr5 x h6' h7' h8' (by simp only [sNE]; exact h4) (by omega) (by omega),
      hfr14 x h1 (by omega) h9' h3 h6' (by simp only [sNE]; exact h4), hm1 x h5 h6']
  have hm5fp : m5 (VB + 2) = fp2 + tp.RS := by
    rw [hfr5 _ (by omega) (by omega) (by omega) (by simp [sNE]) (by omega) (by omega), hm4 _ (by simp [sNE]),
      ← hfpc, hfp3]
  have hcK : c2 + c3 + c5 + 200 ≤ cK * (D.P.d * D.P.B * (tp.fuelUp + 1) + tp.fuelDec + D.P.resid + 1) := by
    have e1 : (callK * (tp.fuelUp + 1) + 100) * nX ≤ (callK * (tp.fuelUp + 1) + 100) * (D.P.d * D.P.B) :=
      Nat.mul_le_mul_left _ hnXB
    have e2 : (callK * (tp.fuelUp + 1) + 100) * (D.P.d * D.P.B) ≤
        (callK + 100) * (D.P.d * D.P.B * (tp.fuelUp + 1)) := by
      obtain ⟨X, hX⟩ : ∃ X, D.P.d * D.P.B = X := ⟨_, rfl⟩
      obtain ⟨U, hU⟩ : ∃ U, tp.fuelUp + 1 = U := ⟨_, rfl⟩
      rw [hX, hU]
      have : X ≤ X * U := Nat.le_mul_of_pos_right _ (by omega)
      have q1 : (callK * U + 100) * X = callK * (X * U) + 100 * X := by ring
      have q2 : (callK + 100) * (X * U) = callK * (X * U) + 100 * (X * U) := by ring
      omega
    have e3 : (callK + 100) * (D.P.d * D.P.B * (tp.fuelUp + 1)) ≤ cK * (D.P.d * D.P.B * (tp.fuelUp + 1)) :=
      Nat.mul_le_mul_right _ (by simp [callK, cK])
    have e4 : callK * (tp.fuelDec + 1) + (callK + 300) * D.P.resid + 1000 ≤
        cK * (tp.fuelDec + D.P.resid + 1) := by
      simp only [callK, cK]; omega
    have e5 : cK * (D.P.d * D.P.B * (tp.fuelUp + 1) + tp.fuelDec + D.P.resid + 1) =
        cK * (D.P.d * D.P.B * (tp.fuelUp + 1)) + cK * (tp.fuelDec + D.P.resid + 1) := by ring
    omega
  have hsz : (scalE 6).size + pcXLE.size + 1 + ((scalE 7).size + (Ex.c 0).size + 1) +
      ((scalE sNE).size + (Ex.c 0).size + 1) ≤ 200 := by decide
  refine hQ _ m5 ⟨⟨y2, fun a ha => ?_⟩, ?_, ?_, ?_⟩ ?_ ?_ ?_ (by omega) ?_
  · rw [hfr5 a (by omega) (by omega) (by omega) (by simp only [sNE]; omega) (by omega) (by omega),
      hm4 a (by simp only [sNE]; omega), hfr3 a (by omega) (by rw [hcfg]; omega) (by rw [hfpc]; omega)]
    exact hpay2 a ha
  · rw [hfpc, hm5fp]; omega
  · rw [hfpc, hm5fp]; omega
  · rw [hfpc, hm5fp]; intro x hx
    rw [hfr5 x (by omega) (by omega) (by omega) (by simp only [sNE]; omega) (by omega) (by omega),
      hm4 x (by simp only [sNE]; omega)]
    exact hfresh3 x hx
  · rw [hscal]
    exact hfr5m _ (by simp only [sNX]; omega) (by simp only [sNX]; omega) (by simp [sNX]) (by simp [sNX]) (by simp [sNX]) (by simp [sNX])
      (by simp [sNX]) (by simp [sNX]) (by simp only [sNX]; omega)
  · intro i hi
    rw [hscal, hnXd] at hi
    rw [hXLd]
    exact hfr5m _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · refine ⟨by rw [hscal]; exact hsNE, fun i hi => ?_⟩
    rw [hscal] at hi; rw [hELd]; exact hent5 i hi
  intro x y hxs hBl hPay hXO hCR hcard
  have hy1e : y1 = D.yAt y x D.P.ell := pc_payOK_inj hW0 hy1 hPay
  obtain ⟨hXnd, hXmem⟩ := hXO
  rw [hscal, hnXd, hXLd] at hXnd hXmem
  have hlist : listAt m1 XL nX = listAt m XL nX := pc_listAt_congr (fun k _ => hXLm1 k)
  have hxsub : D.xhat x ⊆ range D.P.n := by
    intro v hv
    rw [← hXmem v] at hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    exact mem_range.2 (hent i (List.mem_range.1 hi))
  have hSsub : symmDiff x (D.xhat x) ⊆ range D.P.n := by
    intro v hv
    rw [mem_symmDiff] at hv
    rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩
    · exact hxs hv
    · exact hxsub hv
  have hsum : pcSum D.P.n (listAt m1 XL nX) = vecOf D.P.n (D.xhat x) := by
    rw [hlist, pc_sum_nodup _ _ hXnd]
    congr 1; ext v; rw [List.mem_toFinset]; exact hXmem v
  have hblk : blockOf y2 D.boCR D.R = D.Hcr (vecOf D.P.n (symmDiff x (D.xhat x))) := by
    rw [hy2, blockOf_add, hy1e, blockOf_yAt_CR, hBl.2, hsum,
      blockOf_embedBlock_self _ (by rw [hMt]) _, ← map_add, vecOf_symmDiff]
  have hc0 : pcC0 tp (pcPwE.eval E m2) ((Ex.c 0).eval E m2) y2 [] =
      decoderStart D.Wcr (D.Hcr (vecOf D.P.n (symmDiff x (D.xhat x)))) [] := by
    rw [hf.ePw, htp, hc0e]
    exact pc_c0_eq tp D.Wcr D.R y2 _ tWc tpw tMb (by rw [tbo]; exact hblk)
  obtain ⟨s', hH, hOS⟩ := hCR
  rw [htp] at hH
  rw [hc0] at hcase
  rcases hcase with ⟨kk, hkk, hhalt, hfirst, hst1, hregs, hVV, hzero, -, -⟩ | ⟨hnh, -, -⟩
  swap
  · exfalso
    obtain ⟨k, hk, hks, hhk⟩ := hH
    exact hnh k (by exact_mod_cast hk) (hks ▸ hhk)
  obtain ⟨hs'eq, -⟩ := first_halt_eq _ _ _ _ _ hH kk hhalt hfirst
  rw [hs'eq] at hregs hVV hzero
  obtain ⟨hnd, hmem⟩ := outputsSupport_vecOf_iff D.P.n _ hSsub s' hOS
  have hlen : (outList s').length = s'.regs 1 := by simp [outList]
  have hcardL : (outList s').length ≤ D.P.resid := by
    have e : (outList s').toFinset = symmDiff x (D.xhat x) := by
      ext v; rw [List.mem_toFinset]; exact hmem v
    rw [← List.toFinset_card_of_nodup hnd, e]; exact hcard
  have hregs_le : ∀ i, s'.regs i ≤ 2 ^ D.Wcr := by
    rw [← hs'eq]
    refine pc_iter_regs_le (by rw [tEcW]) ?_ kk
    intro i
    simp only [decoderStart, initState]
    split_ifs <;> first | exact Nat.zero_le _ | exact hpwR
  have hr0 := hregs_le 0
  have hr1 := hregs_le 1
  have hWcrP : 2 ^ D.Wcr < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e160 : m4 (VB + 160) % 2 ^ E.W = 1 := by
    rw [hm4 _ (by simp only [sNE]; omega), show VB + 160 = cfgOf E + 32 by rw [hcfg], hst1]
    exact Nat.mod_eq_of_lt h1P
  have e145 : m4 (VB + 145) % 2 ^ E.W = s'.regs 1 := by
    have := hregs 1
    simp only [Fin.val_one] at this
    rw [hcfg, show VB + 128 + 16 + 1 = VB + 145 by omega] at this
    rw [hm4 _ (by simp only [sNE]; omega), this]; exact Nat.mod_eq_of_lt (by omega)
  have e144 : m4 (VB + 144) % 2 ^ E.W = s'.regs 0 := by
    have := hregs 0
    simp only [Fin.val_zero] at this
    rw [hcfg, show VB + 128 + 16 + 0 = VB + 144 by omega] at this
    rw [hm4 _ (by simp only [sNE]; omega), this]; exact Nat.mod_eq_of_lt (by omega)
  have e139 : m4 (VB + 139) % 2 ^ E.W = tp.vsize := by
    have := congrArg Cfg.vsize hrc4
    simp only [readCfg, hg, tplCfg] at this
    rw [show VB + 128 + 11 = VB + 139 by omega] at this
    rw [this, tvs]; exact Nat.mod_eq_of_lt (by omega)
  have hmemlt : ∀ j < s'.regs 1, s'.mem (s'.regs 0 + j) < D.P.n := by
    intro j hj
    have hin : s'.mem (s'.regs 0 + j) ∈ outList s' :=
      List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
    exact mem_range.1 (hSsub ((hmem _).1 hin))
  have hcongg : g.bo + g.Mb ≤ VB * E.W := by simp only [hg, tplCfg]; rw [tbo, tMb]; omega
  have hval : ∀ j < s'.regs 1, (if (s'.regs 0 + j) % 2 ^ E.W < tp.vsize then
      VV E.W m4 g ((s'.regs 0 + j) % 2 ^ E.W) % 2 ^ E.W else 0) = s'.mem (s'.regs 0 + j) := by
    intro j hj
    have hj' : s'.regs 0 + j < 2 ^ E.W := by omega
    rw [Nat.mod_eq_of_lt hj']
    have hlt := hmemlt j hj
    split_ifs with hc
    · rw [pc_VV_congr E.W hW0 m4 m3 g VB hcongg (fun x hx => hm4 x (by
          rcases hx with hx | ⟨hx1, -⟩
          · simp only [sNE]; omega
          · have : g.S = fp2 := rfl
            simp only [sNE]; omega)) _ (by simpa [hg, tplCfg] using hc), hVV _ hc]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [hzero _ (by omega)]
  rw [e160, e145, e144, e139] at hcorr
  obtain ⟨hNEv, hELv⟩ := hcorr one_ne_zero (by omega)
    (fun j hj => by rw [hval j hj]; exact hmemlt j hj)
  have hlistEL : listAt m5 (lay E).EL (m5 (scal E sNE)) = outList s' := by
    rw [hscal, hNEv, hELd]
    unfold listAt outList
    exact List.map_congr_left (fun j hj => by
      rw [hELv j (List.mem_range.1 hj), hval j (List.mem_range.1 hj)])
  unfold ELOK
  rw [hlistEL]
  exact ⟨hnd, hmem⟩
end Main
section PhOut
def pcoElem : Ex := .m (.add (pcRd 10) (pcRd 7))
def pcoAddr : Ex := .add (pcRd 6) pcoElem
def pcoInc (k : ℕ) : St := .store (scalE k) (.add (pcRd k) (.c 1))
def pcoCond : Ex := .lt (pcRd 7) (pcRd 11)
def pcoTogBody : St := .seq (.store pcoAddr (.bxor (.m pcoAddr) (.c 1))) (pcoInc 7)
def pcoTogLoop : St := .seq (.store (scalE 7) (.c 0)) (.loop pcoCond pcoTogBody)
def pcoScanBody : St :=
  .seq (.ite (.m pcoAddr)
      (.seq (.store (.add (pcRd 8) (pcRd 9)) pcoElem) (.seq (pcoInc 9) (.store pcoAddr (.c 0))))
      .skip)
    (pcoInc 7)
def pcoScanLoop : St := .seq (.store (scalE 7) (.c 0)) (.loop pcoCond pcoScanBody)
def pcoXLE : Ex :=
  .add (.add (.add (pcD dFree) (.mul (pcD dD) (pcD dEll))) (.mul (.c 7) (pcD dD)))
    (.add (pcD dEll) (.c 1))
def pcoELE : Ex := .add pcoXLE (.mul (pcD dD) (pcD dB))
def pcoSet (b l : Ex) : St := .seq (.store (scalE 10) b) (.store (scalE 11) l)
def pcoFin : St := .seq (.store (scalE 0) (pcRd 8)) (.store (scalE 1) (pcRd 9))
def pcoP5 : St := .seq (pcoSet pcoELE (pcRd sNE)) (.seq pcoScanLoop pcoFin)
def pcoP4 : St := .seq (pcoSet pcoXLE (pcRd sNX)) (.seq pcoScanLoop pcoP5)
def pcoP3 : St := .seq (pcoSet pcoELE (pcRd sNE)) (.seq pcoTogLoop pcoP4)
def pcoP2 : St := .seq (pcoSet pcoXLE (pcRd sNX)) (.seq pcoTogLoop pcoP3)
def phOutImpl : St :=
  .seq (.store (scalE 6) (pcRd 2))
    (.seq (.store (scalE 8) (.add (pcRd 2) (pcD dN))) (.seq (.store (scalE 9) (.c 0)) pcoP2))
theorem pco_256 {E : RAMEnv} (h8 : 8 ≤ E.W) : 256 ≤ 2 ^ E.W :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h8)
theorem pco_ev_scal {E : RAMEnv} {m : ℕ → ℕ} (h8 : 8 ≤ E.W) (hV : E.det dVB + 4096 < 2 ^ E.W)
    {k : ℕ} (hk : k < 4096) : (scalE k).eval E m = E.det dVB + k := by
  have := pco_256 h8
  exact pc_ev_add (pc_ev_D (by simp only [dVB]; omega) (by omega)) (pc_ev_c (by omega)) (by omega)
theorem pco_ev_rd {E : RAMEnv} {m : ℕ → ℕ} (h8 : 8 ≤ E.W) (hV : E.det dVB + 4096 < 2 ^ E.W)
    {k : ℕ} (hk : k < 4096) (hv : m (E.det dVB + k) < 2 ^ E.W) :
    (pcRd k).eval E m = m (E.det dVB + k) :=
  pc_ev_m (pco_ev_scal h8 hV hk) hv
theorem pco_wp_st {G : EmuGen} {progs : List Program} {E : RAMEnv} {a v : Ex} {m : ℕ → ℕ}
    {Q : ℕ → (ℕ → ℕ) → Prop} (ha : a.depth ≤ 16) (hv : v.depth ≤ 15) {A V : ℕ}
    (hA : a.eval E m = A) (hV : v.eval E m = V)
    (h : Q (a.size + v.size + 1) (Function.update m A V)) : WP G progs E (.store a v) m Q :=
  wp_store ha hv (by rw [hA, hV]; exact h)
theorem pco_listAt_succ (m : ℕ → ℕ) (b k : ℕ) :
    listAt m b (k + 1) = listAt m b k ++ [m (b + k)] := by
  simp [listAt, List.range_succ]
theorem pco_listAt_zero (m : ℕ → ℕ) (b : ℕ) : listAt m b 0 = [] := by simp [listAt]
theorem pco_listAt_length (m : ℕ → ℕ) (b k : ℕ) : (listAt m b k).length = k := by simp [listAt]
theorem pco_mem_listAt {m : ℕ → ℕ} {b k v : ℕ} (h : v ∈ listAt m b k) : ∃ j < k, m (b + j) = v := by
  simp only [listAt, List.mem_map, List.mem_range] at h
  exact h
end PhOut
end LinearSetReconciliation327.Main.Z
end


