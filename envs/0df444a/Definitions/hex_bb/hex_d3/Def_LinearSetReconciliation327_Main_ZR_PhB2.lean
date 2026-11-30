-- Prove2me | Definitions.hex_bb.hex_d3.Def_LinearSetReconciliation327_Main_ZR_PhB2
-- name    : LinearSetReconciliation327_Main_ZR_PhB2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:48.166543+00:00
-- url     : https://prove2.me/theorems/bbd3f43f-4617-53c3-a28d-d7be7797f9fb
-- title:
--   Theorem 6.5 library chunk PhB2
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_03.hex_f1.Def_LinearSetReconciliation327_Main_ZR_PhB1

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
noncomputable def ph3 : St := decCall eS kHdec (eBase 5) (eR 7) pb_eTplPw (eR 7)
def c0Of {M : ℕ} (t : Tpl) (v1 v2 : ℕ) (y : Fin M → ZMod 2) (L : List ℕ) : RAMState :=
  ⟨0, fun r => if r.val = 1 then v1 else if r.val = 2 then v2 else 0,
    fun a => if a < t.pw then packMem t.Wc (blockOf y t.bo t.Mb) a else L.getD (a - t.pw) 0⟩
def DecRes (E : RAMEnv) (P : Program) (Ec : RAMEnv) (t : Tpl) (c0 : RAMState) (g : Cfg)
    (m' : ℕ → ℕ) : Prop :=
  (∃ kk ≤ t.fuelDec, Halted P ((step P Ec)^[kk] c0) ∧
      (∀ j < kk, ¬ Halted P ((step P Ec)^[j] c0)) ∧ m' (cfgOf E + 32) = 1 ∧
      (∀ i : Fin 16, m' (cfgOf E + 16 + i.val) = ((step P Ec)^[kk] c0).regs i) ∧
      (∀ a < t.vsize, VV E.W m' g a = ((step P Ec)^[kk] c0).mem a) ∧
      (∀ a, t.vsize ≤ a → ((step P Ec)^[kk] c0).mem a = 0) ∧
      (∀ a < t.pw, m' (g.flag a) ≤ 1)) ∨
  ((∀ kk ≤ t.fuelDec, ¬ Halted P ((step P Ec)^[kk] c0)) ∧ m' (cfgOf E + 32) = 0)
theorem phb_dec {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : EmuOK G)
    {κ lst len v1 v2 : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hl : lst.depth ≤ 8) (hlen : len.depth ≤ 8)
    (h1 : v1.depth ≤ 8) (h2 : v2.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    {κv : ℕ} (hκv : κ.eval E m = κv)
    (htpl : TplOK E M m (tplAt E.det κv))
    (Ec : RAMEnv) (hag : TplAgree E Ec (tplAt E.det κv))
    (hEcW : Ec.W = (tplAt E.det κv).Wc)
    (L : List ℕ) (hL : L.length = len.eval E m)
    {lv : ℕ} (hlv : lst.eval E m = lv) (hLm : ∀ i < L.length, m (lv + i) = L.getD i 0)
    (hLroom : (tplAt E.det κv).pw + L.length ≤ (tplAt E.det κv).vsize)
    {u1 u2 : ℕ} (hu1 : v1.eval E m = u1) (hu2 : v2.eval E m = u2)
    (hv1 : u1 ≤ 2 ^ (tplAt E.det κv).Wc)
    (hv2 : u2 ≤ 2 ^ (tplAt E.det κv).Wc)
    (hκI : CfgIndep E κ m) (hlI : CfgIndep E lst m) (hnI : CfgIndep E len m) (h1I : CfgIndep E v1 m)
    (hsz : κ.size + lst.size + len.size + v1.size + v2.size ≤ 500)
    (hκa : E.det dTpl + 16 * κv + 16 ≤ 2 ^ E.W)
    (hLloc : ∀ i < L.length, (lv + i < cfgOf E ∨ cfgOf E + 64 ≤ lv + i) ∧ lv + i < m (fpCell E))
    (hLlt : ∀ i < L.length, L.getD i 0 < 2 ^ E.W) :
    WP G progs E (decCall κ k lst len v1 v2) m (fun c m' =>
      c ≤ callK * ((tplAt E.det κv).fuelDec + L.length + 1) ∧
      (∀ x, x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E → m' x = m x) ∧
      m' (fpCell E) = m (fpCell E) + (tplAt E.det κv).RS ∧
      Fresh m' (m (fpCell E) + (tplAt E.det κv).RS) ∧
      readCfg m' (cfgOf E) = tplCfg (tplAt E.det κv) (m (fpCell E)) (tplAt E.det κv).fuelDec ∧
      DecRes E (progs.getD k []) Ec (tplAt E.det κv) (c0Of (tplAt E.det κv) u1 u2 y L)
        (tplCfg (tplAt E.det κv) (m (fpCell E)) (tplAt E.det κv).fuelDec) m') := by
  subst hκv hlv hu1 hu2
  refine wp_decCall hG hκ hl hlen h1 h2 hctx y hy htpl Ec hag hEcW L hL hLm hLroom hv1 hv2 hκI hlI hnI h1I hsz hκa hLloc hLlt ?_
  intro c m'
  dsimp only
  intro h1' h2' h3' h4' h5'
  refine ⟨?_, h1', h2', h3', h4', ?_⟩
  · rcases h5' with ⟨kk, hkk, -, -, -, -, -, -, -, hc⟩ | ⟨-, -, hc⟩
    · exact le_trans hc (Nat.mul_le_mul_left _ (by omega))
    · exact hc
  · rcases h5' with ⟨kk, hkk, a1, a2, a3, a4, a5, a6, a7, -⟩ | ⟨a1, a2, -⟩
    · exact Or.inl ⟨kk, hkk, a1, a2, a3, a4, a5, a6, a7⟩
    · exact Or.inr ⟨a1, a2⟩
section P3
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem ph3_ok (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {m : ℕ → ℕ} (J : List ℕ) (hJd : J.length ≤ D.P.d)
    (h7 : m (vbOf E + 7) = J.length)
    (hJL : ∀ i < J.length, m (adr E D.P.d D.P.ell 5 + i) = J.getD i 0)
    (hJlt : ∀ i < J.length, J.getD i 0 < 2 ^ E.W)
    (hsc : m (vbOf E + 3) = s) (y2 : Fin D.Mtot → ZMod 2) (hy : PayOK E D m y2)
    (htop : (lay E).top ≤ m (fpCell E))
    (hroom : m (fpCell E) + rsM E + 64 < 2 ^ E.W)
    (hfr : Fresh m (m (fpCell E))) :
    WP G progs E ph3 m (fun c m3 =>
      c ≤ callK * ((tplAt E.det s).fuelDec + D.P.d + 1) ∧
      (∀ x, x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E → m3 x = m x) ∧
      m3 (fpCell E) = m (fpCell E) + (tplAt E.det s).RS ∧
      Fresh m3 (m (fpCell E) + (tplAt E.det s).RS) ∧
      readCfg m3 (cfgOf E) = tplCfg (tplAt E.det s) (m (fpCell E)) (tplAt E.det s).fuelDec ∧
      DecRes E (progs.getD kHdec []) (D.Ecs ⟨s, hs⟩) (tplAt E.det s)
        (c0Of (tplAt E.det s) (tplAt E.det s).pw J.length y2 J)
        (tplCfg (tplAt E.det s) (m (fpCell E)) (tplAt E.det s).fuelDec) m3) := by
  have C := mkCx hM hR hs
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have htg := lay_top_ge E
  have hctx := mkCtx hM hR htop hfr
  have hRS : (tplAt E.det s).RS ≤ rsM E := (hR.tpl_lt s (by unfold kapCR; omega)).2.2.2.2.2.2.2
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hM.tplC ⟨s, hs⟩
  simp only [kapChild] at t1 t2 t3 t4 t5 t6
  obtain ⟨w1, w2, w3⟩ := hR.Ws_le ⟨s, hs⟩
  have hpw := hR.pwC_le ⟨s, hs⟩
  have hWs : 2 ^ D.Ws ⟨s, hs⟩ < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htb := hR.tplBase
  have hpwE' : ∀ mm : ℕ → ℕ, mm (vbOf E + 3) = s → pb_eTplPw.eval E mm = (tplAt E.det s).pw := by
    intro mm hsc
    unfold pb_eTplPw
    have hs16 : 16 * s ≤ 16 * (kapCR D.P.ell D.P.B + 1) := by unfold kapCR; omega
    have e1 : (Ex.add (.add (.det (.c dTpl)) (.mul (.c 16) eS)) (.c tPw)).eval E mm =
        E.det dTpl + 16 * s + tPw :=
      phb_ev_add (phb_ev_add (phb_ev_detc (by simp only [dTpl]; omega) (by omega))
        (phb_ev_mul (phb_ev_c (by omega)) (C.ev_S hsc) (by omega)) (by omega))
        (phb_ev_c (by simp only [tPw]; omega)) (by simp only [tPw]; unfold kapCR at hs16 htb; omega)
    show E.det (Ex.eval E mm _) % 2 ^ E.W = _
    rw [e1]
    show E.det (E.det dTpl + 16 * s + tPw) % 2 ^ E.W = E.det (E.det dTpl + 16 * s + tPw)
    exact Nat.mod_eq_of_lt (by
      have : E.det (E.det dTpl + 16 * s + tPw) = (tplAt E.det s).pw := rfl
      rw [this, t2]; omega)
  have hpwE : pb_eTplPw.eval E m = (tplAt E.det s).pw := hpwE' m hsc
  have hJ7 : (eR 7).eval E m = J.length := C.ev_R' (by omega) h7 (by omega)
  refine wp_mono (phb_dec hG (by decide) (by decide) (by decide) (by decide) (by decide) hctx y2 hy
    (C.ev_S hsc) (mkTpl hM hR hs (by omega)) (D.Ecs ⟨s, hs⟩) t6 (by rw [t7, t1]) J hJ7.symm
    (C.ev_Base (k := 5) (by omega)) hJL (by rw [t2, t5]; omega) hpwE hJ7 (by rw [t2, t1]; exact hpw)
    (by rw [t1]; omega)
    (phb_indep_S C hctx.cfg_eq hsc) (phb_indep_Base C hctx.cfg_eq (by omega))
    (phb_indep_R C hctx.cfg_eq (by omega))
    (phb_indep hctx.cfg_eq _ (fun m' h => hpwE' m' (by rw [h 3 (by omega)]; exact hsc)))
    (by decide) (by have := hR.tplBase; unfold kapCR at this; omega)
    (fun i hi => by
      rw [hctx.cfg_eq]
      have := lay_top_ge E; have := C.lay_top
      unfold adr at *; omega) hJlt) ?_
  rintro c m3 ⟨hc, h1, h2, h3, h4, h5⟩
  exact ⟨le_trans hc (Nat.mul_le_mul_left _ (by omega)), h1, h2, h3, h4, h5⟩
end P3
noncomputable def rdSt : St :=
  .ite (.lt (.add (eR 144) (eR 9)) (eR 139)) (vreadSt (scalE 11) (.add (eR 144) (eR 9)))
    (.store (scalE 11) (.c 0))
def togBD : St :=
  .ite (.lt (eR 11) eD) (.store (eA 4 (eR 11)) (.bxor (.m (eA 4 (eR 11))) (.c 1))) .skip
noncomputable def body4 : St := .seq rdSt (.seq togBD (stInc 9))
noncomputable def ph4 : St :=
  .ite (eR 160) (.ite (.lt (eR 145) (.add eD (.c 1)))
    (.seq (stZero 9) (.loop (.lt (eR 9) (eR 145)) body4)) .skip) .skip
def outV (E : RAMEnv) (m3 : ℕ → ℕ) (g : Cfg) (i : ℕ) : ℕ :=
  if (m3 (vbOf E + 144) % 2 ^ E.W + i) % 2 ^ E.W < m3 (vbOf E + 139) % 2 ^ E.W then
    VV E.W m3 g ((m3 (vbOf E + 144) % 2 ^ E.W + i) % 2 ^ E.W) % 2 ^ E.W else 0
def cntV (E : RAMEnv) (m3 : ℕ → ℕ) (g : Cfg) (i j : ℕ) : ℕ :=
  ((List.range i).filter (fun i' => decide (outV E m3 g i' = j))).length
theorem cntV_succ (E : RAMEnv) (m3 : ℕ → ℕ) (g : Cfg) (i j : ℕ) :
    cntV E m3 g (i + 1) j = cntV E m3 g i j + if outV E m3 g i = j then 1 else 0 := by
  unfold cntV; rw [filt_succ]
  by_cases h : outV E m3 g i = j <;> simp [h]
theorem xor_one_mod (b : ℕ) : b % 2 ^^^ 1 = (b + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one b with h | h
  · rw [h, Nat.add_mod, h]; rfl
  · rw [h, Nat.add_mod, h]; rfl
theorem phb_VV_congr (W : ℕ) (hW : 0 < W) (m m₁ : ℕ → ℕ) (g : Cfg) (B1 : ℕ)
    (hB : g.bo + g.Mb ≤ B1 * W)
    (hag : ∀ x, (x < B1 ∨ (g.S ≤ x ∧ x < g.top)) → m x = m₁ x)
    (a : ℕ) (ha : a < g.vsize) : VV W m g a = VV W m₁ g a := by
  have hflag : a < g.pw → m (g.flag a) = m₁ (g.flag a) := fun h =>
    hag _ (Or.inr ⟨by unfold Cfg.flag; omega, by unfold Cfg.flag Cfg.top; omega⟩)
  have hun : unpackW W m g a = unpackW W m₁ g a := by
    unfold unpackW
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · unfold bitAt
      rw [hag _ (Or.inl ?_)]
      rw [Nat.div_lt_iff_lt_mul hW]; omega
    · rfl
  have hS : m (g.S + a) = m₁ (g.S + a) := hag _ (Or.inr ⟨by omega, by unfold Cfg.top; omega⟩)
  unfold VV
  by_cases hp : a < g.pw
  · rw [hflag hp, hun, hS]
  · simp [hp, hS]
theorem phb_ev_add_raw {E : RAMEnv} {m : ℕ → ℕ} {a b : Ex} {x y : ℕ} (ha : a.eval E m = x)
    (hb : b.eval E m = y) : (Ex.add a b).eval E m = (x + y) % 2 ^ E.W := by
  show (a.eval E m + b.eval E m) % 2 ^ E.W = _
  rw [ha, hb]
section P4
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {d ℓ w s : ℕ}
def Fr4 (E : RAMEnv) (d ℓ : ℕ) (m3 mm : ℕ → ℕ) : Prop :=
  ∀ x, x ≠ vbOf E + 9 → x ≠ vbOf E + 11 → (x < adr E d ℓ 4 ∨ adr E d ℓ 5 ≤ x) →
    (x < vbOf E + 162 ∨ vbOf E + 192 ≤ x) → mm x = m3 x
theorem body4_ok (hG : EmuOK G) (C : Cx E d ℓ w s) {m3 mm : ℕ → ℕ} {g : Cfg} {i : ℕ}
    (hcfg : cfgOf E = vbOf E + 128) (hTW : E.det dTW % 2 ^ E.W = E.W)
    (hrc : readCfg m3 (cfgOf E) = g)
    (hsane : g.Wc + 2 ≤ E.W ∧ g.bo + g.pw * g.Wc < 2 ^ E.W ∧ g.top < 2 ^ E.W ∧
      (g.bo + g.pw * g.Wc) / E.W + 2 ≤ cfgOf E ∧ cfgOf E + 64 ≤ g.S)
    (hS : adr E d ℓ 7 ≤ g.S) (hcong : g.bo + g.Mb ≤ vbOf E * E.W)
    (hMb : g.Mb < 2 ^ E.W) (hfl : ∀ a < g.pw, m3 (g.flag a) ≤ 1)
    (hi : i < d) (h9 : mm (vbOf E + 9) = i)
    (hBD : ∀ j < d, mm (adr E d ℓ 4 + j) = cntV E m3 g i j % 2) (hfr : Fr4 E d ℓ m3 mm) :
    WP G progs E body4 mm (fun c m' => c ≤ callK + 200 ∧ m' (vbOf E + 9) = i + 1 ∧
      (∀ j < d, m' (adr E d ℓ 4 + j) = cntV E m3 g (i + 1) j % 2) ∧ Fr4 E d ℓ m3 m') := by
  have hL : LenOK G := hG.1
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have hcK : callK = 5000 := rfl
  have hW1 : 1 ≤ E.W := by have := C.W8; omega
  have hgS := hsane.2.2.2.2
  have hi9 : (eR 9).eval E mm = i := C.ev_R' (by omega) h9 (by omega)
  have h144 : (eR 144).eval E mm = m3 (vbOf E + 144) % 2 ^ E.W := by
    rw [C.ev_R (by omega), hfr _ (by omega) (by omega) (by unfold adr; omega) (by omega)]
  have h139 : (eR 139).eval E mm = m3 (vbOf E + 139) % 2 ^ E.W := by
    rw [C.ev_R (by omega), hfr _ (by omega) (by omega) (by unfold adr; omega) (by omega)]
  have haddr := phb_ev_add_raw h144 hi9
  have hrcm : readCfg mm (cfgOf E) = g := by
    rw [← hrc]; unfold readCfg; rw [hcfg]
    congr 1 <;> exact hfr _ (by omega) (by omega) (by unfold adr; omega) (by omega)
  have hvs : g.vsize = m3 (vbOf E + 139) := by
    rw [← hrc]; show m3 (cfgOf E + 11) = _; rw [hcfg]
  have hrd : WP G progs E rdSt mm (fun c m1 => c ≤ callK + 50 ∧ m1 (vbOf E + 11) = outV E m3 g i ∧
      ∀ x, x ≠ vbOf E + 11 → (x < vbOf E + 162 ∨ vbOf E + 192 ≤ x) → m1 x = mm x) := by
    have hcz : (Ex.lt (.add (eR 144) (eR 9)) (eR 139)).size ≤ 30 := by decide
    refine wp_ite (by decide) (fun hc => ?_) (fun hc => ?_)
    · rw [phb_ev_lt hW1 haddr h139] at hc
      have hlt : (m3 (vbOf E + 144) % 2 ^ E.W + i) % 2 ^ E.W < m3 (vbOf E + 139) % 2 ^ E.W := by
        by_contra hn; exact hc (if_neg hn)
      refine wp_vread hG (by decide) (by decide) C.W8 (by rw [hcfg]; omega) hTW ?_ ?_ ?_
        (phb_indep hcfg (vbOf E + 11) (fun m' _ => C.ev_scal (by omega))) (by decide)
        (by rw [hrcm]; exact hMb) ?_ ?_
      · dsimp only; rw [hrcm]; exact hsane
      · rw [C.ev_scal (by omega), hcfg]; omega
      · rw [hrcm, haddr, hvs]; exact lt_of_lt_of_le hlt (Nat.mod_le _ _)
      · intro ha'
        rw [hrcm] at ha' ⊢
        have h1 := hfl _ ha'
        have h2 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by omega)
        have hS' := hS
        unfold adr at hS'
        rw [hfr _ (by unfold Cfg.flag; omega) (by unfold Cfg.flag; omega)
          (Or.inr (by unfold Cfg.flag adr; omega)) (Or.inr (by unfold Cfg.flag; omega))]
        omega
      intro c m1 hf1 _ hcells hval hc1
      rw [C.ev_scal (by omega)] at hf1 hval
      refine ⟨by omega, ?_, fun x x11 hx => ?_⟩
      swap
      · by_cases hxc : x < vbOf E + 128 ∨ vbOf E + 192 ≤ x
        · exact hf1 x (by rw [hcfg]; omega) x11
        · have := hcells (x - (vbOf E + 128)) (by omega)
          rw [hcfg, show vbOf E + 128 + (x - (vbOf E + 128)) = x by omega] at this
          exact this
      rw [hval, hrcm, haddr]
      unfold outV; rw [if_pos hlt]
      congr 1
      refine phb_VV_congr E.W (by omega) mm m3 g (vbOf E) hcong (fun x hx => ?_) _
        (by rw [hvs]; exact lt_of_lt_of_le hlt (Nat.mod_le _ _))
      rcases hx with hx | ⟨hx1, hx2⟩
      · exact hfr _ (by omega) (by omega) (by unfold adr at hS ⊢; omega) (by omega)
      · exact hfr _ (by omega) (by omega) (by unfold adr at hS ⊢; omega) (by omega)
    · rw [phb_ev_lt hW1 haddr h139] at hc
      have hlt : ¬ (m3 (vbOf E + 144) % 2 ^ E.W + i) % 2 ^ E.W < m3 (vbOf E + 139) % 2 ^ E.W := by
        intro hn; rw [if_pos hn] at hc; exact one_ne_zero hc
      refine phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 11) (by omega))
        (phb_ev_c (by omega)) ?_
      intro c1 m1 hc1 hm1 hf1
      refine ⟨by omega, ?_, fun x x11 _ => hf1 x x11⟩
      rw [hm1]; unfold outV; rw [if_neg hlt]
  refine wp_seq (wp_mono hrd ?_)
  rintro c1 m1 ⟨hc1, h11, hf1⟩
  have hoP : outV E m3 g i < 2 ^ E.W := by
    unfold outV; split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  have hv11 : (eR 11).eval E m1 = outV E m3 g i := C.ev_R' (by omega) h11 hoP
  have hBD1 : ∀ j < d, m1 (adr E d ℓ 4 + j) = cntV E m3 g i j % 2 := by
    intro j hj; rw [hf1 _ (by unfold adr; omega) (by unfold adr; omega), hBD j hj]
  have h91 : m1 (vbOf E + 9) = i := by rw [hf1 _ (by omega) (by omega), h9]
  have htg : WP G progs E togBD m1 (fun c m2 => c ≤ 100 ∧
      (∀ j < d, m2 (adr E d ℓ 4 + j) = cntV E m3 g (i + 1) j % 2) ∧
      ∀ x, (x < adr E d ℓ 4 ∨ adr E d ℓ 5 ≤ x) → m2 x = m1 x) := by
    have hcz : (Ex.lt (eR 11) eD).size ≤ 30 := by decide
    refine wp_ite (by decide) (fun hc => ?_) (fun hc => ?_)
    · rw [phb_ev_lt hW1 hv11 C.ev_D] at hc
      have hlt : outV E m3 g i < d := by by_contra hn; exact hc (if_neg hn)
      have hA := C.ev_A (k := 4) (m := m1) (by omega) hv11 hlt.le
      refine phb_st 60 (by decide) (by decide) (by decide) hA
        (show (Ex.bxor _ _).eval E m1 = (cntV E m3 g i (outV E m3 g i) + 1) % 2 from ?_) ?_
      · show ((Ex.m (eA 4 (eR 11))).eval E m1 ^^^ (Ex.c 1).eval E m1) % 2 ^ E.W = _
        rw [phb_ev_m hA, hBD1 _ hlt, phb_ev_c (by omega),
          Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ two_pos) (by omega)), xor_one_mod]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ two_pos) (by omega))
      intro c2 m2 hc2 hm2 hf2
      refine ⟨by omega, fun j hj => ?_, fun x hx => hf2 x (by unfold adr at hx ⊢; omega)⟩
      rw [cntV_succ]
      by_cases hj' : outV E m3 g i = j
      · subst hj'; rw [hm2, if_pos rfl]
      · rw [hf2 _ (by omega), hBD1 j hj, if_neg hj', Nat.add_zero]
    · rw [phb_ev_lt hW1 hv11 C.ev_D] at hc
      have hlt : ¬ outV E m3 g i < d := by intro hn; rw [if_pos hn] at hc; exact one_ne_zero hc
      refine wp_skip ⟨by omega, fun j hj => ?_, fun x _ => rfl⟩
      rw [cntV_succ, if_neg (by omega), Nat.add_zero, hBD1 j hj]
  refine wp_seq (wp_mono htg ?_)
  rintro c2 m2 ⟨hc2, hBD2, hf2⟩
  have h92 : m2 (vbOf E + 9) = i := by rw [hf2 _ (by unfold adr; omega), h91]
  refine phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 9) (by omega))
    (phb_ev_add (C.ev_R' (by omega) h92 (by omega)) (phb_ev_c (by omega)) (by omega)) ?_
  intro c3 m3' hc3 hm3 hf3
  refine ⟨by omega, hm3, fun j hj => ?_, fun x x9 x11 hx hx2 => ?_⟩
  · rw [hf3 _ (by unfold adr; omega), hBD2 j hj]
  · rw [hf3 _ x9, hf2 _ hx, hf1 _ x11 hx2]; exact hfr x x9 x11 hx hx2
theorem ph4_ok (hG : EmuOK G) (C : Cx E d ℓ w s) {m3 : ℕ → ℕ} {g : Cfg}
    (hcfg : cfgOf E = vbOf E + 128) (hTW : E.det dTW % 2 ^ E.W = E.W)
    (hrc : readCfg m3 (cfgOf E) = g)
    (hsane : g.Wc + 2 ≤ E.W ∧ g.bo + g.pw * g.Wc < 2 ^ E.W ∧ g.top < 2 ^ E.W ∧
      (g.bo + g.pw * g.Wc) / E.W + 2 ≤ cfgOf E ∧ cfgOf E + 64 ≤ g.S)
    (hS : adr E d ℓ 7 ≤ g.S) (hcong : g.bo + g.Mb ≤ vbOf E * E.W)
    (hMb : g.Mb < 2 ^ E.W) (hfl : m3 (vbOf E + 160) % 2 ^ E.W ≠ 0 → ∀ a < g.pw, m3 (g.flag a) ≤ 1)
    (hBD0 : ∀ j < d, m3 (adr E d ℓ 4 + j) = 0) :
    WP G progs E ph4 m3 (fun c m4 => c ≤ d * (callK + 300) + 300 ∧ Fr4 E d ℓ m3 m4 ∧
      ∀ j < d, m4 (adr E d ℓ 4 + j) =
        if m3 (vbOf E + 160) % 2 ^ E.W ≠ 0 ∧ m3 (vbOf E + 145) % 2 ^ E.W ≤ d then
          cntV E m3 g (m3 (vbOf E + 145) % 2 ^ E.W) j % 2 else 0) := by
  have hL : LenOK G := hG.1
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have hcK : callK = 5000 := rfl
  have hW1 : 1 ≤ E.W := by have := C.W8; omega
  have hfr0 : Fr4 E d ℓ m3 m3 := fun x _ _ _ _ => rfl
  have hc1 : (eR 160).size ≤ 30 := by decide
  have hc2 : (Ex.lt (eR 145) (.add eD (.c 1))).size ≤ 30 := by decide
  have hc3 : (Ex.lt (eR 9) (eR 145)).size ≤ 30 := by decide
  set len := m3 (vbOf E + 145) % 2 ^ E.W with hlen
  refine wp_ite (by decide) (fun hs1 => ?_) (fun hs1 => ?_)
  · rw [C.ev_R (by omega)] at hs1
    refine wp_ite (by decide) (fun hs2 => ?_) (fun hs2 => ?_)
    · rw [phb_ev_lt hW1 (C.ev_R (by omega)) (phb_ev_add C.ev_D (phb_ev_c (by omega)) (by omega))] at hs2
      have hld : len ≤ d := by
        by_contra hn; exact hs2 (if_neg (by rw [← hlen]; omega))
      refine wp_seq (phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 9) (by omega))
        (phb_ev_c (by omega)) ?_)
      intro c0 m1 hc0 hm1 hf1
      have hloop := phb_loop (G := G) (progs := progs) (E := E) hL (c := .lt (eR 9) (eR 145))
        (s := body4) (by decide)
        (fun k mm => ∃ i, i + k = len ∧ mm (vbOf E + 9) = i ∧
          (∀ j < d, mm (adr E d ℓ 4 + j) = cntV E m3 g i j % 2) ∧ Fr4 E d ℓ m3 mm)
        (callK + 250)
        (fun mm => (∀ j < d, mm (adr E d ℓ 4 + j) = cntV E m3 g len j % 2) ∧ Fr4 E d ℓ m3 mm)
        ?_ ?_ len m1 ⟨0, by omega, hm1, fun j hj => by
          rw [hf1 _ (by unfold adr; omega), hBD0 j hj]; simp [cntV],
          fun x x9 _ _ _ => hf1 x x9⟩
      · refine wp_mono hloop ?_
        rintro c m4 ⟨hc, hBD4, hfr4⟩
        refine ⟨?_, hfr4, fun j hj => ?_⟩
        · have : (callK + 250) * len ≤ (callK + 250) * d := Nat.mul_le_mul_left _ hld
          nlinarith
        · rw [if_pos ⟨hs1, hld⟩]; exact hBD4 j hj
      · rintro k mm ⟨i, hik, h9, hBD, hfr⟩ hc
        have h145 : (eR 145).eval E mm = len := by
          rw [C.ev_R (by omega), hfr _ (by omega) (by omega) (by unfold adr; omega) (by omega)]
        rw [phb_ev_lt hW1 (C.ev_R' (by omega) h9 (by omega)) h145] at hc
        have hi : i < len := by by_contra hn; exact hc (if_neg hn)
        refine ⟨by omega, wp_mono (body4_ok hG C hcfg hTW hrc hsane hS hcong hMb (hfl hs1) (by omega) h9 hBD hfr) ?_⟩
        rintro c1 m1' ⟨hc1', h91, hBD1, hfr1⟩
        exact ⟨by omega, i + 1, by omega, h91, hBD1, hfr1⟩
      · rintro k mm ⟨i, hik, h9, hBD, hfr⟩ hc
        have h145 : (eR 145).eval E mm = len := by
          rw [C.ev_R (by omega), hfr _ (by omega) (by omega) (by unfold adr; omega) (by omega)]
        rw [phb_ev_lt hW1 (C.ev_R' (by omega) h9 (by omega)) h145] at hc
        have hi : ¬ i < len := by intro hn; rw [if_pos hn] at hc; exact one_ne_zero hc
        have : i = len := by omega
        subst this
        exact ⟨hBD, hfr⟩
    · rw [phb_ev_lt hW1 (C.ev_R (by omega)) (phb_ev_add C.ev_D (phb_ev_c (by omega)) (by omega))] at hs2
      have hld : ¬ len ≤ d := by
        intro hn; rw [if_pos (by rw [← hlen]; omega)] at hs2; exact one_ne_zero hs2
      refine wp_skip ⟨by omega, hfr0, fun j hj => ?_⟩
      rw [if_neg (fun h => hld h.2), hBD0 j hj]
  · rw [C.ev_R (by omega)] at hs1
    refine wp_skip ⟨by omega, hfr0, fun j hj => ?_⟩
    rw [if_neg (fun h => h.1 hs1), hBD0 j hj]
end P4
def body5 : St :=
  .seq (.store ePR (.bxor (.m (eA 3 (eR 6))) (.m (eA 4 (eR 6)))))
    (.seq (.store (eA 2 (eR 6)) (.bor (.m (eA 2 (eR 6))) (.bxor (eBit (eA 0 (eR 6))) (.m ePR))))
      (stInc 6))
def ph5 : St := .seq (stZero 6) (.loop (.lt (eR 6) eD) body5)
def prV (E : RAMEnv) (d ℓ : ℕ) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  (m (adr E d ℓ 3 + j) % 2 ^ E.W ^^^ m (adr E d ℓ 4 + j) % 2 ^ E.W) % 2 ^ E.W
def mmV (E : RAMEnv) (d ℓ k : ℕ) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  (m (adr E d ℓ 2 + j) % 2 ^ E.W |||
    ((m (adr E d ℓ 0 + j) % 2 ^ E.W / 2 ^ k % 2) ^^^ prV E d ℓ m j) % 2 ^ E.W) % 2 ^ E.W
section P5
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {d ℓ w s : ℕ}
theorem Cx.pr_ne (C : Cx E d ℓ w s) {j j' : ℕ} (h : j' < j) :
    E.det dFree + j' * ℓ + s < E.det dFree + j * ℓ + s := by
  have := C.hs
  have : j' * ℓ < j * ℓ := Nat.mul_lt_mul_of_pos_right h (by omega)
  omega
def Inv5 (E : RAMEnv) (d ℓ k s : ℕ) (m4 mm : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ j' < j, mm (E.det dFree + j' * ℓ + s) = prV E d ℓ m4 j' ∧
    mm (adr E d ℓ 2 + j') = mmV E d ℓ k m4 j') ∧
  ∀ x, x ≠ vbOf E + 6 → (∀ j' < j, x ≠ E.det dFree + j' * ℓ + s ∧ x ≠ adr E d ℓ 2 + j') →
    mm x = m4 x
theorem body5_ok (hG : LenOK G) (C : Cx E d ℓ w s) {m4 mm : ℕ → ℕ} {j : ℕ} (hj : j < d)
    (hsc : m4 (vbOf E + 3) = s) (h6 : mm (vbOf E + 6) = j) (hI : Inv5 E d ℓ (s % w) s m4 mm j) :
    WP G progs E body5 mm (fun c m' => c ≤ 400 ∧ m' (vbOf E + 6) = j + 1 ∧
      Inv5 E d ℓ (s % w) s m4 m' (j + 1)) := by
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have hjl := C.jl_lt hj
  obtain ⟨hI1, hfr⟩ := hI
  have hrd : ∀ x, x ≠ vbOf E + 6 → (E.det dFree + d * ℓ ≤ x ∨ x < E.det dFree) →
      (∀ j' < j, x ≠ adr E d ℓ 2 + j') → mm x = m4 x := by
    intro x x6 hx1 hx2
    refine hfr x x6 (fun j' hj' => ⟨?_, hx2 j' hj'⟩)
    have := C.jl_lt (show j' < d by omega); omega
  have hsc' : mm (scal E sCol) = s := by
    rw [show scal E sCol = vbOf E + 3 from rfl, hrd _ (by omega) (by omega) (by unfold adr; omega),
      hsc]
  have hj6 : (eR 6).eval E mm = j := C.ev_R' (by omega) h6 (by omega)
  have hpr := C.ev_PR (m := mm) hsc' h6 hj
  have hprv : (Ex.bxor (.m (eA 3 (eR 6))) (.m (eA 4 (eR 6)))).eval E mm = prV E d ℓ m4 j := by
    show ((Ex.m (eA 3 (eR 6))).eval E mm ^^^ (Ex.m (eA 4 (eR 6))).eval E mm) % 2 ^ E.W = _
    rw [phb_ev_m (C.ev_A (k := 3) (by omega) hj6 hj.le), phb_ev_m (C.ev_A (k := 4) (by omega) hj6 hj.le),
      hrd _ (by unfold adr; omega) (by unfold adr; omega) (fun j' hj' => by unfold adr; omega),
      hrd _ (by unfold adr; omega) (by unfold adr; omega) (fun j' hj' => by unfold adr; omega)]
    rfl
  refine wp_seq (phb_st 60 (by decide) (by decide) (by decide) hpr hprv ?_)
  intro c1 m1 hc1 hm1 hf1
  have h61 : m1 (vbOf E + 6) = j := by rw [hf1 _ (by omega), h6]
  have hj61 : (eR 6).eval E m1 = j := C.ev_R' (by omega) h61 (by omega)
  have hsc1 : m1 (scal E sCol) = s := by
    rw [hf1 _ (by show vbOf E + 3 ≠ _; omega), hsc']
  have hprP : prV E d ℓ m4 j < 2 ^ E.W := Nat.mod_lt _ (by positivity)
  have hA2 : adr E d ℓ 2 + j ≠ E.det dFree + j * ℓ + s := by unfold adr; omega
  have hA0 : adr E d ℓ 0 + j ≠ E.det dFree + j * ℓ + s := by unfold adr; omega
  have hmmv : (Ex.bor (.m (eA 2 (eR 6))) (.bxor (eBit (eA 0 (eR 6))) (.m ePR))).eval E m1 =
      mmV E d ℓ (s % w) m4 j := by
    show ((Ex.m (eA 2 (eR 6))).eval E m1 |||
      ((eBit (eA 0 (eR 6))).eval E m1 ^^^ (Ex.m ePR).eval E m1) % 2 ^ E.W) % 2 ^ E.W = _
    rw [phb_ev_m (C.ev_A (k := 2) (by omega) hj61 hj.le),
      C.ev_Bit hsc1 (C.ev_A (k := 0) (by omega) hj61 hj.le),
      phb_ev_m (C.ev_PR hsc1 h61 hj), hm1, Nat.mod_eq_of_lt hprP,
      hf1 _ hA2, hf1 _ hA0,
      hrd (adr E d ℓ 2 + j) (by unfold adr; omega) (by unfold adr; omega) (fun j' hj' => by unfold adr; omega),
      hrd (adr E d ℓ 0 + j) (by unfold adr; omega) (by unfold adr; omega) (fun j' hj' => by unfold adr; omega)]
    rfl
  refine wp_seq (phb_st 120 (by decide) (by decide) (by decide)
    (C.ev_A (k := 2) (by omega) hj61 hj.le) hmmv ?_)
  intro c2 m2 hc2 hm2 hf2
  have h62 : m2 (vbOf E + 6) = j := by rw [hf2 _ (by unfold adr; omega), h61]
  refine phb_st 40 (by decide) (by decide) (by decide) (C.ev_scal (k := 6) (by omega))
    (phb_ev_add (C.ev_R' (by omega) h62 (by omega)) (phb_ev_c (by omega)) (by omega)) ?_
  intro c3 m3 hc3 hm3 hf3
  refine ⟨by omega, hm3, fun j' hj' => ?_, fun x x6 hx => ?_⟩
  · by_cases hjj : j' < j
    · have hne := C.pr_ne hjj
      have hjl' := C.jl_lt (show j' < d by omega)
      rw [hf3 _ (by omega), hf3 _ (by unfold adr; omega), hf2 _ (by unfold adr; omega),
        hf2 _ (by unfold adr; omega), hf1 _ (by omega), hf1 _ (by unfold adr; omega)]
      exact hI1 j' hjj
    · have : j' = j := by omega
      subst this
      rw [hf3 _ (by omega), hf3 _ (by unfold adr; omega), hf2 _ (by unfold adr; omega), hm1, hm2]
      exact ⟨rfl, rfl⟩
  · obtain ⟨x1, x2⟩ := hx j (by omega)
    rw [hf3 _ x6, hf2 _ x2, hf1 _ x1]
    exact hfr x x6 (fun j' hj' => hx j' (by omega))
theorem ph5_ok (hG : LenOK G) (C : Cx E d ℓ w s) {m4 : ℕ → ℕ} (hsc : m4 (vbOf E + 3) = s) :
    WP G progs E ph5 m4 (fun c m5 => c ≤ 430 * d + 100 ∧
      (∀ j < d, m5 (E.det dFree + j * ℓ + s) = prV E d ℓ m4 j ∧
        m5 (adr E d ℓ 2 + j) = mmV E d ℓ (s % w) m4 j) ∧
      ∀ x, x ≠ vbOf E + 6 → (∀ j < d, x ≠ E.det dFree + j * ℓ + s ∧ x ≠ adr E d ℓ 2 + j) →
        m5 x = m4 x) := by
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have hW1 : 1 ≤ E.W := by have := C.W8; omega
  have hcs : (Ex.lt (eR 6) eD).size ≤ 20 := by decide
  refine wp_seq (phb_st 20 (by decide) (by decide) (by decide) (C.ev_scal (k := 6) (by omega))
    (phb_ev_c (by omega)) ?_)
  intro c0 m1 hc0 hm1 hf1
  have hloop := phb_loop (G := G) (progs := progs) (E := E) hG (c := .lt (eR 6) eD) (s := body5)
    (by decide)
    (fun k mm => ∃ j, j + k = d ∧ mm (vbOf E + 6) = j ∧ Inv5 E d ℓ (s % w) s m4 mm j)
    430 (fun mm => Inv5 E d ℓ (s % w) s m4 mm d) ?_ ?_ d m1
    ⟨0, by omega, hm1, fun j hj => by omega, fun x x6 _ => hf1 x x6⟩
  · refine wp_mono hloop ?_
    rintro c m5 ⟨hc, hI1, hfr⟩
    exact ⟨by omega, hI1, fun x x6 hx => hfr x x6 hx⟩
  · rintro k mm ⟨j, hjk, h6, hI⟩ hc
    rw [phb_ev_lt hW1 (C.ev_R' (by omega) h6 (by omega)) C.ev_D] at hc
    have hj : j < d := by by_contra hn; exact hc (if_neg hn)
    refine ⟨by omega, wp_mono (body5_ok hG C hj hsc h6 hI) ?_⟩
    rintro c1 m' ⟨hc1, h6', hI'⟩
    exact ⟨by omega, j + 1, by omega, h6', hI'⟩
  · rintro k mm ⟨j, hjk, h6, hI⟩ hc
    rw [phb_ev_lt hW1 (C.ev_R' (by omega) h6 (by omega)) C.ev_D] at hc
    have hj : ¬ j < d := by intro hn; rw [if_pos hn] at hc; exact one_ne_zero hc
    have : j = d := by omega
    subst this; exact hI
end P5
open Classical in
noncomputable def phbBit {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) : ℕ :=
  if ∃ p : Fin M, p.val = q ∧ y p = 1 then 1 else 0
theorem phbBit_le {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) : phbBit y q ≤ 1 := by
  unfold phbBit; split_ifs <;> omega
theorem phbBit_eq_one {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) :
    phbBit y q = 1 ↔ ∃ p : Fin M, p.val = q ∧ y p = 1 := by
  unfold phbBit; split_ifs with h <;> simp [h]
theorem phb_bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
theorem phb_bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
    (∑ k' ∈ range w, f k' * 2 ^ k') / 2 ^ k % 2 = f k := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · have e : f w * 2 ^ w = 2 ^ k * (f w * 2 ^ (w - k)) := by
        rw [show w = k + (w - k) by omega, pow_add]; simp only [Nat.add_sub_cancel_left]; ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mod, ih hk]
      have : f w * 2 ^ (w - k) % 2 = 0 := by
        rw [Nat.mul_mod, show 2 ^ (w - k) % 2 = 0 from by
          rw [Nat.two_pow_mod_two_eq_zero]; omega]; simp
      rw [this, Nat.add_zero]
      have := hf k; omega
    · subst hk
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (phb_bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega
theorem phb_packMem_bits (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a = ∑ b ∈ range W, phbBit y (a * W + b) * 2 ^ b := by
  classical
  have hR : ∑ b ∈ range W, phbBit y (a * W + b) * 2 ^ b
      = ∑ b ∈ (range W).filter (fun b => ∃ p : Fin M, p.val = a * W + b ∧ y p = 1), 2 ^ b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b _
    by_cases h : ∃ p : Fin M, p.val = a * W + b ∧ y p = 1
    · rw [if_pos h, (phbBit_eq_one y _).2 h, one_mul]
    · rw [if_neg h]
      have : phbBit y (a * W + b) = 0 := by
        have h1 := phbBit_le y (a * W + b)
        have h2 : phbBit y (a * W + b) ≠ 1 := fun e => h ((phbBit_eq_one y _).1 e)
        omega
      rw [this, zero_mul]
  rw [hR, packMem]
  have hL : (∑ p : Fin M, (if p.val / W = a ∧ y p = 1 then 2 ^ (p.val % W) else 0))
      = ∑ b ∈ (Finset.univ.filter (fun p : Fin M => p.val / W = a ∧ y p = 1)).image
          (fun p => p.val % W), 2 ^ b := by
    rw [Finset.sum_image]
    · rw [Finset.sum_filter]
    · intro p hp p' hp' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      have heq' : p.val % W = p'.val % W := heq
      refine Fin.ext ?_
      rw [← Nat.div_add_mod p.val W, hp.1, ← Nat.div_add_mod p'.val W, hp'.1, heq']
  rw [hL]
  have himg : (Finset.univ.filter (fun p : Fin M => p.val / W = a ∧ y p = 1)).image
        (fun p => p.val % W)
      = (Finset.range W).filter (fun b => ∃ p : Fin M, p.val = a * W + b ∧ y p = 1) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨Nat.mod_lt _ hW, p, ?_, hp2⟩
      rw [← hp1, Nat.mul_comm]
      exact (Nat.div_add_mod p.val W).symm
    · rintro ⟨hb, p, hp, hp2⟩
      refine ⟨p, ⟨?_, hp2⟩, ?_⟩
      · rw [hp, Nat.mul_comm a W, Nat.mul_add_div hW, Nat.div_eq_of_lt hb, Nat.add_zero]
      · rw [hp, Nat.mul_comm a W, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [himg]
theorem phb_packMem_bit (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) :
    packMem W y (q / W) / 2 ^ (q % W) % 2 = phbBit y q := by
  rw [phb_packMem_bits W hW]
  rw [phb_bits_sum_bit (fun b => phbBit y (q / W * W + b)) (fun k => phbBit_le y _) W (q % W)
    (Nat.mod_lt _ hW)]
  rw [Nat.div_add_mod']
theorem phb_div_lt_wordsOf {W n p : ℕ} (hW : 0 < W) (hp : p < n) : p / W < wordsOf W n := by
  unfold wordsOf
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self p W
  omega
theorem zmod2_cases' (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem phb_packMem_inj (W : ℕ) (hW : 0 < W) {M : ℕ} (y y' : Fin M → ZMod 2)
    (h : ∀ a < wordsOf W M, packMem W y a = packMem W y' a) : y = y' := by
  funext p
  have h1 := phb_packMem_bit W hW y p.val
  have h2 := phb_packMem_bit W hW y' p.val
  rw [h _ (phb_div_lt_wordsOf hW p.isLt), h2] at h1
  have e : ∀ z : Fin M → ZMod 2, phbBit z p.val = 1 ↔ z p = 1 := by
    intro z
    rw [phbBit_eq_one]
    constructor
    · rintro ⟨q, hq, hq1⟩; rw [show p = q from Fin.ext hq.symm]; exact hq1
    · intro hp; exact ⟨p, rfl, hp⟩
  have hiff : y p = 1 ↔ y' p = 1 := by rw [← e y, ← e y', h1]
  rcases zmod2_cases' (y p) with hy | hy <;> rcases zmod2_cases' (y' p) with hy' | hy'
  · rw [hy, hy']
  · rw [hy'] at hiff; rw [hy] at hiff; exact absurd (hiff.2 rfl) (by decide)
  · rw [hy'] at hiff; rw [hy] at hiff; exact absurd (hiff.1 rfl) (by decide)
  · rw [hy, hy']
section Pred
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem natCast_two_eq_one (b : ℕ) (hb : b < 2) : ((b : ZMod 2) = 1 ↔ b = 1) := by
  interval_cases b <;> decide
theorem cwA_lt (D : M2 F) (j : Fin D.P.d) (a : ℕ) (C : Finset ℕ) : D.cwA j a C < 2 ^ D.P.w := by
  unfold M2.cwA; split_ifs
  · exact encF_lt D _
  · positivity
theorem w_pow_lt (hM : M2OK progs E D) (hR : Room2 E D) : 2 ^ D.P.w < 2 ^ E.W := by
  have h1 : 2 ^ (2 * D.P.w) ≤ 2 ^ E.W := by have := hR.tbl.1; omega
  have h2 : 2 ^ D.P.w < 2 ^ (2 * D.P.w) := Nat.pow_lt_pow_right (by norm_num) (by
    have := hM.w_pos; omega)
  omega
theorem pred_iff (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {x : Finset ℕ} {m : ℕ → ℕ} (hwok : WordOK E D x m (s / D.P.w) (s % D.P.w)) (j : Fin D.P.d)
    (hmm : ∀ C, D.candA x j (s / D.P.w) = some C → m ((lay E).MM + j.val) < 2 ^ E.W) :
    (hintB E m j.val = true ↔ D.sch.exactPred D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell) j = none) ∧
    (oneB E (s % D.P.w) m j.val = true ↔
      D.sch.exactPred D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell) j = some 1) := by
  have hwP := w_pow_lt hM hR
  have hP2 : 2 ≤ 2 ^ E.W := by
    have : 2 ^ 1 ≤ 2 ^ D.P.w := Nat.pow_le_pow_right (by norm_num) hM.w_pos
    omega
  rw [exactPred_word D hM.d_pos hM.w_pos hM.addr x ⟨s, hs⟩ j]
  obtain ⟨hn, hsome⟩ := hwok j
  dsimp only
  cases hc : D.candA x j (s / D.P.w) with
  | none =>
    dsimp only
    have h0 := hn hc
    have hh : hintB E m j.val = true := by simp [hintB, h0]
    refine ⟨by simp [hh], ?_⟩
    simp [oneB, hh]
  | some C =>
    dsimp only
    obtain ⟨h1, h2, h3⟩ := hsome C hc
    have hb := hmm C hc
    have hcw := cwA_lt D j (s / D.P.w) C
    have hhint : hintB E m j.val = decide (m ((lay E).MM + j.val) ≠ 0) := by
      simp [hintB, h1, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.W)]
    by_cases hall : ∀ k' < s % D.P.w, ((D.cwA j (s / D.P.w) C / 2 ^ k' % 2 : ℕ) : ZMod 2) =
        D.cbitN x j (s / D.P.w * D.P.w + k')
    · have hm0 := h3.2 hall
      have hh : hintB E m j.val = false := by rw [hhint, hm0]; simp
      rw [if_pos hall]
      refine ⟨by simp [hh], ?_⟩
      have hbit : D.cwA j (s / D.P.w) C / 2 ^ (s % D.P.w) % 2 < 2 := Nat.mod_lt _ two_pos
      simp only [oneB, hh, h2, Nat.mod_eq_of_lt (by omega : D.cwA j (s / D.P.w) C < 2 ^ E.W),
        Bool.not_false, Bool.true_and, decide_eq_true_eq, Option.some.injEq]
      exact (natCast_two_eq_one _ hbit).symm
    · have hm0 : m ((lay E).MM + j.val) ≠ 0 := fun h => hall (h3.1 h)
      have hh : hintB E m j.val = true := by rw [hhint]; simpa using hm0
      rw [if_neg hall]
      refine ⟨by simp [hh], ?_⟩
      simp [oneB, hh]
end Pred
end LinearSetReconciliation327.Main.Z
end


