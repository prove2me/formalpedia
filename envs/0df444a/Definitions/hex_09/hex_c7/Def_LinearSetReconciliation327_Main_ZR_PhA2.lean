-- Prove2me | Definitions.hex_09.hex_c7.Def_LinearSetReconciliation327_Main_ZR_PhA2
-- name    : LinearSetReconciliation327_Main_ZR_PhA2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:47.194634+00:00
-- url     : https://prove2.me/theorems/09c78b10-687d-58f9-bf1e-c12f977c8712
-- title:
--   Theorem 6.5 library chunk PhA2
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_89.hex_56.Def_LinearSetReconciliation327_Main_ZR_PhA1

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
open LinearSetReconciliation327.Main Finset
section Syn
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_paU_gd (hF : PaF E D) (hE : PaE E D) {x : Finset ℕ} {m : ℕ → ℕ} {j : Fin D.P.d}
    {a a' : ℕ} (hg : Gd E D x m a) (ha' : a' < a) (haB : a ≤ D.P.B) :
    paU m ((lay E).PR + (j.val * D.P.ell + a' * D.P.w)) D.P.w =
      ∑ k ∈ range D.P.w, (D.cbitN x j (a' * D.P.w + k)).val * 2 ^ k := by
  unfold paU
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have h1 : a' * D.P.w + k < a * D.P.w := pa_aw ha' hk
  have h2 : a' * D.P.w + k < D.P.ell := by rw [hF.ell]; exact pa_aw (by omega) hk
  have := hg.2 j (a' * D.P.w + k) h1 h2
  rw [show (lay E).PR + (j.val * D.P.ell + a' * D.P.w) + k =
    (lay E).PR + j.val * D.P.ell + (a' * D.P.w + k) by ring, this,
    Nat.mod_eq_of_lt (by have := pa_zmod2_val_le (D.cbitN x j (a' * D.P.w + k)); omega)]
theorem pa_ds_eval {progs : List Program} (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D)
    (hinv : InvRoom E D) {x : Finset ℕ} {m : ℕ → ℕ} {j : Fin D.P.d} {a a' : ℕ}
    (ha' : a' < a) (haB : a ≤ D.P.B) (h6 : m (vbOf E + 6) = j.val)
    (h11 : m (vbOf E + 11) = a')
    (h13 : m (vbOf E + 13) = ∑ k ∈ range D.P.w, (D.cbitN x j (a' * D.P.w + k)).val * 2 ^ k) :
    paDsEx.eval E m = D.dsc x j a a' := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hwW := hF.wW
  have hmul := hF.mulB
  have ha'B : a' < D.P.B := by omega
  unfold InvRoom at hinv
  have hpw : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdB : j.val * D.P.B + a' < D.P.d * D.P.B := pa_jl j.isLt ha'B
  obtain ⟨-, -, hco⟩ := hM.seed
  have hα := hco j ⟨a', ha'B⟩
  simp only at hα
  obtain ⟨α, hαdef⟩ : ∃ α : F, α = ((D.lr.2 j ⟨a', ha'B⟩ : Fˣ) : F) := ⟨_, rfl⟩
  rw [← hαdef] at hα
  have hαlt := encF_lt D α
  obtain ⟨hFm, hFi, -⟩ := hM.field
  set z := D.P.wordOf D.b (D.zPre x j (a * D.P.w)) a' with hz
  have hzv : encF D.b z = ∑ k ∈ range D.P.w, (D.cbitN x j (a' * D.P.w + k)).val * 2 ^ k :=
    encF_wordOf_zPre D x j a a' ha'
  have hzlt := encF_lt D z
  have hilt := encF_lt D α⁻¹
  have eC : paCoefE.eval E m = encF D.b α := by
    rw [← hα]
    exact pe_add (pe_coeff (pe_c (by omega)) (pe_add (pe_mul (pa_R hF (by norm_num) h6 (by omega))
      (hE.eB m) (by omega)) (pa_R hF (by norm_num) h11 (by omega)) (by omega)) (by omega))
      (pe_c (by omega)) (by omega)
  have eI : (Ex.det (.add (paD dInv) paCoefE)).eval E m = encF D.b α⁻¹ := by
    rw [pe_det (pe_add (hE.eInv m) eC (by omega)) (by rw [hFi]; omega), hFi]
  have hprod : encF D.b α⁻¹ * 2 ^ D.P.w + encF D.b z < 2 ^ D.P.w * 2 ^ D.P.w := by
    have : (encF D.b α⁻¹ + 1) * 2 ^ D.P.w ≤ 2 ^ D.P.w * 2 ^ D.P.w := Nat.mul_le_mul_right _ hilt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hres := encF_lt D (α⁻¹ * z)
  unfold paDsEx
  rw [pe_det (pe_add (pe_add (hE.eMul m) (pe_shl eI (hE.eW m) (by omega)) (by omega))
    (pa_R hF (by norm_num) (h13.trans hzv.symm) (by omega)) (by omega)) (by rw [hFm]; omega), hFm]
  unfold M2.dsc
  rw [dif_pos ha'B, hαdef]
end Syn
open LinearSetReconciliation327.Main Finset
section Bits
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
def SynOK (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (j : Fin D.P.d) (a P : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ q < wordsOf (D.Wp a) (a * D.P.w),
    m ((lay E).SYN + q) = packMem (D.Wp a) (paTr (D.synA x j a) P) q
def SynLt (E : RAMEnv) (m0 m : ℕ → ℕ) : Prop :=
  ∀ q, m ((lay E).SYN + q) = m0 ((lay E).SYN + q) ∨ m ((lay E).SYN + q) < 2 ^ E.W
theorem SynLt.trans {E : RAMEnv} {m0 m1 m2 : ℕ → ℕ} (h1 : SynLt E m0 m1) (h2 : SynLt E m1 m2) :
    SynLt E m0 m2 := fun q => by
  rcases h2 q with h | h
  · rw [h]; exact h1 q
  · exact Or.inr h
theorem pa_bitval (hF : PaF E D) (hE : PaE E D) {x : Finset ℕ} {j : Fin D.P.d} {a a' k : ℕ}
    {m : ℕ → ℕ} (haB : a ≤ D.P.B) (ha' : a' < a) (hk : k < D.P.w)
    (h8 : m (vbOf E + 8) = D.Wp a) (h12 : m (vbOf E + 12) = k)
    (h14 : m (vbOf E + 14) = D.dsc x j a a') (h18 : m (vbOf E + 18) = a' * D.P.w + k)
    (hs : SynOK E D x j a (a' * D.P.w + k) m) :
    paBitVal.eval E m = packMem (D.Wp a) (paTr (D.synA x j a) (a' * D.P.w + k + 1))
      ((a' * D.P.w + k) / D.Wp a) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hwW := hF.wW
  obtain ⟨hWp1, hWp2, -⟩ := hF.Wp a haB
  set p := a' * D.P.w + k with hp
  set Wp := D.Wp a with hWp
  have hpa : p < a * D.P.w := pa_aw ha' hk
  have hpl : p < D.P.ell := by rw [hF.ell]; exact pa_aw (by omega) hk
  have hP4 : 4 * 2 ^ Wp ≤ 2 ^ E.W := by
    rw [show E.W = 2 + (E.W - 2) by omega, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq0 : p / Wp < wordsOf Wp (a * D.P.w) := pa_div_lt_wordsOf (by omega) hpa
  have hL := pa_len_le hF haB
  have hdsl : D.dsc x j a a' < 2 ^ E.W := by
    unfold M2.dsc; split_ifs
    · have := encF_lt D (((D.lr.2 j ⟨a', by omega⟩ : Fˣ) : F)⁻¹ *
        D.P.wordOf D.b (D.zPre x j (a * D.P.w)) a')
      have : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · exact Nat.two_pow_pos _
  have hold : m ((lay E).SYN + p / Wp) = packMem Wp (paTr (D.synA x j a) p) (p / Wp) :=
    hs (p / Wp) hq0
  have hpk := pa_packMem_lt Wp (by omega) (paTr (D.synA x j a) p) (p / Wp)
  have hsuc := pa_packMem_tr_succ Wp (D.synA x j a) p hpa (p / Wp)
  rw [if_pos rfl] at hsuc
  have hbit := synA_bit D x j a haB p hpa
  have hpw : p / D.P.w = a' := by
    rw [hp, show a' * D.P.w + k = k + a' * D.P.w by ring, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hk, Nat.zero_add]
  have hpm : p % D.P.w = k := by
    rw [hp, show a' * D.P.w + k = k + a' * D.P.w by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hk]
  rw [hpw, hpm] at hbit
  have hnew := pa_packMem_lt Wp (by omega) (paTr (D.synA x j a) (p + 1)) (p / Wp)
  have hpos : 2 ^ (p % Wp) ≤ 2 ^ Wp := Nat.pow_le_pow_right (by norm_num)
    (Nat.mod_lt _ (by omega)).le
  have hb1 : D.dsc x j a a' / 2 ^ k % 2 ≤ 1 := by
    have := Nat.mod_lt (D.dsc x j a a' / 2 ^ k) (by norm_num : 0 < 2); omega
  have hWpl : Wp < 2 ^ E.W := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e18 : (paR 18).eval E m = p := pa_R hF (by norm_num) h18 (by omega)
  have e8 : (paR 8).eval E m = Wp := pa_R hF (by norm_num) h8 hWpl
  have eAddr : paSynAddr.eval E m = (lay E).SYN + p / Wp := by
    have := hF.arr; unfold paArr at this; have hsyn := pa_eSYN hF hE (m := m); have := hE.lSYN
    have : p / Wp ≤ p := Nat.div_le_self _ _
    exact pe_add hsyn (pe_div e18 e8 (by omega)) (by omega)
  unfold paBitVal
  rw [pe_add (pe_m eAddr (by rw [hold]; omega))
    (pe_shl (pe_band1 (pe_shr (pa_R hF (by norm_num) h14 hdsl) (pa_R hF (by norm_num) h12
      (by omega)) hdsl) (pe_c (by omega)) (by omega)) (pe_mod e18 e8 (by omega))
      (by have : D.dsc x j a a' / 2 ^ k % 2 * 2 ^ (p % Wp) ≤ 2 ^ Wp := by nlinarith
          omega))
    (by rw [hold, ← hbit, ← hsuc]; omega),
    hold, ← hbit, ← hsuc]
theorem pa_bloop (hG : LenOK G) (hF : PaF E D) (hE : PaE E D) {mb : ℕ → ℕ} {j : Fin D.P.d}
    {a a' : ℕ} (hr : PaRow E D mb j a) (h11 : mb (vbOf E + 11) = a') (ha' : a' < a)
    (h12 : mb (vbOf E + 12) = 0) :
    WP G progs E paBLoop mb (fun c m' => c ≤ 200 * D.P.w + 20 ∧
      (∀ x, ¬ paW E D x → m' x = mb x) ∧ m' (vbOf E + 11) = a' ∧
      (∀ q, mb ((lay E).SYN + q) ≠ m' ((lay E).SYN + q) → q < wordsOf (D.Wp a) (a * D.P.w)) ∧
      SynLt E mb m' ∧
      ∀ x, mb (vbOf E + 14) = D.dsc x j a a' → SynOK E D x j a (a' * D.P.w) mb →
        SynOK E D x j a (a' * D.P.w + D.P.w) m') := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hwW := hF.wW
  have haB := hr.a_le
  obtain ⟨hWp1, hWp2, -⟩ := hF.Wp a haB
  have hL := pa_len_le hF haB
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun k m acc => m (vbOf E + 12) = k ∧ k ≤ D.P.w ∧
    m (vbOf E + 11) = a' ∧ m (vbOf E + 14) = mb (vbOf E + 14) ∧
    (∀ x, ¬ paW E D x → m x = mb x) ∧
    (∀ q, mb ((lay E).SYN + q) ≠ m ((lay E).SYN + q) → q < wordsOf (D.Wp a) (a * D.P.w)) ∧
    SynLt E mb m ∧ (∀ x, mb (vbOf E + 14) = D.dsc x j a a' → SynOK E D x j a (a' * D.P.w) mb →
      SynOK E D x j a (a' * D.P.w + k) m) ∧ acc ≤ 190 * k
  have r12 : ∀ m : ℕ → ℕ, ∀ k, m (vbOf E + 12) = k → k ≤ D.P.w → (paR 12).eval E m = k :=
    fun m k h hk => pa_R hF (by norm_num) h (by omega)
  refine wp_mono (pa_loop (E := E) (progs := progs) hG (by decide) D.P.w I
    (fun c m' => c ≤ 200 * D.P.w + 20 ∧ (∀ x, ¬ paW E D x → m' x = mb x) ∧
      m' (vbOf E + 11) = a' ∧
      (∀ q, mb ((lay E).SYN + q) ≠ m' ((lay E).SYN + q) → q < wordsOf (D.Wp a) (a * D.P.w)) ∧
      SynLt E mb m' ∧
      ∀ x, mb (vbOf E + 14) = D.dsc x j a a' → SynOK E D x j a (a' * D.P.w) mb →
        SynOK E D x j a (a' * D.P.w + D.P.w) m') ?_ ?_ ?_ 0 mb 0
      ⟨h12, by omega, h11, rfl, fun _ _ => rfl, fun q h => absurd rfl h, fun q => Or.inl rfl,
        fun x _ h => by simpa using h, le_refl _⟩) ?_
  · rintro k m acc ⟨h12', hk, h11', h14', hfr, hch, hsl, hcor, hacc⟩ hc
    have hk' := pa_lt_eq (r12 m k h12' hk) (hE.eW m) (by omega) hc
    have hkw : k = D.P.w := by omega
    subst hkw
    refine ⟨?_, hfr, h11', hch, hsl, hcor⟩
    simp only [Ex.size, paR, scalE, paD]; omega
  · rintro k m acc ⟨h12', hk, h11', h14', hfr, hch, hsl, hcor, hacc⟩ hc
    exact pa_lt_ne (r12 m k h12' hk) (hE.eW m) (by omega) hc
  · rintro k m acc ⟨h12', hk, h11', h14', hfr, hch, hsl, hcor, hacc⟩ hc
    have hkw := pa_lt_ne (r12 m k h12' hk) (hE.eW m) (by omega) hc
    have h8 : m (vbOf E + 8) = D.Wp a := by
      rw [hfr _ (pa_notW_low hF hE (by omega))]; exact hr.c8
    set p := a' * D.P.w + k with hp
    have hpa : p < a * D.P.w := pa_aw ha' hkw
    have hpl : p < D.P.ell := by rw [hF.ell]; exact pa_aw (by omega) hkw
    have hq0 : p / D.Wp a < wordsOf (D.Wp a) (a * D.P.w) := pa_div_lt_wordsOf (by omega) hpa
    refine wp_seq (wp_store (by decide) (by decide) ?_)
    have ePos : paPos.eval E m = p := pe_add (pe_mul (pa_R hF (by norm_num) h11' (by omega))
      (hE.eW m) (by omega)) (r12 m k h12' hk) (by omega)
    rw [pa_C hF (by norm_num), ePos]
    set m1 := Function.update m (vbOf E + 18) p with hm1
    have h18 : m1 (vbOf E + 18) = p := by rw [hm1, Function.update_self]
    have h8' : m1 (vbOf E + 8) = D.Wp a := by rw [hm1, Function.update_of_ne (by omega)]; exact h8
    have h12'' : m1 (vbOf E + 12) = k := by rw [hm1, Function.update_of_ne (by omega)]; exact h12'
    have h14'' : m1 (vbOf E + 14) = mb (vbOf E + 14) := by
      rw [hm1, Function.update_of_ne (by omega)]; exact h14'
    have h11'' : m1 (vbOf E + 11) = a' := by rw [hm1, Function.update_of_ne (by omega)]; exact h11'
    have hsynm1 : ∀ q, m1 ((lay E).SYN + q) = m ((lay E).SYN + q) := fun q => by
      rw [hm1, Function.update_of_ne (pa_syn_ne hF hE (by norm_num))]
    have eAddr : paSynAddr.eval E m1 = (lay E).SYN + p / D.Wp a := by
      have := hF.arr; unfold paArr at this; have hsyn := pa_eSYN hF hE (m := m1)
      have := hE.lSYN
      have hWpl : D.Wp a < 2 ^ E.W := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : p / D.Wp a ≤ p := Nat.div_le_self _ _
      exact pe_add hsyn (pe_div (pa_R hF (by norm_num) h18 (by omega))
        (pa_R hF (by norm_num) h8' hWpl) (by omega)) (by omega)
    refine wp_seq (wp_store (by decide) (by decide) ?_)
    rw [eAddr]
    set V := paBitVal.eval E m1 with hV
    set m2 := Function.update m1 ((lay E).SYN + p / D.Wp a) V with hm2
    have hne2 : ∀ k', k' < 4096 → m2 (vbOf E + k') = m1 (vbOf E + k') := fun k' hk' => by
      rw [hm2, Function.update_of_ne (Ne.symm (pa_syn_ne hF hE hk'))]
    refine wp_store (by decide) (by decide) ?_
    rw [pa_C hF (by norm_num), pe_add (r12 m2 k (by rw [hne2 12 (by norm_num)]; exact h12'') hk)
      (pe_c (by omega)) (by omega)]
    have hupd : ∀ k' v, 10 ≤ k' → k' < 192 → ∀ q,
        Function.update m2 (vbOf E + k') v ((lay E).SYN + q) = m2 ((lay E).SYN + q) :=
      fun k' v h1 h2 q => Function.update_of_ne (pa_syn_ne hF hE (by omega)) _ _
    refine ⟨by rw [Function.update_self], by omega, ?_, ?_, fun x hx => ?_, fun q hq => ?_,
      fun q => ?_, fun x hds hinit q hqL => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), hne2 11 (by norm_num)]; exact h11''
    · rw [Function.update_of_ne (by omega), hne2 14 (by norm_num)]; exact h14''
    · rw [pa_upd_sc (by norm_num) (by norm_num) hx, hm2,
        Function.update_of_ne (fun h => hx (by rw [h]; exact pa_W_syn hE (by omega))),
        hm1, pa_upd_sc (by norm_num) (by norm_num) hx]
      exact hfr x hx
    · rw [hupd 12 _ (by norm_num) (by norm_num), hm2, Function.update_apply] at hq
      split_ifs at hq with hqq
      · have : q = p / D.Wp a := by omega
        omega
      · rw [hsynm1] at hq; exact hch q hq
    · rw [hupd 12 _ (by norm_num) (by norm_num), hm2, Function.update_apply]
      split_ifs with hqq
      · exact Or.inr (by rw [hV]; exact Ex.eval_lt _ _)
      · rw [hsynm1]; exact hsl q
    · rw [hupd 12 _ (by norm_num) (by norm_num), hm2, Function.update_apply]
      have hs := hcor x hds hinit
      rw [show a' * D.P.w + (k + 1) = p + 1 by omega]
      split_ifs with hqq
      · have hq' : q = p / D.Wp a := by omega
        subst hq'
        rw [hV]
        exact pa_bitval hF hE haB ha' hkw h8' h12'' (h14''.trans hds) h18
          (fun q' hq' => by rw [hsynm1]; exact hs q' hq')
      · rw [hsynm1, hs q hqL, pa_packMem_tr_succ _ _ p hpa q, if_neg (by omega), Nat.add_zero]
    · simp only [Ex.size, paR, paC, scalE, paSynAddr, paBitVal, paPos, paSYN, paPR, paD]; omega
  · rintro c m' ⟨hc, hfr, h11', hch, hsl, hcor⟩
    exact ⟨by omega, hfr, h11', hch, hsl, hcor⟩
end Bits
open LinearSetReconciliation327.Main Finset
section Word
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_word (hG : LenOK G) (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D)
    (hinv : InvRoom E D) {mw : ℕ → ℕ} {j : Fin D.P.d} {a a' : ℕ} (hr : PaRow E D mw j a)
    (h11 : mw (vbOf E + 11) = a') (ha' : a' < a) :
    WP G progs E paWordBody mw (fun c m' => c ≤ 400 * D.P.w + 200 ∧
      (∀ x, ¬ paW E D x → m' x = mw x) ∧ m' (vbOf E + 11) = a' + 1 ∧
      (∀ x, Gd E D x mw a → SynOK E D x j a (a' * D.P.w) mw →
        SynOK E D x j a ((a' + 1) * D.P.w) m') ∧ SynLt E mw m') := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have haB := hr.a_le
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  set m2 := Function.update (Function.update mw (vbOf E + 13) 0) (vbOf E + 12) 0 with hm2
  have f2 : ∀ x, ¬ paW E D x → m2 x = mw x := fun x hx => by
    rw [hm2, pa_upd_sc (by norm_num) (by norm_num) hx, pa_upd_sc (by norm_num) (by norm_num) hx]
  have s2 : ∀ q, m2 ((lay E).SYN + q) = mw ((lay E).SYN + q) := fun q => by
    rw [hm2, Function.update_of_ne (pa_syn_ne hF hE (by norm_num)),
      Function.update_of_ne (pa_syn_ne hF hE (by norm_num))]
  have hr2 := hr.frame hF hE f2
  refine wp_seq (wp_mono (pa_uloop (progs := progs) hG hF hE hr2
    (by rw [hm2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h11) ha'
    (by rw [hm2, Function.update_self])
    (by rw [hm2, Function.update_of_ne (by omega), Function.update_self])) ?_)
  rintro c3 m3 ⟨hc3, hfr3, h13⟩
  have f3 : ∀ x, ¬ paW E D x → m3 x = mw x := fun x hx => by
    rw [hfr3 x (fun h => hx (by rw [h]; exact pa_W_sc (by norm_num) (by norm_num)))
      (fun h => hx (by rw [h]; exact pa_W_sc (by norm_num) (by norm_num)))]; exact f2 x hx
  have s3 : ∀ q, m3 ((lay E).SYN + q) = mw ((lay E).SYN + q) := fun q => by
    rw [hfr3 _ (pa_syn_ne hF hE (by norm_num)) (pa_syn_ne hF hE (by norm_num))]; exact s2 q
  have h11' : m3 (vbOf E + 11) = a' := by
    rw [hfr3 _ (by omega) (by omega), hm2, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact h11
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num)]
  set ds := paDsEx.eval E m3 with hds
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  set m5 := Function.update (Function.update m3 (vbOf E + 14) ds) (vbOf E + 12) 0 with hm5
  have f5 : ∀ x, ¬ paW E D x → m5 x = mw x := fun x hx => by
    rw [hm5, pa_upd_sc (by norm_num) (by norm_num) hx, pa_upd_sc (by norm_num) (by norm_num) hx]
    exact f3 x hx
  have s5 : ∀ q, m5 ((lay E).SYN + q) = mw ((lay E).SYN + q) := fun q => by
    rw [hm5, Function.update_of_ne (pa_syn_ne hF hE (by norm_num)),
      Function.update_of_ne (pa_syn_ne hF hE (by norm_num))]; exact s3 q
  have hr5 := hr.frame hF hE f5
  have h14 : m5 (vbOf E + 14) = ds := by
    rw [hm5, Function.update_of_ne (by omega), Function.update_self]
  refine wp_seq (wp_mono (pa_bloop (progs := progs) hG hF hE hr5
    (by rw [hm5, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h11')
    ha' (by rw [hm5, Function.update_self])) ?_)
  rintro c6 m6 ⟨hc6, hfr6, h11'', -, hlt6, hcor⟩
  refine wp_store (by decide) (by decide) ?_
  rw [pa_C hF (by norm_num), pe_add (pa_R hF (by norm_num) h11'' (by omega)) (pe_c (by omega))
    (by omega)]
  refine ⟨?_, fun x hx => ?_, by rw [Function.update_self], fun x hg hs => ?_, fun q => ?_⟩
  · simp only [Ex.size, paR, paC, scalE, paDsEx, paCoefE, paD] at hc3 hc6 ⊢; omega
  · rw [pa_upd_sc (by norm_num) (by norm_num) hx, hfr6 x hx]; exact f5 x hx
  · intro q hq
    rw [Function.update_of_ne (pa_syn_ne hF hE (by norm_num))]
    have hg3 : Gd E D x m3 a := hg.frame hF hE f3
    have e13 : m3 (vbOf E + 13) =
        ∑ k ∈ range D.P.w, (D.cbitN x j (a' * D.P.w + k)).val * 2 ^ k := by
      rw [h13, pa_paU_gd hF hE (hg.frame hF hE f2) ha' haB]
    have hdsv : ds = D.dsc x j a a' := by
      rw [hds]
      exact pa_ds_eval hM hF hE hinv ha' haB
        (by rw [f3 _ (pa_notW_low hF hE (by omega))]; exact hr.c6) h11' e13
    have := hcor x (h14.trans hdsv) (fun q' hq' => by rw [s5]; exact hs q' hq') q hq
    rw [show (a' + 1) * D.P.w = a' * D.P.w + D.P.w by ring]; exact this
  · rw [Function.update_of_ne (pa_syn_ne hF hE (by norm_num))]
    rcases hlt6 q with h | h
    · left; rw [h, s5]
    · right; exact h
theorem pa_syn (hG : LenOK G) (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D)
    (hinv : InvRoom E D) {ms : ℕ → ℕ} {j : Fin D.P.d} {a : ℕ} (hr : PaRow E D ms j a)
    (hz : ∀ q < wordsOf (D.Wp a) (a * D.P.w), ms ((lay E).SYN + q) = 0) :
    WP G progs E paSyn ms (fun c m' => c ≤ 500 * D.P.ell + 500 * D.P.B + 100 ∧
      (∀ x, ¬ paW E D x → m' x = ms x) ∧
      (∀ x, Gd E D x ms a → ∀ q < wordsOf (D.Wp a) (a * D.P.w),
        m' ((lay E).SYN + q) = packMem (D.Wp a) (D.synA x j a) q) ∧
      ∀ q < wordsOf (D.Wp a) (a * D.P.w), m' ((lay E).SYN + q) < 2 ^ E.W) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have haB := hr.a_le
  have hell := hF.ell
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num), pe_c (by omega)]
  set m0 := Function.update ms (vbOf E + 11) 0 with hm0
  have f0 : ∀ x, ¬ paW E D x → m0 x = ms x := fun x hx => by
    rw [hm0, pa_upd_sc (by norm_num) (by norm_num) hx]
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun a' m acc => m (vbOf E + 11) = a' ∧ a' ≤ a ∧
    (∀ x, ¬ paW E D x → m x = ms x) ∧ SynLt E ms m ∧
    (∀ x, Gd E D x ms a → SynOK E D x j a (a' * D.P.w) m) ∧ acc ≤ (400 * D.P.w + 220) * a'
  have r7 : ∀ m : ℕ → ℕ, (∀ x, ¬ paW E D x → m x = ms x) → (paR 7).eval E m = a :=
    fun m hm => pa_R hF (by norm_num) (by rw [hm _ (pa_notW_low hF hE (by omega))]; exact hr.c7)
      (by omega)
  have r11 : ∀ m : ℕ → ℕ, ∀ a', m (vbOf E + 11) = a' → a' ≤ a → (paR 11).eval E m = a' :=
    fun m a' h ha => pa_R hF (by norm_num) h (by omega)
  have hcost : (400 * D.P.w + 220) * a ≤ 400 * D.P.ell + 220 * D.P.B := by
    rw [hell]
    have h1 : a * D.P.w ≤ D.P.B * D.P.w := Nat.mul_le_mul_right _ haB
    nlinarith
  refine wp_mono (pa_loop (E := E) (progs := progs) hG (by decide) a I
    (fun c m' => c ≤ 400 * D.P.ell + 220 * D.P.B + 20 ∧ (∀ x, ¬ paW E D x → m' x = ms x) ∧
      SynLt E ms m' ∧ ∀ x, Gd E D x ms a → SynOK E D x j a (a * D.P.w) m') ?_ ?_ ?_ 0 m0 0
      ⟨by rw [hm0, Function.update_self], by omega, f0,
        fun q => Or.inl (by rw [hm0, Function.update_of_ne (pa_syn_ne hF hE (by norm_num))]),
        fun x _ q hq => by
        rw [hm0, Function.update_of_ne (pa_syn_ne hF hE (by norm_num)), hz q hq, Nat.zero_mul,
          pa_packMem_tr_zero], le_refl _⟩) ?_
  · rintro a' m acc ⟨h11, ha', hfr, hsl, hcor, hacc⟩ hc
    have := pa_lt_eq (r11 m a' h11 ha') (r7 m hfr) (by omega) hc
    have : a' = a := by omega
    subst this
    refine ⟨?_, hfr, hsl, hcor⟩
    simp only [Ex.size, paR, scalE]; omega
  · rintro a' m acc ⟨h11, ha', hfr, hsl, hcor, hacc⟩ hc
    exact pa_lt_ne (r11 m a' h11 ha') (r7 m hfr) (by omega) hc
  · rintro a' m acc ⟨h11, ha', hfr, hsl, hcor, hacc⟩ hc
    have hlt := pa_lt_ne (r11 m a' h11 ha') (r7 m hfr) (by omega) hc
    refine wp_mono (pa_word hG hM hF hE hinv (hr.frame hF hE hfr) h11 hlt) ?_
    rintro c1 m1 ⟨hc1, hfr1, h11', hcor1, hsl1⟩
    refine ⟨h11', by omega, fun x hx => (hfr1 x hx).trans (hfr x hx), hsl.trans hsl1,
      fun x hg => hcor1 x (hg.frame hF hE hfr) (hcor x hg), ?_⟩
    rw [Nat.mul_succ]
    simp only [Ex.size, paR, scalE]; omega
  · rintro c m' ⟨hc, hfr, hsl, hcor⟩
    refine ⟨?_, hfr, fun x hg q hq => ?_, fun q hq => ?_⟩
    · simp only [Ex.size, paC, scalE] at hc ⊢; omega
    · rw [hcor x hg q hq, pa_tr_full _ (le_refl _)]
    · rcases hsl q with h | h
      · rw [h, hz q hq]; positivity
      · exact h
end Word
open LinearSetReconciliation327.Main Finset
section Call
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
def PaOut (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (j : Fin D.P.d) (a : ℕ) (m : ℕ → ℕ) : Prop :=
  ∃ s' : RAMState,
    (∀ i : Fin 16, m (cfgOf E + 16 + i.val) = s'.regs i) ∧
    (∀ b < (tplAt E.det (kapPin D.P.ell a)).vsize, VV E.W m (readCfg m (cfgOf E)) b = s'.mem b) ∧
    (∀ b, (tplAt E.det (kapPin D.P.ell a)).vsize ≤ b → s'.mem b = 0) ∧
    (∀ i, s'.regs i ≤ 2 ^ D.Wp a) ∧
    (s'.regs 2 ≠ 0 → ∃ v : Fin D.P.N → ZMod 2, (univ.filter fun i => v i = 1).card ≤ a ∧
        pinBits D.b (pin D.ι a v) = D.synA x j a ∧ OutputsSupport s' v) ∧
    (s'.regs 2 = 0 → ¬ ∃ v : Fin D.P.N → ZMod 2, (univ.filter fun i => v i = 1).card ≤ a ∧
        pinBits D.b (pin D.ι a v) = D.synA x j a)
theorem pa_c0_eq (W Len : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (pw : ℕ) (hpw : pw = 0)
    (L : List ℕ) (hLen : Len = wordsOf W M) (hl : L.length = Len)
    (hLv : ∀ q < Len, L.getD q 0 = packMem W y q) (f : ℕ → ℕ) :
    (⟨0, fun r : Fin 16 => if r.val = 1 then Len else if r.val = 2 then 0 else 0,
      fun b => if b < pw then f b else L.getD (b - pw) 0⟩ : RAMState) =
      decoderStart W y [] := by
  subst hpw
  unfold decoderStart initState
  congr 1
  · funext r
    fin_cases r <;> simp [hLen]
  · funext b
    simp only [Nat.not_lt_zero, if_false, Nat.sub_zero, hintMem]
    by_cases hb : b < Len
    · rw [hLv b hb, if_pos (by omega)]
    · rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
theorem pa_call (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (hF : PaF E D)
    (hE : PaE E D) {m1 : ℕ → ℕ} {j : Fin D.P.d} {a : ℕ} (hr : PaRow E D m1 j a)
    (hsyn : ∀ x, Gd E D x m1 a → ∀ q < wordsOf (D.Wp a) (a * D.P.w),
        m1 ((lay E).SYN + q) = packMem (D.Wp a) (D.synA x j a) q)
    (hslt : ∀ q < wordsOf (D.Wp a) (a * D.P.w), m1 ((lay E).SYN + q) < 2 ^ E.W) :
    WP G progs E paCall m1 (fun c m2 =>
      c ≤ callK * ((tplAt E.det (kapPin D.P.ell a)).fuelDec + D.P.ell + 1) ∧
      (∀ x, x < m1 (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E → m2 x = m1 x) ∧
      m2 (fpCell E) = m1 (fpCell E) + (tplAt E.det (kapPin D.P.ell a)).RS ∧
      Fresh m2 (m1 (fpCell E) + (tplAt E.det (kapPin D.P.ell a)).RS) ∧
      readCfg m2 (cfgOf E) = tplCfg (tplAt E.det (kapPin D.P.ell a)) (m1 (fpCell E))
        (tplAt E.det (kapPin D.P.ell a)).fuelDec ∧
      ∀ x, Gd E D x m1 a → PaOut E D x j a m2) := by
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have haB := hr.a_le
  have hL := pa_len_le hF haB
  obtain ⟨hWp1, hWp2, hWp3⟩ := hF.Wp a haB
  set Len := wordsOf (D.Wp a) (a * D.P.w) with hLen
  have hk : paKap.eval E m1 = kapPin D.P.ell a :=
    pe_add (hE.eEll m1) (pa_R hF (by norm_num) hr.c7 (by omega)) (by omega)
  obtain ⟨tW, -, -, -, tV, tA, tE⟩ := hM.tplP a haB
  obtain ⟨tl1, tl2, tl3, tl4, tl5, tl6, tl7, tl8⟩ := hR.tpl_lt (kapPin D.P.ell a)
    (by unfold kapPin kapCR; omega)
  have tP : (tplAt E.det (kapPin D.P.ell a)).pw = 0 := (hM.tplP a haB).2.1
  have tM : (tplAt E.det (kapPin D.P.ell a)).Mb = 0 := (hM.tplP a haB).2.2.1
  have tB : (tplAt E.det (kapPin D.P.ell a)).bo = 0 := (hM.tplP a haB).2.2.2.1
  have hfpge : vbOf E + 4096 ≤ m1 (fpCell E) := by
    have := hr.fplo; have := hE.lTop; have := hE.lXL; have := hF.work; omega
  obtain ⟨y, hy⟩ := hr.pay
  have h9 : (paR 9).eval E m1 = Len := pa_R hF (by norm_num) hr.c9 (by omega)
  set L : List ℕ := (List.range Len).map (fun q => m1 ((lay E).SYN + q)) with hLdef
  have hLl : L.length = Len := by simp [hLdef]
  have hLg : ∀ q < Len, L.getD q 0 = m1 ((lay E).SYN + q) := fun q hq => by
    simp [hLdef, List.getD_eq_getElem?_getD, hq]
  have hWpP : 2 ^ D.Wp a ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc := hF.cfg
  have cI : ∀ k, k < 128 → CfgIndep E (paR k) m1 := fun k hk m' h => by
    rw [pa_R' hF (by omega), pa_R' hF (by omega), h _ (Or.inl (by rw [hc]; omega))]
  have cK' : CfgIndep E paKap m1 := fun m' h => by
    show ((paD dEll).eval E m' + (paR 7).eval E m') % 2 ^ E.W =
      ((paD dEll).eval E m1 + (paR 7).eval E m1) % 2 ^ E.W
    rw [cI 7 (by norm_num) m' h, hE.eEll, hE.eEll]
  have cS : CfgIndep E paSYN m1 := fun m' _ => by rw [pa_eSYN hF hE, pa_eSYN hF hE]
  have hκa : E.det dTpl + 16 * paKap.eval E m1 + 16 ≤ 2 ^ E.W := by
    rw [hk]; have := hF.tplB; unfold kapPin; omega
  have hLloc : ∀ i < L.length, (paSYN.eval E m1 + i < cfgOf E ∨ cfgOf E + 64 ≤ paSYN.eval E m1 + i) ∧
      paSYN.eval E m1 + i < m1 (fpCell E) := fun i hi => by
    rw [pa_eSYN hF hE]; rw [hLl] at hi
    have := hE.lSYN; have := hF.work; have := hr.fplo; have := hE.lTop; have := hE.lXL
    exact ⟨Or.inr (by omega), by omega⟩
  have hLlt : ∀ i < L.length, L.getD i 0 < 2 ^ E.W := fun i hi => by
    rw [hLl] at hi; rw [hLg i hi]; exact hslt i hi
  refine wp_decCall (L := L) (Ec := D.Ep a) (y := y) hG (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨hW, hF.cfg, hF.pay, hfpge, hr.fresh, hF.Mtot, hF.hTW⟩ hy ?_ ?_ ?_
    (by rw [hLl, h9]) ?_ ?_ ?_ ?_ cK' cS (cI 9 (by norm_num)) (cI 9 (by norm_num))
    (by decide) hκa hLloc hLlt ?_
  · rw [hk]
    have hrs : (tplAt E.det (kapPin D.P.ell a)).RS ≤ rsM E := tl8
    have := hr.fphi
    refine ⟨by rw [tW]; exact hWp2, by rw [tW]; exact hWp1, by rw [tV, tW], tl6,
      by omega, ⟨tl1, tl2⟩, tl3, tl4, tl5, tl7, ?_, by rw [tB, tM]; omega⟩
    rw [tP, tM]; unfold wordsOf; rw [Nat.div_eq_of_lt (by omega)]
  · rw [hk]; exact tA
  · rw [hk, tE, tW]
  · intro i hi
    rw [hLl] at hi
    rw [pa_eSYN hF hE, hLg i hi]
  · rw [hk, tP, hLl, tV]; omega
  · rw [hk, h9, tW]; exact hWp3
  · rw [hk, pe_c (by omega)]; exact Nat.zero_le _
  · intro c m2
    dsimp only
    intro hfr hfp hfresh hcfg hcase
    rw [hk] at hfp hfresh hcfg hcase
    rw [h9, pe_c (by omega)] at hcase
    refine ⟨?_, hfr, hfp, hfresh, hcfg, ?_⟩
    · rcases hcase with ⟨kk, hkk, -, -, -, -, -, -, -, hc⟩ | ⟨-, -, hc⟩
      · rw [hLl] at hc
        have : kk + Len + 1 ≤ (tplAt E.det (kapPin D.P.ell a)).fuelDec + D.P.ell + 1 := by omega
        exact le_trans hc (Nat.mul_le_mul_left _ this)
      · rw [hLl] at hc
        exact le_trans hc (Nat.mul_le_mul_left _ (by omega))
    · intro x hg
      have hc0 := pa_c0_eq (D.Wp a) Len (D.synA x j a) _ tP L hLen hLl
        (fun q hq => by rw [hLg q hq]; exact hsyn x hg q hq)
        (fun b => packMem (tplAt E.det (kapPin D.P.ell a)).Wc
          (blockOf y (tplAt E.det (kapPin D.P.ell a)).bo (tplAt E.det (kapPin D.P.ell a)).Mb) b)
      rw [hc0] at hcase
      obtain ⟨s', hH, hpos, hzer⟩ := hM.pin a haB (D.synA x j a)
      rcases hcase with ⟨kk, hkk, hhalt, hfirst, -, hregs, hVV, hmem0, -, -⟩ | ⟨hnot, -, -⟩
      · obtain ⟨hks, -⟩ := first_halt_eq _ _ _ _ _ hH kk hhalt hfirst
        rw [hks] at hregs hVV hmem0
        refine ⟨s', ?_, ?_, hmem0, ?_, hpos, hzer⟩
        · exact hregs
        · rw [hcfg]; exact hVV
        · intro i
          rw [← hks]
          refine pa_iter_regs_le (by rw [tE]) (fun r => ?_) kk i
          unfold decoderStart initState
          dsimp only
          split_ifs <;> first | exact Nat.zero_le _ | exact hWp3 | simp
      · exfalso
        obtain ⟨k, hkT, hks, hhs⟩ := hH
        exact hnot k (by exact_mod_cast hkT) (by rw [hks]; exact hhs)
end Call
open LinearSetReconciliation327.Main Finset
section Valid
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
def paEntV (E : RAMEnv) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  if (m (vbOf E + 144) % 2 ^ E.W + i) % 2 ^ E.W < m (vbOf E + 139) % 2 ^ E.W then
    VV E.W m (readCfg m (cfgOf E)) ((m (vbOf E + 144) % 2 ^ E.W + i) % 2 ^ E.W) % 2 ^ E.W
  else 0
def paCond (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) (j a : ℕ) : Prop :=
  m (vbOf E + 146) % 2 ^ E.W ≠ 0 ∧ m (vbOf E + 145) % 2 ^ E.W ≤ a ∧
    ∀ i < m (vbOf E + 145) % 2 ^ E.W, paEntV E m i < rowLen D.P.n D.P.d j
noncomputable def paAcc (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) (a L : ℕ) : ℕ :=
  (List.range L).foldl
    (fun acc i => acc ^^^ (E.det (E.det dPow + paEntV E m i * D.P.B + a) % 2 ^ E.W)) 0
def FrV (E : RAMEnv) (D : M2 F) (m m2 : ℕ → ℕ) : Prop :=
  ∀ x, x ≠ vbOf E + 10 → x ≠ vbOf E + 15 → x ≠ vbOf E + 16 → x ≠ vbOf E + 17 →
    ¬ ((lay E).XL ≤ x ∧ x < (lay E).XL + D.P.d * D.P.B) →
    ¬ (cfgOf E + 34 ≤ x ∧ x < cfgOf E + 64) → m x = m2 x
structure PaV (E : RAMEnv) (D : M2 F) (m2 : ℕ → ℕ) (j : Fin D.P.d) (a fp0 : ℕ) : Prop where
  c6 : m2 (vbOf E + 6) = j.val
  c7 : m2 (vbOf E + 7) = a
  a_le : a ≤ D.P.B
  nx : m2 (vbOf E + 4) + a ≤ D.P.d * D.P.B
  cfg : readCfg m2 (cfgOf E) = tplCfg (tplAt E.det (kapPin D.P.ell a)) fp0
    (tplAt E.det (kapPin D.P.ell a)).fuelDec
  fp_lo : (lay E).top ≤ fp0
  fp_hi : fp0 + rsM E ≤ fpCap E D
  t_pw : (tplAt E.det (kapPin D.P.ell a)).pw = 0
  t_bo : (tplAt E.det (kapPin D.P.ell a)).bo = 0
  t_Wc : (tplAt E.det (kapPin D.P.ell a)).Wc + 2 ≤ E.W
  t_vs : (tplAt E.det (kapPin D.P.ell a)).vsize ≤ rsM E
  t_Mb : (tplAt E.det (kapPin D.P.ell a)).Mb = 0
theorem pa_VV0 (W : ℕ) (m : ℕ → ℕ) (g : Cfg) (b : ℕ) (h : g.pw = 0) : VV W m g b = m (g.S + b) := by
  simp [VV, h]
theorem FrV.trans {m m1 m2 : ℕ → ℕ} (h1 : FrV E D m m1) (h2 : FrV E D m1 m2) : FrV E D m m2 :=
  fun x a b c d e f => (h1 x a b c d e f).trans (h2 x a b c d e f)
theorem pa_FrV_low (hF : PaF E D) (hE : PaE E D) {m m2 : ℕ → ℕ} (hfr : FrV E D m m2) {k : ℕ}
    (hk : k < 162) (h1 : k ≠ 10) (h2 : k ≠ 15) (h3 : k ≠ 16) (h4 : k ≠ 17) :
    m (vbOf E + k) = m2 (vbOf E + k) := by
  have := hF.cfg; have := hE.lXL; have := hF.work
  exact hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem pa_FrV_cfg (hF : PaF E D) (hE : PaE E D) {m m2 : ℕ → ℕ} (hfr : FrV E D m m2) :
    readCfg m (cfgOf E) = readCfg m2 (cfgOf E) := by
  have hc := hF.cfg
  unfold readCfg
  have h : ∀ k, k < 12 → m (cfgOf E + k) = m2 (cfgOf E + k) := fun k hk => by
    rw [hc, Nat.add_assoc]; exact pa_FrV_low hF hE hfr (by omega) (by omega) (by omega)
      (by omega) (by omega)
  rw [show cfgOf E = cfgOf E + 0 by rfl, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num),
    h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num),
    h 8 (by norm_num), h 9 (by norm_num), h 10 (by norm_num), h 11 (by norm_num)]
theorem pa_read (hG : EmuOK G) (hF : PaF E D) (hE : PaE E D) {m2 m : ℕ → ℕ} {j : Fin D.P.d}
    {a fp0 i : ℕ} (hv : PaV E D m2 j a fp0) (hfr : FrV E D m m2) (h10 : m (vbOf E + 10) = i)
    (hi : i ≤ D.P.B) :
    WP G progs E paRead m (fun c m' => c ≤ callK + 60 ∧
      (∀ x, x ≠ vbOf E + 17 → ¬ (cfgOf E + 34 ≤ x ∧ x < cfgOf E + 64) → m' x = m x) ∧
      m' (vbOf E + 17) = paEntV E m2 i) := by
  have hLen : LenOK G := hG.1
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hc := hF.cfg
  have hwk := hF.work
  have hpay := hF.pay
  have hrc : readCfg m (cfgOf E) = readCfg m2 (cfgOf E) := pa_FrV_cfg hF hE hfr
  set P := 2 ^ E.W with hP
  have e144 : (paR 144).eval E m = m2 (vbOf E + 144) % P := by
    rw [pa_R' hF (by norm_num), pa_FrV_low hF hE hfr (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  have e139 : (paR 139).eval E m = m2 (vbOf E + 139) % P := by
    rw [pa_R' hF (by norm_num), pa_FrV_low hF hE hfr (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  have e10 : (paR 10).eval E m = i := pa_R hF (by norm_num) h10 (by omega)
  have eA : paEAddr.eval E m = (m2 (vbOf E + 144) % P + i) % P := by
    show ((paR 144).eval E m + (paR 10).eval E m) % P = _
    rw [e144, e10]
  have hvs : m2 (vbOf E + 139) = (tplAt E.det (kapPin D.P.ell a)).vsize := by
    have := congrArg Cfg.vsize hv.cfg
    simp only [readCfg, tplCfg] at this
    rw [hc] at this; rw [show vbOf E + 139 = vbOf E + 128 + 11 by omega]; exact this
  have hfp := hv.fp_hi
  have htv := hv.t_vs
  have hrsm : rsM E = E.det dRSmax := rfl
  have hfplo := hv.fp_lo
  have htop := hE.lTop
  have hxl := hE.lXL
  have hvsP : (tplAt E.det (kapPin D.P.ell a)).vsize < P := by omega
  rw [hvs, Nat.mod_eq_of_lt hvsP] at e139
  have eC : (Ex.lt paEAddr (paR 139)).eval E m =
      if (m2 (vbOf E + 144) % P + i) % P < (tplAt E.det (kapPin D.P.ell a)).vsize then 1 else 0 :=
    pe_lt eA e139 (by omega)
  have hS : (readCfg m2 (cfgOf E)).S = fp0 := by rw [hv.cfg]; rfl
  have hpw : (readCfg m2 (cfgOf E)).pw = 0 := by rw [hv.cfg]; exact hv.t_pw
  refine wp_ite (by decide) (fun hcnd => ?_) (fun hcnd => ?_)
  · rw [eC] at hcnd
    have hlt : (m2 (vbOf E + 144) % P + i) % P < (tplAt E.det (kapPin D.P.ell a)).vsize := by
      by_contra h; rw [if_neg h] at hcnd; exact hcnd rfl
    refine wp_vread hG (by decide) (by decide) hW (by omega) hF.hTW ?_ ?_ ?_
      (fun m' _ => by rw [pa_C hF (by norm_num), pa_C hF (by norm_num)]) (by decide)
      (by rw [hrc, hv.cfg]; simp only [tplCfg]; rw [hv.t_Mb]; omega)
      (fun h => absurd h (by rw [hrc, hv.cfg]; simp only [tplCfg]; rw [hv.t_pw]; omega)) ?_
    · dsimp only
      rw [hrc, hv.cfg]
      simp only [tplCfg, Cfg.top]
      rw [hv.t_pw, hv.t_bo]
      refine ⟨hv.t_Wc, by simp, by omega, by simp; omega, by omega⟩
    · rw [pa_C hF (by norm_num)]; omega
    · rw [eA, hrc, hv.cfg]; exact hlt
    intro c m' hfr' hrc' h34 hval hc'
    rw [pa_C hF (by norm_num), eA, hrc] at hval
    refine ⟨?_, fun x hx1 hx2 => ?_, ?_⟩
    · simp only [Ex.size, paEAddr, paR, scalE] ; omega
    · by_cases hxc : x < cfgOf E ∨ cfgOf E + 64 ≤ x
      · exact hfr' x hxc (by rw [pa_C hF (by norm_num)]; exact hx1)
      · have := h34 (x - cfgOf E) (by omega)
        rwa [show cfgOf E + (x - cfgOf E) = x by omega] at this
    · rw [hval, pa_VV0 _ _ _ _ hpw, hS]
      unfold paEntV
      have hm := hfr (fp0 + (m2 (vbOf E + 144) % P + i) % P) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rw [if_pos (by rw [hvs, Nat.mod_eq_of_lt hvsP]; exact hlt), pa_VV0 _ _ _ _ hpw, hS, hm]
  · rw [eC] at hcnd
    have hlt : ¬ (m2 (vbOf E + 144) % P + i) % P < (tplAt E.det (kapPin D.P.ell a)).vsize := by
      intro h; rw [if_pos h] at hcnd; exact one_ne_zero hcnd
    refine wp_store (by decide) (by decide) ?_
    rw [pa_C hF (by norm_num), pe_c (by omega)]
    refine ⟨?_, fun x hx1 _ => Function.update_of_ne hx1 _ _, ?_⟩
    · simp only [Ex.size, paEAddr, paR, paC, scalE]; omega
    · rw [Function.update_self]
      unfold paEntV
      rw [if_neg (by rw [hvs, Nat.mod_eq_of_lt hvsP]; exact hlt)]
end Valid
open LinearSetReconciliation327.Main Finset
theorem pa_rowLen_le_N (P : TopParams) (hd : 1 ≤ P.d) (j : ℕ) : rowLen P.n P.d j ≤ P.N := by
  unfold rowLen TopParams.N
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  calc ((range P.n).filter fun p => p % P.d = j).card
      ≤ (range ⌈(P.n : ℝ) / P.d⌉₊).card := by
        apply card_le_card_of_injOn (fun p => p / P.d)
        · intro p hp
          simp only [coe_filter, mem_range, Set.mem_setOf_eq, coe_range, Set.mem_Iio] at hp ⊢
          apply Nat.lt_ceil.mpr
          rw [lt_div_iff₀ hdpos]
          have : p / P.d * P.d < P.n := lt_of_le_of_lt (Nat.div_mul_le_self p P.d) hp.1
          exact_mod_cast this
        · intro p hp q hq h
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hp hq h
          rw [← Nat.div_add_mod p P.d, ← Nat.div_add_mod q P.d, h, hp.2, hq.2]
    _ = _ := card_range _
theorem paEntV_lt (E : RAMEnv) (m : ℕ → ℕ) (i : ℕ) : paEntV E m i < 2 ^ E.W := by
  unfold paEntV; split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · exact Nat.two_pow_pos _
section Ent
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem pa_upd_vb {m : ℕ → ℕ} {k k' v : ℕ} (h : k ≠ k') :
    Function.update m (vbOf E + k') v (vbOf E + k) = m (vbOf E + k) :=
  Function.update_of_ne (by omega) _ _
theorem pa_upd_xlvb (hF : PaF E D) (hE : PaE E D) {m : ℕ → ℕ} {q k v : ℕ} (hk : k < 4096) :
    Function.update m ((lay E).XL + q) v (vbOf E + k) = m (vbOf E + k) :=
  Function.update_of_ne (by have := hF.work; have := hE.lXL; omega) _ _
theorem pa_entbody (hG : EmuOK G) (hM : M2OK progs E D) (hF : PaF E D) (hE : PaE E D)
    {m2 m : ℕ → ℕ} {j : Fin D.P.d} {a fp0 i : ℕ} (hv : PaV E D m2 j a fp0)
    (hfr : FrV E D m m2) (h10 : m (vbOf E + 10) = i) (hi : i < a) (h15 : m (vbOf E + 15) ≤ 1)
    (h16 : m (vbOf E + 16) < 2 ^ E.W) :
    WP G progs E paEntBody m (fun c m' => c ≤ callK + 300 ∧ FrV E D m' m2 ∧
      m' (vbOf E + 10) = i + 1 ∧
      m' (vbOf E + 15) = (if paEntV E m2 i < rowLen D.P.n D.P.d j.val then m (vbOf E + 15) else 0) ∧
      m' (vbOf E + 16) < 2 ^ E.W ∧
      (paEntV E m2 i < rowLen D.P.n D.P.d j.val → a < D.P.B → m' (vbOf E + 16) =
        m (vbOf E + 16) ^^^ (E.det (E.det dPow + paEntV E m2 i * D.P.B + a) % 2 ^ E.W)) ∧
      (paEntV E m2 i < rowLen D.P.n D.P.d j.val →
        m' ((lay E).XL + (m2 (vbOf E + 4) + i)) =
          E.permInv 0 (paEntV E m2 i * D.P.d + j.val) % 2 ^ E.W) ∧
      (∀ q, q ≠ m2 (vbOf E + 4) + i → m' ((lay E).XL + q) = m ((lay E).XL + q))) := by
  have hLen : LenOK G := hG.1
  have hW := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hc := hF.cfg
  have hwk := hF.work
  have hxl := hE.lXL
  have haB := hv.a_le
  have hnx := hv.nx
  have hd1 := hF.d_pos
  set P := 2 ^ E.W with hP
  set T := paEntV E m2 i with hT
  have hTP : T < P := paEntV_lt E m2 i
  set RL := rowLen D.P.n D.P.d j.val with hRL
  have hRLN : RL ≤ D.P.N := pa_rowLen_le_N D.P hd1 j.val
  have hRLe : RL = (D.P.n + D.P.d - 1 - j.val) / D.P.d := rowLen_eq _ _ _ j.isLt
  have hNn := hF.N_le
  have hpow := hF.powB
  refine wp_seq (wp_mono (pa_read hG hF hE hv hfr h10 (by omega)) ?_)
  rintro c1 m1 ⟨hc1, hfr1, h17⟩
  have g1 : ∀ k, k < 162 → k ≠ 17 → m1 (vbOf E + k) = m (vbOf E + k) := fun k hk hk' =>
    hfr1 _ (by omega) (by omega)
  have gx : ∀ q, m1 ((lay E).XL + q) = m ((lay E).XL + q) := fun q =>
    hfr1 _ (by omega) (by omega)
  have f1 : FrV E D m1 m2 := fun x a1 a2 a3 a4 a5 a6 =>
    (hfr1 x a4 a6).trans (hfr x a1 a2 a3 a4 a5 a6)
  have c6 : m (vbOf E + 6) = j.val := by
    rw [pa_FrV_low hF hE hfr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact hv.c6
  have c7 : m (vbOf E + 7) = a := by
    rw [pa_FrV_low hF hE hfr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact hv.c7
  have c4 : m (vbOf E + 4) = m2 (vbOf E + 4) :=
    pa_FrV_low hF hE hfr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have eRL : ∀ mm : ℕ → ℕ, mm (vbOf E + 6) = j.val → paRowLen.eval E mm = RL := fun mm h6 => by
    rw [hRLe]
    exact pe_div (pe_sub (pe_sub (pe_add (hE.eN mm) (hE.eD mm) (by omega)) (pe_c (by omega))
      (by omega) (by omega)) (pa_R hF (by norm_num) h6 (by omega)) (by omega) (by omega))
      (hE.eD mm) (by omega)
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  have v15 : (Ex.mul (paR 15) (.lt (paR 17) paRowLen)).eval E m1 =
      (if T < RL then m (vbOf E + 15) else 0) := by
    have h6' : m1 (vbOf E + 6) = j.val := by rw [g1 6 (by norm_num) (by norm_num)]; exact c6
    have h15' : m1 (vbOf E + 15) = m (vbOf E + 15) := g1 15 (by norm_num) (by norm_num)
    rw [pe_mul (pa_R hF (by norm_num) h15' (by omega))
      (pe_lt (pa_R hF (by norm_num) h17 hTP) (eRL m1 h6') (by omega)) (by split_ifs <;> omega)]
    split_ifs <;> simp
  rw [pa_C hF (by norm_num), v15]
  set ma := Function.update m1 (vbOf E + 15) (if T < RL then m (vbOf E + 15) else 0) with hma
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [pa_C hF (by norm_num)]
  set V16 := (Ex.bxor (paR 16) (.det (.add (.add (paD dPow) (.mul (paR 17) (paD dB)))
    (paR 7)))).eval E ma with hV16
  have hV16v : T < RL → a < D.P.B →
      V16 = m (vbOf E + 16) ^^^ (E.det (E.det dPow + T * D.P.B + a) % P) := fun hT1 haB' => by
    have hTB : T * D.P.B + a < D.P.N * D.P.B := by
      have : (T + 1) * D.P.B ≤ D.P.N * D.P.B := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have eA : (Ex.add (.add (paD dPow) (.mul (paR 17) (paD dB))) (paR 7)).eval E ma =
        E.det dPow + T * D.P.B + a :=
      pe_add (pe_add (hE.ePow ma) (pe_mul (pa_R hF (by norm_num)
        (by rw [hma, pa_upd_vb (by norm_num)]; exact h17) hTP) (hE.eB ma) (by omega)) (by omega))
        (pa_R hF (by norm_num) (by rw [hma, pa_upd_vb (by norm_num),
          g1 7 (by norm_num) (by norm_num)]; exact c7) (by omega)) (by omega)
    rw [hV16]
    refine pe_bxor (pa_R hF (by norm_num) (by rw [hma, pa_upd_vb (by norm_num),
      g1 16 (by norm_num) (by norm_num)]) h16) ?_ h16 (Nat.mod_lt _ (by positivity))
    show E.det _ % P = _
    rw [eA]
  set mb := Function.update ma (vbOf E + 16) V16 with hmb
  have eXA : (Ex.add paXL (.add (paR 4) (paR 10))).eval E mb =
      (lay E).XL + (m2 (vbOf E + 4) + i) := by
    have := hF.arr; unfold paArr at this
    have m4 : mb (vbOf E + 4) = m2 (vbOf E + 4) := by
      rw [hmb, hma, pa_upd_vb (by norm_num), pa_upd_vb (by norm_num), g1 4 (by norm_num) (by norm_num)]
      exact c4
    have m10 : mb (vbOf E + 10) = i := by
      rw [hmb, hma, pa_upd_vb (by norm_num), pa_upd_vb (by norm_num), g1 10 (by norm_num) (by norm_num)]
      exact h10
    have r4 : (paR 4).eval E mb = m2 (vbOf E + 4) := pa_R hF (by norm_num) m4 (by omega)
    have r10 : (paR 10).eval E mb = i := pa_R hF (by norm_num) m10 (by omega)
    rw [pe_add (pa_eXL hF hE) (pe_add r4 r10 (by omega)) (by omega)]
  refine wp_seq (wp_store (by decide) (by decide) ?_)
  rw [eXA]
  set VX := (Ex.pinv (.c 0) (.add (.mul (paR 17) (paD dD)) (paR 6))).eval E mb with hVX
  have hVXv : T < RL → VX = E.permInv 0 (T * D.P.d + j.val) % P := fun hT1 => by
    have hlt := lt_of_lt_rowLen D.P.n D.P.d j.val T j.isLt hT1
    have m17 : mb (vbOf E + 17) = T := by
      rw [hmb, hma, pa_upd_vb (by norm_num), pa_upd_vb (by norm_num)]; exact h17
    have m6 : mb (vbOf E + 6) = j.val := by
      rw [hmb, hma, pa_upd_vb (by norm_num), pa_upd_vb (by norm_num), g1 6 (by norm_num) (by norm_num)]
      exact c6
    have r17 : (paR 17).eval E mb = T := pa_R hF (by norm_num) m17 hTP
    have r6 : (paR 6).eval E mb = j.val := pa_R hF (by norm_num) m6 (by omega)
    have e1 : (Ex.add (.mul (paR 17) (paD dD)) (paR 6)).eval E mb = T * D.P.d + j.val :=
      pe_add (pe_mul r17 (hE.eD mb) (by omega)) r6 (by omega)
    rw [hVX]
    show E.permInv _ _ % P = _
    rw [e1, pe_c (by omega)]
  set mc := Function.update mb ((lay E).XL + (m2 (vbOf E + 4) + i)) VX with hmc
  refine wp_store (by decide) (by decide) ?_
  have mc10 : mc (vbOf E + 10) = i := by
    rw [hmc, pa_upd_xlvb hF hE (by norm_num), hmb, hma, pa_upd_vb (by norm_num),
      pa_upd_vb (by norm_num), g1 10 (by norm_num) (by norm_num)]
    exact h10
  rw [pa_C hF (by norm_num), pe_add (pa_R hF (by norm_num) mc10 (by omega)) (pe_c (by omega))
    (by omega)]
  have hxne : ∀ q k, k < 4096 → (lay E).XL + q ≠ vbOf E + k := fun q k hk => by omega
  refine ⟨?_, fun x a1 a2 a3 a4 a5 a6 => ?_, by rw [Function.update_self], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ex.size, paR, paC, scalE, paRowLen, paXL, paSYN, paPR, paD] at hc1 ⊢; omega
  · rw [Function.update_of_ne a1, hmc, Function.update_of_ne (fun h => a5 (by rw [h]; exact ⟨by omega, by omega⟩)),
      hmb, Function.update_of_ne a3, hma, Function.update_of_ne a2]
    exact f1 x a1 a2 a3 a4 a5 a6
  · rw [pa_upd_vb (by norm_num), hmc, pa_upd_xlvb hF hE (by norm_num), hmb, pa_upd_vb (by norm_num),
      hma, Function.update_self]
  · rw [pa_upd_vb (by norm_num), hmc, pa_upd_xlvb hF hE (by norm_num), hmb, Function.update_self]
    exact Ex.eval_lt _ _
  · intro hT1 haB'
    rw [pa_upd_vb (by norm_num), hmc, pa_upd_xlvb hF hE (by norm_num), hmb, Function.update_self]
    exact hV16v hT1 haB'
  · intro hT1
    rw [Function.update_of_ne (Ne.symm (hxne _ _ (by norm_num)).symm), hmc, Function.update_self]
    exact hVXv hT1
  · intro q hq
    rw [Function.update_of_ne (hxne _ _ (by norm_num)), hmc,
      Function.update_of_ne (by omega), hmb, Function.update_of_ne (hxne _ _ (by norm_num)),
      hma, Function.update_of_ne (hxne _ _ (by norm_num)), gx]
end Ent
open LinearSetReconciliation327.Main Finset
section ValidAll
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
end ValidAll
end LinearSetReconciliation327.Main.Z
end


