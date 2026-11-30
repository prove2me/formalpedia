-- Prove2me | Definitions.hex_ea.hex_a8.Def_CMatch_P2C
-- name    : CMatch_P2C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:37:53.521929+00:00
-- url     : https://prove2.me/theorems/eaa85436-f3c8-512e-8beb-4884cc1e48aa
-- title:
--   Catalytic matching: Phase 2 (part C)
-- statement:
--   Phase 2: weight blocks from the catalyst are tested with the threshold criterion of Lemma 3.10; an isolating block yields the perfect matching of the dummy graph which is output; otherwise blocks are compressed, with a self-reduction fallback. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_18.hex_79.Def_CMatch_P1A
import Definitions.hex_3c.hex_42.Def_CMatch_P2B

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem Scr8_MPr {tb : ℕ} (q : Reg) (hq : Scr (tb + 64) 8 q) : MPr tb q := by
  right; right; right; unfold Scr at hq ⊢; omega
section
variable (L : LibOps) (hL : LibOK L) (E : EngOps) (I : ImpOps) (hI : ImpOK E I)
include hL hI
theorem f2Pair_spec (hTN : TwoNuEqIffPM) {n d tb : ℕ} {G : SimpleGraph (Fin n)}
    (hx : x = graphBits G) {s : St NR} (h : FC x w n d tb s) {p q : ℕ}
    (hp : s.reg (lc tb 4) = p) (hq : s.reg (lc tb 5) = q) (hpq : p < q) (hqN : q < n + d) :
    Terminates x w (f2Pair L I tb) s
      (fun s' => FC x w n d tb s' ∧ GK x w (MPr tb) s s' ∧ FreeOK n s.cat s'.cat ∧ s'.out = s.out ∧
        (∀ e, e ≠ p * gN2 n + q → s'.cat.getD (mA n e) false = s.cat.getD (mA n e) false) ∧
        (s'.cat.getD (mA n (p * gN2 n + q)) false = true ↔
          ¬ ∃ S, IsPMPairs ((kG G d (fun a b => s.cat.getD (mA n (a * gN2 n + b)) false)).deleteEdges
            {s(⟨p, by omega⟩, ⟨q, hqN⟩)}) S))
      (Bb x.length s.cat.length w n ^ 33) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hbw := hz.base_lt_w
  have hcat := h.cat_ge
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hE := gEB_eq n
  have hgB : gB n = 8 * gLg n := rfl
  have hN2 := h.N2
  have hzb := hz.hb
  have hbw' := hz.b_lt_w
  have hS1 : 1 ≤ gS n := by have := h.n1; unfold gS gN2; nlinarith
  have hBS1 : 1 ≤ gBS n := by
    have : 8 ≤ gB n := by unfold gB; omega
    omega
  have he : p * gN2 n + q < gS n := by unfold gS; exact p2_pair_lt (by omega) (by omega)
  have hmA : mA n (p * gN2 n + q) < gEB n := by
    have h3 := Nat.mul_le_mul_right (gBS n) (show p * gN2 n + q + 1 ≤ gS n from he)
    rw [add_mul, one_mul] at h3
    unfold mA; omega
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hwB : w ≤ B := hz.hw
  have hCB : C ≤ B := hz.hC
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by rw [hgB]; omega)
    omega
  have e5 : 256 * B ≤ B * B := Nat.mul_le_mul_right _ e4
  have e6 : B ^ 2 = B * B := by ring
  have e7 : B ^ 2 ≤ B ^ 32 := Bb_pow_mono hz (by norm_num)
  have e8 : 16 * B ^ 32 ≤ B ^ 33 := pow_step hB16 32 (l := 33)
  set Hdel := (kG G d (fun a b => s.cat.getD (mA n (a * gN2 n + b)) false)).deleteEdges
    {s(⟨p, by omega⟩, ⟨q, hqN⟩)} with hHdel
  refine Terminates.seq' (f2Addr_spec L hL h hp hq (by omega) (by omega)) (fun s1 hs1 => ?_)
    (B₂ := B ^ 32 + B ^ 2) (by show B ^ 2 + (B ^ 32 + B ^ 2) ≤ B ^ 33; omega)
  obtain ⟨h1v, h1⟩ := hs1
  have h01 : GK x w (MPr tb) s s1 := h1.gk.mono (fun q hq => MA0_MPr q hq)
  have hc1 : FC x w n d tb s1 := h.gk (h01.mono (MPr_MF hT))
  have h1c : s1.cat = s.cat := h1.2.1
  refine T_op_seq (B := B ^ 32 + B ^ 2 - 1) ?_ |>.mono (fun _ h => h) (by omega)
  rw [sem_clr]
  set s2 := setReg s1 (lc tb 11) 0 with hs2
  have h12 : SP x w (MPr tb) s1 s2 := SP.set hc1.R hc1.H (Or.inl rfl) (Nat.two_pow_pos w)
  have hc2 : FC x w n d tb s2 := hc1.gk (h12.gk.mono (MPr_MF hT))
  have h2z : s2.reg (lc tb 11) = 0 := by rw [hs2, setReg_reg_self]
  have h2a : s2.reg (lc tb 21) = mA n (p * gN2 n + q) := by
    rw [hs2, setReg_reg_ne _ _ (lc_ne hT), h1v]
  have h2c : s2.cat = s.cat := h1c
  have h2one : s2.reg (lc tb 23) = 1 := hc2.one
  refine Terminates.seq' (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
    (lc tb 21) (lc tb 23) (lc tb 11) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) s2 hc2.R hc2.H (by rw [h2one]; omega)
    (by rw [h2a, h2one, h2c]; omega)) (fun s3 hs3 => ?_) (B₂ := B ^ 32 + 10 * (C + C + 3) + 2) ?_
  rotate_left
  · have := hc2.H.2
    rw [h2c] at this
    rw [h2a, h2one]
    omega
  obtain ⟨h3c, h3k, h3o, h3R, h3H⟩ := hs3
  rw [h2a, h2one, h2z, h2c] at h3c
  have hl3 : s3.cat.length = C := by rw [h3c, bitsSet_length]
  have h23 : GK x w (MPr tb) s2 s3 :=
    ⟨h3k.mono (fun q hq => Scr8_MPr q hq), by rw [hl3, h2c], h3R, h3H⟩
  have hc3 : FC x w n d tb s3 := hc2.gk (h23.mono (MPr_MF hT))
  have h3a : s3.reg (lc tb 21) = mA n (p * gN2 n + q) := by
    rw [h3k _ (lc_nscr hT (by norm_num)), h2a]
  have hgls := hI.gls x w n G (lc tb 12) (tb + 64) s3 hx hc3.hS hc3.oparOK hc3.pPe hc3.pZf hc3.pSp
    (by show gLg n ≤ s3.reg RSw; rw [hc3.pSw]; omega) hc3.srcDisj (by omega)
    (by have := hT.cb; change tb + 64 + 280 ≤ 512 at this; show tb + 64 + (64 + 192 + 24) ≤ 512; omega)
    (by rw [lc_val hT (by norm_num)]; have := hT.1; omega) (lc_nscr hT (by norm_num))
  refine Terminates.seq' hgls (fun s4 hs4 => ?_) (B₂ := 10 * (C + C + 3) + 2)
    (by rw [pc_eq, hl3, ← hB]; omega)
  obtain ⟨h4src, -, -, h4out, -, h4fr, h4o, h4R, h4H⟩ := hs4
  have hl4 : s4.cat.length = C := by rw [h4src.1, hl3]
  have h34 : GK x w (MPr tb) s3 s4 :=
    ⟨fun q hq => h4fr q (fun e => hq (Or.inr (Or.inl e))) (fun e => hq (Or.inr (Or.inr (Or.inr e)))),
      by rw [hl4, hl3], h4R, h4H⟩
  have hc4 : FC x w n d tb s4 := hc3.gk (h34.mono (MPr_MF hT))
  have h4D : s4.reg RDim = n + d := hc4.pDim
  have h4one : s4.reg (lc tb 23) = 1 := hc4.one
  have h4a : s4.reg (lc tb 21) = mA n (p * gN2 n + q) := by
    rw [h4fr (lc tb 21) (lc_ne hT) (lc_nscr hT (by norm_num)), h3a]
  have h4c3 : ∀ e', s4.cat.getD (mA n e') false = s3.cat.getD (mA n e') false :=
    fun e' => hc3.onlySrc_mA h4src e'
  have hd : (opar s3).d = d := hc3.pDd
  rw [hd] at h4out
  have hkey : kG G d (keepM s3.cat (gN2 n) (opar s3)) = Hdel := by
    refine kG_del G _ _ p q hpq hqN (fun a b hab hb => ?_)
    rw [hc3.keep a b, min_eq_left hab.le, max_eq_right hab.le, h3c]
    by_cases hab' : a = p ∧ b = q
    · obtain ⟨rfl, rfl⟩ := hab'
      rw [getD_bitsSet, if_pos ⟨le_refl _, by omega, by omega⟩, Nat.sub_self]
      simp
    · have hne : mA n (a * gN2 n + b) ≠ mA n (p * gN2 n + q) := fun e =>
        hab' (p2_pair_inj (by omega) (by omega) (mA_inj h.n1 e))
      rw [getD_bitsSet_out (by omega)]
      simp [hab']
  have hPM : s4.reg (lc tb 12) = n + d ↔ ∃ S, IsPMPairs Hdel S := by
    rw [h4out, hkey]; exact hTN _
  have hfin : ∀ s5 : St NR, GK x w (MPr tb) s4 s5 → s5.out = s4.out →
      ((s5.cat = s4.cat ∧ s4.reg (lc tb 12) = n + d) ∨
        (s5.cat = bitsSet s4.cat (mA n (p * gN2 n + q)) 1 1 ∧ s4.reg (lc tb 12) ≠ n + d)) →
      FC x w n d tb s5 ∧ GK x w (MPr tb) s s5 ∧ FreeOK n s.cat s5.cat ∧ s5.out = s.out ∧
        (∀ e, e ≠ p * gN2 n + q → s5.cat.getD (mA n e) false = s.cat.getD (mA n e) false) ∧
        (s5.cat.getD (mA n (p * gN2 n + q)) false = true ↔ ¬ ∃ S, IsPMPairs Hdel S) := by
    intro s5 h45 h5o hcase
    have h05 : GK x w (MPr tb) s s5 := (((h01.trans h12.gk).trans h23).trans h34).trans h45
    refine ⟨hc4.gk (h45.mono (MPr_MF hT)), h05, ?_, ?_, ?_, ?_⟩
    · have f3 : FreeOK n s.cat s3.cat := by rw [h3c]; exact (FreeOK.refl n s.cat).bitsSet_mA he 0
      have f4 : FreeOK n s.cat s4.cat := f3.trans (hc3.onlySrc h4src)
      rcases hcase with ⟨e5, -⟩ | ⟨e5, -⟩
      · rw [e5]; exact f4
      · rw [e5]; exact f4.bitsSet_mA he 1
    · rw [h5o, h4o, h3o, h12.2.2.1, h1.2.2.1]
    · intro e hne
      have hne' : mA n e ≠ mA n (p * gN2 n + q) := fun h' => hne (mA_inj h.n1 h')
      have h54 : s5.cat.getD (mA n e) false = s4.cat.getD (mA n e) false := by
        rcases hcase with ⟨e5, -⟩ | ⟨e5, -⟩
        · rw [e5]
        · rw [e5, getD_bitsSet_out (by omega)]
      rw [h54, h4c3, h3c, getD_bitsSet_out (by omega)]
    · rcases hcase with ⟨e5, hN⟩ | ⟨e5, hN⟩
      · rw [e5, h4c3, h3c, getD_bitsSet, if_pos ⟨le_refl _, by omega, by omega⟩, Nat.sub_self]
        exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (hPM.1 hN) h'⟩
      · rw [e5, getD_bitsSet, if_pos ⟨le_refl _, by omega, by rw [hl4]; omega⟩, Nat.sub_self]
        exact ⟨fun _ hS => hN (hPM.2 hS), fun _ => by decide⟩
  have hwb : ∀ (hne : s4.reg (lc tb 12) ≠ n + d),
      Terminates x w (L.writeBits (lc tb 21) (lc tb 23) (lc tb 23) (tb + 64)) s4
        (fun s5 => FC x w n d tb s5 ∧ GK x w (MPr tb) s s5 ∧ FreeOK n s.cat s5.cat ∧ s5.out = s.out ∧
          (∀ e, e ≠ p * gN2 n + q → s5.cat.getD (mA n e) false = s.cat.getD (mA n e) false) ∧
          (s5.cat.getD (mA n (p * gN2 n + q)) false = true ↔ ¬ ∃ S, IsPMPairs Hdel S))
        (10 * (C + C + 3)) := by
    intro hne
    refine (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
      (lc tb 21) (lc tb 23) (lc tb 23) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
      (lc_nscr hT (by norm_num)) s4 hc4.R hc4.H (by rw [h4one]; omega)
      (by rw [h4a, h4one, hl4]; omega)).mono (fun s5 hs5 => ?_) ?_
    · obtain ⟨h5c, h5k, h5o, h5R, h5H⟩ := hs5
      rw [h4a, h4one] at h5c
      exact hfin s5 ⟨h5k.mono (fun q hq => Scr8_MPr q hq), by rw [h5c, bitsSet_length], h5R, h5H⟩
        h5o (Or.inr ⟨h5c, hne⟩)
    · have := hc4.H.2
      rw [hl4] at this
      rw [h4a, h4one]
      omega
  refine Terminates.ite' (B := 10 * (C + C + 3) + 1) (fun hc => ?_) (fun hc => ?_) (by omega)
  · rw [eval_lt] at hc
    have hlt := of_decide_eq_true hc
    exact (hwb (by omega)).mono (fun _ h => h) (by omega)
  · rw [eval_lt] at hc
    have hge := of_decide_eq_false hc
    refine Terminates.ite' (B := 10 * (C + C + 3)) (fun hc' => ?_) (fun hc' => ?_) le_rfl
    · rw [eval_lt] at hc'
      have hlt := of_decide_eq_true hc'
      exact hwb (by omega)
    · rw [eval_lt] at hc'
      have hge' := of_decide_eq_false hc'
      exact Terminates.skip' (hfin s4 ⟨Kp.refl _ _, rfl, hc4.R, hc4.H⟩ rfl
        (Or.inl ⟨rfl, by omega⟩))
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def kkM (n : ℕ) (c : List Bool) (a b : ℕ) : Bool := c.getD (mA n (a * gN2 n + b)) false
def F2J (x : List Bool) (w n d tb : ℕ) (G : SimpleGraph (Fin n)) (s0 : St NR) (k l : ℕ)
    (s' : St NR) : Prop :=
  FC x w n d tb s' ∧ GK x w (MF tb) s0 s' ∧ FreeOK n s0.cat s'.cat ∧ s'.out = s0.out ∧
    kG G d (kkM n s'.cat) = ((vertexPairs (n + d)).take (k * (n + d) + l)).foldl srStep (dummyG G d) ∧
    ∀ a b, a < b → b < n + d → k * (n + d) + l ≤ a * (n + d) + b → kkM n s'.cat a b = true
section
variable (L : LibOps) (hL : LibOK L) (E : EngOps) (I : ImpOps) (hI : ImpOK E I)
include hL hI
theorem f2Loop_spec (hTN : TwoNuEqIffPM) {n d tb : ℕ} {G : SimpleGraph (Fin n)}
    (hx : x = graphBits G) {s : St NR} (h : FC x w n d tb s)
    (hm : ∀ a b, a < b → b < n + d → kkM n s.cat a b = true) :
    Terminates x w (f2Loop L I tb) s
      (fun s' => FC x w n d tb s' ∧ GK x w (MF tb) s s' ∧ FreeOK n s.cat s'.cat ∧ s'.out = s.out ∧
        kG G d (kkM n s'.cat) = srRun (dummyG G d))
      (Bb x.length s.cat.length w n ^ 36) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hbw := hz.base_lt_w
  have hzb := hz.hb
  have hzN := hz.hN2
  have hgB : gB n = 8 * gLg n := rfl
  have hl := lg_pos n
  have hN2 := h.N2
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by rw [hgB]; omega)
    omega
  have hN1 : n + d + 1 ≤ B := by omega
  have hNw : n + d < 2 ^ w := by omega
  have hJs : ∀ (r : Reg), MF tb r → ∀ k l (s' : St NR) v, v ≤ n + d →
      F2J x w n d tb G s k l s' → F2J x w n d tb G s k l (setReg s' r v) := by
    rintro r hr k l s' v hv ⟨j1, j2, j3, j4, j5, j6⟩
    have hset : GK x w (MF tb) s' (setReg s' r v) := (SP.set j1.R j1.H hr (by omega)).gk
    exact ⟨j1.gk hset, j2.trans hset, j3, j4, j5, j6⟩
  unfold f2Loop
  refine (forC2_spec (i := lc tb 4) (j := lc tb 5) (ni := RDim) (nj := RDim)
    (F2J x w n d tb G s) (n + d) (n + d) (B ^ 33 + 1) hNw hNw (lc_ne hT)
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (hJs _ (MF_lc hT (by norm_num) (by norm_num))) (hJs _ (MF_lc hT (by norm_num) (by norm_num)))
    (fun k s' hJ => ?_) (fun k l s' hk hl hJ hi hj hni hnj => ?_) s ?_ h.pDim h.pDim).mono ?_ ?_
  · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    refine ⟨j1, j2, j3, j4, by rw [j5, show (k + 1) * (n + d) + 0 = k * (n + d) + (n + d) by ring],
      fun a b hab hb hle => j6 a b hab hb (by rw [show (k + 1) * (n + d) + 0 = k * (n + d) + (n + d) by ring] at hle; exact hle)⟩
  · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hJ
    have hfold : ((vertexPairs (n + d)).take (k * (n + d) + (l + 1))).foldl srStep (dummyG G d) =
        srStep (kG G d (kkM n s'.cat)) (⟨k, hk⟩, ⟨l, hl⟩) := by
      rw [show k * (n + d) + (l + 1) = k * (n + d) + l + 1 by ring, vp_take_succ _ k l hk hl,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ← j5]
    unfold f2Body
    refine Terminates.ite' (B := B ^ 33) (fun hc => ?_) (fun hc => ?_) le_rfl
    · rw [eval_lt, hi, hj] at hc
      have hkl := of_decide_eq_true hc
      refine (f2Pair_spec L hL E I hI hTN hx j1 hi hj hkl hl).mono (fun s5 hs5 => ?_)
        (le_of_eq (by rw [show s'.cat.length = C from j2.2.1]))
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs5
      have hkk : ∀ a b, b < n + d → ¬ (a = k ∧ b = l) → kkM n s5.cat a b = kkM n s'.cat a b :=
        fun a b hb hne => g5 _ (fun e => hne (p2_pair_inj (by omega) (by omega) e))
      have hkl' : kkM n s'.cat k l = true := j6 k l hkl hl le_rfl
      have hG5 : kG G d (kkM n s5.cat) = srStep (kG G d (kkM n s'.cat)) (⟨k, hk⟩, ⟨l, hl⟩) := by
        by_cases hPM : ∃ S, IsPMPairs ((kG G d (kkM n s'.cat)).deleteEdges
            {s(⟨k, hk⟩, ⟨l, hl⟩)}) S
        · have hf : kkM n s5.cat k l = false := by
            have := g6
            unfold kkM
            cases hb5 : s5.cat.getD (mA n (k * gN2 n + l)) false
            · rfl
            · exact absurd hPM ((g6.1 hb5))
          rw [srStep_del _ _ _ (Fin.mk_lt_mk.2 hkl) hPM]
          refine kG_del G _ _ k l hkl hl (fun a b hab hb => ?_)
          by_cases h' : a = k ∧ b = l
          · obtain ⟨rfl, rfl⟩ := h'
            rw [hf]; simp
          · rw [hkk a b hb h']; simp [h']
        · have ht : kkM n s5.cat k l = true := g6.2 hPM
          rw [srStep_keep _ _ _ hPM]
          refine kG_ext G _ _ (fun a b hab hb => ?_)
          by_cases h' : a = k ∧ b = l
          · obtain ⟨rfl, rfl⟩ := h'
            rw [ht, hkl']
          · exact hkk a b hb h'
      refine ⟨⟨g1, j2.trans (g2.mono (MPr_MF hT)), j3.trans g3, g4.trans j4, by rw [hfold, hG5],
        fun a b hab hb hle => ?_⟩, ?_, ?_, g1.pDim, g1.pDim⟩
      · have h' : ¬ (a = k ∧ b = l) := by rintro ⟨rfl, rfl⟩; omega
        rw [hkk a b hb h']
        exact j6 a b hab hb (by omega)
      · rw [g2.reg (nMPr_lc hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)), hi]
      · rw [g2.reg (nMPr_lc hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)), hj]
    · rw [eval_lt, hi, hj] at hc
      have hkl := of_decide_eq_false hc
      refine Terminates.skip' ⟨⟨j1, j2, j3, j4, ?_, fun a b hab hb hle => j6 a b hab hb (by omega)⟩,
        hi, hj, hni, hnj⟩
      rw [hfold, srStep_ge _ _ _ (fun h' => hkl (Fin.mk_lt_mk.1 h'))]
  · refine ⟨h, ⟨Kp.refl _ _, rfl, h.R, h.H⟩, FreeOK.refl _ _, rfl, ?_,
      fun a b hab hb _ => hm a b hab hb⟩
    rw [zero_mul, add_zero, List.take_zero, List.foldl_nil]
    exact kG_all G _ (fun a b hab hb => hm a b hab hb)
  · rintro s' ⟨⟨j1, j2, j3, j4, j5, -⟩, -, -⟩
    refine ⟨j1, j2, j3, j4, ?_⟩
    rw [j5, add_zero, ← vp_length, List.take_length]
    rfl
  · have g1 : (n + d + 1) * (B ^ 33 + 1 + 2) ≤ B * (B ^ 33 + 1 + 2) := Nat.mul_le_mul_right _ hN1
    have g2 : (n + d + 1) * ((n + d + 1) * (B ^ 33 + 1 + 2) + 3) ≤ B * (B * (B ^ 33 + 1 + 2) + 3) :=
      Nat.mul_le_mul hN1 (by omega)
    have g3 : B * (B * (B ^ 33 + 1 + 2) + 3) = B ^ 35 + 3 * (B * B) + 3 * B := by ring
    have g4 : B * B ≤ B ^ 35 := by
      have : B ^ 2 ≤ B ^ 35 := Bb_pow_mono hz (by norm_num)
      rw [show B ^ 2 = B * B by ring] at this; exact this
    have g5 : 256 * B ^ 35 ≤ B ^ 36 := by
      rw [show B ^ 36 = B * B ^ 35 by ring]; exact Nat.mul_le_mul_right _ e4
    have g6 : B ≤ B * B := Nat.le_mul_of_pos_left _ (by omega)
    omega
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem p2_bitsVal_one (c : List Bool) (a : ℕ) :
    bitsVal c a 1 = if c.getD a false then 1 else 0 := by
  simp [bitsVal]
def fBit (x : List Bool) (n d : ℕ) (c : List Bool) (k l : ℕ) : Bool :=
  decide (min k l < max k l ∧ adjX x n d (min k l) (max k l) = true ∧
    kkM n c (min k l) (max k l) = true)
def MFo (tb : ℕ) (q : Reg) : Prop := Scr (tb + 6) 17 q ∨ Scr (tb + 64) 280 q
theorem MFo_MF {tb : ℕ} (q : Reg) (h : MFo tb q) : MF tb q := by
  rcases h with e | e
  · left; unfold Scr at e ⊢; omega
  · exact Or.inr e
theorem MFo_lc {tb k : ℕ} (h : TB tb) (hk : 6 ≤ k) (hk' : k < 23) : MFo tb (lc tb k) := by
  left; unfold Scr; rw [lc_val h (by omega)]; omega
theorem nMFo_lc {tb k : ℕ} (h : TB tb) (hk : k < 6) : ¬ MFo tb (lc tb k) := by
  have := h.1
  rintro (e | e) <;> (unfold Scr at e; rw [lc_val h (by omega)] at e; omega)
theorem MFo_cb {tb j : ℕ} (hj : j ≤ 280) (q : Reg) (hq : Scr (tb + 64) j q) : MFo tb q := by
  right; unfold Scr at hq ⊢; omega
section
variable (L : LibOps) (tb : ℕ)
def f2AddrG (ki kj : ℕ) : Prog NR :=
  .seq (L.mul (lc tb 21) (lc tb ki) RN2 (tb + 64)) (.seq (.op (.add (lc tb 21) (lc tb kj)))
    (.seq (L.mul (lc tb 21) (lc tb 21) RMst (tb + 64)) (.op (.add (lc tb 21) RMb))))
def fobody2 : Prog NR :=
  .seq (adjP L (lc tb 17) (lc tb 18) (lc tb 11) (lc tb 12) (tb + 64))
    (.ite (.zero (lc tb 11)) (.op (.emit false))
      (.seq (f2AddrG L tb 17 18) (.seq (L.readBits (lc tb 22) (lc tb 21) (lc tb 23) (tb + 64))
        (.ite (.zero (lc tb 22)) (.op (.emit false)) (.op (.emit true))))))
def fobody : Prog NR :=
  .seq (.ite (.lt (lc tb 4) (lc tb 5))
      (.seq (.op (.mov (lc tb 17) (lc tb 4))) (.op (.mov (lc tb 18) (lc tb 5))))
      (.seq (.op (.mov (lc tb 17) (lc tb 5))) (.op (.mov (lc tb 18) (lc tb 4)))))
    (.ite (.lt (lc tb 17) (lc tb 18)) (fobody2 L tb) (.op (.emit false)))
def f2Out : Prog NR := forC (lc tb 4) RN (forC (lc tb 5) RN (fobody L tb))
end
theorem T_mov2F {tb : ℕ} (hT : TB tb) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (a b : Reg)
    (hb : b ≠ lc tb 17) :
    Terminates x w (.seq (.op (.mov (lc tb 17) a)) (.op (.mov (lc tb 18) b))) s
      (fun s' => SP x w (MFo tb) s s' ∧ s'.reg (lc tb 17) = s.reg a ∧ s'.reg (lc tb 18) = s.reg b) 2 := by
  refine T_op_seq (T_op ?_)
  rw [sem_mov, sem_mov]
  have hb' : (setReg s (lc tb 17) (s.reg a)).reg b = s.reg b := setReg_reg_ne _ _ hb
  refine ⟨(SP.set hR hH (MFo_lc hT (by norm_num) (by norm_num)) (hR a)).trans
    (SP.set (hR.setReg (hR a)) hH (MFo_lc hT (by norm_num) (by norm_num)) (by rw [hb']; exact hR b)),
    ?_, ?_⟩
  · rw [setReg_reg_ne _ _ (lc_ne hT), setReg_reg_self]
  · rw [setReg_reg_self, hb']
section
variable (L : LibOps) (hL : LibOK L)
include hL
theorem f2AddrG_spec {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) (ki kj : ℕ) (hki : ki < 64)
    (hkj : kj < 64) (hkj' : kj ≠ 21) {p q : ℕ}
    (hp : s.reg (lc tb ki) = p) (hq : s.reg (lc tb kj) = q) (hpN : p < gN2 n) (hqN : q < gN2 n) :
    Terminates x w (f2AddrG L tb ki kj) s
      (fun s' => s'.reg (lc tb 21) = mA n (p * gN2 n + q) ∧ SP x w (MA0 tb) s s')
      (Bb x.length s.cat.length w n ^ 2) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hbw := hz.base_lt_w
  have hcat := h.cat_ge
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hE := gEB_eq n
  have hzS := hz.hS
  have hzb := hz.hb
  have hzN := hz.hN2
  have hgB : gB n = 8 * gLg n := rfl
  have hS1 : 1 ≤ gS n := by have := h.n1; unfold gS gN2; nlinarith
  have hBS1 : 1 ≤ gBS n := by
    have : 8 ≤ gB n := by unfold gB; omega
    omega
  have hBS2 : gBS n ≤ gS n * gBS n := Nat.le_mul_of_pos_left _ hS1
  have he : p * gN2 n + q < gS n := by unfold gS; exact p2_pair_lt hpN hqN
  have hmA : mA n (p * gN2 n + q) < gEB n := by
    have h3 := Nat.mul_le_mul_right (gBS n) (show p * gN2 n + q + 1 ≤ gS n from he)
    rw [add_mul, one_mul] at h3
    unfold mA; omega
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hwB : w ≤ B := hz.hw
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by rw [hgB]; omega)
    omega
  have e5 : 256 * B ≤ B * B := Nat.mul_le_mul_right _ e4
  have e6 : B ^ 2 = B * B := by ring
  have hRN2 : s.reg RN2 = gN2 n := h.RN2
  have hRMst : s.reg RMst = gBS n := h.pMst
  have hRMb : s.reg RMb = gRC n + gS n * gBS n + 4 * gLg n := h.pMb
  have hMA : ∀ q, Scr (tb + 64) 8 q → MA0 tb q := fun q hq => Or.inr hq
  refine Terminates.seq' (T_mul L hL hT (M := MA0 tb) hMA (lc tb 21) (lc tb ki) RN2 (Or.inl rfl)
    (lc_nscr hT (by norm_num)) (lc_nscr hT hki) (rg_nscr hT (by norm_num)) s h.R h.H
    (hz.mul_ok (by rw [hp]; omega) (by rw [hRN2]; omega)))
    (fun s1 hs1 => ?_) (B₂ := 20 * (w + 2) + 2) (by omega)
  obtain ⟨h1v, h1⟩ := hs1
  rw [hp, hRN2] at h1v
  have h1q : s1.reg (lc tb kj) = q := by rw [h1.reg (nMA0_lc hT hkj hkj'), hq]
  refine T_op_seq (B := 20 * (w + 2) + 1) ?_ |>.mono (fun _ h => h) (by omega)
  have hv2 : s1.reg (lc tb 21) + s1.reg (lc tb kj) = p * gN2 n + q := by rw [h1v, h1q]
  rw [sem_add s1 (lc tb 21) (lc tb kj) (by rw [hv2]; omega)]
  set s2 := setReg s1 (lc tb 21) (s1.reg (lc tb 21) + s1.reg (lc tb kj)) with hs2
  have h12 : SP x w (MA0 tb) s1 s2 := SP.set h1.2.2.2.1 h1.2.2.2.2 (Or.inl rfl) (by rw [hv2]; omega)
  have h2v : s2.reg (lc tb 21) = p * gN2 n + q := by rw [hs2, setReg_reg_self, hv2]
  have h02 := h1.trans h12
  have h2m : s2.reg RMst = gBS n := by rw [h02.reg (q := RMst) (nMA0_rg hT (by norm_num)), hRMst]
  refine Terminates.seq' (T_mul L hL hT (M := MA0 tb) hMA (lc tb 21) (lc tb 21) RMst (Or.inl rfl)
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s2
    h02.2.2.2.1 h02.2.2.2.2 (hz.mul_ok (by rw [h2v]; omega) (by rw [h2m]; omega)))
    (fun s3 hs3 => ?_) (B₂ := 1) (by omega)
  obtain ⟨h3v, h23⟩ := hs3
  rw [h2v, h2m] at h3v
  have h03 := h02.trans h23
  have h3b : s3.reg RMb = gRC n + gS n * gBS n + 4 * gLg n := by
    rw [h03.reg (q := RMb) (nMA0_rg hT (by norm_num)), hRMb]
  have hv4 : s3.reg (lc tb 21) + s3.reg RMb = mA n (p * gN2 n + q) := by
    rw [h3v, h3b]; unfold mA; ring
  refine T_op ?_
  rw [sem_add s3 (lc tb 21) RMb (by rw [hv4]; omega)]
  refine ⟨by rw [setReg_reg_self, hv4], h03.trans ?_⟩
  exact SP.set h03.2.2.2.1 h03.2.2.2.2 (Or.inl rfl) (by rw [hv4]; omega)
theorem adjF {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s)
    (ri rj out t : Reg) (hloc : ∀ q ∈ [ri, rj, out, t], 64 ≤ q.val ∧ q.val < tb + 64)
    (hot : out ≠ t) (hor : out ≠ ri) (hoj : out ≠ rj) (hti : t ≠ ri) (htj : t ≠ rj) :
    Terminates x w (adjP L ri rj out t (tb + 64)) s
      (fun s' => s'.reg out = (if adjX x n d (s.reg ri) (s.reg rj) then 1 else 0) ∧
        SP x w (fun q => q = out ∨ q = t ∨ Scr (tb + 64) 8 q) s s')
      (Bb x.length s.cat.length w n ^ 3) := by
  have hT := h.hT
  have hz := h.sz
  have hLC := hz.hLC
  have hcl := hz.le_base
  have hBg := hz.Bb_ge
  have hB16 := hz.b16
  have hbig : 4 * (x.length + 2) * (x.length + 2) < 2 ^ w := by
    apply hz.lt_w
    have hLC' := hz.hLC
    have h0 := Nat.zero_le (2 ^ gB n)
    have hT' : x.length + 2 ≤ 2 ^ gB n + s.cat.length + gK n + 16 := by omega
    have h4 : 16 ≤ 2 ^ gB n + s.cat.length + gK n + 16 := by omega
    generalize 2 ^ gB n + s.cat.length + gK n + 16 = T at *
    calc 4 * (x.length + 2) * (x.length + 2) ≤ T * T * T := by
          have := Nat.mul_le_mul hT' hT'
          nlinarith
      _ = T ^ 3 := by ring
      _ ≤ T ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hw1 : 1 ≤ w := by have := hz.b_lt_w; omega
  refine (adjP_spec L hL n d ri rj out t (tb + 64) s (by have := hT.1; omega)
    (by have := hT.le; show tb + 64 + 8 ≤ 512; omega) hloc hot hor hoj hti htj h.R h.H hw1 h.RN h.pDim
    h.hS.2.1 hbig).mono ?_ ?_
  · rintro s' ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3)
    have : 20 * (w + 2) + 10 * (2 * x.length + 6) + 20 ≤ 256 * Bb x.length s.cat.length w n := by
      omega
    generalize Bb x.length s.cat.length w n ^ 3 = B3 at *
    generalize Bb x.length s.cat.length w n ^ 2 = B2 at *; simp only [pow_one] at *; omega
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem MA0_MFo {tb : ℕ} (hT : TB tb) (q : Reg) (h : MA0 tb q) : MFo tb q := by
  rcases h with e | e
  · exact e ▸ MFo_lc hT (by norm_num) (by norm_num)
  · exact MFo_cb (by norm_num) q e
section
variable (L : LibOps) (hL : LibOK L)
include hL
theorem fobody2_spec {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {a b : ℕ}
    (ha : s.reg (lc tb 17) = a) (hb : s.reg (lc tb 18) = b) (hab : a < b) (hbn : b < n + d) :
    Terminates x w (fobody2 L tb) s
      (fun s' => FC x w n d tb s' ∧ SPO x w (MFo tb) s s' ∧
        s'.out = s.out ++ [decide (adjX x n d a b = true ∧ kkM n s.cat a b = true)])
      (Bb x.length s.cat.length w n ^ 4) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hcat := h.cat_ge
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hE := gEB_eq n
  have hgB : gB n = 8 * gLg n := rfl
  have hzb := hz.hb
  have hbw' := hz.b_lt_w
  have hN2 := h.N2
  have hS1 : 1 ≤ gS n := by have := h.n1; unfold gS gN2; nlinarith
  have hBS1 : 1 ≤ gBS n := by
    have : 8 ≤ gB n := by unfold gB; omega
    omega
  have he : a * gN2 n + b < gS n := by unfold gS; exact p2_pair_lt (by omega) (by omega)
  have hmA : mA n (a * gN2 n + b) < gEB n := by
    have h3 := Nat.mul_le_mul_right (gBS n) (show a * gN2 n + b + 1 ≤ gS n from he)
    rw [add_mul, one_mul] at h3
    unfold mA; omega
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hCB : C ≤ B := hz.hC
  have hwB : w ≤ B := hz.hw
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by rw [hgB]; omega)
    omega
  have hp2 : 16 * B ^ 2 ≤ B ^ 3 := pow_step hB16 2 (l := 3)
  have hp3 : 16 * B ^ 3 ≤ B ^ 4 := pow_step hB16 3 (l := 4)
  have e5 : 256 * B ≤ B * B := Nat.mul_le_mul_right _ e4
  have e6 : B ^ 2 = B * B := by ring
  have hloc : ∀ m, m < 64 → 64 ≤ (lc tb m).val ∧ (lc tb m).val < tb + 64 := fun m hm =>
    ⟨lc_ge hT hm, lc_lt hT hm⟩
  unfold fobody2
  refine Terminates.seq' (adjF L hL h (lc tb 17) (lc tb 18) (lc tb 11) (lc tb 12)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl) <;> exact hloc _ (by norm_num))
    (lc_ne hT) (lc_ne hT) (lc_ne hT) (lc_ne hT) (lc_ne hT)) (fun s1 hs1 => ?_)
    (B₂ := B ^ 3) (by show B ^ 3 + B ^ 3 ≤ B ^ 4; omega)
  obtain ⟨h1v, h1⟩ := hs1
  rw [ha, hb] at h1v
  have h1' : SP x w (MFo tb) s s1 := h1.mono (fun q hq => by
    rcases hq with rfl | rfl | hq
    · exact MFo_lc hT (by norm_num) (by norm_num)
    · exact MFo_lc hT (by norm_num) (by norm_num)
    · exact MFo_cb (by norm_num) q hq)
  have hc1 : FC x w n d tb s1 := h.gk (h1'.gk.mono MFo_MF)
  have hn17 : ¬ (lc tb 17 = lc tb 11 ∨ lc tb 17 = lc tb 12 ∨ Scr (tb + 64) 8 (lc tb 17)) := by
    rintro (e | e | e)
    · exact absurd e (lc_ne hT)
    · exact absurd e (lc_ne hT)
    · exact lc_nscr hT (by norm_num) e
  have hn18 : ¬ (lc tb 18 = lc tb 11 ∨ lc tb 18 = lc tb 12 ∨ Scr (tb + 64) 8 (lc tb 18)) := by
    rintro (e | e | e)
    · exact absurd e (lc_ne hT)
    · exact absurd e (lc_ne hT)
    · exact lc_nscr hT (by norm_num) e
  have h1a : s1.reg (lc tb 17) = a := by rw [h1.reg hn17, ha]
  have h1b : s1.reg (lc tb 18) = b := by rw [h1.reg hn18, hb]
  have h1c : s1.cat = s.cat := h1.2.1
  have h1o : s1.out = s.out := h1.2.2.1
  refine Terminates.ite' (B := B ^ 3 - 1) (fun hc2 => ?_) (fun hc2 => ?_) (by omega)
  · simp only [eval_zero, h1v, beq_iff_eq] at hc2
    have hadj : adjX x n d a b = false := by
      by_contra hne; simp only [Bool.not_eq_false] at hne; rw [if_pos hne] at hc2
      exact absurd hc2 (by norm_num)
    refine (T_emit false hc1.R hc1.H (MFo tb)).mono ?_ (by omega)
    rintro s2 ⟨h2, h2o⟩
    exact ⟨hc1.gk (h2.gk.mono MFo_MF), h1'.spo.trans h2, by rw [h2o, h1o]; simp [hadj]⟩
  · simp only [eval_zero, h1v, beq_eq_false_iff_ne, ne_eq] at hc2
    have hadj : adjX x n d a b = true := by
      by_contra hne; simp only [Bool.not_eq_true] at hne; rw [hne] at hc2; exact hc2 (by simp)
    refine Terminates.seq' (f2AddrG_spec L hL hc1 17 18 (by norm_num) (by norm_num) (by norm_num)
      h1a h1b (by omega) (by omega)) (fun s2 hs2 => ?_) (B₂ := 10 * (C + C + 3) + 2)
      (by rw [h1c]; show B ^ 2 + (10 * (C + C + 3) + 2) ≤ B ^ 3 - 1; omega)
    obtain ⟨h2v, h2⟩ := hs2
    have h2' : SP x w (MFo tb) s1 s2 := h2.mono (MA0_MFo hT)
    have hc2' : FC x w n d tb s2 := hc1.gk (h2'.gk.mono MFo_MF)
    have h2c : s2.cat = s.cat := h2.2.1.trans h1c
    have h2one : s2.reg (lc tb 23) = 1 := hc2'.one
    refine Terminates.seq' (T_readBits L hL hT (M := fun q => q = lc tb 22 ∨ Scr (tb + 64) 8 q)
      (fun q hq => Or.inr hq) (lc tb 22) (lc tb 21) (lc tb 23) (Or.inl rfl) (lc_nscr hT (by norm_num))
      (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) s2 hc2'.R hc2'.H (by rw [h2one]; omega)
      (by rw [h2v, h2one, h2c]; omega)) (fun s3 hs3 => ?_) (B₂ := 2) ?_
    rotate_left
    · have := hc2'.H.2
      rw [h2c] at this
      rw [h2v, h2one]
      omega
    obtain ⟨h3v, h3⟩ := hs3
    rw [h2v, h2one, h2c, p2_bitsVal_one] at h3v
    have h3' : SP x w (MFo tb) s2 s3 := h3.mono (fun q hq => by
      rcases hq with rfl | hq
      · exact MFo_lc hT (by norm_num) (by norm_num)
      · exact MFo_cb (by norm_num) q hq)
    have hc3 : FC x w n d tb s3 := hc2'.gk (h3'.gk.mono MFo_MF)
    have h03 : SPO x w (MFo tb) s s3 := (h1'.trans (h2'.trans h3')).spo
    have h3o : s3.out = s.out := by rw [h3.2.2.1, h2.2.2.1, h1o]
    refine Terminates.ite' (B := 1) (fun hc3' => ?_) (fun hc3' => ?_) le_rfl
    · simp only [eval_zero, h3v, beq_iff_eq] at hc3'
      have hk : kkM n s.cat a b = false := by
        unfold kkM
        by_contra hne; simp only [Bool.not_eq_false] at hne; rw [if_pos hne] at hc3'
        exact absurd hc3' (by norm_num)
      refine (T_emit false hc3.R hc3.H (MFo tb)).mono ?_ le_rfl
      rintro s4 ⟨h4, h4o⟩
      exact ⟨hc3.gk (h4.gk.mono MFo_MF), h03.trans h4, by rw [h4o, h3o]; simp [hk]⟩
    · simp only [eval_zero, h3v, beq_eq_false_iff_ne, ne_eq] at hc3'
      have hk : kkM n s.cat a b = true := by
        unfold kkM
        by_contra hne; simp only [Bool.not_eq_true] at hne; rw [hne] at hc3'; exact hc3' (by simp)
      refine (T_emit true hc3.R hc3.H (MFo tb)).mono ?_ le_rfl
      rintro s4 ⟨h4, h4o⟩
      exact ⟨hc3.gk (h4.gk.mono MFo_MF), h03.trans h4, by rw [h4o, h3o]; simp [hadj, hk]⟩
theorem fobody_spec {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {k l : ℕ}
    (hk : s.reg (lc tb 4) = k) (hl : s.reg (lc tb 5) = l) (hkn : k < n) (hln : l < n) :
    Terminates x w (fobody L tb) s
      (fun s' => FC x w n d tb s' ∧ SPO x w (MFo tb) s s' ∧ s'.out = s.out ++ [fBit x n d s.cat k l])
      (Bb x.length s.cat.length w n ^ 5) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  set B := Bb x.length s.cat.length w n with hB
  have hp4 : 16 * B ^ 4 ≤ B ^ 5 := pow_step hB16 4 (l := 5)
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ (by omega)
  unfold fobody
  refine Terminates.seq' (M := fun s1 => SP x w (MFo tb) s s1 ∧ s1.reg (lc tb 17) = min k l ∧
      s1.reg (lc tb 18) = max k l)
    (B₁ := 3) (B₂ := B ^ 4 + 1)
    (Terminates.ite' (B := 2) (fun hc1 => ?_) (fun hc1 => ?_) le_rfl) (fun s1 hs1 => ?_) (by omega)
  · simp only [eval_lt, decide_eq_true_eq, hk, hl] at hc1
    refine (T_mov2F hT h.R h.H (lc tb 4) (lc tb 5) (lc_ne hT)).mono ?_ le_rfl
    rintro s1 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, hk, min_eq_left hc1.le], by rw [h3, hl, max_eq_right hc1.le]⟩
  · simp only [eval_lt, decide_eq_false_iff_not, not_lt, hk, hl] at hc1
    refine (T_mov2F hT h.R h.H (lc tb 5) (lc tb 4) (lc_ne hT)).mono ?_ le_rfl
    rintro s1 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, hl, min_eq_right hc1], by rw [h3, hk, max_eq_left hc1]⟩
  obtain ⟨h1, h1p, h1q⟩ := hs1
  have hc1 : FC x w n d tb s1 := h.gk (h1.gk.mono MFo_MF)
  have h1c : s1.cat = s.cat := h1.2.1
  have h1o : s1.out = s.out := h1.2.2.1
  refine Terminates.ite' (B := B ^ 4) (fun hc2 => ?_) (fun hc2 => ?_) le_rfl
  · simp only [eval_lt, decide_eq_true_eq, h1p, h1q] at hc2
    refine (fobody2_spec L hL hc1 h1p h1q hc2 (by have := max_lt hkn hln; omega)).mono ?_
      (le_of_eq (by rw [h1c]))
    rintro s2 ⟨h2c, h2, h2o⟩
    refine ⟨h2c, h1.spo.trans h2, ?_⟩
    rw [h2o, h1o, h1c]
    unfold fBit
    simp only [hc2, true_and]
  · simp only [eval_lt, decide_eq_false_iff_not, not_lt, h1p, h1q] at hc2
    refine (T_emit false hc1.R hc1.H (MFo tb)).mono ?_ (by omega)
    rintro s2 ⟨h2, h2o⟩
    refine ⟨hc1.gk (h2.gk.mono MFo_MF), h1.spo.trans h2, ?_⟩
    rw [h2o, h1o]
    unfold fBit
    have : ¬ (min k l < max k l) := by omega
    simp [this]
theorem f2Out_spec {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) :
    Terminates x w (f2Out L tb) s
      (fun s' => FC x w n d tb s' ∧ SPO x w (MF tb) s s' ∧
        s'.out = s.out ++ (vertexPairs n).map (fun ij => fBit x n d s.cat ij.1.val ij.2.val))
      (Bb x.length s.cat.length w n ^ 8) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hzb := hz.hb
  have hzN := hz.hN2
  have hbw := hz.base_lt_w
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hn1 : n + 1 ≤ B := by unfold gN2 at hzN; omega
  have hnw : n < 2 ^ w := by unfold gN2 at hzN; omega
  have hIs : ∀ (r : Reg), MF tb r → ∀ (s' : St NR) v, v ≤ n →
      (FC x w n d tb s' ∧ SPO x w (MF tb) s s') →
        (FC x w n d tb (setReg s' r v) ∧ SPO x w (MF tb) s (setReg s' r v)) := by
    rintro r hr s' v hv ⟨j1, j2⟩
    have hset : SP x w (MF tb) s' (setReg s' r v) := SP.set j1.R j1.H hr (by omega)
    exact ⟨j1.gk hset.gk, j2.trans hset.spo⟩
  unfold f2Out
  refine (emitLoop (i := lc tb 4) (j := lc tb 5) (ni := RN) (nj := RN)
    (fun s' => FC x w n d tb s' ∧ SPO x w (MF tb) s s') n (B ^ 5)
    (fun k l => fBit x n d s.cat k l) hnw (lc_ne hT)
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (hIs _ (MF_lc hT (by norm_num) (by norm_num))) (hIs _ (MF_lc hT (by norm_num) (by norm_num)))
    (fun k l s' hk hl hI hi hj hni hnj => ?_) s ⟨h, ⟨Kp.refl _ _, rfl, h.R, h.H⟩⟩ h.RN h.RN).mono ?_ ?_
  · obtain ⟨j1, j2⟩ := hI
    refine (fobody_spec L hL j1 hi hj hk hl).mono (fun s5 hs5 => ?_)
      (le_of_eq (by rw [show s'.cat.length = C by rw [j2.2.1]]))
    obtain ⟨g1, g2, g3⟩ := hs5
    refine ⟨⟨g1, j2.trans (g2.mono MFo_MF)⟩, by rw [g3, j2.2.1], ?_, ?_, g1.RN, g1.RN⟩
    · rw [g2.reg (nMFo_lc hT (by norm_num)), hi]
    · rw [g2.reg (nMFo_lc hT (by norm_num)), hj]
  · rintro s' ⟨⟨j1, j2⟩, j3, -, -⟩
    exact ⟨j1, j2, j3⟩
  · have g1 : (n + 1) * (B ^ 5 + 2) ≤ B * (B ^ 5 + 2) := Nat.mul_le_mul_right _ hn1
    have g2 : (n + 1) * ((n + 1) * (B ^ 5 + 2) + 3) ≤ B * (B * (B ^ 5 + 2) + 3) :=
      Nat.mul_le_mul hn1 (by omega)
    have g3 : B * (B * (B ^ 5 + 2) + 3) = B ^ 7 + 2 * (B * B) + 3 * B := by ring
    have g4 : B * B ≤ B ^ 7 := by
      have : B ^ 2 ≤ B ^ 7 := Bb_pow_mono hz (by norm_num)
      rw [show B ^ 2 = B * B by ring] at this; exact this
    have g5 : 16 * B ^ 7 ≤ B ^ 8 := pow_step hB16 7 (l := 8)
    have g6 : B ≤ B * B := Nat.le_mul_of_pos_left _ (by omega)
    omega
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def f2Prog (L : LibOps) (I : ImpOps) (tb : ℕ) : Prog NR :=
  .seq (f2Setup L tb) (.seq (f2Init L tb) (.seq (f2Loop L I tb) (f2Out L tb)))
theorem f2_bits (hSR : SelfRedCorrect) {n d : ℕ} {G : SimpleGraph (Fin n)} (hx : x = graphBits G)
    (hPMd : ∃ S, IsPMPairs (dummyG G d) S) (c : List Bool)
    (hloop : kG G d (kkM n c) = srRun (dummyG G d)) :
    ∃ S, IsPMPairs (dummyG G d) S ∧
      (vertexPairs n).map (fun ij => fBit x n d c ij.1.val ij.2.val) = p2Bits n d S := by
  refine ⟨fun p q => p < q ∧ (srRun (dummyG G d)).Adj p q, hSR _ hPMd, ?_⟩
  refine (p2Bits_eq n d _ (fBit x n d c) (fun i j hi hj => ?_)).symm
  show fBit x n d c i j = true ↔
    ((⟨i, by omega⟩ : Fin (n + d)) < ⟨j, by omega⟩ ∧ (srRun (dummyG G d)).Adj ⟨i, by omega⟩ ⟨j, by omega⟩) ∨
    ((⟨j, by omega⟩ : Fin (n + d)) < ⟨i, by omega⟩ ∧ (srRun (dummyG G d)).Adj ⟨j, by omega⟩ ⟨i, by omega⟩)
  rw [← hloop]
  unfold fBit
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [min_eq_left hij.le, max_eq_right hij.le, kG_adj_lt G _ i j hij (by omega), ← hx]
    simp only [decide_eq_true_eq, Fin.mk_lt_mk]
    constructor
    · intro h'; exact Or.inl h'
    · rintro (h' | ⟨h', -⟩)
      · exact h'
      · exact absurd h' (by omega)
  · simp
  · rw [min_eq_right hij.le, max_eq_left hij.le, kG_adj_lt G _ j i hij (by omega), ← hx]
    simp only [decide_eq_true_eq, Fin.mk_lt_mk]
    constructor
    · intro h'; exact Or.inr h'
    · rintro (⟨h', -⟩ | h')
      · exact absurd h' (by omega)
      · exact h'
section
variable (L : LibOps) (hL : LibOK L) (E : EngOps) (I : ImpOps) (hI : ImpOK E I)
include hL hI
theorem f2_spec (hTN : TwoNuEqIffPM) (hSR : SelfRedCorrect) {n d tb : ℕ} {G : SimpleGraph (Fin n)}
    (hx : x = graphBits G) (hPMd : ∃ S, IsPMPairs (dummyG G d) S) {s : St NR} (hT : TB tb)
    (hS : StdPre x w n s) (hdn : d ≤ n)
    (hD : s.reg RDim = n + d) (hDd : s.reg RDd = d) (hPe : s.reg RPe = 0) (hPy : s.reg RPy = 0)
    (hZf : s.reg RZf = 0) :
    Terminates x w (f2Prog L I tb) s
      (fun s' => FC x w n d tb s' ∧ GK x w (MSU tb) s s' ∧ FreeOK n s.cat s'.cat ∧
        ∃ S, IsPMPairs (dummyG G d) S ∧ s'.out = s.out ++ p2Bits n d S)
      (Bb x.length s.cat.length w n ^ 37) := by
  have hz := stdpre_sz hS
  have hB16 := hz.b16
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have e3 : B ^ 3 ≤ B ^ 36 := Bb_pow_mono hz (by norm_num)
  have e8 : B ^ 8 ≤ B ^ 36 := Bb_pow_mono hz (by norm_num)
  have e37 : 16 * B ^ 36 ≤ B ^ 37 := pow_step hB16 36 (l := 37)
  unfold f2Prog
  refine Terminates.seq' (f2Setup_spec L hL hT hS hdn hD hDd hPe hPy hZf) (fun s1 hs1 => ?_)
    (B₂ := B ^ 3 + B ^ 36 + B ^ 8) (by show B ^ 3 + (B ^ 3 + B ^ 36 + B ^ 8) ≤ B ^ 37; omega)
  obtain ⟨hc1, h1⟩ := hs1
  have h1c : s1.cat = s.cat := h1.2.1
  refine Terminates.seq' (f2Init_spec L hL hc1) (fun s2 hs2 => ?_) (B₂ := B ^ 36 + B ^ 8)
    (by rw [h1c]; show B ^ 3 + (B ^ 36 + B ^ 8) ≤ B ^ 3 + B ^ 36 + B ^ 8; omega)
  obtain ⟨hc2, h12, hf2, ho2, hm2⟩ := hs2
  have hl2 : s2.cat.length = C := by rw [h12.2.1, h1c]
  have hN2 := hc2.N2
  refine Terminates.seq' (f2Loop_spec L hL E I hI hTN hx hc2 (fun a b hab hb => ?_))
    (fun s3 hs3 => ?_) (B₂ := B ^ 8) (by rw [hl2])
  · exact hm2 _ (by unfold gS; exact p2_pair_lt (by omega) (by omega))
  obtain ⟨hc3, h23, hf3, ho3, hk3⟩ := hs3
  have hl3 : s3.cat.length = C := by rw [h23.2.1, hl2]
  refine (f2Out_spec L hL hc3).mono (fun s4 hs4 => ?_) (le_of_eq (by rw [hl3]))
  obtain ⟨hc4, h34, ho4⟩ := hs4
  obtain ⟨S, hS', hbits⟩ := f2_bits hSR hx hPMd s3.cat hk3
  refine ⟨hc4, ((h1.gk.trans (h12.mono MF_MSU)).trans (h23.mono MF_MSU)).trans
    (h34.gk.mono MF_MSU), ?_, S, hS', ?_⟩
  · rw [h34.2.1, ← h1c]
    exact hf2.trans hf3
  · rw [ho4, ho3, ho2, h1.2.2.1, hbits]
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
def DC (x : List Bool) (n d : ℕ) (a : Src) (c0 c : List Bool) (k m : ℕ) : Prop :=
  c.length = c0.length ∧ (∀ i, (i < blkA n k ∨ blkA n m ≤ i) → c.getD i false = c0.getD i false) ∧
  ∀ r, k ≤ r → r < m → ∃ i0 j0, i0 < j0 ∧ j0 < n + d ∧
    CompOK n c0 c (blkA n r) (i0 * gN2 n + j0) ∧ ThrAt x c0 n d a (blkA n r) i0 j0
theorem blkA_succ (n r : ℕ) : blkA n (r + 1) = blkA n r + gBS n := by unfold blkA; ring
theorem blkA_mono (n : ℕ) {r r' : ℕ} (h : r ≤ r') : blkA n r ≤ blkA n r' := by
  unfold blkA; have := Nat.mul_le_mul_right (gBS n) h; omega
theorem blkA_le (n : ℕ) {r r' : ℕ} (h : r < r') : blkA n r + gBS n ≤ blkA n r' := by
  rw [← blkA_succ]; exact blkA_mono n h
theorem blkA_top (n : ℕ) : blkA n (2 * gS n) = gEB n := by unfold blkA gEB gRC; ring
theorem p2_bitsVal_congr (c c' : List Bool) (a len : ℕ)
    (h : ∀ i, i < len → c.getD (a + i) false = c'.getD (a + i) false) :
    bitsVal c a len = bitsVal c' a len := by
  unfold bitsVal
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.1 hi)])
theorem slot_fit {n e : ℕ} (he : e < gS n) : e * gB n + gB n ≤ gBS n := by
  have := Nat.mul_le_mul_right (gB n) (show e + 1 ≤ gS n from he)
  rw [add_mul, one_mul] at this
  rw [gBS_eq]; exact this
theorem lg_le_gB (n : ℕ) : gLg n ≤ gB n := by unfold gB; omega
theorem gB_le_gBS' {n : ℕ} (h : 1 ≤ gS n) : gB n ≤ gBS n := by
  rw [gBS_eq]; exact Nat.le_mul_of_pos_left _ h
theorem CompOK.congr {n : ℕ} {c0 c c0' c' : List Bool} {a e : ℕ} (h : CompOK n c0 c a e)
    (he1 : 1 ≤ e) (heS : e < gS n)
    (h0 : ∀ i, a ≤ i → i < a + gBS n → c0'.getD i false = c0.getD i false)
    (h1 : ∀ i, (a ≤ i ∧ i < a + gLg n) ∨ (a + gB n ≤ i ∧ i < a + gBS n) →
      c'.getD i false = c.getD i false) :
    CompOK n c0' c' a e := by
  have hfit := slot_fit heS
  have hle := lg_le_gB n
  have hb1 : gB n ≤ e * gB n := Nat.le_mul_of_pos_left _ he1
  have hBS : gB n ≤ gBS n := by have := Nat.zero_le (e * gB n); omega
  refine ⟨?_, fun t ht => ?_, fun i hi1 hi2 hi3 => ?_⟩
  · rw [← h.hdr]
    exact p2_bitsVal_congr _ _ _ _ (fun i hi => h1 _ (Or.inl ⟨by omega, by omega⟩))
  · rw [h1 _ (Or.inr ⟨by omega, by omega⟩), h.slot t ht, h0 _ (by omega) (by omega)]
  · rw [h1 _ (Or.inr ⟨hi1, hi2⟩), h.rest i hi1 hi2 hi3, h0 _ (by omega) (by omega)]
variable {x : List Bool}
theorem DC_init (n d : ℕ) (a : Src) (c0 : List Bool) : DC x n d a c0 c0 0 0 :=
  ⟨rfl, fun _ _ => rfl, fun r h1 h2 => absurd h2 (by omega)⟩
theorem DC_comp {n d : ℕ} {a : Src} {c0 c : List Bool} {m : ℕ} (h : DC x n d a c0 c 0 m)
    (hm : m < 2 * gS n) (hlen : gEB n ≤ c0.length) (hN2 : n + d ≤ gN2 n) {i0 j0 : ℕ}
    (hij : i0 < j0) (hj : j0 < n + d) (hthr : ThrAt x c0 n d a (blkA n m) i0 j0) :
    DC x n d a c0 (comp n c (blkA n m) (i0 * gN2 n + j0)) 0 (m + 1) := by
  have he1 : 1 ≤ i0 * gN2 n + j0 := by omega
  have heS : i0 * gN2 n + j0 < gS n := by unfold gS; exact idx_lt' (by omega) (by omega)
  have hm1 := blkA_mono n (show m + 1 ≤ 2 * gS n by omega)
  rw [blkA_top, blkA_succ] at hm1
  have hlg := lg_big n
  have h4 : gS n = 4 * n * n := by unfold gS gN2; ring
  have heL : i0 * gN2 n + j0 < 2 ^ gLg n := by omega
  have hLB := lg_le_gB n
  have hBB := gB_le_gBS' (n := n) (by omega)
  obtain ⟨hco, hl', hout⟩ := comp_ok (c := c) (a := blkA n m) he1 heS (by rw [h.1]; omega) heL
    (lg_le_gB n)
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  refine ⟨by rw [hl', h.1], fun i hi => ?_, fun r _ hr => ?_⟩
  · rw [blkA_succ] at hi
    rcases hi with hi | hi
    · rw [hout i (Or.inl (by have := blkA_mono n (Nat.zero_le m); omega)), h.2.1 i (Or.inl hi)]
    · rw [hout i (Or.inr hi), h.2.1 i (Or.inr (by omega))]
  · by_cases hrm : r = m
    · subst hrm
      refine ⟨i0, j0, hij, hj, hco.congr he1 heS (fun i hi1 _ => (h.2.1 i (Or.inr hi1)).symm)
        (fun _ _ => rfl), hthr⟩
    · obtain ⟨p0, q0, hpq, hq, hc, ht⟩ := h.2.2 r (Nat.zero_le r) (by omega)
      have hrb := blkA_le n (show r < m by omega)
      refine ⟨p0, q0, hpq, hq, hc.congr (by omega) (by unfold gS; exact idx_lt' (by omega) (by omega))
        (fun _ _ _ => rfl) (fun i hi => hout i (Or.inl (by omega))), ht⟩
theorem not_fw {n r i : ℕ} (hr : r < 2 * gS n) (h1 : blkA n r ≤ i) (h2 : i < blkA n r + gBS n)
    (h3 : i < blkA n r + 4 * gLg n ∨ blkA n r + 8 * gLg n ≤ i) : ¬ InFW n i := by
  rintro ⟨r', hr', hi1, hi2⟩
  have hgb : 8 * gLg n ≤ gBS n := by
    have : gB n ≤ gBS n := by
      rw [gBS_eq]; have : 1 ≤ gS n := by omega
      exact Nat.le_mul_of_pos_left _ this
    unfold gB at this; omega
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · have := blkA_le n hlt; omega
  · omega
  · have := blkA_le n hgt; omega
theorem not_fw_out {n i : ℕ} (h : i < gRC n ∨ gEB n ≤ i) : ¬ InFW n i := by
  rintro ⟨r', hr', hi1, hi2⟩
  have h0 := blkA_mono n (Nat.zero_le r')
  have h1 := blkA_le n hr'
  rw [blkA_top] at h1
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  have hgb : 8 * gLg n ≤ gBS n := by
    have : gB n ≤ gBS n := by
      rw [gBS_eq]; have : 1 ≤ gS n := by omega
      exact Nat.le_mul_of_pos_left _ this
    unfold gB at this; omega
  omega
theorem DC_free {n d : ℕ} {a : Src} {c0 c c' : List Bool} (h : DC x n d a c0 c 0 (2 * gS n))
    (hf : FreeOK n c c') (hN2 : n + d ≤ gN2 n) : DC x n d a c0 c' 0 (2 * gS n) := by
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  have hLB := lg_le_gB n
  have hl := lg_pos n
  have hgB : gB n = 8 * gLg n := rfl
  refine ⟨hf.1.trans h.1, fun i hi => ?_, fun r _ hr => ?_⟩
  · have hi' : i < gRC n ∨ gEB n ≤ i := by rw [← hb0, ← blkA_top]; exact hi
    rw [hf.2 i (not_fw_out hi')]
    exact h.2.1 i hi
  · obtain ⟨p0, q0, hpq, hq, hc, ht⟩ := h.2.2 r (Nat.zero_le r) hr
    have hBB := gB_le_gBS' (n := n) (by omega)
    refine ⟨p0, q0, hpq, hq, hc.congr (by omega) (by unfold gS; exact idx_lt' (by omega) (by omega))
      (fun _ _ _ => rfl) (fun i hi => hf.2 i ?_), ht⟩
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
    · exact not_fw hr hi1 (by omega) (Or.inl (by omega))
    · exact not_fw hr (by omega) hi2 (Or.inr (by omega))
theorem DC_decomp {n d : ℕ} {a : Src} {c0 c : List Bool} {k m : ℕ} (h : DC x n d a c0 c k m)
    (hkm : k < m) (hm : m ≤ 2 * gS n) (hlen : gEB n ≤ c0.length) (hN2 : n + d ≤ gN2 n)
    {i0 j0 : ℕ} (hij : i0 < j0) (hj : j0 < n + d) (hco : CompOK n c0 c (blkA n k) (i0 * gN2 n + j0)) :
    DC x n d a c0 (decomp n c (blkA n k) (i0 * gN2 n + j0)
      (bitsVal c0 (blkA n k + (i0 * gN2 n + j0) * gB n) (gB n))) (k + 1) m := by
  have he1 : 1 ≤ i0 * gN2 n + j0 := by omega
  have heS : i0 * gN2 n + j0 < gS n := by unfold gS; exact idx_lt' (by omega) (by omega)
  have hm1 := blkA_mono n (show k + 1 ≤ 2 * gS n by omega)
  rw [blkA_top, blkA_succ] at hm1
  have hLB := lg_le_gB n
  have hBB := gB_le_gBS' (n := n) (by omega)
  obtain ⟨hl', hget⟩ := decomp_ok hco he1 heS (by rw [h.1]; omega) h.1
  refine ⟨by rw [hl', h.1], fun i hi => ?_, fun r hr1 hr2 => ?_⟩
  · rw [hget i]
    split_ifs with hin
    · rfl
    · rw [blkA_succ] at hi
      exact h.2.1 i (by have := blkA_mono n hkm.le; omega)
  · obtain ⟨p0, q0, hpq, hq, hc, ht⟩ := h.2.2 r (by omega) hr2
    have hrb := blkA_le n (show k < r by omega)
    refine ⟨p0, q0, hpq, hq, hc.congr (by omega) (by unfold gS; exact idx_lt' (by omega) (by omega))
      (fun _ _ _ => rfl) (fun i hi => ?_), ht⟩
    rw [hget i, if_neg (by omega)]
theorem DC_done {n d : ℕ} {a : Src} {c0 c : List Bool} {m : ℕ} (h : DC x n d a c0 c m m) : c = c0 := by
  apply List.ext_getElem h.1
  intro i h1 h2
  have := h.2.1 i (by omega)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool}
theorem p2_hdiag {n d : ℕ} {G : SimpleGraph (Fin n)} (hx : x = graphBits G) :
    ∀ p, p < n + d → adjX x n d p p = false := by
  intro p hp
  subst hx
  rw [P1x.adjX_graphBits G d p p hp hp]
  simp only [decide_eq_false_iff_not]
  exact dummyAdj_irrefl G d _
theorem wV_pA (c : List Bool) (n d : ℕ) (a : Src) (wb i j : ℕ) :
    wV c (gN2 n) (pA n d a wb) i j = bitsVal c (wb + (i * gN2 n + j) * gB n) (gB n) := rfl
theorem thr_to_c0 {n d : ℕ} {a : Src} (ha : AOK n a) (hdn : d ≤ n)
    (hdiag : ∀ p, p < n + d → adjX x n d p p = false) {c0 c : List Bool} {m : ℕ}
    (h : DC x n d a c0 c 0 m) (hN2 : n + d ≤ gN2 n) {i0 j0 : ℕ} (hj : j0 < n + d)
    (ht : ThrAt x c n d a (blkA n m) i0 j0) : ThrAt x c0 n d a (blkA n m) i0 j0 := by
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  have hsrc : ∀ t, t < gRC n → c.getD t false = c0.getD t false :=
    fun t ht => h.2.1 t (Or.inl (by rw [hb0]; exact ht))
  have hw : ∀ f, f < gS n → f ≠ 0 → f ≠ i0 * gN2 n + j0 →
      bitsVal c (blkA n m + f * gB n) (gB n) = bitsVal c0 (blkA n m + f * gB n) (gB n) :=
    fun f _ _ _ => p2_bitsVal_congr _ _ _ _ (fun t _ => h.2.1 _ (Or.inr (by omega)))
  have e1 := DZ_congr ha hdn x c c0 (blkA n m) 1 i0 j0 hdiag (Or.inl rfl) (by omega) hsrc hw
  have e2 := DZ_congr ha hdn x c c0 (blkA n m) 2 i0 j0 hdiag (Or.inr rfl) (by omega) hsrc hw
  have ew : wV c (gN2 n) (pA n d a (blkA n m)) i0 j0 = wV c0 (gN2 n) (pA n d a (blkA n m)) i0 j0 := by
    rw [wV_pA, wV_pA]
    exact p2_bitsVal_congr _ _ _ _ (fun t _ => h.2.1 _ (Or.inr (by omega)))
  obtain ⟨h1, h2, h3⟩ := ht
  exact ⟨by rw [← e1]; exact h1, by rw [← e2]; exact h2, by rw [← e1, ← e2, ← ew]; exact h3⟩
theorem thr_decomp {n d : ℕ} {a : Src} (ha : AOK n a) (hdn : d ≤ n)
    (hdiag : ∀ p, p < n + d → adjX x n d p p = false) {c0 c : List Bool} {k m : ℕ}
    (h : DC x n d a c0 c k m) (hN2 : n + d ≤ gN2 n) {i0 j0 : ℕ} (hij : i0 < j0) (hj : j0 < n + d)
    (hco : CompOK n c0 c (blkA n k) (i0 * gN2 n + j0)) (ht : ThrAt x c0 n d a (blkA n k) i0 j0) :
    DZ x c n (pA n d a (blkA n k)) 1 i0 j0 ≠ 0 ∧ DZ x c n (pA n d a (blkA n k)) 2 i0 j0 ≠ 0 ∧
      padicValInt 2 (DZ x c n (pA n d a (blkA n k)) 1 i0 j0) / gs n =
        padicValInt 2 (DZ x c n (pA n d a (blkA n k)) 2 i0 j0) / gs n +
          2 * bitsVal c0 (blkA n k + (i0 * gN2 n + j0) * gB n) (gB n) := by
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  have hk0 := blkA_mono n (Nat.zero_le k)
  have hsrc : ∀ t, t < gRC n → c.getD t false = c0.getD t false :=
    fun t ht => h.2.1 t (Or.inl (by omega))
  have heS : i0 * gN2 n + j0 < gS n := by unfold gS; exact idx_lt' (by omega) (by omega)
  have hw : ∀ f, f < gS n → f ≠ 0 → f ≠ i0 * gN2 n + j0 →
      bitsVal c (blkA n k + f * gB n) (gB n) = bitsVal c0 (blkA n k + f * gB n) (gB n) := by
    intro f hf hf0 hfe
    refine p2_bitsVal_congr _ _ _ _ (fun t ht => ?_)
    have hfit := slot_fit hf
    have hb1 : gB n ≤ f * gB n := Nat.le_mul_of_pos_left _ (by omega)
    refine hco.rest _ (by omega) (by omega) ?_
    rcases Nat.lt_or_gt_of_ne hfe with hlt | hgt
    · have := Nat.mul_le_mul_right (gB n) (show f + 1 ≤ i0 * gN2 n + j0 by omega)
      rw [add_mul, one_mul] at this
      left; omega
    · have := Nat.mul_le_mul_right (gB n) (show i0 * gN2 n + j0 + 1 ≤ f by omega)
      rw [add_mul, one_mul] at this
      right; omega
  have e1 := DZ_congr ha hdn x c c0 (blkA n k) 1 i0 j0 hdiag (Or.inl rfl) (by omega) hsrc hw
  have e2 := DZ_congr ha hdn x c c0 (blkA n k) 2 i0 j0 hdiag (Or.inr rfl) (by omega) hsrc hw
  obtain ⟨h1, h2, h3⟩ := ht
  rw [wV_pA] at h3
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e1, e2]; exact h3⟩
theorem p2_M1_rank_congr (x cat : List Bool) (n : ℕ) (P P' : OPar) (hN : P.N = P'.N) (hd : P.d = P'.d)
    (hz : P.zf = 0) (hz' : P'.zf = 0) (hm : P.mf = 0) (hm' : P'.mf = 0) (h1 : P.pe = 0) (h2 : P'.pe = 0)
    (hb : P.sb = P'.sb) (ht : P.st = P'.st) (hw : P.sw = P'.sw) (hp : P.sp = P'.sp) :
    (M1 x cat n P).rank = (M1 x cat n P').rank := by
  have hA : ∀ i j, aV cat (gN2 n) P i j = aV cat (gN2 n) P' i j := by
    intro i j; simp [aV, h1, h2, hb, ht, hw, hp]
  have hT : tutteZ x cat n (gN2 n) P = tutteZ x cat n (gN2 n) P' := by
    funext i j
    simp only [tutteZ, adjM, keepM, hz, hz', hm, hm', hd, hA]
    simp
  unfold M1
  rw [hT]
  obtain ⟨N, _⟩ := P
  obtain ⟨N', _⟩ := P'
  simp only at hN
  subst hN
  rfl
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool}
theorem good_out (hB : Bridge1) (hP2 : Phase2Dichotomy) (hDP : DetPolyBound) (hT : TdegViaEval)
    {n d : ℕ} {G : SimpleGraph (Fin n)} (hx : x = graphBits G) (hn : 1 ≤ n) (hdn : d ≤ n)
    {a : Src} (ha : AOK n a) (wb : ℕ) {c c0 : List Bool}
    (hsrc : ∀ t, t < gRC n → c.getD t false = c0.getD t false)
    (Q : OPar) (hQN : Q.N = n + d) (hQd : Q.d = d) (hQz : Q.zf = 0) (hQm : Q.mf = 0) (hQp : Q.pe = 0)
    (hQb : Q.sb = a.sb) (hQt : Q.st = a.st) (hQw : Q.sw = a.sw) (hQs : Q.sp = a.sp)
    (ha1 : ∀ i j, i < n + d → j < n + d → 1 ≤ aV c0 (gN2 n) Q i j)
    (hrk : (M1 x c0 n Q).rank = n + d)
    (hno : ∀ i j, i < j → j < n + d → adjX x n d i j = true → ¬ ThrAt x c n d a wb i j) :
    DZ x c n (pA n d a wb) 0 0 0 ≠ 0 ∧ ∃ S, IsPMPairs (dummyG G d) S ∧
      (vertexPairs n).map (fun ij => oBit x c n d a wb ij.1.val ij.2.val) = p2Bits n d S := by
  have hN2 : n + d ≤ gN2 n := by unfold gN2; omega
  have hsv : ∀ idx, idx < gS n →
      srcV c a.sb a.st a.sw a.sp idx = srcV c0 a.sb a.st a.sw a.sp idx := by
    intro idx hidx
    unfold srcV
    rw [p2_bitsVal_congr c c0 _ _ (fun t ht => hsrc _ (by have := ha.2.2 idx hidx; omega))]
  have hidx : ∀ i j, i < n + d → j < n + d → i * gN2 n + j < gS n := fun i j hi hj => by
    unfold gS; exact idx_lt' (by omega) (by omega)
  have eP : ∀ i j, aV c (gN2 n) (pA n d a wb) i j = srcV c a.sb a.st a.sw a.sp (i * gN2 n + j) := by
    intro i j; simp [aV, pA]
  have hav : ∀ i j, i < n + d → j < n + d → aV c (gN2 n) (pA n d a wb) i j = aV c0 (gN2 n) Q i j := by
    intro i j hi hj
    have e2 : aV c0 (gN2 n) Q i j = srcV c0 a.sb a.st a.sw a.sp (i * gN2 n + j) := by
      simp [aV, hQp, hQb, hQt, hQw, hQs]
    rw [eP, e2, hsv _ (hidx i j hi hj)]
  have ha2 : ∀ i j, aV c (gN2 n) (pA n d a wb) i j ≤ 2 ^ gB n := by
    intro i j
    rw [eP]; unfold srcV
    have h1 := bitsVal_lt c a.sw (a.sb + (i * gN2 n + j) * a.st)
    have h2 : 2 ^ a.sw ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) ha.1
    have h3 := ha.2.1
    omega
  have hcong := P1x.M1_cat_congr G x c c0 hx (pA n d a wb) rfl rfl (show n + d ≤ gN2 n from hN2)
    (fun idx _ hidx' _ => hsv idx (by unfold gS; exact hidx'))
  have hrkP : (M1 x c n (pA n d a wb)).rank = n + d := by
    rw [hcong, p2_M1_rank_congr x c0 n (pA n d a wb) Q hQN.symm hQd.symm rfl hQz rfl hQm rfl hQp
      hQb.symm hQt.symm hQw.symm hQs.symm, hrk]
  have hG : GoodH G x c d (pA n d a wb) :=
    ⟨hx, rfl, rfl, hdn, rfl, rfl, rfl, le_rfl, fun i j hi hj => by rw [hav i j hi hj]; exact ha1 i j hi hj,
      ha2, hrkP⟩
  have hadjM : ∀ p q, adjM x c n (gN2 n) (pA n d a wb) p q = adjX x n d p q := by
    intro p q
    simp only [adjM, keepM_mf0 (show (pA n d a wb).mf = 0 from rfl), Bool.and_true]
    rfl
  have hno' : ∀ i j, i < j → j < n + d → adjM x c n (gN2 n) (pA n d a wb) i j = true →
      ¬ thrZ x c n (pA n d a wb) i j := by
    intro i j hij hj hadj
    rw [hadjM] at hadj
    exact hno i j hij hj hadj
  have hpm := good_pm G x c d hB hP2 hDP hT (pA n d a wb) hG hn hno'
  obtain ⟨hadj, hrk'⟩ := adj_bridge G x c d hB (pA n d a wb) hx rfl rfl rfl rfl rfl hG.ha1
  rw [hrkP] at hrk'
  have hD0 := dz0_ne G x c d hDP hT (pA n d a wb) rfl hdn (by omega) hadj ha2 hrk'
  refine ⟨hD0, _, hpm, ?_⟩
  refine (p2Bits_eq n d _ _ (fun i j hi hj => ?_)).symm
  have hin : ∀ p q, inMZ x c n (pA n d a wb) p q ↔ gBit x c n d a wb p q := by
    intro p q
    unfold inMZ gBit
    rw [hadjM]
  show oBit x c n d a wb i j = true ↔
    ((⟨i, by omega⟩ : Fin (n + d)) < ⟨j, by omega⟩ ∧ inMZ x c n (pA n d a wb) i j) ∨
    ((⟨j, by omega⟩ : Fin (n + d)) < ⟨i, by omega⟩ ∧ inMZ x c n (pA n d a wb) j i)
  unfold oBit
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [min_eq_left hij.le, max_eq_right hij.le, hin, hin]
    simp only [decide_eq_true_eq, Fin.mk_lt_mk]
    constructor
    · intro h'; exact Or.inl h'
    · rintro (h' | ⟨h', -⟩)
      · exact h'
      · exact absurd h' (by omega)
  · simp
  · rw [min_eq_right hij.le, max_eq_left hij.le, hin, hin]
    simp only [decide_eq_true_eq, Fin.mk_lt_mk]
    constructor
    · intro h'; exact Or.inr h'
    · rintro (⟨h', -⟩ | h')
      · exact absurd h' (by omega)
      · exact h'
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def MM (tb : ℕ) (q : Reg) : Prop := ParamReg q ∨ Scr tb 344 q
theorem MM_lc {tb k : ℕ} (h : TB tb) (hk : k < 64) : MM tb (lc tb k) := by
  right; unfold Scr; rw [lc_val h hk]; omega
theorem MP_MM {tb : ℕ} (q : Reg) (hq : MP tb q) : MM tb q := by
  rcases hq with e | e | e | e
  · left; rw [e]; unfold ParamReg; decide
  · left; rw [e]; unfold ParamReg; decide
  · left; rw [e]; unfold ParamReg; decide
  · exact Or.inr e
theorem MS_MM {tb : ℕ} (q : Reg) (hq : MS tb q) : MM tb q := MP_MM q (MS_MP q hq)
theorem MO_MM {tb : ℕ} (hT : TB tb) (q : Reg) (hq : MO tb q) : MM tb q := MP_MM q (MO_MP hT q hq)
theorem MF_MM {tb : ℕ} (q : Reg) (hq : MF tb q) : MM tb q := MP_MM q (MF_MP q hq)
theorem MSU_MM {tb : ℕ} (hT : TB tb) (q : Reg) (hq : MSU tb q) : MM tb q := by
  rcases hq with e | e | e
  · exact Or.inl e
  · exact MF_MM q e
  · exact e ▸ MM_lc hT (by norm_num)
theorem Scr64_MM {tb j : ℕ} (hj : j ≤ 280) (q : Reg) (hq : Scr (tb + 64) j q) : MM tb q := by
  right; unfold Scr at hq ⊢; omega
theorem PR_MM {tb : ℕ} (q : Reg) (hq : ParamReg q) : MM tb q := Or.inl hq
theorem lc_eq_rg_iff {tb k m : ℕ} (h : TB tb) (hk : k < 64) (hm : m < 64) : lc tb k = rg m ↔ False :=
  ⟨lc_ne_rg h hk hm, False.elim⟩
theorem rg_eq_lc_iff {tb k m : ℕ} (h : TB tb) (hk : k < 64) (hm : m < 64) : rg m = lc tb k ↔ False :=
  ⟨fun e => lc_ne_rg h hk hm e.symm, False.elim⟩
def p2src (s : St NR) : Src := ⟨s.reg RSb, s.reg RSt, s.reg RSw, s.reg RSp⟩
def LcA (tb : ℕ) (a : Src) (s : St NR) : Prop :=
  s.reg (lc tb 24) = a.sb ∧ s.reg (lc tb 25) = a.st ∧ s.reg (lc tb 26) = a.sw ∧ s.reg (lc tb 27) = a.sp
theorem LcA.of {tb : ℕ} {a : Src} {s s' : St NR} (h : LcA tb a s)
    (hk : ∀ k, 24 ≤ k → k < 28 → s'.reg (lc tb k) = s.reg (lc tb k)) : LcA tb a s' :=
  ⟨(hk 24 (by norm_num) (by norm_num)).trans h.1, (hk 25 (by norm_num) (by norm_num)).trans h.2.1,
    (hk 26 (by norm_num) (by norm_num)).trans h.2.2.1, (hk 27 (by norm_num) (by norm_num)).trans h.2.2.2⟩
section
variable (L : LibOps) (R : RankOps) (ent2 : EntCode) (I : ImpOps) (tb : ℕ)
def setupP : Prog NR :=
  .seq (.op (.mov (lc tb 24) RSb)) (.seq (.op (.mov (lc tb 25) RSt)) (.seq (.op (.mov (lc tb 26) RSw))
  (.seq (.op (.mov (lc tb 27) RSp)) (.seq (.op (.clr (lc tb 2))) (.seq (.op (.mov (lc tb 29) RS))
  (.seq (.op (.add (lc tb 29) RS)) (.seq (.op (.clr RPy)) (.seq (.op (.mov RWst RB))
  (.seq (.op (.mov RWw RB)) (.op (.mov RWb RRC)))))))))))
def setWbP (k : ℕ) : Prog NR := .seq (L.mul RWb (lc tb k) RBS (tb + 64)) (.op (.add RWb RRC))
def fwdBody : Prog NR :=
  .ite (.zero (lc tb 2))
    (.seq (setWbP L tb 0) (.seq (thrScan L R ent2 tb)
      (.ite (.zero (lc tb 10))
        (.seq (.op (.mov (lc tb 3) (lc tb 0))) (.seq (.op (.clr (lc tb 2))) (.op (.inc (lc tb 2)))))
        (compP L tb))))
    .skip
def fwdLoop : Prog NR := forC (lc tb 0) (lc tb 29) (fwdBody L R ent2 tb)
def outPhase : Prog NR :=
  .ite (.zero (lc tb 2)) (.seq (.op (.mov (lc tb 3) (lc tb 29))) (f2Prog L I tb))
    (.seq (setWbP L tb 3) (outGood L R ent2 tb))
def restP : Prog NR :=
  .seq (.op (.mov RSb (lc tb 24))) (.seq (.op (.mov RSt (lc tb 25))) (.seq (.op (.mov RSw (lc tb 26)))
  (.seq (.op (.mov RSp (lc tb 27))) (.seq (.op (.clr RMf)) (.seq (.op (.clr RPy))
  (.seq (.op (.mov RWst RB)) (.seq (.op (.mov RWw RB)) (.op (.mov RWb RRC)))))))))
def decBody : Prog NR := .seq (setWbP L tb 1) (decompP L R ent2 tb)
def decLoop : Prog NR := forC (lc tb 1) (lc tb 3) (decBody L R ent2 tb)
def p2Run : Prog NR :=
  .seq (setupP tb) (.seq (fwdLoop L R ent2 tb) (.seq (outPhase L R ent2 I tb)
    (.seq (restP tb) (decLoop L R ent2 tb))))
end
theorem setupP_spec {n d tb : ℕ} (hT : TB tb) {s : St NR} (hS : StdPre x w n s) (hdn : d ≤ n)
    (hDd : s.reg RDd = d) (hD : s.reg RDim = n + d) (hpe : s.reg RPe = 0) (hzf : s.reg RZf = 0)
    (hmf : s.reg RMf = 0) (ha : AOK n (p2src s)) :
    Terminates x w (setupP tb) s (fun s' => Ctx x w n d (p2src s) (blkA n 0) tb s' ∧
      GK x w (MM tb) s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ LcA tb (p2src s) s' ∧
      s'.reg (lc tb 2) = 0 ∧ s'.reg (lc tb 29) = 2 * gS n) 11 := by
  have hG := hS.2.2.1
  have hR : RegOK w s := hS.2.2.2.1
  have hH : HeadsOK x s := hS.2.2.2.2.1
  have hz := stdpre_sz hS
  have hSw : gS n + gS n < 2 ^ w := by have := hz.hS; have := hz.base_lt_w; omega
  have hT1 := hT.1
  have key : Terminates x w (setupP tb) s (fun s' => s' =
      Op.sem x w (.mov RWb RRC) (Op.sem x w (.mov RWw RB) (Op.sem x w (.mov RWst RB)
      (Op.sem x w (.clr RPy) (Op.sem x w (.add (lc tb 29) RS) (Op.sem x w (.mov (lc tb 29) RS)
      (Op.sem x w (.clr (lc tb 2)) (Op.sem x w (.mov (lc tb 27) RSp) (Op.sem x w (.mov (lc tb 26) RSw)
      (Op.sem x w (.mov (lc tb 25) RSt) (Op.sem x w (.mov (lc tb 24) RSb) s))))))))))) 11 :=
    T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq
      (T_op_seq (T_op rfl))))))))))
  refine (Terminates.inv key hR hH).mono (fun S ⟨hSdef, hRS, hHS, hlS⟩ => ?_) le_rfl
  simp only [Op.sem] at hSdef
  have rd : ∀ q : Reg, (∀ k, k < 64 → q ≠ lc tb k) → q ≠ RPy → q ≠ RWst → q ≠ RWw → q ≠ RWb →
      S.reg q = s.reg q := by
    intro q h1 h2 h3 h4 h5
    rw [hSdef]
    simp only [setReg_reg', h1 24 (by norm_num), h1 25 (by norm_num), h1 26 (by norm_num),
      h1 27 (by norm_num), h1 2 (by norm_num), h1 29 (by norm_num), h2, h3, h4, h5, if_false]
  have hcS : S.cat = s.cat := by rw [hSdef]; rfl
  have hoS : S.out = s.out := by rw [hSdef]; rfl
  have rdR : ∀ q : Reg, q.val < 64 → q ≠ RPy → q ≠ RWst → q ≠ RWw → q ≠ RWb → S.reg q = s.reg q :=
    fun q hq h2 h3 h4 h5 => rd q (fun k hk e => by rw [e, lc_val hT hk] at hq; omega) h2 h3 h4 h5
  have nlow : ∀ q : Reg, q.val < 16 → S.reg q = s.reg q := by
    intro q hq
    refine rdR q (by omega) (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_) <;>
      (rw [e] at hq; revert hq; decide)
  have hS' : StdPre x w n S := stdpre_of hS nlow hRS hHS hlS
  have vRB : s.reg RB = gB n := hG.2.2.2.2.1
  have vRRC : s.reg RRC = gRC n := gl_RRC hG
  have vRS : s.reg RS = gS n := gl_RS hG
  have vWb : S.reg RWb = gRC n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    exact vRRC
  have vWw : S.reg RWw = gB n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    exact vRB
  have vWst : S.reg RWst = gB n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    exact vRB
  have vPy : S.reg RPy = 0 := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
  have v29 : S.reg (lc tb 29) = 2 * gS n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    rw [show s.reg (rg 3) = gS n from vRS, Nat.mod_eq_of_lt hSw]
    ring
  have v2 : S.reg (lc tb 2) = 0 := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
  have vA : LcA tb (p2src s) S := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hSdef]
      simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
        lc_eq_rg_iff hT, rg_eq_lc_iff hT, RS, RSb, RSt, RSw, RSp, RB, RRC, RPy, RWst, RWw, RWb, if_true,
        if_false]
      rfl
  have hPA : PA n d (p2src s) S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, vPy, ?_, ?_, vWst, vWw⟩
    · rw [rdR RDim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD
    · rw [rdR RDd (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hDd
    · exact rdR RSb (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rdR RSt (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rdR RSw (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rdR RSp (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [rdR RPe (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpe
    · rw [rdR RZf (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hzf
    · rw [rdR RMf (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hmf
  have pr1 : ParamReg RPy := by unfold ParamReg; decide
  have pr2 : ParamReg RWst := by unfold ParamReg; decide
  have pr3 : ParamReg RWw := by unfold ParamReg; decide
  have pr4 : ParamReg RWb := by unfold ParamReg; decide
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  refine ⟨⟨hT, hS', hPA, by rw [vWb, hb0], ha, hdn, ⟨0, ?_, rfl⟩⟩,
    ⟨fun q hq => rd q (fun k hk e => hq (e ▸ MM_lc hT hk)) (fun e => hq (e ▸ PR_MM _ pr1))
      (fun e => hq (e ▸ PR_MM _ pr2)) (fun e => hq (e ▸ PR_MM _ pr3)) (fun e => hq (e ▸ PR_MM _ pr4)),
      hlS, hRS, hHS⟩, hcS, hoS, vA, v2, v29⟩
  have := hS.1
  have : 1 ≤ gS n := by unfold gS gN2; nlinarith
  omega
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem Ctx.ofWb {n d : ℕ} {a : Src} {wb tb : ℕ} {s s' : St NR} (h : Ctx x w n d a wb tb s)
    {M : Reg → Prop} (h' : SP x w M s s') (hM : ∀ q, M q → q = RWb ∨ MP tb q) {r : ℕ}
    (hr : r < 2 * gS n) (hv : s'.reg RWb = blkA n r) : Ctx x w n d a (blkA n r) tb s' := by
  have e : ∀ q : Reg, q.val < 33 → q ≠ RWb → s'.reg q = s.reg q := fun q hq hne => h'.1 q (by
    intro hm
    rcases hM q hm with e | e
    · exact hne e
    · exact nMP_low h.hT hq e)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.hP
  refine ⟨h.hT, stdpre_of h.hS (fun q hq => e q (by omega) (fun e' => by rw [e'] at hq; revert hq; decide))
    h'.2.2.2.1 h'.2.2.2.2 (by rw [h'.2.1]), ?_, hv, h.ha, h.hdn, ⟨r, hr, rfl⟩⟩
  exact ⟨(e Impl.RDim (by decide) (by decide)).trans p1, (e Impl.RDd (by decide) (by decide)).trans p2,
    (e RSb (by decide) (by decide)).trans p3, (e RSt (by decide) (by decide)).trans p4,
    (e RSw (by decide) (by decide)).trans p5, (e RSp (by decide) (by decide)).trans p6,
    (e RPe (by decide) (by decide)).trans p7, (e RPy (by decide) (by decide)).trans p8,
    (e RZf (by decide) (by decide)).trans p9, (e RMf (by decide) (by decide)).trans p10,
    (e RWst (by decide) (by decide)).trans p11, (e RWw (by decide) (by decide)).trans p12⟩
def MW (tb : ℕ) (q : Reg) : Prop := q = RWb ∨ Scr (tb + 64) 8 q
theorem MW_MP {tb : ℕ} (q : Reg) (h : MW tb q) : q = RWb ∨ MP tb q := by
  rcases h with e | e
  · exact Or.inl e
  · right; right; right; right; unfold Scr at e ⊢; omega
theorem MW_MM {tb : ℕ} (q : Reg) (h : MW tb q) : MM tb q := by
  rcases MW_MP q h with e | e
  · left; rw [e]; unfold ParamReg; decide
  · exact MP_MM q e
theorem nMW_lc {tb k : ℕ} (hT : TB tb) (hk : k < 64) : ¬ MW tb (lc tb k) := by
  rintro (e | e)
  · exact lc_ne_rg hT hk (by norm_num) e
  · exact lc_nscr hT hk e
section
variable (L : LibOps) (hL : LibOK L)
include hL
theorem setWb_spec {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s) (k : ℕ)
    (hk : k < 64) {r : ℕ} (hr : s.reg (lc tb k) = r) (hrS : r < 2 * gS n) :
    Terminates x w (setWbP L tb k) s
      (fun s' => Ctx x w n d a (blkA n r) tb s' ∧ SP x w (MW tb) s s')
      (Bb x.length s.cat.length w n ^ 2) := by
  have hT := hc.hT
  have hz := hc.sz
  have hG := hc.hS.2.2.1
  have hcat := hc.cat_ge
  have hBS := gl_RBS hG
  have hRC := gl_RRC hG
  have hE := gEB_eq n
  have hzS := hz.hS
  have hzb := hz.hb
  have hbw := hz.base_lt_w
  have hB16 := hz.b16
  have hwB := hz.hw
  have hrb : r * gBS n + gBS n ≤ 2 * gS n * gBS n := by
    have := Nat.mul_le_mul_right (gBS n) (show r + 1 ≤ 2 * gS n by omega)
    rw [add_mul, one_mul] at this; exact this
  have h2 : 2 * gS n * gBS n = 2 * (gS n * gBS n) := by ring
  have e4 : 256 ≤ Bb x.length s.cat.length w n := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have e5 : 256 * Bb x.length s.cat.length w n ≤ Bb x.length s.cat.length w n * Bb x.length s.cat.length w n :=
    Nat.mul_le_mul_right _ e4
  have e6 : Bb x.length s.cat.length w n ^ 2 = Bb x.length s.cat.length w n * Bb x.length s.cat.length w n := by ring
  unfold setWbP
  refine Terminates.seq' (T_mul L hL hT (M := MW tb) (fun q hq => Or.inr hq) RWb (lc tb k) RBS
    (Or.inl rfl) (rg_nscr hT (by norm_num)) (lc_nscr hT hk) (rg_nscr hT (by norm_num)) s hc.R hc.H
    (hz.mul_ok (by rw [hr]; omega) (by rw [hBS]; omega))) (fun s1 hs1 => ?_) (B₂ := 1) (by omega)
  obtain ⟨h1v, h1⟩ := hs1
  rw [hr, hBS] at h1v
  have h1c : s1.reg RRC = gRC n := by
    rw [h1.reg (q := RRC) (by rintro (e | e); exact absurd e (by decide); exact rg_nscr hT (by norm_num) e),
      hRC]
  have hv : s1.reg RWb + s1.reg RRC = blkA n r := by rw [h1v, h1c]; unfold blkA; ring
  refine T_op ?_
  rw [sem_add s1 RWb RRC (by rw [hv]; unfold blkA; omega)]
  have h12 : SP x w (MW tb) s1 (setReg s1 RWb (s1.reg RWb + s1.reg RRC)) :=
    SP.set h1.2.2.2.1 h1.2.2.2.2 (Or.inl rfl) (by rw [hv]; unfold blkA; omega)
  exact ⟨hc.ofWb (h1.trans h12) MW_MP hrS (by rw [setReg_reg_self, hv]), h1.trans h12⟩
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem p2nMS_lc {tb k : ℕ} (hT : TB tb) (hk : k < 4 ∨ (23 ≤ k ∧ k < 30)) : ¬ MS tb (lc tb k) := by
  have hk64 : k < 64 := by omega
  rintro (e | e | e | e | e)
  · exact lc_ne_rg hT hk64 (by norm_num) e
  · exact lc_ne_rg hT hk64 (by norm_num) e
  · exact lc_ne_rg hT hk64 (by norm_num) e
  · unfold Scr at e; rw [lc_val hT hk64] at e; omega
  · unfold Scr at e; rw [lc_val hT hk64] at e; omega
def FI (x : List Bool) (w n d tb : ℕ) (a : Src) (c0 : List Bool) (s1 : St NR) (k : ℕ)
    (s : St NR) : Prop :=
  (∃ wb, Ctx x w n d a wb tb s) ∧ GK x w (MM tb) s1 s ∧ s.out = s1.out ∧
  s.reg (lc tb 29) = 2 * gS n ∧ LcA tb a s ∧
  ((s.reg (lc tb 2) = 0 ∧ DC x n d a c0 s.cat 0 k) ∨
   (s.reg (lc tb 2) = 1 ∧ s.reg (lc tb 3) < k ∧ DC x n d a c0 s.cat 0 (s.reg (lc tb 3)) ∧
    ∀ i j, i < j → j < n + d → adjX x n d i j = true →
      ¬ ThrAt x s.cat n d a (blkA n (s.reg (lc tb 3))) i j))
theorem FI.set0 {n d tb : ℕ} {a : Src} {c0 : List Bool} {s1 : St NR} {k : ℕ} {s : St NR}
    (h : FI x w n d tb a c0 s1 k s) {v : ℕ} (hv : v < 2 ^ w) :
    FI x w n d tb a c0 s1 k (setReg s (lc tb 0) v) := by
  obtain ⟨⟨wb, hc⟩, hg, ho, h29, hA, hD⟩ := h
  have hT := hc.hT
  have ne : ∀ j, 0 < j → j < 64 → (setReg s (lc tb 0) v).reg (lc tb j) = s.reg (lc tb j) :=
    fun j hj hj' => setReg_reg_ne _ _ (fun e => by
      rw [lc_eq_iff hT hj' (by norm_num)] at e; omega)
  refine ⟨⟨wb, hc.sp (SP.set hc.R hc.H (MP_lc hT (by norm_num)) hv)⟩,
    hg.trans (SP.set hc.R hc.H (MM_lc hT (by norm_num)) hv).gk, ho,
    by rw [ne 29 (by norm_num) (by norm_num)]; exact h29,
    hA.of (fun j h1 h2 => ne j (by omega) (by omega)), ?_⟩
  rw [ne 2 (by norm_num) (by norm_num), ne 3 (by norm_num) (by norm_num), setReg_cat]
  exact hD
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem fwdBody_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n0 : ℕ} {G : SimpleGraph (Fin n0)} (hx : x = graphBits G)
    {d tb : ℕ} {a : Src} {c0 : List Bool} {s1 : St NR} {k : ℕ} {s : St NR}
    (h : FI x w n0 d tb a c0 s1 k s) (hk : k < 2 * gS n0) (hi : s.reg (lc tb 0) = k) :
    Terminates x w (fwdBody L R ent2 tb) s
      (fun s' => FI x w n0 d tb a c0 s1 (k + 1) s' ∧ s'.reg (lc tb 0) = k)
      (Bb x.length s.cat.length w n0 ^ 41) := by
  obtain ⟨⟨wb, hc⟩, hg, ho, h29, hA, hD⟩ := h
  have hT := hc.hT
  have hz := hc.sz
  have hN2 := hc.N2
  have hcat := hc.cat_ge
  have hbw := hz.base_lt_w
  have hzS := hz.hS
  have hzb := hz.hb
  set B := Bb x.length s.cat.length w n0 with hB
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n0 := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have p2 : B ^ 2 ≤ B ^ 40 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p3 : B ^ 3 ≤ B ^ 40 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p1 : 3 ≤ B ^ 3 := le_trans (by omega : 3 ≤ B) (Nat.le_self_pow (by norm_num) B)
  have p40 : 2 ≤ B ^ 40 := le_trans (by omega : 2 ≤ B) (Nat.le_self_pow (by norm_num) B)
  have p41 : 4 * B ^ 40 ≤ B ^ 41 := by
    calc 4 * B ^ 40 ≤ B * B ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 41 := by ring
  unfold fwdBody
  refine Terminates.ite' (B := B ^ 2 + (B ^ 40 + (B ^ 3 + 1))) ?_ ?_ (by omega)
  · intro hcnd
    simp only [eval_zero, beq_iff_eq] at hcnd
    have hDC : DC x n0 d a c0 s.cat 0 k := by
      rcases hD with ⟨_, hD⟩ | ⟨e, _⟩
      · exact hD
      · omega
    have hlen : gEB n0 ≤ c0.length := by rw [← hDC.1]; exact hcat
    refine Terminates.seq' (setWb_spec L hL hc 0 (by norm_num) hi hk) (fun s2 hs2 => ?_)
      (B₂ := B ^ 40 + (B ^ 3 + 1)) le_rfl
    obtain ⟨hc2, hw2⟩ := hs2
    have hTS := thrScan_spec L hL R ent2 E hE hR ent1 hO hc2
    rw [show s2.cat = s.cat from hw2.2.1] at hTS
    refine Terminates.seq' hTS (fun s3 hs3 => ?_) (B₂ := B ^ 3 + 1) le_rfl
    obtain ⟨h3, hts⟩ := hs3
    have hc3 := hc2.sp (h3.mono MS_MP)
    have keep3 : ∀ j, (j < 4 ∨ (23 ≤ j ∧ j < 30)) → s3.reg (lc tb j) = s.reg (lc tb j) :=
      fun j hj => (h3.reg (p2nMS_lc hT hj)).trans (hw2.reg (nMW_lc hT (by omega)))
    have hcat3 : s3.cat = s.cat := h3.2.1.trans hw2.2.1
    have gk3 : GK x w (MM tb) s1 s3 := hg.trans ((hw2.gk.mono MW_MM).trans (h3.gk.mono MS_MM))
    refine Terminates.ite' (B := B ^ 3) ?_ ?_ le_rfl
    · intro hcnd3
      simp only [eval_zero, beq_iff_eq] at hcnd3
      rw [hcnd3] at hts
      have hno : ∀ i j, i < j → j < n0 + d → adjX x n0 d i j = true →
          ¬ ThrAt x s.cat n0 d a (blkA n0 k) i j := by
        rcases hts with ⟨_, hts⟩ | ⟨e, _⟩
        · exact fun i j hij hj ha => hts i j (Or.inl (by omega)) hij hj ha
        · omega
      have hsem : Op.sem x w (.inc (lc tb 2)) (Op.sem x w (.clr (lc tb 2))
          (Op.sem x w (.mov (lc tb 3) (lc tb 0)) s3)) =
          setReg (setReg (setReg s3 (lc tb 3) (s3.reg (lc tb 0))) (lc tb 2) 0) (lc tb 2) 1 := by
        rw [sem_mov, sem_clr, sem_inc _ _ (by rw [setReg_reg_self]; omega), setReg_reg_self]
      refine (T_op_seq (T_op_seq (T_op ?_))).mono (fun _ h => h) (by omega)
      rw [hsem]
      have ne23 : lc tb 2 ≠ lc tb 3 := fun e => by rw [lc_eq_iff hT (by norm_num) (by norm_num)] at e; omega
      have v0 : s3.reg (lc tb 0) = k := (keep3 0 (by omega)).trans hi
      have hv0 : s3.reg (lc tb 0) < 2 ^ w := by omega
      have hRa := hc3.R
      have hHa := hc3.H
      have S1 : SP x w (fun q => q = lc tb 2 ∨ q = lc tb 3) s3 (setReg s3 (lc tb 3) (s3.reg (lc tb 0))) :=
        SP.set hRa hHa (Or.inr rfl) hv0
      have S2 := S1.trans (SP.set S1.2.2.2.1 S1.2.2.2.2 (Or.inl rfl) (v := 0) (by omega))
      have S3 := S2.trans (SP.set S2.2.2.2.1 S2.2.2.2.2 (Or.inl rfl) (v := 1) (by omega))
      set s4 := setReg (setReg (setReg s3 (lc tb 3) (s3.reg (lc tb 0))) (lc tb 2) 0) (lc tb 2) 1
      have M23 : ∀ q, (q = lc tb 2 ∨ q = lc tb 3) → MP tb q := by
        rintro q (e | e) <;> exact e ▸ MP_lc hT (by norm_num)
      have M23' : ∀ q, (q = lc tb 2 ∨ q = lc tb 3) → MM tb q := by
        rintro q (e | e) <;> exact e ▸ MM_lc hT (by norm_num)
      have keep4 : ∀ j, (j = 0 ∨ (24 ≤ j ∧ j < 30)) → s4.reg (lc tb j) = s.reg (lc tb j) := by
        intro j hj
        rw [S3.reg (q := lc tb j) (by
          rintro (e | e) <;> (rw [lc_eq_iff hT (by omega) (by norm_num)] at e; omega))]
        exact keep3 j (by omega)
      have v2 : s4.reg (lc tb 2) = 1 := setReg_reg_self _ _ _
      have v3 : s4.reg (lc tb 3) = k := by
        show (setReg _ _ _).reg _ = _
        rw [setReg_reg_ne _ _ (Ne.symm ne23), setReg_reg_ne _ _ (Ne.symm ne23), setReg_reg_self, v0]
      have hcat4 : s4.cat = s.cat := by rw [S3.2.1, hcat3]
      refine ⟨⟨⟨_, hc3.sp (S3.mono M23)⟩, gk3.trans (S3.gk.mono M23'),
        by rw [S3.2.2.1, h3.2.2.1, hw2.2.2.1, ho], by rw [keep4 29 (by omega)]; exact h29,
        hA.of (fun j h1 h2 => keep4 j (by omega)), Or.inr ⟨v2, by omega, ?_, ?_⟩⟩,
        by rw [keep4 0 (by omega)]; exact hi⟩
      · rw [v3, hcat4]; exact hDC
      · rw [v3, hcat4]; exact hno
    · intro hcnd3
      simp only [eval_zero, beq_eq_false_iff_ne, ne_eq] at hcnd3
      obtain ⟨i0, j0, hij, hj, hadj, hthr, hte⟩ : ∃ i j, i < j ∧ j < n0 + d ∧ adjX x n0 d i j = true ∧
          ThrAt x s.cat n0 d a (blkA n0 k) i j ∧ s3.reg (lc tb 6) = i * gN2 n0 + j := by
        rcases hts with ⟨e, _⟩ | ⟨_, hts⟩
        · exact absurd e hcnd3
        · exact hts
      have he1 : 1 ≤ s3.reg (lc tb 6) := by rw [hte]; omega
      have heS : s3.reg (lc tb 6) < gS n0 := by
        rw [hte]; unfold gS; exact idx_lt' (by omega) (by omega)
      have hCP := compP_spec L hL hc3 he1 heS
      rw [hcat3] at hCP
      refine hCP.mono (fun s5 hs5 => ?_) le_rfl
      obtain ⟨hcat5, h5⟩ := hs5
      have keep5 : ∀ j, (j < 4 ∨ (23 ≤ j ∧ j < 30)) → s5.reg (lc tb j) = s.reg (lc tb j) :=
        fun j hj => (h5.reg (p2nMS_lc hT hj)).trans (keep3 j hj)
      refine ⟨⟨⟨_, hc3.spc (h5.mono MS_MP)⟩, gk3.trans (h5.gk.mono MS_MM),
        by rw [h5.2.2.1, h3.2.2.1, hw2.2.2.1, ho], by rw [keep5 29 (by omega)]; exact h29,
        hA.of (fun j h1 h2 => keep5 j (by omega)), Or.inl ⟨by rw [keep5 2 (by omega)]; exact hcnd, ?_⟩⟩,
        by rw [keep5 0 (by omega)]; exact hi⟩
      rw [hcat5, hte]
      exact DC_comp hDC hk hlen hN2 hij hj (thr_to_c0 hc.ha hc.hdn (p2_hdiag hx) hDC hN2 hj hthr)
  · intro hcnd
    simp only [eval_zero, beq_eq_false_iff_ne, ne_eq] at hcnd
    refine Terminates.skip' ⟨⟨⟨wb, hc⟩, hg, ho, h29, hA, ?_⟩, hi⟩
    rcases hD with ⟨e, _⟩ | ⟨e2, e3, e4, e5⟩
    · exact absurd e hcnd
    · exact Or.inr ⟨e2, by omega, e4, e5⟩
theorem fwdLoop_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n0 : ℕ} {G : SimpleGraph (Fin n0)} (hx : x = graphBits G)
    {d tb : ℕ} {a : Src} {c0 : List Bool} {s : St NR}
    (h : FI x w n0 d tb a c0 s 0 s) :
    Terminates x w (fwdLoop L R ent2 tb) s (fun s' => FI x w n0 d tb a c0 s (2 * gS n0) s')
      (Bb x.length s.cat.length w n0 ^ 43) := by
  obtain ⟨wb, hc⟩ := h.1
  have hT := hc.hT
  have hz := hc.sz
  have hbw := hz.base_lt_w
  have hzS := hz.hS
  have hzb := hz.hb
  set B := Bb x.length s.cat.length w n0 with hB
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n0 := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have hN : 2 * gS n0 < 2 ^ w := by omega
  have hin : lc tb 0 ≠ lc tb 29 := fun e => by
    rw [lc_eq_iff hT (by norm_num) (by norm_num)] at e; omega
  refine (forC_spec (i := lc tb 0) (n := lc tb 29) (fun k s' => FI x w n0 d tb a c0 s k s')
    (2 * gS n0) (B ^ 41) hN hin ?_ s (h.set0 (by omega)) h.2.2.2.1).mono (fun s' h' => h'.1) ?_
  · intro k s' hk hI hi hn
    have hlen : s'.cat.length = s.cat.length := hI.2.1.2.1
    have := fwdBody_spec L hL R ent2 E hE hR ent1 hO hx hI hk hi
    rw [hlen] at this
    exact this.mono (fun s'' ⟨hF, h0⟩ => ⟨hF.set0 (by omega), h0, hF.2.2.2.1⟩) le_rfl
  · have q1 : 2 * gS n0 + 1 ≤ B := by omega
    have p41 : 2 ≤ B ^ 41 := le_trans (by omega : 2 ≤ B) (Nat.le_self_pow (by norm_num) B)
    have p42 : 2 * B + 1 ≤ B ^ 42 := by
      have : B * B ≤ B ^ 42 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith
    calc (2 * gS n0 + 1) * (B ^ 41 + 2) + 1 ≤ B * (B ^ 41 + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ q1) 1
      _ = B ^ 42 + (2 * B + 1) := by ring
      _ ≤ B ^ 42 + B ^ 42 := Nat.add_le_add_left p42 _
      _ = 2 * B ^ 42 := by ring
      _ ≤ B * B ^ 42 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 43 := by ring
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem p2nMSU_lc {tb k : ℕ} (hT : TB tb) (hk : k < 4 ∨ (24 ≤ k ∧ k < 30)) : ¬ MSU tb (lc tb k) := by
  have hk64 : k < 64 := by omega
  have h64 := hT.1
  rintro (e | (e | e) | e)
  · unfold ParamReg at e; rw [lc_val hT hk64] at e; omega
  · unfold Scr at e; rw [lc_val hT hk64] at e; omega
  · unfold Scr at e; rw [lc_val hT hk64] at e; omega
  · rw [lc_eq_iff hT hk64 (by norm_num)] at e; omega
theorem p2nMO_lc {tb k : ℕ} (hT : TB tb) (hk : k < 4 ∨ (23 ≤ k ∧ k < 28) ∨ k = 29) :
    ¬ MO tb (lc tb k) := by
  have hk64 : k < 64 := by omega
  rintro (e | e)
  · exact p2nMS_lc hT (by omega) e
  · rw [lc_eq_iff hT hk64 (by norm_num)] at e; omega
def OPost (x : List Bool) (w n d tb : ℕ) (a : Src) (c0 : List Bool) (s1 : St NR)
    (G : SimpleGraph (Fin n)) (s : St NR) : Prop :=
  StdPre x w n s ∧ s.reg Impl.RDim = n + d ∧ s.reg Impl.RDd = d ∧ s.reg RPe = 0 ∧ s.reg RZf = 0 ∧
  d ≤ n ∧ AOK n a ∧ GK x w (MM tb) s1 s ∧ LcA tb a s ∧ s.reg (lc tb 3) ≤ 2 * gS n ∧
  DC x n d a c0 s.cat 0 (s.reg (lc tb 3)) ∧
  ∃ S, IsPMPairs (dummyG G d) S ∧ s.out = s1.out ++ p2Bits n d S
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode) (E : EngOps) (I : ImpOps)
  (hI : ImpOK E I)
include hL hI
theorem outPhase_spec (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) (hTN : TwoNuEqIffPM) (hSR : SelfRedCorrect) (hB : Bridge1)
    (hP2 : Phase2Dichotomy) (hDP : DetPolyBound) (hTd : TdegViaEval)
    {n d tb : ℕ} {G : SimpleGraph (Fin n)} (hx : x = graphBits G)
    (hPMd : ∃ S, IsPMPairs (dummyG G d) S) {a : Src} {c0 : List Bool}
    (Q : OPar) (hQN : Q.N = n + d) (hQd : Q.d = d) (hQz : Q.zf = 0) (hQm : Q.mf = 0) (hQp : Q.pe = 0)
    (hQb : Q.sb = a.sb) (hQt : Q.st = a.st) (hQw : Q.sw = a.sw) (hQs : Q.sp = a.sp)
    (ha1 : ∀ i j, i < n + d → j < n + d → 1 ≤ aV c0 (gN2 n) Q i j)
    (hrk : (M1 x c0 n Q).rank = n + d)
    {s1 s : St NR} (h : FI x w n d tb a c0 s1 (2 * gS n) s) :
    Terminates x w (outPhase L R ent2 I tb) s (fun s' => OPost x w n d tb a c0 s1 G s')
      (Bb x.length s.cat.length w n ^ 42) := by
  obtain ⟨⟨wb, hc⟩, hg, ho, h29, hA, hD⟩ := h
  have hT := hc.hT
  have hz := hc.sz
  have hN2 := hc.N2
  have hbw := hz.base_lt_w
  have hzS := hz.hS
  have hzb := hz.hb
  set B := Bb x.length s.cat.length w n with hB'
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have p2 : B ^ 2 ≤ B ^ 41 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p37 : B ^ 37 ≤ B ^ 41 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p1 : 1 ≤ B ^ 41 := Nat.one_le_pow _ _ (by omega)
  have p1' : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
  have p42 : 3 * B ^ 41 ≤ B ^ 42 := by
    calc 3 * B ^ 41 ≤ B * B ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 42 := by ring
  unfold outPhase
  refine Terminates.ite' (B := B ^ 2 + B ^ 41) ?_ ?_ (by omega)
  · intro hcnd
    simp only [eval_zero, beq_iff_eq] at hcnd
    have hDC : DC x n d a c0 s.cat 0 (2 * gS n) := by
      rcases hD with ⟨_, hD⟩ | ⟨e, _⟩
      · exact hD
      · omega
    refine Terminates.mono (B := B ^ 37 + 1) (T_op_seq ?_) (fun _ h => h) (by omega)
    rw [sem_mov, h29]
    have hv : 2 * gS n < 2 ^ w := by omega
    have S1 : SP x w (fun q => q = lc tb 3) s (setReg s (lc tb 3) (2 * gS n)) :=
      SP.set (M := fun q => q = lc tb 3) (r := lc tb 3) hc.R hc.H rfl hv
    have hc2 := hc.sp (S1.mono (fun q e => e ▸ MP_lc hT (by norm_num)))
    obtain ⟨p1', p2', p3', p4', p5', p6', p7', p8', p9', p10', p11', p12'⟩ := hc2.hP
    have hF := f2_spec L hL E I hI hTN hSR hx hPMd hT hc2.hS hc2.hdn p1' p2' p7' p8' p9'
    refine hF.mono (fun s3 hs3 => ?_) le_rfl
    obtain ⟨hf, hg3, hfr, hout⟩ := hs3
    have keep : ∀ j, (j < 4 ∨ (24 ≤ j ∧ j < 30)) →
        s3.reg (lc tb j) = (setReg s (lc tb 3) (2 * gS n)).reg (lc tb j) :=
      fun j hj => hg3.reg (p2nMSU_lc hT hj)
    have v3 : s3.reg (lc tb 3) = 2 * gS n := by rw [keep 3 (by omega), setReg_reg_self]
    have keepA : ∀ j, 24 ≤ j → j < 28 → s3.reg (lc tb j) = s.reg (lc tb j) := by
      intro j h1 h2
      rw [keep j (by omega), setReg_reg_ne _ _ (fun e => by
        rw [lc_eq_iff hT (by omega) (by norm_num)] at e; omega)]
    refine ⟨hf.hS, hf.pDim, hf.pDd, hf.pPe, hf.pZf, hf.hdn, hc.ha,
      hg.trans ((S1.gk.mono (fun q e => e ▸ MM_lc hT (by norm_num))).trans (hg3.mono (MSU_MM hT))),
      hA.of keepA, by omega, ?_, ?_⟩
    · rw [v3]; exact DC_free hDC hfr hN2
    · obtain ⟨S, hS, hSo⟩ := hout
      exact ⟨S, hS, by rw [hSo, setReg_out, ho]⟩
  · intro hcnd
    simp only [eval_zero, beq_eq_false_iff_ne, ne_eq] at hcnd
    obtain ⟨hl2, hr, hDC, hno⟩ : s.reg (lc tb 2) = 1 ∧ s.reg (lc tb 3) < 2 * gS n ∧
        DC x n d a c0 s.cat 0 (s.reg (lc tb 3)) ∧
        ∀ i j, i < j → j < n + d → adjX x n d i j = true →
          ¬ ThrAt x s.cat n d a (blkA n (s.reg (lc tb 3))) i j := by
      rcases hD with ⟨e, _⟩ | hD
      · exact absurd e hcnd
      · exact hD
    refine Terminates.seq' (setWb_spec L hL hc 3 (by norm_num) rfl hr) (fun s2 hs2 => ?_)
      (B₂ := B ^ 41) le_rfl
    obtain ⟨hc2, hw2⟩ := hs2
    have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
    obtain ⟨hD0, S, hS, hSb⟩ := good_out hB hP2 hDP hTd hx hc.n1 hc.hdn hc.ha
      (blkA n (s.reg (lc tb 3))) (c := s.cat) (c0 := c0)
      (fun t ht => hDC.2.1 t (Or.inl (by rw [hb0]; exact ht)))
      Q hQN hQd hQz hQm hQp hQb hQt hQw hQs ha1 hrk hno
    have hcat2 : s2.cat = s.cat := hw2.2.1
    have hOG := outGood_spec L hL R ent2 E hE hR ent1 hO hc2 (by rw [hcat2]; exact hD0)
    rw [hcat2] at hOG
    refine hOG.mono (fun s3 hs3 => ?_) le_rfl
    obtain ⟨h3, hout⟩ := hs3
    have hc3 := hc2.spo (SPO.mono h3 (MO_MP hT))
    have keep : ∀ j, (j < 4 ∨ (23 ≤ j ∧ j < 28) ∨ j = 29) → s3.reg (lc tb j) = s.reg (lc tb j) :=
      fun j hj => (h3.reg (p2nMO_lc hT hj)).trans (hw2.reg (nMW_lc hT (by omega)))
    obtain ⟨p1', p2', p3', p4', p5', p6', p7', p8', p9', p10', p11', p12'⟩ := hc3.hP
    refine ⟨hc3.hS, p1', p2', p7', p9', hc.hdn, hc.ha,
      hg.trans ((hw2.gk.mono MW_MM).trans (h3.gk.mono (MO_MM hT))),
      hA.of (fun j h1 h2 => keep j (by omega)), by rw [keep 3 (by omega)]; omega, ?_, ?_⟩
    · rw [keep 3 (by omega), h3.2.1, hcat2]; exact hDC
    · exact ⟨S, hS, by rw [hout, hSb, hw2.2.2.1, ho]⟩
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem restP_spec {n d tb : ℕ} (hT : TB tb) {a : Src} {c0 : List Bool} {s1 s : St NR}
    {G : SimpleGraph (Fin n)} (h : OPost x w n d tb a c0 s1 G s) :
    Terminates x w (restP tb) s (fun s' => Ctx x w n d a (blkA n 0) tb s' ∧ GK x w (MM tb) s1 s' ∧
      s'.out = s.out ∧ s'.cat = s.cat ∧ s'.reg (lc tb 3) = s.reg (lc tb 3)) 9 := by
  obtain ⟨hS, hDim, hDd, hPe, hZf, hdn, ha, hg, hA, -, -, -⟩ := h
  have hG := hS.2.2.1
  have hR : RegOK w s := hS.2.2.2.1
  have hH : HeadsOK x s := hS.2.2.2.2.1
  have hT1 := hT.1
  have key : Terminates x w (restP tb) s (fun s' => s' =
      Op.sem x w (.mov RWb RRC) (Op.sem x w (.mov RWw RB) (Op.sem x w (.mov RWst RB)
      (Op.sem x w (.clr RPy) (Op.sem x w (.clr RMf) (Op.sem x w (.mov RSp (lc tb 27))
      (Op.sem x w (.mov RSw (lc tb 26)) (Op.sem x w (.mov RSt (lc tb 25))
      (Op.sem x w (.mov RSb (lc tb 24)) s))))))))) 9 :=
    T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op_seq (T_op rfl))))))))
  refine (Terminates.inv key hR hH).mono (fun S ⟨hSdef, hRS, hHS, hlS⟩ => ?_) le_rfl
  simp only [Op.sem] at hSdef
  have rd : ∀ q : Reg, q ≠ RSb → q ≠ RSt → q ≠ RSw → q ≠ RSp → q ≠ RMf → q ≠ RPy → q ≠ RWst →
      q ≠ RWw → q ≠ RWb → S.reg q = s.reg q := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [hSdef]
    simp only [setReg_reg', h1, h2, h3, h4, h5, h6, h7, h8, h9, if_false]
  have hcS : S.cat = s.cat := by rw [hSdef]; rfl
  have hoS : S.out = s.out := by rw [hSdef]; rfl
  have nlow : ∀ q : Reg, q.val < 16 → S.reg q = s.reg q := by
    intro q hq
    refine rd q ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro e; rw [e] at hq; revert hq; decide)
  have hS' : StdPre x w n S := stdpre_of hS nlow hRS hHS hlS
  have vRB : s.reg RB = gB n := hG.2.2.2.2.1
  have vRRC : s.reg RRC = gRC n := gl_RRC hG
  have vWb : S.reg RWb = gRC n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    exact vRRC
  have vWw : S.reg RWw = gB n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    exact vRB
  have vWst : S.reg RWst = gB n := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
    exact vRB
  have vPy : S.reg RPy = 0 := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
  have vMf : S.reg RMf = 0 := by
    rw [hSdef]
    simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
      lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
      if_false]
  have vS : S.reg RSb = a.sb ∧ S.reg RSt = a.st ∧ S.reg RSw = a.sw ∧ S.reg RSp = a.sp := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hA.1, hSdef]
      simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
        lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
        if_false]
    · rw [← hA.2.1, hSdef]
      simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
        lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
        if_false]
    · rw [← hA.2.2.1, hSdef]
      simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
        lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
        if_false]
    · rw [← hA.2.2.2, hSdef]
      simp (config := {decide := true}) (disch := norm_num) only [setReg_reg', lc_eq_iff hT,
        lc_eq_rg_iff hT, rg_eq_lc_iff hT, RSb, RSt, RSw, RSp, RMf, RB, RRC, RPy, RWst, RWw, RWb, if_true,
        if_false]
  have hPA : PA n d a S := by
    refine ⟨?_, ?_, vS.1, vS.2.1, vS.2.2.1, vS.2.2.2, ?_, vPy, ?_, vMf, vWst, vWw⟩
    · rw [rd Impl.RDim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hDim
    · rw [rd Impl.RDd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hDd
    · rw [rd RPe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hPe
    · rw [rd RZf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hZf
  have hb0 : blkA n 0 = gRC n := by unfold blkA; ring
  have hPR : ∀ q : Reg, (q = RSb ∨ q = RSt ∨ q = RSw ∨ q = RSp ∨ q = RMf ∨ q = RPy ∨ q = RWst ∨
      q = RWw ∨ q = RWb) → MM tb q := by
    intro q hq
    left
    rcases hq with e | e | e | e | e | e | e | e | e <;> (rw [e]; unfold ParamReg; decide)
  have hlc3 : S.reg (lc tb 3) = s.reg (lc tb 3) := by
    refine rd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact lc_ne_rg hT (by norm_num) (by norm_num)
  have hKp : Kp (MM tb) s S := by
    intro q hq
    apply rd <;> intro e <;> apply hq <;> apply hPR <;> simp only [e, true_or, or_true]
  have hgk : GK x w (MM tb) s S := ⟨hKp, hlS, hRS, hHS⟩
  refine ⟨⟨hT, hS', hPA, by rw [vWb, hb0], ha, hdn, ⟨0, ?_, rfl⟩⟩, hg.trans hgk, hoS, hcS, hlc3⟩
  have := hS.1
  have : 1 ≤ gS n := by unfold gS gN2; nlinarith
  omega
def DI (x : List Bool) (w n d tb : ℕ) (a : Src) (c0 : List Bool) (s1 : St NR) (o : List Bool)
    (rs k : ℕ) (s : St NR) : Prop :=
  (∃ wb, Ctx x w n d a wb tb s) ∧ GK x w (MM tb) s1 s ∧ s.out = o ∧ s.reg (lc tb 3) = rs ∧
  DC x n d a c0 s.cat k rs
theorem DI.set1 {n d tb : ℕ} {a : Src} {c0 : List Bool} {s1 : St NR} {o : List Bool} {rs k : ℕ}
    {s : St NR} (h : DI x w n d tb a c0 s1 o rs k s) {v : ℕ} (hv : v < 2 ^ w) :
    DI x w n d tb a c0 s1 o rs k (setReg s (lc tb 1) v) := by
  obtain ⟨⟨wb, hc⟩, hg, ho, h3, hD⟩ := h
  have hT := hc.hT
  refine ⟨⟨wb, hc.sp (SP.set hc.R hc.H (MP_lc hT (by norm_num)) hv)⟩,
    hg.trans (SP.set hc.R hc.H (MM_lc hT (by norm_num)) hv).gk, ho, ?_, hD⟩
  rw [setReg_reg_ne _ _ (fun e => by rw [lc_eq_iff hT (by norm_num) (by norm_num)] at e; omega)]
  exact h3
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem decBody_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n0 : ℕ} {G : SimpleGraph (Fin n0)} (hx : x = graphBits G)
    {d tb : ℕ} {a : Src} {c0 : List Bool} {s1 : St NR} {o : List Bool} {rs k : ℕ} {s : St NR}
    (h : DI x w n0 d tb a c0 s1 o rs k s) (hrs : rs ≤ 2 * gS n0) (hk : k < rs)
    (hi : s.reg (lc tb 1) = k) :
    Terminates x w (decBody L R ent2 tb) s
      (fun s' => DI x w n0 d tb a c0 s1 o rs (k + 1) s' ∧ s'.reg (lc tb 1) = k)
      (Bb x.length s.cat.length w n0 ^ 37) := by
  obtain ⟨⟨wb, hc⟩, hg, ho, h3, hDC⟩ := h
  have hT := hc.hT
  have hz := hc.sz
  have hN2 := hc.N2
  have hcat := hc.cat_ge
  have hzb := hz.hb
  set B := Bb x.length s.cat.length w n0 with hB
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n0 := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have p2 : B ^ 2 ≤ B ^ 36 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p37 : 4 * B ^ 36 ≤ B ^ 37 := by
    calc 4 * B ^ 36 ≤ B * B ^ 36 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 37 := by ring
  have hlen : gEB n0 ≤ c0.length := by rw [← hDC.1]; exact hcat
  obtain ⟨i0, j0, hij, hj, hco, hthr⟩ := hDC.2.2 k le_rfl hk
  have ht := thr_decomp hc.ha hc.hdn (p2_hdiag hx) hDC hN2 hij hj hco hthr
  unfold decBody
  refine Terminates.seq' (setWb_spec L hL hc 1 (by norm_num) hi (by omega)) (fun s2 hs2 => ?_)
    (B₂ := 3 * B ^ 36) (by show B ^ 2 + 3 * B ^ 36 ≤ B ^ 37; omega)
  obtain ⟨hc2, hw2⟩ := hs2
  have hcat2 : s2.cat = s.cat := hw2.2.1
  have hDP := decompP_spec L hL R ent2 E hE hR ent1 hO hc2 i0 j0
    (bitsVal c0 (blkA n0 k + (i0 * gN2 n0 + j0) * gB n0) (gB n0)) hij hj
    (by rw [hcat2]; exact hco.hdr) (bitsVal_lt _ _ _) (by rw [hcat2]; exact ht)
  rw [hcat2] at hDP
  refine hDP.mono (fun s3 hs3 => ?_) le_rfl
  obtain ⟨hcat3, h5⟩ := hs3
  have keep : ∀ j, j < 4 → s3.reg (lc tb j) = s.reg (lc tb j) :=
    fun j hj => (h5.reg (p2nMS_lc hT (by omega))).trans (hw2.reg (nMW_lc hT (by omega)))
  refine ⟨⟨⟨_, hc2.spc (h5.mono MS_MP)⟩,
    hg.trans ((hw2.gk.mono MW_MM).trans (h5.gk.mono MS_MM)),
    by rw [h5.2.2.1, hw2.2.2.1, ho], by rw [keep 3 (by norm_num)]; exact h3, ?_⟩,
    by rw [keep 1 (by norm_num)]; exact hi⟩
  rw [hcat3]
  exact DC_decomp hDC hk hrs hlen hN2 hij hj hco
theorem decLoop_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n0 : ℕ} {G : SimpleGraph (Fin n0)} (hx : x = graphBits G)
    {d tb : ℕ} {a : Src} {c0 : List Bool} {s1 : St NR} {o : List Bool} {rs : ℕ} {s : St NR}
    (h : DI x w n0 d tb a c0 s1 o rs 0 s) (hrs : rs ≤ 2 * gS n0) :
    Terminates x w (decLoop L R ent2 tb) s
      (fun s' => (∃ wb, Ctx x w n0 d a wb tb s') ∧ GK x w (MM tb) s1 s' ∧ s'.out = o ∧ s'.cat = c0)
      (Bb x.length s.cat.length w n0 ^ 39) := by
  obtain ⟨wb, hc⟩ := h.1
  have hT := hc.hT
  have hz := hc.sz
  have hbw := hz.base_lt_w
  have hzS := hz.hS
  have hzb := hz.hb
  set B := Bb x.length s.cat.length w n0 with hB
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n0 := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have hN : rs < 2 ^ w := by omega
  have hin : lc tb 1 ≠ lc tb 3 := fun e => by
    rw [lc_eq_iff hT (by norm_num) (by norm_num)] at e; omega
  have hlen1 : s.cat.length = (setReg s (lc tb 1) 0).cat.length := rfl
  refine (forC_spec (i := lc tb 1) (n := lc tb 3) (fun k s' => DI x w n0 d tb a c0 s1 o rs k s')
    rs (B ^ 37) hN hin ?_ s (h.set1 (by omega)) h.2.2.2.1).mono
    (fun s' h' => ⟨h'.1.1, h'.1.2.1, h'.1.2.2.1, DC_done h'.1.2.2.2.2⟩) ?_
  · intro k s' hk hI hi hn
    have hlen : s'.cat.length = s.cat.length := hI.2.1.2.1.trans h.2.1.2.1.symm
    have := decBody_spec L hL R ent2 E hE hR ent1 hO hx hI hrs hk hi
    rw [hlen] at this
    exact this.mono (fun s'' ⟨hF, h0⟩ => ⟨hF.set1 (by omega), h0, hF.2.2.2.1⟩) le_rfl
  · have q1 : rs + 1 ≤ B := by omega
    have p37 : 2 ≤ B ^ 37 := le_trans (by omega : 2 ≤ B) (Nat.le_self_pow (by norm_num) B)
    have p38 : 2 * B + 1 ≤ B ^ 38 := by
      have : B * B ≤ B ^ 38 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith
    calc (rs + 1) * (B ^ 37 + 2) + 1 ≤ B * (B ^ 37 + 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ q1) 1
      _ = B ^ 38 + (2 * B + 1) := by ring
      _ ≤ B ^ 38 + B ^ 38 := Nat.add_le_add_left p38 _
      _ = 2 * B ^ 38 := by ring
      _ ≤ B * B ^ 38 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 39 := by ring
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem p2Tot_val : p2Tot = 344 := rfl
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode) (E : EngOps) (I : ImpOps)
  (hI : ImpOK E I)
include hL hI
theorem p2Run_spec (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) (hTN : TwoNuEqIffPM) (hSR : SelfRedCorrect) (hB : Bridge1)
    (hP2 : Phase2Dichotomy) (hDP : DetPolyBound) (hTd : TdegViaEval) (hDPM : DummyHasPM)
    (n : ℕ) (G : SimpleGraph (Fin n)) (d tb : ℕ) (s : St NR)
    (hx : x = graphBits G) (hS : StdPre x w n s) (hd : d = n - 2 * matchingNumber G)
    (hDd : s.reg RDd = d) (hD : s.reg RDim = n + d)
    (hpe : (opar s).pe = 0) (hzf : (opar s).zf = 0) (hmf : (opar s).mf = 0)
    (hsw : (opar s).sw ≤ gB n) (hsp : (opar s).sp ≤ 1)
    (hsrc : ∀ e, e < gS n → (opar s).sb + e * (opar s).st + (opar s).sw ≤ gRC n)
    (haV : ∀ i j, i < n + d → j < n + d →
      1 ≤ aV s.cat (gN2 n) (opar s) i j ∧ aV s.cat (gN2 n) (opar s) i j ≤ 2 ^ gB n)
    (hrk : (M1 x s.cat n (opar s)).rank = n + d)
    (htb : 64 ≤ tb) (htb2 : tb + p2Tot ≤ NR) :
    Terminates x w (p2Run L R ent2 I tb) s
      (fun s' => (∃ S, IsPMPairs (dummyG G d) S ∧ s'.out = s.out ++ p2Bits n d S) ∧
        s'.cat = s.cat ∧ (∀ q, ¬ ParamReg q → ¬ Scr tb p2Tot q → s'.reg q = s.reg q) ∧
        RegOK w s' ∧ HeadsOK x s')
      (pc n x.length s.cat.length w 50) := by
  have hT : TB tb := ⟨htb, htb2⟩
  have hdn : d ≤ n := by omega
  have hz := stdpre_sz hS
  have hzb := hz.hb
  set B := Bb x.length s.cat.length w n with hB'
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB gLg; omega)
    omega
  have p39 : B ^ 39 ≤ B ^ 43 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p42 : B ^ 42 ≤ B ^ 43 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p20 : 20 ≤ B ^ 43 := le_trans (by omega : 20 ≤ B) (Nat.le_self_pow (by norm_num) B)
  have p44 : 4 * B ^ 43 ≤ B ^ 44 := by
    calc 4 * B ^ 43 ≤ B * B ^ 43 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 44 := by ring
  have p50 : B ^ 44 ≤ B ^ 50 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have ha : AOK n (p2src s) := ⟨hsw, hsp, hsrc⟩
  have hPMd : ∃ S, IsPMPairs (dummyG G d) S := by rw [hd]; exact hDPM G
  rw [pc_eq]
  unfold p2Run
  refine Terminates.seq' (setupP_spec hT hS hdn hDd hD hpe hzf hmf ha) (fun s2 hs2 => ?_)
    (B₂ := B ^ 43 + (B ^ 42 + (9 + B ^ 39)))
    (by show 11 + (B ^ 43 + (B ^ 42 + (9 + B ^ 39))) ≤ B ^ 50; omega)
  obtain ⟨hc2, hg2, hcat2, hout2, hA2, hl2, h29⟩ := hs2
  have hFI : FI x w n d tb (p2src s) s.cat s2 0 s2 :=
    ⟨⟨_, hc2⟩, ⟨Kp.refl _ _, rfl, hc2.R, hc2.H⟩, rfl, h29, hA2,
      Or.inl ⟨hl2, by rw [hcat2]; exact DC_init n d _ _⟩⟩
  have hF := fwdLoop_spec L hL R ent2 E hE hR ent1 hO hx hFI
  rw [hcat2] at hF
  refine Terminates.seq' hF (fun s3 hs3 => ?_) (B₂ := B ^ 42 + (9 + B ^ 39)) le_rfl
  have hlen3 : s3.cat.length = s.cat.length := by rw [hs3.2.1.2.1, hcat2]
  have hOP := outPhase_spec L hL R ent2 E I hI hE hR ent1 hO hTN hSR hB hP2 hDP hTd hx hPMd
    (opar s) hD hDd hzf hmf hpe rfl rfl rfl rfl (fun i j hi hj => (haV i j hi hj).1) hrk hs3
  rw [hlen3] at hOP
  refine Terminates.seq' hOP (fun s4 hs4 => ?_) (B₂ := 9 + B ^ 39) le_rfl
  refine Terminates.seq' (restP_spec hT hs4) (fun s5 hs5 => ?_) (B₂ := B ^ 39) le_rfl
  obtain ⟨hc5, hg5, hout5, hcat5, hl35⟩ := hs5
  obtain ⟨-, -, -, -, -, -, -, hg4, -, hrs, hDC4, hPM⟩ := hs4
  have hDI : DI x w n d tb (p2src s) s.cat s2 s4.out (s4.reg (lc tb 3)) 0 s5 :=
    ⟨⟨_, hc5⟩, hg5, hout5, hl35, by rw [hcat5]; exact hDC4⟩
  have hlen5 : s5.cat.length = s.cat.length := by rw [hg5.2.1, hcat2]
  have hDL := decLoop_spec L hL R ent2 E hE hR ent1 hO hx hDI hrs
  rw [hlen5] at hDL
  refine hDL.mono (fun s6 hs6 => ?_) le_rfl
  obtain ⟨-, hg6, hout6, hcat6⟩ := hs6
  have hgk := hg2.trans hg6
  obtain ⟨S, hS', hSo⟩ := hPM
  refine ⟨⟨S, hS', by rw [hout6, hSo, hout2]⟩, hcat6, fun q h1 h2 => hgk.1 q ?_, hgk.2.2.1, hgk.2.2.2⟩
  rintro (e | e)
  · exact h1 e
  · rw [p2Tot_val] at h2; exact h2 e
end
end CatalyticMatching.Impl.P2
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def mkP2 (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (I : ImpOps) : P2Ops :=
  ⟨fun tb => P2.p2Run L R ent2 I tb⟩
theorem mkP2_ok (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (I : ImpOps)
    (hL : LibOK L) (hE : EngOK E) (hR : RankOK E R) (hO : OracleOK ent1 ent2) (hI : ImpOK E I)
    (hB : Bridge1) (hP2 : Phase2Dichotomy) (hT : TdegViaEval) (hDP : DetPolyBound)
    (hSR : SelfRedCorrect) (hTN : TwoNuEqIffPM) (hDPM : DummyHasPM) :
    P2OK (mkP2 L E R ent1 ent2 I) :=
  ⟨fun x w n G d tb s hx hS hd hDd hD hpe hzf hmf hsw hsp hsrc haV hrk htb htb2 =>
    P2.p2Run_spec L hL R ent2 E I hI hE hR ent1 hO hTN hSR hB hP2 hDP hT hDPM n G d tb s hx hS hd
      hDd hD hpe hzf hmf hsw hsp hsrc haV hrk htb htb2⟩
end CatalyticMatching.Impl
end


