-- Prove2me | Definitions.hex_45.hex_cf.Def_CCT_PC_U2
-- name    : CCT_PC_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:24:28.192632+00:00
-- url     : https://prove2.me/theorems/45cf6abb-2a7d-5cf1-82ab-1fd738128d1a
-- title:
--   Plain compilation of the flow-oracle reduction, support unit 2
-- statement:
--   Support unit 2 of the verified compilation of the rooted reduction into a plain word program, used to prove `compile_flow_oracle`: each oracle call is replaced by a nested run of a given fixed-pair flow program inside a dictionary-based virtual machine. It bundles the Lean modules `PCDW_Load`, `PCDW_Ext1`, `PCDW_Ext`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (Theorem 1.1: each oracle call replaced by a fixed-pair flow algorithm) and Section 4; verified plain-program implementation.

import Definitions.hex_ff.hex_14.Def_CCT_PC_U1

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wl_srcRev (i : ℕ) (hi : 3 ≤ i) (h : (i - 3) % 3 = 0) :
    srcIdx true i = i + 1 ∧ srcIdx true (i + 1) = i ∧ srcIdx true (i + 1 + 1) = i + 1 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [srcIdx, true_and] <;> split_ifs <;> omega

theorem wl_loadWord_ne {rev : Bool} {A0 : St W} {k : ℕ} (hk : k ≠ 2) :
    loadWord rev A0 k = A0.e (srcIdx rev k) := by simp [loadWord, hk]

theorem wl_fwd1 {rev : Bool} {A0 A : St W} {k N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L)
    (hk2 : k ≠ 2) (hsi : srcIdx rev k = k)
    (hLS : wl_LS rev A0 A k N) (hI : A.v lI = BitVec.ofNat W k)
    (hc : ∀ A' N', wl_LS rev A0 A' (k + 1) N' → A'.v lI = BitVec.ofNat W (k + 1) →
      A'.v lC = A.v lC → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.eget dIN lI :: .mov dKEY lI :: dset J0 :: .add lI lI lONE :: r)) A N
      (1 + (2 + (wl_G L + 50 + (1 + c2)))) P2 := by
  refine wl_store_e lI lI (by decide) (by decide) hW1 hwin hk hk hLS hI hI ?_ ?_
  · rw [wl_loadWord_ne hk2, hsi]
  · intro A1 N1 hLS1 hv
    refine wl_RP.step (HExec.add _ _ _ _)
      (hc _ _ (wl_LS_setv hLS1 lI (by decide) (by decide) (by decide) (by decide) _) ?_ ?_)
    · rw [St.setv_v, if_pos rfl, hv lI (by decide) (by decide), hI, hLS1.2.2.1, wl_ofNat_succ]
    · simp [show lC ≠ lI by decide, hv lC (by decide) (by decide)]

theorem wl_fwdV {rev : Bool} {A0 A : St W} {N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hL : 3 ≤ L)
    (hLS : wl_LS rev A0 A 2 N) (hI : A.v lI = BitVec.ofNat W 2)
    (hc : ∀ A' N', wl_LS rev A0 A' 3 N' → A'.v lI = BitVec.ofNat W 3 →
      wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.mov dIN wMODE :: .mov dKEY lI :: dset J0 :: .add lI lI lONE :: r)) A N
      (2 + (2 + (wl_G L + 50 + (1 + c2)))) P2 := by
  obtain ⟨hD, hN, h1, hF⟩ := hLS
  refine wl_RP.step (HExec.mov dIN wMODE A) (wl_RP.step (HExec.mov dKEY lI _) ?_)
  refine wl_dset (k := 2) hW1 hwin (by omega)
    (vm_dinv_setv (vm_dinv_setv hD _ (by decide) _) _ (by decide) _) hN ?_ ?_ ?_
  · simp [show lI ≠ dIN by decide, hI]
  · simp [show dIN ≠ dKEY by decide, loadWord, hF.1 wMODE (by decide)]
  · intro A' N' hD' hN' hDF
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ J0.kv → A'.v x = A.v x := by
      intro x hx hx0; rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    have hLS' : wl_LS rev A0 A' 3 N' :=
      ⟨hD', hN', by rw [hv lONE (by decide) (by decide)]; exact h1,
        wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)⟩
    refine wl_RP.step (HExec.add _ _ _ _)
      (hc _ _ (wl_LS_setv hLS' lI (by decide) (by decide) (by decide) (by decide) _) ?_)
    rw [St.setv_v, if_pos rfl, hv lI (by decide) (by decide), hI, hLS'.2.2.1, wl_ofNat_succ]

theorem wl_rev3 {A0 A : St W} {i N L c2 : ℕ} {r : List HS} {P2 : St W → ℕ → Prop}
    (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hi3 : 3 ≤ i) (him : (i - 3) % 3 = 0)
    (hiL : i + 3 ≤ L) (hLS : wl_LS true A0 A i N) (hI : A.v lI = BitVec.ofNat W i)
    (hc : ∀ A' N', wl_LS true A0 A' (i + 3) N' → A'.v lI = BitVec.ofNat W (i + 3) →
      A'.v lC = A.v lC → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (triRev ++ r)) A N
      (1 + (1 + (2 + (wl_G L + 50 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + c2)))))))))))) P2 := by
  simp only [triRev, List.cons_append, List.nil_append]
  obtain ⟨s1, s2, s3⟩ := wl_srcRev i hi3 him
  have one := hLS.2.2.1
  refine wl_RP.step (HExec.add lT lI lONE A) ?_
  have hLS1 := wl_LS_setv hLS lT (by decide) (by decide) (by decide) (by decide) (A.v lI + A.v lONE)
  have hT1 : (A.setv lT (A.v lI + A.v lONE)).v lT = BitVec.ofNat W (i + 1) := by
    rw [St.setv_v, if_pos rfl, hI, one, wl_ofNat_succ]
  have hI1 : (A.setv lT (A.v lI + A.v lONE)).v lI = BitVec.ofNat W i := by
    simp [show lI ≠ lT by decide, hI]
  have hC1 : (A.setv lT (A.v lI + A.v lONE)).v lC = A.v lC := by simp [show lC ≠ lT by decide]
  refine wl_store_e lT lI (by decide) (by decide) hW1 hwin (by omega) (by omega) hLS1 hT1 hI1
    (by rw [wl_loadWord_ne (by omega), s1]) ?_
  intro A2 N2 hLS2 hv2
  refine wl_store_e (src := i) lI lT (by decide) (by decide) hW1 hwin (by omega) (by omega) hLS2
    (by rw [hv2 lI (by decide) (by decide), hI1]) (by rw [hv2 lT (by decide) (by decide), hT1])
    (by rw [wl_loadWord_ne (by omega), s2]) ?_
  intro A3 N3 hLS3 hv3
  refine wl_RP.step (HExec.add lT lT lONE A3) ?_
  have hLS4 := wl_LS_setv hLS3 lT (by decide) (by decide) (by decide) (by decide)
    (A3.v lT + A3.v lONE)
  have hT4 : (A3.setv lT (A3.v lT + A3.v lONE)).v lT = BitVec.ofNat W (i + 1 + 1) := by
    rw [St.setv_v, if_pos rfl, hv3 lT (by decide) (by decide), hv2 lT (by decide) (by decide), hT1,
      hLS3.2.2.1, wl_ofNat_succ]
  refine wl_store_e (src := i + 1 + 1) lT lT (by decide) (by decide) hW1 hwin (by omega)
    (by omega) hLS4 hT4 hT4 (by rw [wl_loadWord_ne (by omega), s3]) ?_
  intro A5 N5 hLS5 hv5
  refine wl_RP.step (HExec.add lI lT lONE A5)
    (hc _ _ (wl_LS_setv hLS5 lI (by decide) (by decide) (by decide) (by decide) _) ?_ ?_)
  · rw [St.setv_v, if_pos rfl, hv5 lT (by decide) (by decide), hT4, hLS5.2.2.1, wl_ofNat_succ]
  · simp [show lC ≠ lI by decide, hv5 lC (by decide) (by decide), show lC ≠ lT by decide,
      hv3 lC (by decide) (by decide), hv2 lC (by decide) (by decide), hC1]

def wl_Inv (rev : Bool) (A0 : St W) (m : ℕ) (j : ℕ) (A : St W) (N : ℕ) : Prop :=
  wl_LS rev A0 A (3 + 3 * j) N ∧ A.v lI = BitVec.ofNat W (3 + 3 * j) ∧
    (A.v lC).toInt = (j : ℤ) - m

theorem wl_Inv_next {rev : Bool} {A0 A : St W} {m j N : ℕ} (hW1 : 1 ≤ W) (hj : j < m)
    (hLS : wl_LS rev A0 A (3 + 3 * j + 1 + 1 + 1) N)
    (hI : A.v lI = BitVec.ofNat W (3 + 3 * j + 1 + 1 + 1)) (hC : (A.v lC).toInt = (j : ℤ) - m) :
    wl_Inv rev A0 m (j + 1) (A.setv lC (A.v lC + A.v lONE)) N := by
  have e : 3 + 3 * (j + 1) = 3 + 3 * j + 1 + 1 + 1 := by ring
  unfold wl_Inv; rw [e]
  refine ⟨wl_LS_setv hLS lC (by decide) (by decide) (by decide) (by decide) _,
    by simp [show lI ≠ lC by decide, hI], ?_⟩
  rw [St.setv_v, if_pos rfl, hLS.2.2.1, wl_toInt_succ hW1 hC (by omega)]; push_cast; ring

theorem wl_body (rev : Bool) (A0 : St W) (m L : ℕ) (hL : L = 3 + 3 * m) (hW1 : 1 ≤ W)
    (hwin : Win W (8 * L + 8)) (j : ℕ) (hj : j < m) (A : St W) (N : ℕ)
    (h : wl_Inv rev A0 m j A N) :
    wl_RP O (seqs ((if rev then triRev else triFwd) ++ [.add lC lC lONE])) A N
      (3 * wl_G L + 200) (wl_Inv rev A0 m (j + 1)) := by
  obtain ⟨hLS, hI, hC⟩ := h
  cases rev
  · rw [if_neg (by decide)]
    simp only [triFwd, List.cons_append, List.nil_append]
    refine wl_RP.le (c := 1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 +
      (wl_G L + 50 + (1 + (1 + 0))))))))))))) ?_ (by omega)
    have hs : ∀ k, srcIdx false k = k := fun k => by simp [srcIdx]
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) hLS hI (fun A1 N1 h1 hI1 hC1 => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) h1 hI1 (fun A2 N2 h2 hI2 hC2 => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) h2 hI2 (fun A3 N3 h3 hI3 hC3 => ?_)
    exact wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil (wl_Inv_next hW1 hj h3 hI3
      (by rw [hC3, hC2, hC1, hC])))
  · rw [if_pos rfl]
    refine wl_RP.le (wl_rev3 (r := [.add lC lC lONE]) (c2 := 1 + 0) hW1 hwin (by omega)
      (by omega) (by omega) hLS hI (fun A3 N3 h3 hI3 hC3 => ?_)) (by omega)
    exact wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil (wl_Inv_next hW1 hj h3 hI3
      (by rw [hC3, hC])))

theorem loadIn_spec : LoadSpec := by
  intro W O rev A m hD hM hwin
  have hW1 := wl_W1 hwin
  set L := 3 + 3 * m with hL
  have hmW : m < 2 ^ (W - 1) := by unfold Win at hwin; omega
  suffices H : ∃ c, c ≤ L * (cGet * (Nat.size L + 1) ^ 2 + 100) + 100 ∧
      wl_RP O (loadIn rev) A 0 c (fun A' N' => wl_LS rev A A' L N') by
    obtain ⟨c, hc, t, A', N', E, hLS, ht⟩ := H
    refine ⟨N', hLS.2.1, t, A', E, ⟨hLS.1, hLS.2.2.2⟩, ?_⟩
    have : isum 0 = 0 := by simp [isum]
    rw [this] at ht; omega
  refine ⟨cC 1 + (cC 0 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + (2 + (2 + (wl_G L + 50 + (1 + (cC 0 + (1 + ((m * (3 * wl_G L + 200 + 5) + 5) + 0)))))))))))))))), ?le, ?main⟩
  case main =>
    unfold loadIn
    refine wl_RP.step (HExec.setc lONE 1 A) ?_
    have LS0 : wl_LS rev A (A.setv lONE (BitVec.ofInt W 1)) 0 0 := by
      refine ⟨?_, le_rfl, by simp, ?_⟩
      · rw [wl_loadmap_zero]; exact vm_dinv_setv hD _ (by decide) _
      · exact ⟨fun x hx => by
          simp [show x ≠ lONE from fun e => by rw [e] at hx; revert hx; decide],
          by simp [show J1.kv ≠ lONE by decide], fun _ _ => rfl, rfl⟩
    refine wl_RP.step (HExec.setc lI 0 _) ?_
    have LS0' := wl_LS_setv LS0 lI (by decide) (by decide) (by decide) (by decide)
      (BitVec.ofInt W 0)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (by simp [srcIdx]) LS0' (by simp)
      (fun A3 N3 h3 hI3 _ => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (by simp [srcIdx]) h3 hI3
      (fun A4 N4 h4 hI4 _ => ?_)
    refine wl_fwdV hW1 hwin (by omega) h4 hI4 (fun A5 N5 h5 hI5 => ?_)
    refine wl_RP.step (HExec.setc lC 0 A5) ?_
    refine wl_RP.step (HExec.sub lC lC wM _) ?_
    have hInv0 : wl_Inv rev A m 0 (((A5.setv lC (BitVec.ofInt W 0))).setv lC
        ((A5.setv lC (BitVec.ofInt W 0)).v lC - (A5.setv lC (BitVec.ofInt W 0)).v wM)) N5 := by
      unfold wl_Inv; simp only [Nat.mul_zero, Nat.add_zero]
      have hS := wl_LS_setv h5 lC (by decide) (by decide) (by decide) (by decide)
        (BitVec.ofInt W 0)
      refine ⟨wl_LS_setv hS lC (by decide) (by decide) (by decide) (by decide) _,
        by simp [show lI ≠ lC by decide, hI5], ?_⟩
      have hw : A5.v wM = BitVec.ofNat W m := by rw [h5.2.2.2.1 wM (by decide), hM]
      simp only [St.setv_v, if_true, show wM ≠ lC by decide, if_false, hw]
      rw [wl_neg_toInt hW1 hmW]; push_cast; ring
    refine wl_RP.cons (wl_loop (O := O) lC _ m (3 * wl_G L + 200) (wl_Inv rev A m)
      (fun k A N _ h => h.2.2) (fun k hk B N h => wl_body rev A m L hL hW1 hwin k hk B N h)
      _ N5 hInv0) (fun A8 N8 h8 => wl_RP.nil h8.1)
  case le =>
    simp only [cC_0, cC_1, wl_G]
    have e1 : L * (cGet * (Nat.size L + 1) ^ 2 + 100) =
        3 * (cGet * (Nat.size L + 1) ^ 2) + 300 + 3 * (m * (cGet * (Nat.size L + 1) ^ 2)) +
          300 * m := by rw [hL]; ring
    have e2 : m * (3 * (cGet * (Nat.size L + 1) ^ 2) + 200 + 5) =
        3 * (m * (cGet * (Nat.size L + 1) ^ 2)) + 205 * m := by ring
    rw [e1, e2]
    generalize m * (cGet * (Nat.size L + 1) ^ 2) = X
    generalize cGet * (Nat.size L + 1) ^ 2 = G
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wx_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eoc := ha I.oc (by simp [DI.arrs])
  have epw := ha I.pw (by simp [DI.arrs])
  have elk := ha I.lk (by simp [DI.arrs])
  have elv := ha I.lv (by simp [DI.arrs])
  exact ⟨L, by rw [hk]; exact h1, fun i => by rw [eoc]; exact h2 i,
    fun i hi => by rw [epw]; exact h3 i hi, h4, h5,
    fun i j hj => by rw [elk, elv]; exact h6 i j hj, h7, h8, h9⟩

theorem wx_W {n : ℕ} (hw : Win W n) : 1 ≤ W := by
  rcases Nat.eq_zero_or_pos W with h | h
  · exfalso; unfold Win at hw
    have : 2 ^ (W - 1) = 1 := by subst h; rfl
    omega
  · exact h

theorem wx_win_lt {n : ℕ} (hw : Win W n) : n < 2 ^ (W - 1) := by unfold Win at hw; omega

theorem wx_win_mono {a b : ℕ} (h : a ≤ b) (hw : Win W b) : Win W a := by unfold Win at *; omega

theorem wx_toInt_ofInt (hW : 1 ≤ W) {a : ℤ} (h1 : -2 ^ (W - 1) ≤ a) (h2 : a < 2 ^ (W - 1)) :
    (BitVec.ofInt W a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem wx_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast]
  have h1 : (k : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hk
  have h2 : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact wx_toInt_ofInt hW (by omega) h1

theorem wx_nat_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt.toNat = k := by
  rw [wx_toInt_ofNat hW hk]; simp

theorem wx_ofInt_succ (z : ℤ) : BitVec.ofInt W z + 1 = BitVec.ofInt W (z + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofInt W 1 by simp, ← BitVec.ofInt_add]

theorem wx_ofNat_succ (k : ℕ) : BitVec.ofNat W k + 1 = BitVec.ofNat W (k + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem wx_cnt0 (n : ℕ) :
    BitVec.ofInt W 0 - BitVec.ofNat W n = BitVec.ofInt W (((0 : ℕ) : ℤ) - n) := by
  rw [← BitVec.ofInt_natCast, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 1 <;> push_cast <;> ring

theorem wx_cnt_step (k n : ℕ) :
    BitVec.ofInt W ((k : ℤ) - n) + 1 = BitVec.ofInt W (((k + 1 : ℕ) : ℤ) - n) := by
  rw [wx_ofInt_succ]; congr 1 <;> push_cast <;> ring

theorem wx_cnt_toInt (hW : 1 ≤ W) {k n : ℕ} (hk : k ≤ n) (hn : n < 2 ^ (W - 1)) :
    (BitVec.ofInt W ((k : ℤ) - n)).toInt = (k : ℤ) - n := by
  have : (n : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hn
  have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact wx_toInt_ofInt hW (by omega) (by omega)

def wx_RInv (A : St W) (n L : ℕ) (k : ℕ) (B : St W) : Prop :=
  B.v fK = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v fP = BitVec.ofNat W (L + k) ∧
  B.v fV = BitVec.ofNat W k ∧ B.v fONE = 1 ∧ B.a = A.a ∧
  ∀ j : ℕ, B.e j = if L ≤ j ∧ j < L + k then A.a aX (j - L) else A.e j

theorem finishR_spec : FinishRSpec := by
  intro W O A n L hn hL hwn hLn
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  set A5 := ((((A.setv fONE (BitVec.ofInt W 1)).setv fP
    ((A.setv fONE (BitVec.ofInt W 1)).v wL)).setv fV (BitVec.ofInt W 0)).setv fK
    (BitVec.ofInt W 0)) with hA5
  set A6 := A5.setv fK (A5.v fK - A5.v wN) with hA6
  have h0 : wx_RInv A n L 0 A6 := by
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]
      exact hL
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]; simp
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]; simp
    · intro j; simp [hA6, hA5] <;> omega
  obtain ⟨tl, A', El, hI, htl⟩ := hloop_count' (O := O) fK
    (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE, .add fV fV fONE, .add fK fK fONE ])
    n (cA aX + 4) (wx_RInv A n L)
    (fun k B hk hB => by rw [hB.1]; exact wx_cnt_toInt hW hk hnlt)
    (fun k hk B hB => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
      have hv0 : 0 ≤ (B.v fV).toInt := by rw [b3, wx_toInt_ofNat hW (by omega)]; omega
      have hvw : Win W (B.nat fV) := by
        unfold St.nat; rw [b3, wx_nat_ofNat hW (by omega)]; exact wx_win_mono hk.le hwn
      set B1 := B.setv fXT (B.a aX (B.nat fV)) with hB1
      have hp0 : 0 ≤ (B1.v fP).toInt := by
        simp only [hB1, St.setv_v, show fP ≠ fXT by decide, if_false]
        rw [b2, wx_toInt_ofNat hW (by omega)]; omega
      set B2 := B1.sete (B1.nat fP) (B1.v fXT) with hB2
      refine ⟨_, _, HExec.seqs_cons (HExec.aget _ _ _ B hv0 hvw) (HExec.seqs_cons
        (HExec.eset _ _ B1 hp0) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
          (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _))))), ?_,
        by omega⟩
      have nP : B1.nat fP = L + k := by
        unfold St.nat; simp only [hB1, St.setv_v, show fP ≠ fXT by decide, if_false]
        rw [b2, wx_nat_ofNat hW (by omega)]
      have nV : B.nat fV = k := by unfold St.nat; rw [b3, wx_nat_ofNat hW (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b1, b4, wx_cnt_step]
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b2, b4, wx_ofNat_succ]; rfl
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b3, b4, wx_ofNat_succ]
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        exact b4
      · simp [hB2, hB1, b5]
      · intro j
        have hx : B1.v fXT = A.a aX k := by simp [hB1, nV, b5]
        simp only [St.setv_e, St.sete_e]
        rw [nP, hx, show B1.e j = B.e j from rfl, b6]
        by_cases hj : j = L + k
        · subst hj; simp
        · rw [if_neg hj]
          by_cases h1 : L ≤ j ∧ j < L + k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)])
    A6 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
    (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
      (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons El (HExec.seqs_nil _)))))), ?_, ?_⟩
  · intro j; rw [hI.2.2.2.2.2 j]
  · have := cA_le aX
    rw [cC_1, cC_0]
    have h2 := Nat.mul_le_mul_left n (show cA aX + 4 + 5 ≤ 100 by omega)
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wx_xf_refl (arr : Fin NA) (A : St W) : XFrame arr A A :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

theorem wx_xf_trans {arr : Fin NA} {A B C : St W} (h1 : XFrame arr A B) (h2 : XFrame arr B C) :
    XFrame arr A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], by rw [h2.2.1, h1.2.1],
    fun t ht hta => by rw [h2.2.2.1 t ht hta, h1.2.2.1 t ht hta], by rw [h2.2.2.2, h1.2.2.2]⟩

theorem wx_xf_setv (arr : Fin NA) (A : St W) (y : Fin NV) (w : BitVec W) (hy : y.val < 32)
    (hk : y ≠ J1.kv) : XFrame arr A (A.setv y w) := by
  refine ⟨fun x hx => ?_, ?_, fun _ _ _ => rfl, rfl⟩
  · have : x ≠ y := fun e => by subst e; omega
    simp [this]
  · simp [Ne.symm hk]

theorem wx_xf_seta (arr : Fin NA) (A : St W) (k : ℕ) (w : BitVec W) :
    XFrame arr A (A.seta arr k w) := by
  refine ⟨fun _ _ => rfl, rfl, fun t _ hta => ?_, rfl⟩
  funext l; simp [hta]

theorem wx_xf_dframe (arr : Fin NA) {A B : St W} (h : DFrame J0 A B) : XFrame arr A B := by
  refine ⟨fun x hx => h.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
    h.1 _ (by decide) (by decide), fun t ht _ => h.2.1 t (fun hm => ?_), h.2.2.1⟩
  have := pcdw_J0_lt t hm; omega

def wx_XInv (arr : Fin NA) (A : St W) (M : BitVec W → BitVec W) (N n L : ℕ) (k : ℕ)
    (B : St W) : Prop :=
  DInv J0 B M N ∧ B.v lC = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v lI = BitVec.ofNat W (L + k) ∧
  B.v lU = BitVec.ofNat W k ∧ B.v lONE = 1 ∧
  (∀ v < k, B.a arr v = M (BitVec.ofNat W (L + v))) ∧ XFrame arr A B

theorem extract_spec : ExtractSpec := by
  intro W O arr harr A M N n L hD hn hL hw4 hwn hLn
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  have harr0 : arr ∉ J0.arrs := fun hm => by have := pcdw_J0_lt arr hm; omega
  set A2 := (A.setv lONE (BitVec.ofInt W 1)).setv lC (BitVec.ofInt W 0) with hA2
  set A3 := A2.setv lC (A2.v lC - A2.v wN) with hA3
  set A4 := A3.setv lI (A3.v wL) with hA4
  set A5 := A4.setv lU (BitVec.ofInt W 0) with hA5
  have h0 : wx_XInv arr A M N n L 0 A5 := by
    refine ⟨wx_dinv_congr hD ?_ (fun _ _ => rfl), ?_, ?_, ?_, ?_, fun v hv => absurd hv (by omega), ?_⟩
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      rw [hL]; rfl
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      simp
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      simp
    · exact wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans
        (wx_xf_setv arr _ lONE _ (by decide) (by decide)) (wx_xf_setv arr _ lC _ (by decide) (by decide)))
        (wx_xf_setv arr _ lC _ (by decide) (by decide))) (wx_xf_setv arr _ lI _ (by decide) (by decide)))
        (wx_xf_setv arr _ lU _ (by decide) (by decide))
  obtain ⟨tl, A', El, hI, htl⟩ := hloop_count' (O := O) lC
    (seqs [ .mov dKEY lI, dget J0, .aset arr lU dVAL, .add lI lI lONE,
      .add lU lU lONE, .add lC lC lONE ])
    n (cGet * (Nat.size N + 1) ^ 2 + 35) (wx_XInv arr A M N n L)
    (fun k B hk hB => by rw [hB.2.1]; exact wx_cnt_toInt hW hk hnlt)
    (fun k hk B hB => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hB
      set B1 := B.setv dKEY (B.v lI) with hB1
      have d1 : DInv J0 B1 M N := wx_dinv_congr b0 (by simp (config := { decide := true }) [hB1])
        (fun _ _ => rfl)
      obtain ⟨t2, B2, E2, ⟨d2, hval, hfr⟩, ht2⟩ := dget_spec W O J0 J0_good B1 M N d1 hw4
      have kp : ∀ x : Fin NV, 23 ≤ x.val → x ≠ J0.kv → x ≠ dKEY → B2.v x = B.v x := by
        intro x hx hx0 hxk; rw [hfr.1 x hx hx0]; simp [hB1, hxk]
      have u2 : B2.v lU = BitVec.ofNat W k := by rw [kp lU (by decide) (by decide) (by decide), b3]
      have hu0 : 0 ≤ (B2.v lU).toInt := by rw [u2, wx_toInt_ofNat hW (by omega)]; omega
      have nU : B2.nat lU = k := by unfold St.nat; rw [u2, wx_nat_ofNat hW (by omega)]
      have huw : Win W (B2.nat lU) := by rw [nU]; exact wx_win_mono hk.le hwn
      set B3 := B2.seta arr (B2.nat lU) (B2.v dVAL) with hB3
      refine ⟨_, _, HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.aset _ _ _ B2 hu0 huw) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
          (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_,
        by have := cA_le arr; omega⟩
      have i2 : B2.v lI = BitVec.ofNat W (L + k) := by rw [kp lI (by decide) (by decide) (by decide), b2]
      have o2 : B2.v lONE = 1 := by rw [kp lONE (by decide) (by decide) (by decide), b4]
      have c2 : B2.v lC = BitVec.ofInt W ((k : ℤ) - n) := by
        rw [kp lC (by decide) (by decide) (by decide), b1]
      have v2 : B2.v dVAL = M (BitVec.ofNat W (L + k)) := by rw [hval]; simp [hB1, b2]
      have a2 : ∀ v, B2.a arr v = B.a arr v := fun v => by rw [hfr.2.1 arr harr0]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine wx_dinv_congr d2 ?_ ?_
        · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        · intro t ht
          have : t ≠ arr := fun e => harr0 (e ▸ ht)
          funext l; simp [this]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [c2, o2, wx_cnt_step]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [i2, o2, wx_ofNat_succ]; rfl
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [u2, o2, wx_ofNat_succ]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        exact o2
      · intro v hv
        simp only [St.setv_a, hB3, St.seta_a, nU, true_and]
        by_cases hvk : v = k
        · subst hvk; rw [if_pos rfl, v2]
        · rw [if_neg hvk, a2, b5 v (by omega)]
      · exact wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans b6
          (wx_xf_setv arr _ dKEY _ (by decide) (by decide))) (wx_xf_dframe arr hfr))
          (wx_xf_seta arr _ _ _)) (wx_xf_setv arr _ lI _ (by decide) (by decide)))
          (wx_xf_setv arr _ lU _ (by decide) (by decide)))
          (wx_xf_setv arr _ lC _ (by decide) (by decide)))
    A5 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
    (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons El (HExec.seqs_nil _)))))),
    ⟨hI.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2⟩, ?_⟩
  rw [cC_1, cC_0]
  have h2 := Nat.mul_le_mul_left n
    (show cGet * (Nat.size N + 1) ^ 2 + 35 + 5 ≤ cGet * (Nat.size N + 1) ^ 2 + 100 by omega)
  omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end


