-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_old_start_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T09:46:21.410617+00:00
-- url     : https://prove2.me/submissions/e4012aa0-dd46-4852-a15b-9ae921d579de

import Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
import Theorems.hex_78.hex_26.Thm_DynApproxIdx_Main_native_scheduled_single_charge_bound

set_option maxHeartbeats 5000000

open DynApproxIdx.Main
open NativeGoodScheduledOldStartCapacity NativeGoodScheduledNewReadyCapacity
open NativeScheduledSingleChargeBound NativeExecuteEditLayer NativeExecutePatchPair
open NativePublishedOldCount NativeReadyWindowSize NativeRunBoundaries NativeNumericBatch
open FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode
open NativeAdvanceEditPatchHeader NativeEmitParentPatch OrderedNameTable NumericParsePass

theorem solution : NativeGoodScheduledOldStartCapacity.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c
    words start root' L' g d hs hbase hp hraw hH hpower hscale htop hready hpub hNext
    hOldText hNewSize hedge
  have hcount : ∀ j, j < H → count (t j) ≤ count (t 0)+j*(rawOld+2*H+2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjlt : j < H := by omega
      have hprev := ih hjlt
      have holdj := hready j hjlt
      have hpubj := hpub j hjlt
      have hpack := native_published_old_count σ B top root (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) holdj (words j) (start j)
        (root' j) (L' j) (g j) (d j) hpubj
      have hsize := native_ready_window_size σ B top root .old (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) holdj
      have hedges := hedge j hjlt
      have hOldBound : (x j).size (e j) ≤ rawOld+2*H+2 := by
        have ht := hOldText j hjlt
        omega
      rw [hNext j (by omega)]
      calc
        count (pack (t j) ((x j).rows (e j) (side j))).2 ≤ count (t j)+(x j).size (e j) := hpack
        _ ≤ count (t 0)+j*(rawOld+2*H+2)+(rawOld+2*H+2) := Nat.add_le_add hprev hOldBound
        _ = count (t 0)+(j+1)*(rawOld+2*H+2) := by simp [Nat.succ_mul, Nat.add_assoc]
  intro j hj p he hx hy hU hphase hbank
  have hreadyj := hready j hj
  have hpubj := hpub j hj
  have hedgej := hedge j hj
  have hSizeOld := native_ready_window_size σ B top root .old (e j) (x j)
    (w j) (side j) (t j) (L j) (c j) hreadyj
  have hOldSize : (x j).size (e j) ≤ rawOld+2*j+2 := by
    have ht := hOldText j hj
    omega
  have hPacked := native_published_old_count σ B top root (e j) (x j)
    (w j) (side j) (t j) (L j) (c j) hreadyj (words j) (start j)
    (root' j) (L' j) (g j) (d j) hpubj
  let M := count (t 0)+H*(rawOld+2*H+2)+rawOld+rawNew+4*H+4
  have hN : count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j) ≤ M := by
    have hc := hcount j hj
    have hn := hNewSize j hj
    have hpacksize := hPacked
    have hjle : j ≤ H := Nat.le_of_lt hj
    have hmul : j*(rawOld+2*H+2) ≤ H*(rawOld+2*H+2) :=
      Nat.mul_le_mul_right _ hjle
    have hfour : 4*j ≤ 4*H := Nat.mul_le_mul_left 4 hjle
    dsimp [M]
    omega
  have hcharge := native_scheduled_single_charge_bound b s power H (count (t 0))
    rawOld rawNew j (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))
    ((y j).size (e j)) hs hbase hraw hH hpower hj hN (hNewSize j hj)
  have hleft : p.left.limit = middle fallbackU - 4 := by
    calc
      p.left.limit = oldEnd p.bank p.current.U p.current.pass := by
        simp [NativeExecuteEditLayer.Plan.left, NativeEmitParentPatch.window]
      _ = oldEnd (NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j)
          (arenaSize b power s) j := by rw [hU, hphase, hbank]
      _ = middle fallbackU - 4 := by
        have hparity : j%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j (by omega))
        have hparityMul : 2*arenaSize b power s*(j%2) ≤ 2*arenaSize b power s := by
          calc
            2*arenaSize b power s*(j%2) ≤ 2*arenaSize b power s*1 :=
              Nat.mul_le_mul_left (2*arenaSize b power s) hparity
            _ = 2*arenaSize b power s := by simp
        have hneed : arenaSize b power s+4+2*arenaSize b power s*(j%2) ≤ middle fallbackU := by
          unfold middle
          omega
        change NativeAdvanceEditPatchHeader.bankBase
          (NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j)
          (arenaSize b power s) j + arenaSize b power s = middle fallbackU - 4
        unfold NativeAdvanceEditPatchHeader.bankBase NativeGoodFallbackPatchBankWindow.bank
        omega
  have hfallback : arenaSize b power s+1 ≤ fallbackU := hscale
  have hmid4 : 4 ≤ middle fallbackU := by unfold middle; omega
  have hmiddle : 69*arenaSize b power s+77 ≤ middle fallbackU := by
    unfold middle
    omega
  have hleftLower : 69*arenaSize b power s+65 ≤ p.left.limit := by
    rw [hleft]
    have hm := hmiddle
    omega
  have hUlower : 256+60*(b+16)*s ≤ arenaSize b power s := by
    rw [FixedScaleController.arenaSize]
    have hpow : 1 ≤ (s+3)^power := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hrows : (x j).size (e j) ≤ 12*(b+16)*s+3 := by
    have hjbound : j ≤ 6*(b+16)*s := by omega
    have hrawOld : rawOld ≤ 1 := by omega
    have hj2 : 2*j ≤ 12*(b+16)*s := by
      calc
        2*j ≤ 2*(6*(b+16)*s) := Nat.mul_le_mul_left 2 hjbound
        _ = 12*(b+16)*s := by ring
    calc
      (x j).size (e j) ≤ rawOld+2*j+2 := hOldSize
      _ ≤ 1+12*(b+16)*s+2 := by omega
      _ = 12*(b+16)*s+3 := by omega
  have hlimitRoom : 2*arenaSize b power s+6*(x j).size (e j) ≤ (x j).limit := by
    rw [hx, hleft]
    have hm := hmiddle
    have hroom : 2*arenaSize b power s+6*(x j).size (e j)+4 ≤ middle fallbackU := by
      nlinarith [hUlower, hrows, hmiddle]
    rw [hx] at hroom
    exact (Nat.le_sub_iff_add_le hmid4).2 hroom
  have hstartRoom : 2*arenaSize b power s ≤ start j := by
    rcases hpubj with ⟨_, _, _, _, _, _, hRowsSize, _, hstartRows, _, _, _, _, _, _, _, _⟩
    have hrowcount : ((x j).rows (e j) (side j)).length ≤ (x j).size (e j) := hRowsSize
    obtain ⟨gap, hgap⟩ := Nat.exists_eq_add_of_le hrowcount
    rw [hgap] at hlimitRoom
    nlinarith [hstartRows, hlimitRoom]
  have htop : top+words j ≤ arenaSize b power s := htop j hj
  omega

