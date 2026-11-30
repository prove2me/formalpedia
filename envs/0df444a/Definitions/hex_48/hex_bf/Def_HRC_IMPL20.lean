-- Prove2me | Definitions.hex_48.hex_bf.Def_HRC_IMPL20
-- name    : HRC_IMPL20
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:50:25.861685+00:00
-- url     : https://prove2.me/theorems/48bf3b6c-9021-5bfe-8c2f-e376a17eac0a
-- title:
--   Hypergraph recovery library, part IMPL20 (IMPL)
-- statement:
--   Part `HRC_IMPL20` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.TOPC.SizeOrc`: IMPL / TOPC / SizeOrc — coins and register widths of the oracle block and the FIN block (k ≥ 3)
--
--   - `Solutions.IMPL.TOPC.SizeK2`: IMPL / TOPC / SizeK2 — coins and register widths of the k = 2 component
--
--   - `Solutions.IMPL.TOPC.Size`: IMPL / TOPC / Size — `CoreSize` for CORE's layouts, from a size hypothesis on the cache
--
--   - `Solutions.IMPL.RR.CertA`: IMPL-RR / CertA — certificates of the power fold and of one reconstruction row
--
--   - `Solutions.IMPL.CACHE.ABor1`: IMPL-CACHE-A / ABor1 — Borůvka helpers: invariants and certificates of `labOf`, `relabel`, `addEdge`, `dedup`, `parts`, generic `filterMap`
--
--   - `Solutions.IMPL.CACHE.ABor2`: IMPL-CACHE-A / ABor2 — certificates of `phase` and `boruvka` (generic in the query)
--
--   - `Solutions.IMPL.CACHE.AForest`: IMPL-CACHE-A / AForest — the query log `logP` and the generic forest decoder with records
--
--   It builds on the parts `HRC_CORE5`, `HRC_IMPL17`, `HRC_IMPL19`, `HRC_IMPL6`, `HRC_IMPL7`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_6b.hex_8d.Def_HRC_CORE5
import Definitions.hex_70.hex_a7.Def_HRC_IMPL17
import Definitions.hex_ef.hex_58.Def_HRC_IMPL19
import Definitions.hex_55.hex_3a.Def_HRC_IMPL6
import Definitions.hex_83.hex_52.Def_HRC_IMPL7

section
namespace HypRecov.IMPL.TOPC
open HypRecov.CORE HypRecov.ORC HypRecov.PR HypRecov.AGM HypRecov.GF
theorem PP_Y : PP (fun n r k => VER.Yv n r (k - 1) 1 (64 * coreTq n k)) := by
  have hB : PP (fun n r k => ((k + 1) * n + 1) * (n * n)) :=
    (((PP.k.add (PP.const 1)).mul PP.n).add (PP.const 1)).mul (PP.n.mul PP.n)
  have hM : PP (fun n r k => 4 * (n + k + 1) + 1 + 2 * r) :=
    (((PP.const 4).mul ((PP.n.add PP.k).add (PP.const 1))).add (PP.const 1)).add
      ((PP.const 2).mul PP.r)
  refine ((((PP.const 64).mul hB).mul hM).add PP.r).mono (fun n r k _ => ?_)
  unfold VER.Yv VER.momBits coreTq ALG.Bpass
  have h1 : (k + 1) * (n - 1) + 1 ≤ (k + 1) * n + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le n 1)) 1
  have h2 : Nat.log 2 (k - 1) ≤ k := (Nat.log_le_self 2 (k - 1)).trans (Nat.sub_le k 1)
  have h3 : 64 * (((k + 1) * (n - 1) + 1) * (n * n)) ≤ 64 * (((k + 1) * n + 1) * (n * n)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
  have h4 : 4 * (n + Nat.log 2 (k - 1) + 1) + 1 + 2 * r ≤ 4 * (n + k + 1) + 1 + 2 * r := by omega
  calc 64 * (((k + 1) * (n - 1) + 1) * (n * n)) * 1 *
        (4 * (n + Nat.log 2 (k - 1) + 1) + 1 + 2 * r) + r
      ≤ 64 * (((k + 1) * n + 1) * (n * n)) * (4 * (n + k + 1) + 1 + 2 * r) + r := by
        rw [Nat.mul_one]; exact Nat.add_le_add_right (Nat.mul_le_mul h3 h4) r
    _ = _ := by ring
theorem PG_lenV : PG (fun n r k => lenP (verP n r k (coreTq n k))) := by
  refine (((PG.const 2).mul ((PG.log PP_Y).add (PG.const 1))).add (PG.const 23)).mono
    (fun n r k _ => ?_)
  rw [lenP_verP]
theorem PG_logn : PG (fun n _ _ => Nat.log 2 n) := PG.log PP.n
theorem nSyn_le (n r k : ℕ) (hr : 1 ≤ r) :
    nSyn n r k ≤ 14 * (n * r * k) * (3 * Nat.log 2 n + 6) := by
  unfold nSyn
  have h := Fd_le n r
  rw [Nat.log2_eq_log_two] at h
  have h1 : 6 * r + 1 ≤ 7 * r := by omega
  have h2 : 2 * (k - 1) ≤ 2 * k := by omega
  calc n * (2 * (k - 1)) * Fd n r ≤ n * (2 * k) * ((3 * Nat.log 2 n + 6) * (7 * r)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (h.trans (Nat.mul_le_mul_left _ h1))
    _ = 14 * (n * r * k) * (3 * Nat.log 2 n + 6) := by ring
theorem size_lt_lenP {q P : ℕ} (h : q < 4 * P) : Nat.size q ≤ lenP P :=
  Nat.size_le.mpr (h.trans (Nat.lt_pow_succ_log_self (by norm_num) _))
theorem orcMd_sum_le (n r k : ℕ) (hr : 1 ≤ r) (ρ : List Bool) :
    ((orcMd n r k (coreTq n k) ρ).map fun q => Nat.size q + 1).sum ≤
      14 * (n * r * k) * (3 * Nat.log 2 n + 6) * (Nat.size (2 * r) + 1) +
        n * (lenP (verP n r k (coreTq n k)) + 1) := by
  unfold orcMd
  rw [sum_size_rep]
  have h1 := Nat.size_le_size (liftMod_le k hr)
  have h2 := size_lt_lenP (orcPrime_lt n r k (coreTq n k) ρ)
  exact Nat.add_le_add (Nat.mul_le_mul (nSyn_le n r k hr) (by omega))
    (Nat.mul_le_mul_left _ (by omega))
theorem orc_size : ∃ K e : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), Vd n r k →
    orcCoins n r k (coreTq n k) + ((orcMd n r k (coreTq n k) ρ).map fun q => Nat.size q + 1).sum ≤
      K * (n * r * k) * lS n r k ^ e := by
  have hL := PG_lenV
  have hc : PB (fun n r k => 6 * lenP (verP n r k (coreTq n k)) ^ 3 +
      2 * (n * r * k) * lenP (verP n r k (coreTq n k))) :=
    (PB.of_PG ((PG.const 6).mul (hL.pow 3))).add ((PB.w.const_mul 2).mul_PG hL)
  have hs : PB (fun n r k => 14 * (n * r * k) * (3 * Nat.log 2 n + 6) * (Nat.size (2 * r) + 1) +
      n * (lenP (verP n r k (coreTq n k)) + 1)) :=
    ((((PB.w.const_mul 14).mul_PG ((PG_logn.const_mul 3).add (PG.const 6))).mul_PG
      ((PG.size ((PP.const 2).mul PP.r)).add (PG.const 1)))).add (PB.n.mul_PG (hL.add (PG.const 1)))
  obtain ⟨K, e, h⟩ := hc.add hs
  refine ⟨K, e, fun n r k ρ hv => le_trans ?_ (h n r k hv)⟩
  have hr : 1 ≤ r := by have := hv.1; omega
  have h1 := orcCoins_le n r k (coreTq n k)
  have h2 := orcMd_sum_le n r k hr ρ
  have h3 : r * (n + 1) ≤ 2 * (n * r * k) := by
    have := hv.le_w.2.2.2.1; have : r ≤ n * r := Nat.le_mul_of_pos_left r (by have := hv.2.1; omega)
    nlinarith
  have h4 : r * (n + 1) * lenP (verP n r k (coreTq n k)) ≤
      2 * (n * r * k) * lenP (verP n r k (coreTq n k)) := Nat.mul_le_mul_right _ h3
  dsimp only
  omega
theorem PG_agmL : PG (fun n _ _ => agmL n) := (PG_logn.add (PG.const 1)).mono (fun _ _ _ _ => le_rfl)
theorem PG_log4nn : PG (fun n _ _ => Nat.log 2 (4 * (n * n))) := PG.log ((PP.const 4).mul (PP.n.mul PP.n))
theorem PG_finD1 : PG (fun n _ _ => finD1 n) :=
  (((PG_log4nn.add (PG.const 1)).const_mul 3).add (PG.const 4)).mono (fun n _ _ _ => by
    have := d_gfLevel_le (Nat.log 2 (4 * (n * n)) + 1)
    unfold finD1 agmLevel; omega)
theorem PG_finB : PG (fun n _ _ => finB n) := ((PG_agmL.const_mul 8).add (PG.const 28)).mono
  (fun _ _ _ _ => le_rfl)
theorem PP_finP0 : PP (fun n r _ => finP0 n r) := by
  refine ((((((PP.const 256).mul (PP.of_PG PG_agmL)).mul (PP.n.pow 3)).mul (PP.of_PG PG_finB)).mul
    (PP.of_PG PG_finD1)).add ((PP.n.mul PP.n).add (PP.r.add (PP.const 1)))).mono
    (fun n r k _ => ?_)
  unfold finP0; omega
theorem PP_finX0 : PP (fun n _ k => FIN.finX0 n (k * (n - 1))) := by
  refine (((PP.n.mul PP.n).mul ((PP.k.mul PP.n).add (PP.const 1))).mul
    ((PP.n.add (PP.k.mul PP.n)).add (PP.const 1))).mono (fun n r k _ => ?_)
  unfold FIN.finX0
  have h : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  gcongr
theorem PG_finE : PG (fun n r k => FIN.finE (finP0 n r) n (k * (n - 1))) :=
  (((PG.log (PP_finP0.add PP_finX0)).const_mul 2).add (PG.const 42)).mono
    (fun _ _ _ _ => le_rfl)
theorem finMd_sum_le (n r k : ℕ) (ρ : List Bool) :
    ((finMd n r k ρ).map fun q => Nat.size q + 1).sum ≤
      3 * n * (agmL n * finB n * finD1 n) * (FIN.finE (finP0 n r) n (k * (n - 1)) + 4) := by
  unfold finMd
  rw [sum_size_rep1]
  have hlt : finPrimeL n r k ρ < 4 * finPP n r k := by
    have h := pickPrime_mem (finPP n r k) (finBits n r k) (finT n r k)
      (by unfold finPP FIN.finP; exact Nat.one_le_two_pow)
      (fun i j => if ρ.getD (i.val * finBits n r k + j.val) false then 1 else 0)
    unfold finPrimeL; exact h.2
  have h2 := size_lt_lenP hlt
  have hP : lenP (finPP n r k) = FIN.finE (finP0 n r) n (k * (n - 1)) + 3 := by
    unfold finPP FIN.finP; exact FIN.lenP_two_pow _
  unfold finNR
  rw [hP] at h2
  calc n * agmL n * finB n * finD1 n * 3 * (Nat.size (finPrimeL n r k ρ) + 1)
      ≤ n * agmL n * finB n * finD1 n * 3 * (FIN.finE (finP0 n r) n (k * (n - 1)) + 4) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
theorem fin_size : ∃ K e : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), Vd n r k →
    finN n r k + ((finMd n r k ρ).map fun q => Nat.size q + 1).sum ≤
      K * (n * r * k) * lS n r k ^ e := by
  have hE := PG_finE
  have hN : PG (fun n r k => 42 * (FIN.finE (finP0 n r) n (k * (n - 1)) + 3) ^ 2 +
      agmL n * ((8 * agmL n + 28) * (2 * (3 * (Nat.log 2 (4 * (n * n)) + 1) + 3) +
        (FIN.finE (finP0 n r) n (k * (n - 1)) + 3)))) :=
    (((hE.add (PG.const 3)).pow 2).const_mul 42).add (PG_agmL.mul (PG_finB.mul
      ((((PG_log4nn.add (PG.const 1)).const_mul 3).add (PG.const 3)).const_mul 2 |>.add
        (hE.add (PG.const 3)))))
  have hM : PB (fun n r k => 3 * n * (agmL n * finB n * finD1 n) *
      (FIN.finE (finP0 n r) n (k * (n - 1)) + 4)) :=
    ((PB.n.const_mul 3).mul_PG ((PG_agmL.mul PG_finB).mul PG_finD1)).mul_PG (hE.add (PG.const 4))
  obtain ⟨K, e, h⟩ := (PB.of_PG hN).add hM
  refine ⟨K, e, fun n r k ρ hv => le_trans ?_ (h n r k hv)⟩
  have h1 := finN_le n r k
  have h2 := finMd_sum_le n r k ρ
  unfold finB at h1
  dsimp only
  omega
end HypRecov.IMPL.TOPC

end
section
namespace HypRecov.IMPL.TOPC
open HypRecov.CORE HypRecov.ORC HypRecov.PR HypRecov.AGM HypRecov.GF HypRecov.K2
theorem k2h_le {r : ℕ} (hr : 1 ≤ r) : k2h r ≤ 2 * r + 2 := by
  unfold k2h
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := r + 1) (by omega)
  have h2 := Nat.clog_pos (b := 2) (by norm_num) (n := r + 1) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 (r + 1) = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
  rw [hc] at h1 ⊢
  simp only [Nat.pred_succ] at h1
  rw [pow_succ]; omega
theorem k2c_le {r : ℕ} (hr : 1 ≤ r) : k2c r ≤ Nat.log 2 (2 * r + 2) :=
  Nat.le_log_of_pow_le (by norm_num) (k2h_le hr)
theorem primeL_lt (P : ℕ) (hP : 1 ≤ P) (ρ : List Bool) : primeL P ρ < 4 * P := by
  unfold primeL; exact (pickPrime_mem _ _ _ hP _).2
theorem PG_GL : PG (fun n _ _ => Nat.log 2 (n + 128) + 1) :=
  (PG.log (PP.n.add (PP.const 128))).add (PG.const 1)
theorem PG_Gc : PG (fun _ r _ => Nat.log 2 (2 * r + 2)) :=
  PG.log (((PP.const 2).mul PP.r).add (PP.const 2))
theorem k2L_le (n : ℕ) {r : ℕ} (hr : 2 ≤ r) : k2L n r ≤ 216 * r * (Nat.log 2 (n + 128) + 1) := by
  unfold k2L AS.asL k2Z
  have := k2h_le (r := r) (by omega)
  have h3 : 72 * k2h r ≤ 216 * r := by omega
  exact Nat.mul_le_mul_right _ h3
theorem PP_k2L : PP (fun n r _ => k2L n r) :=
  (((PP.const 216).mul PP.r).mul (PP.of_PG PG_GL)).mono (fun n r _ hv => k2L_le n hv.1)
theorem PP_k2h : PP (fun _ r _ => k2h r) :=
  (((PP.const 2).mul PP.r).add (PP.const 2)).mono (fun _ r _ hv => k2h_le (by have := hv.1; omega))
theorem PP_k2M : PP (fun n r _ => k2M n r) :=
  (((PP_k2L.mul PP_k2h).mul (PP.of_PG PG_agmL)).mul PP.n).mono (fun _ _ _ _ => le_rfl)
theorem PG_k2B : PG (fun n r _ => k2B n r) :=
  (((PG.log PP_k2M).add (PG.const 9)).const_mul 4).mono (fun _ _ _ _ => le_rfl)
theorem PP_k2P0 : PP (fun n r _ => k2P0 n r) := by
  refine (((((PP.const 512).mul PP_k2M).mul (PP.of_PG PG_k2B)).mul (PP.of_PG PG_finD1)).mul
    (PP.n.mul PP.n) |>.add ((PP.n.mul PP.n).add PP.r)).mono (fun n r _ _ => ?_)
  unfold k2P0 finD1; omega
theorem PP_finX0_0 : PP (fun n _ _ => FIN.finX0 n 0) :=
  (((PP.n.mul PP.n).mul (PP.const 1)).mul (PP.n.add (PP.const 1))).mono
    (fun n _ _ _ => by unfold FIN.finX0; rfl)
theorem PG_E1 : PG (fun n r _ => FIN.finE (k2P0 n r) n 0) :=
  (((PG.log (PP_k2P0.add PP_finX0_0)).const_mul 2).add (PG.const 42)).mono (fun _ _ _ _ => le_rfl)
theorem PP_k2MF : PP (fun n _ _ => k2MF n) :=
  ((PP.of_PG PG_agmL).mul PP.n).mono (fun _ _ _ _ => le_rfl)
theorem PG_k2BF : PG (fun n _ _ => k2BF n) :=
  (((PG.log PP_k2MF).add (PG.const 9)).const_mul 4).mono (fun _ _ _ _ => le_rfl)
theorem PP_k2P0F : PP (fun n r _ => k2P0F n r) := by
  refine (((((PP.const 512).mul PP_k2MF).mul (PP.of_PG PG_k2BF)).mul (PP.of_PG PG_finD1)).mul
    (PP.n.mul PP.n) |>.add ((PP.n.mul PP.n).add (PP.r.add (PP.const 1)))).mono (fun n r _ _ => ?_)
  unfold k2P0F finD1; omega
theorem PP_finX0_n : PP (fun n _ _ => FIN.finX0 n (n - 1)) := by
  refine (((PP.n.mul PP.n).mul (PP.n.add (PP.const 1))).mul
    ((PP.n.add PP.n).add (PP.const 1))).mono (fun n _ _ _ => ?_)
  unfold FIN.finX0
  have h : n - 1 ≤ n := Nat.sub_le n 1
  gcongr
theorem PG_E2 : PG (fun n r _ => FIN.finE (k2P0F n r) n (n - 1)) :=
  (((PG.log (PP_k2P0F.add PP_finX0_n)).const_mul 2).add (PG.const 42)).mono (fun _ _ _ _ => le_rfl)
theorem log_four_two_pow (E : ℕ) : Nat.log 2 (4 * 2 ^ E) = E + 2 := by
  rw [show 4 * 2 ^ E = 2 ^ (E + 2) by rw [pow_add]; ring, Nat.log_pow (by norm_num)]
theorem k2S_two_pow_le (n E : ℕ) : k2S n (2 ^ E) ≤ 2 * finD1 n + E + 3 := by
  unfold k2S seedLen agmBz finD1
  rw [log_four_two_pow]; omega
theorem PG_m1 : PG (fun n r _ => k2m n (k2B n r) (k2P n r)) :=
  (PG_agmL.mul (PG_k2B.mul (((PG_finD1.const_mul 2).add PG_E1).add (PG.const 3)))).mono
    (fun n r _ _ => by
      unfold k2m k2P FIN.finP
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (k2S_two_pow_le n _)))
theorem PG_mF : PG (fun n r _ => k2m n (k2BF n) (k2PF n r)) :=
  (PG_agmL.mul (PG_k2BF.mul (((PG_finD1.const_mul 2).add PG_E2).add (PG.const 3)))).mono
    (fun n r _ _ => by
      unfold k2m k2PF FIN.finP
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (k2S_two_pow_le n _)))
theorem primeCoins_le (P : ℕ) : primeTrials P FIN.finS * primeBits P ≤ 42 * lenP P ^ 2 := by
  unfold primeTrials FIN.finS
  have := pBits_le_lenP P
  calc 6 * lenP P * 7 * primeBits P ≤ 6 * lenP P * 7 * lenP P := Nat.mul_le_mul_left _ this
    _ = 42 * lenP P ^ 2 := by ring
theorem lenP_k2P (n r : ℕ) : lenP (k2P n r) = FIN.finE (k2P0 n r) n 0 + 3 := by
  unfold k2P FIN.finP; exact FIN.lenP_two_pow _
theorem lenP_k2PF (n r : ℕ) : lenP (k2PF n r) = FIN.finE (k2P0F n r) n (n - 1) + 3 := by
  unfold k2PF FIN.finP; exact FIN.lenP_two_pow _
theorem PB_nCol : PB (fun n r _ => nCol n r) :=
  ((PB.nr.const_mul 216).mul_PG (PG_GL.mul PG_Gc)).mono (fun n r _ hv => by
    unfold nCol
    have h1 := k2L_le n hv.1
    have h2 := k2c_le (r := r) (by have := hv.1; omega)
    calc k2L n r * (n * k2c r) ≤ (216 * r * (Nat.log 2 (n + 128) + 1)) * (n * Nat.log 2 (2 * r + 2)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 216 * (n * r) * ((Nat.log 2 (n + 128) + 1) * Nat.log 2 (2 * r + 2)) := by ring)
theorem PB_nPK : PB (fun n r _ => nPK n r) :=
  PB.of_PG ((((PG_E1.add (PG.const 3)).pow 2).const_mul 42).mono (fun n r _ _ => by
    unfold nPK; have := primeCoins_le (k2P n r); rw [lenP_k2P] at this; exact this))
theorem PB_nPF : PB (fun n r _ => nPF n r) :=
  PB.of_PG ((((PG_E2.add (PG.const 3)).pow 2).const_mul 42).mono (fun n r _ _ => by
    unfold nPF; have := primeCoins_le (k2PF n r); rw [lenP_k2PF] at this; exact this))
theorem PB_nSd : PB (fun n r _ => nSd n r) :=
  ((PB.rr.const_mul 648).mul_PG (PG_GL.mul PG_m1)).mono (fun n r _ hv => by
    unfold nSd
    have h1 := k2L_le n hv.1
    have h2 := k2h_le (r := r) (by have := hv.1; omega)
    have h3 : k2h r ≤ 3 * r := by have := hv.1; omega
    calc k2L n r * (k2h r * k2m n (k2B n r) (k2P n r))
        ≤ (216 * r * (Nat.log 2 (n + 128) + 1)) * (3 * r * k2m n (k2B n r) (k2P n r)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h3)
      _ = 648 * (r * r) * ((Nat.log 2 (n + 128) + 1) * k2m n (k2B n r) (k2P n r)) := by ring)
theorem PB_nSF : PB (fun n r _ => nSF n r) := PB.of_PG (PG_mF.mono (fun _ _ _ _ => le_rfl))
theorem PB_nRK : PB (fun n r _ => nRK n r * (FIN.finE (k2P0 n r) n 0 + 4)) :=
  ((PB.nr.const_mul 648).mul_PG ((((PG_GL.mul PG_agmL).mul PG_k2B).mul PG_finD1).mul
    (PG_E1.add (PG.const 4)))).mono (fun n r _ hv => by
    unfold nRK
    have h1 := k2L_le n hv.1
    calc k2L n r * n * agmL n * k2B n r * finD1 n * 3 * (FIN.finE (k2P0 n r) n 0 + 4)
        ≤ (216 * r * (Nat.log 2 (n + 128) + 1)) * n * agmL n * k2B n r * finD1 n * 3 *
            (FIN.finE (k2P0 n r) n 0 + 4) := by gcongr
      _ = 648 * (n * r) * ((Nat.log 2 (n + 128) + 1) * agmL n * k2B n r * finD1 n *
            (FIN.finE (k2P0 n r) n 0 + 4)) := by ring)
theorem PB_nRF : PB (fun n r _ => nRF n * (FIN.finE (k2P0F n r) n (n - 1) + 4)) :=
  ((PB.n.const_mul 3).mul_PG (((PG_agmL.mul PG_k2BF).mul PG_finD1).mul
    (PG_E2.add (PG.const 4)))).mono (fun n r _ _ => by
    unfold nRF
    apply le_of_eq; ring)
theorem k2Md_sum_le (n r : ℕ) (ρ : List Bool) :
    ((k2Md n r ρ).map fun q => Nat.size q + 1).sum ≤
      nRK n r * (FIN.finE (k2P0 n r) n 0 + 4) + nRF n * (FIN.finE (k2P0F n r) n (n - 1) + 4) := by
  unfold k2Md
  rw [sum_size_rep]
  have h1 := size_lt_lenP (primeL_lt (k2P n r) (by unfold k2P FIN.finP; exact Nat.one_le_two_pow)
    (cb2 n r ρ))
  have h2 := size_lt_lenP (primeL_lt (k2PF n r) (by unfold k2PF FIN.finP; exact Nat.one_le_two_pow)
    (cb4 n r ρ))
  rw [lenP_k2P] at h1
  rw [lenP_k2PF] at h2
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
theorem k2_size : ∃ K e : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), Vd n r k →
    k2N n r + ((k2Md n r ρ).map fun q => Nat.size q + 1).sum ≤ K * (n * r * k) * lS n r k ^ e := by
  obtain ⟨K, e, h⟩ := (((((PB_nCol.add PB_nPK).add PB_nSd).add PB_nPF).add PB_nSF).add PB_nRK).add
    PB_nRF
  refine ⟨K, e, fun n r k ρ hv => le_trans ?_ (h n r k hv)⟩
  have := k2Md_sum_le n r ρ
  unfold k2N
  dsimp only
  omega
end HypRecov.IMPL.TOPC

end
section
namespace HypRecov.IMPL.TOPC
open HypRecov.CORE
def CacheSize : Prop := ∃ C₀ c₀ : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), 2 ≤ r → r ≤ n → 3 ≤ k →
    (CORE.cacheComp n r k).N + (((CORE.cacheComp n r k).md ρ).map fun q => Nat.size q + 1).sum ≤
      C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀
theorem bound_raise {x K w S e E : ℕ} (hS : 1 ≤ S) (he : e ≤ E) (h : x ≤ K * w * S ^ e) :
    x ≤ K * w * S ^ E :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS he))
theorem coreMd_two (n r : ℕ) (ρ : List Bool) : coreMd n r 2 ρ = k2Md n r ρ := by
  unfold coreMd coreMdG; rw [if_pos rfl]; rfl
theorem coreMd_ge3 {n r k : ℕ} (hk : 3 ≤ k) (ρ : List Bool) :
    coreMd n r k ρ = (cacheComp n r k).md (blkC (cacheComp n r k) ρ) ++
      (ORC.orcMd n r k (coreTq n k) (blkO (cacheComp n r k) (orcComp n r k) ρ) ++
        finMd n r k (blkF (cacheComp n r k) (orcComp n r k) ρ)) := by
  unfold coreMd coreMdG; rw [if_neg (by omega)]; rfl
theorem coreSize_of_cache (h : CacheSize) : HypRecov.TOP.CoreSize := by
  obtain ⟨Kc, ec, hc⟩ := h
  obtain ⟨Ko, eo, ho⟩ := orc_size
  obtain ⟨Kf, ef, hf⟩ := fin_size
  obtain ⟨K2, e2, h2⟩ := k2_size
  refine ⟨Kc + Ko + Kf + K2, ec + eo + ef + e2, fun n r k ρ hr hrn hk => ?_⟩
  have hv : Vd n r k := ⟨hr, hrn, hk⟩
  have hS : 1 ≤ Nat.size (n * r * k) + 1 := by omega
  have hsum : (Kc + Ko + Kf + K2) * (n * r * k) * (Nat.size (n * r * k) + 1) ^ (ec + eo + ef + e2) =
      Kc * (n * r * k) * (Nat.size (n * r * k) + 1) ^ (ec + eo + ef + e2) +
        Ko * (n * r * k) * (Nat.size (n * r * k) + 1) ^ (ec + eo + ef + e2) +
        Kf * (n * r * k) * (Nat.size (n * r * k) + 1) ^ (ec + eo + ef + e2) +
        K2 * (n * r * k) * (Nat.size (n * r * k) + 1) ^ (ec + eo + ef + e2) := by ring
  rw [hsum]
  rcases Nat.lt_or_ge k 3 with hk2 | hk3
  · obtain rfl : k = 2 := by omega
    rw [coreN_two, coreMd_two]
    have := bound_raise (E := ec + eo + ef + e2) hS (by omega) (h2 n r 2 ρ hv)
    unfold lS at this
    omega
  · rw [coreN_ge3 hk3, coreMd_ge3 hk3]
    simp only [List.map_append, List.sum_append]
    have a := bound_raise (E := ec + eo + ef + e2) hS (by omega)
      (hc n r k (blkC (cacheComp n r k) ρ) hr hrn hk3)
    have b := bound_raise (E := ec + eo + ef + e2) hS (by omega)
      (ho n r k (blkO (cacheComp n r k) (orcComp n r k) ρ) hv)
    have c := bound_raise (E := ec + eo + ef + e2) hS (by omega)
      (hf n r k (blkF (cacheComp n r k) (orcComp n r k) ρ) hv)
    unfold lS at b c
    have z := Nat.zero_le (K2 * (n * r * k) * (Nat.size (n * r * k) + 1) ^ (ec + eo + ef + e2))
    linarith
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.RR
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL UFam
section Inv
variable {R : Type} (O : FOps R)
theorem rPowL_fold_len (a : R) (n : ℕ) (s : R × List R) :
    ((List.replicate n true).foldl (rPowStepL O a) s).2.length = s.2.length + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [rPowStepL, List.length_append, List.length_singleton]
    omega
theorem length_rPowL (a : R) (u : ℕ) : (rPowL O a u).2.length = u := by
  unfold rPowL; rw [rPowL_fold_len]; simp
variable {O} {P : R → Prop}
theorem rPowL_fold_valid (hc : O.Closed P) {a : R} (ha : P a) (l : List Bool) (s : R × List R)
    (hs : P s.1 ∧ ∀ e ∈ s.2, P e) :
    P (l.foldl (rPowStepL O a) s).1 ∧ ∀ e ∈ (l.foldl (rPowStepL O a) s).2, P e :=
  foldl_inv (fun s : R × List R => P s.1 ∧ ∀ e ∈ s.2, P e) _ l s hs fun s _ _ hs =>
    ⟨hc.mul _ _ hs.1 ha, fun e he => by
      simp only [rPowStepL, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hs.2 e he
      · exact hs.1⟩
theorem rPowL_valid (hc : O.Closed P) {a : R} (ha : P a) (u : ℕ) :
    P (rPowL O a u).1 ∧ ∀ e ∈ (rPowL O a u).2, P e :=
  rPowL_fold_valid hc ha _ _ ⟨hc.one, by simp⟩
theorem rRatRow_ok (hc : O.Closed P) (u : ℕ) (pt : R × R) :
    (∀ e ∈ (rRatRow O u pt).1, P e) ∧ P (rRatRow O u pt).2 ∧ (rRatRow O u pt).1.length = 2 * u := by
  have hv := rPowL_valid hc (hc.norm pt.1) u
  refine ⟨fun e he => ?_, hc.mul _ _ (hc.norm _) hv.1, ?_⟩
  · simp only [rRatRow, List.mem_append] at he
    rcases he with he | he
    · exact rScale_valid hc _ _ e he
    · exact hv.2 e he
  · simp only [rRatRow, List.length_append, length_rScale, length_rPowL]; omega
end Inv
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
theorem rPowStepL_pl : PL (fun y : ((U.Par × U.R) × (U.R × List U.R)) × Bool => U.w y.1.1.1)
    (fun y => rPowStepL (U.ops y.1.1.1) y.1.1.2 y.1.2 y.2)
    (encPair (encPair (encPair U.encPar U.encR) (encPair U.encR U.eL)) encBool)
    (encPair U.encR U.eL) := by
  let S := fun y : ((U.Par × U.R) × (U.R × List U.R)) × Bool => U.w y.1.1.1
  let E := encPair (encPair (encPair U.encPar U.encR) (encPair U.encR U.eL)) encBool
  have hpp : PL S (fun y => y.1.1.1) E U.encPar := PL.fst' (PL.fst' pl_fst)
  have ha : PL S (fun y => y.1.1.2) E U.encR := PL.snd' (PL.fst' pl_fst)
  have hc : PL S (fun y => y.1.2.1) E U.encR := PL.fst' (PL.snd' pl_fst)
  have hl : PL S (fun y => y.1.2.2) E U.eL := PL.snd' (PL.snd' pl_fst)
  exact ((mulC hpp hc ha fun _ => le_rfl).prod (PL.ls₂ LS.snoc hl hc)).congr fun y => rfl
theorem rPowL_pl {a : γ → U.R} {u : γ → ℕ} (hpar : PL sz par encIn U.encPar)
    (ha : PL sz a encIn U.encR) (hu : PL sz u encIn encUnary) (hav : ∀ x, U.valid (par x) (a x))
    (hw : ∀ x, U.w (par x) * (u x + 1) ≤ sz x) :
    PL sz (fun x => rPowL (U.ops (par x)) (a x) (u x)) encIn (encPair U.encR U.eL) := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x =>
    (Nat.le_mul_of_pos_right _ (by omega)).trans (hw x)
  have hfold := PL.foldlWith (encP := encPair U.encPar U.encR) (encA := encBool)
    (encL := encList encBool) (encB := encPair U.encR U.eL)
    (par := fun x : γ => (par x, a x)) (list := fun x : γ => List.replicate (u x) true)
    (init := fun x : γ => ((U.ops (par x)).one, ([] : List U.R)))
    (step := fun pp : U.Par × U.R => rPowStepL (U.ops pp.1) pp.2) (hpar.prod ha)
    (PL.ls (LS.replicateU (enc := encBool) true) hu) ((oneC hpar hw0).prod (PL.const []))
    rPowStepL_pl
    ⟨7, fun x i _ => by
      dsimp only
      have hv := rPowL_fold_valid (U.closed (par x)) (hav x) ((List.replicate (u x) true).take i)
        ((U.ops (par x)).one, []) ⟨(U.closed _).one, by simp⟩
      have hlen := rPowL_fold_len (U.ops (par x)) (a x) (min i (u x)) ((U.ops (par x)).one, [])
      rw [← List.take_replicate] at hlen
      simp only [List.length_nil, zero_add] at hlen
      have e1 := encL_le hv.2
      have e2 := U.len_valid _ _ hv.1
      have e3 := lin3 (U.w_pos (par x)) (hw x)
      have e4 : (((List.replicate (u x) true).take i).foldl (rPowStepL (U.ops (par x)) (a x))
          ((U.ops (par x)).one, [])).2.length * (2 * U.w (par x) + 1) ≤
            u x * (2 * U.w (par x) + 1) := Nat.mul_le_mul_right _ (by omega)
      have e5 := hw0 x
      rw [length_encPair]
      simp only [UFam.eL] at e1 ⊢
      omega⟩
    ⟨1, fun x i _ => by dsimp only; have := hw0 x; omega⟩
  exact hfold.congr fun x => rfl
theorem rRatRow_pl {u : γ → ℕ} {pt : γ → U.R × U.R} (hpar : PL sz par encIn U.encPar)
    (hu : PL sz u encIn encUnary) (hpt : PL sz pt encIn (encPair U.encR U.encR))
    (hw : ∀ x, U.w (par x) * (u x + 1) ≤ sz x) :
    PL sz (fun x => rRatRow (U.ops (par x)) (u x) (pt x)) encIn (eRow U) := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x =>
    (Nat.le_mul_of_pos_right _ (by omega)).trans (hw x)
  have ha := normC hpar (PL.fst' hpt) hw0
  have hb := normC hpar (PL.snd' hpt) hw0
  have hP := rPowL_pl hpar ha hu (fun x => U.valid_norm _ _) hw
  have hsc := rScale_pl hpar (negC hpar hb hw0) (PL.snd' hP) fun x => by
    rw [length_rPowL]; exact hw x
  exact ((PL.ls₂ LS.append hsc (PL.snd' hP)).prod (mulC hpar hb (PL.fst' hP) hw0)).congr
    fun x => rfl
end HypRecov.IMPL.RR

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.AGM
def labMax (st : List (ℕ × ℕ)) : ℕ := (st.map Prod.snd).foldr max 0
theorem le_labMax {st : List (ℕ × ℕ)} {q : ℕ × ℕ} (h : q ∈ st) : q.2 ≤ labMax st := by
  induction st with
  | nil => simp at h
  | cons a st ih =>
    simp only [labMax, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem labMax_le {st : List (ℕ × ℕ)} {K : ℕ} (h : ∀ q ∈ st, q.2 ≤ K) : labMax st ≤ K := by
  induction st with
  | nil => simp [labMax]
  | cons a st ih =>
    simp only [labMax, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
theorem labOf_eq (st : List (ℕ × ℕ)) (u : ℕ) :
    labOf st u = (st.findSome? (fun q => if q.1 = u then some q.2 else none)).getD u := by
  unfold labOf
  induction st with
  | nil => rfl
  | cons a st ih =>
    rw [List.find?_cons, List.findSome?_cons]
    by_cases h : a.1 = u
    · simp [h]
    · have h' : (a.1 == u) = false := by simp [h]
      simp only [h', h, if_false]
      exact ih
theorem labOf_le (st : List (ℕ × ℕ)) (u : ℕ) : labOf st u ≤ max (labMax st) u := by
  unfold labOf
  cases h : st.find? (fun q => q.1 == u) with
  | none => exact le_max_right _ _
  | some q => exact (le_labMax (List.mem_of_find?_eq_some h)).trans (le_max_left _ _)
theorem relabel_fst (st : List (ℕ × ℕ)) (a b : ℕ) :
    (relabel st a b).map Prod.fst = st.map Prod.fst := by
  simp [relabel, List.map_map, Function.comp_def]
theorem relabel_length (st : List (ℕ × ℕ)) (a b : ℕ) : (relabel st a b).length = st.length := by
  simp [relabel]
theorem relabel_lab (st : List (ℕ × ℕ)) (a b : ℕ) :
    ∀ q ∈ relabel st a b, q.2 ≤ max (labMax st) a := by
  intro q hq
  simp only [relabel, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  dsimp only
  split_ifs
  · exact le_max_right _ _
  · exact (le_labMax hq').trans (le_max_left _ _)
theorem addEdge_fst (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (addEdge s e).1.map Prod.fst = s.1.map Prod.fst := by
  unfold addEdge; split_ifs
  · rfl
  · exact relabel_fst _ _ _
theorem addEdge_lab (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) :
    labMax (addEdge s e).1 ≤ max (labMax s.1) e.1 := by
  unfold addEdge; split_ifs
  · exact le_max_left _ _
  · refine labMax_le fun q hq => (relabel_lab _ _ _ q hq).trans ?_
    have := labOf_le s.1 e.1
    omega
theorem addEdge_snd (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (addEdge s e).2 = s.2 ∨ (addEdge s e).2 = s.2 ++ [e] := by
  unfold addEdge; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem foldl_addEdge_inv (es : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    (es.foldl addEdge s).1.map Prod.fst = s.1.map Prod.fst ∧
      labMax (es.foldl addEdge s).1 ≤ max (labMax s.1) ((es.map Prod.fst).foldr max 0) ∧
      ∃ t, t.Sublist es ∧ (es.foldl addEdge s).2 = s.2 ++ t := by
  induction es generalizing s with
  | nil => exact ⟨rfl, le_max_left _ _, [], List.nil_sublist _, by simp⟩
  | cons e es ih =>
    obtain ⟨h1, h2, t, ht, h3⟩ := ih (addEdge s e)
    rw [List.foldl_cons]
    refine ⟨h1.trans (addEdge_fst s e), h2.trans ?_, ?_⟩
    · have := addEdge_lab s e
      simp only [List.map_cons, List.foldr_cons]
      omega
    · rcases addEdge_snd s e with h | h
      · exact ⟨t, ht.cons e, by rw [h3, h]⟩
      · exact ⟨e :: t, ht.cons₂ e, by rw [h3, h]; simp⟩
theorem foldr_max_le {l : List ℕ} {K : ℕ} (h : ∀ x ∈ l, x ≤ K) : l.foldr max 0 ≤ K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem length_parts_le (st : List (ℕ × ℕ)) : (parts st).length ≤ st.length := by
  unfold parts
  rw [List.length_map]
  exact (List.dedup_sublist _).length_le.trans (by simp)
def ddStep (acc : List ℕ) (x : ℕ) : List ℕ := if acc.contains x then acc else x :: acc
theorem foldl_ddStep (l : List ℕ) : l.foldl ddStep [] = l.reverse.dedup := by
  rw [← List.reverse_reverse l, List.foldl_reverse, List.reverse_reverse]
  induction l.reverse with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ih]
    unfold ddStep
    by_cases h : x ∈ l
    · rw [List.dedup_cons_of_mem h, if_pos (by simpa using h)]
    · rw [List.dedup_cons_of_notMem h, if_neg (by simpa using h)]
theorem dedup_eq_foldl (l : List ℕ) : l.dedup = l.reverse.foldl ddStep [] := by
  rw [foldl_ddStep, List.reverse_reverse]
variable {Y A B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
open HypRecov.IMPL.ALG in
theorem PL.dedupW {l : Y → List ℕ} (hl : PL sz l encY (encList Turing.MultiTapeTM.encNat)) :
    PL sz (fun y => (l y).dedup) encY (encList Turing.MultiTapeTM.encNat) := by
  obtain ⟨c, hc⟩ := hl.length_le
  have hstep : PL (fun q : (Y × List ℕ) × ℕ => sz q.1.1) (fun q => ddStep q.1.2 q.2)
      (encPair (encPair encY (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) :=
    (PL.ite (PL.contains' (PL.snd' pl1) pl2) (PL.snd' pl1)
      (PL.ls₂ (f := fun q : ℕ × List ℕ => q.1 :: q.2) HypRecov.IMPL.LS.cons pl2 (PL.snd' pl1))).congr
      fun q => rfl
  have h := PL.foldW (step := fun (_ : Y) acc x => ddStep acc x) (init := fun _ => [])
    (PL.ls HypRecov.IMPL.LS.reverse hl) (PL.const []) hstep
    ⟨c + 1, fun y i _ => by
      rw [foldl_ddStep]
      have hs : ((((l y).reverse.take i).reverse).dedup).Sublist (l y) := by
        refine (List.dedup_sublist _).trans ?_
        have := (List.take_sublist i (l y).reverse).reverse
        rwa [List.reverse_reverse] at this
      have := length_encList_sublist Turing.MultiTapeTM.encNat hs
      have := hc y
      dsimp only at this ⊢
      nlinarith⟩
  exact h.congr fun y => (dedup_eq_foldl _).symm
theorem foldl_filterMap_eq (f : A → Option B) (d : B) : ∀ (l : List A) (acc : List B),
    l.foldl (fun acc a => if (f a).isSome then acc ++ [(f a).getD d] else acc) acc =
      acc ++ l.filterMap f
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_filterMap_eq f d l]
    cases h : f a <;> simp [h, List.filterMap_cons]
open HypRecov.IMPL.ALG in
theorem PL.filterMapW {encA : A ↪ List Bool} {encB : B ↪ List Bool} {list : Y → List A}
    {f : Y → A → Option B} (d : B) (hlist : PL sz list encY (encList encA))
    (hf : PL (fun q : Y × A => sz q.1) (fun q => f q.1 q.2) (encPair encY encA) (encOption encB))
    (hout : ∃ c, ∀ y, (encList encB ((list y).filterMap (f y))).length ≤ c * (sz y + (encY y).length + 1)) :
    PL sz (fun y => (list y).filterMap (f y)) encY (encList encB) := by
  obtain ⟨c, hc⟩ := hout
  have h := PL.foldW (encS := encList encB)
    (step := fun y acc a => if (f y a).isSome then acc ++ [(f y a).getD d] else acc)
    (init := fun _ => []) hlist (PL.const [])
    (PL.ite (PL.isSome' (lift_t hf)) (PL.snoc' (PL.snd' pl1) (PL.getD' d (lift_t hf))) (PL.snd' pl1))
    ⟨c, fun y i _ => by
      rw [foldl_filterMap_eq, List.nil_append]
      have h1 := length_encList_sublist encB
        ((List.take_sublist i (list y)).filterMap (f y))
      have := hc y
      omega⟩
  exact h.congr fun y => by rw [foldl_filterMap_eq, List.nil_append]
abbrev eP : ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
abbrev eSt : List (ℕ × ℕ) ↪ List Bool := encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
abbrev eBS : List (ℕ × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
  encPair (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
open HypRecov.IMPL.ALG in
theorem PL.labOfW {st : Y → List (ℕ × ℕ)} {u : Y → ℕ}
    (hst : PL sz st encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (hu : PL sz u encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => labOf (st y) (u y)) encY Turing.MultiTapeTM.encNat := by
  have hf : PL (fun q : Y × (ℕ × ℕ) => sz q.1)
      (fun q => if q.2.1 = u q.1 then some q.2.2 else none)
      (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encOption Turing.MultiTapeTM.encNat) :=
    (PL.ite (PL.natEq' (PL.fst' pl2) (hu.comp_le pl1 fun _ => le_rfl)) (PL.some' (PL.snd' pl2))
      (PL.const none)).congr fun q => by simp only [decide_eq_true_eq]
  have h1 := PL.findSomeW (f := fun y (q : ℕ × ℕ) => if q.1 = u y then some q.2 else none) hst hf
  refine (PL.ite (PL.isSome' h1) (PL.getD' 0 h1) hu).congr fun y => ?_
  rw [labOf_eq]
  cases (st y).findSome? (fun q => if q.1 = u y then some q.2 else none) <;> rfl
theorem length_encSt_relabel (st : List (ℕ × ℕ)) (a b : ℕ) :
    (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (relabel st a b)).length ≤
      (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) st).length + 2 * st.length * (Turing.MultiTapeTM.encNat a).length := by
  induction st with
  | nil => simp [relabel]
  | cons q st ih =>
    simp only [relabel, List.map_cons, FLOW.length_encList', List.sum_cons, length_encPair,
      List.length_cons] at ih ⊢
    have : (Turing.MultiTapeTM.encNat (if q.2 = b then a else q.2)).length ≤ (Turing.MultiTapeTM.encNat q.2).length + (Turing.MultiTapeTM.encNat a).length := by
      split_ifs <;> omega
    nlinarith
open HypRecov.IMPL.ALG in
theorem PL.relabelW {st : Y → List (ℕ × ℕ)} {a b : Y → ℕ}
    (hst : PL sz st encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (ha : PL sz a encY Turing.MultiTapeTM.encNat)
    (hb : PL sz b encY Turing.MultiTapeTM.encNat) (hsz : ∀ y, (st y).length * (Turing.MultiTapeTM.encNat (a y)).length ≤ sz y) :
    PL sz (fun y => relabel (st y) (a y) (b y)) encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := by
  obtain ⟨c, hc⟩ := hst.length_le
  have hf : PL (fun q : Y × (ℕ × ℕ) => sz q.1)
      (fun q => (q.2.1, if q.2.2 = b q.1 then a q.1 else q.2.2))
      (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    (PL.fst' pl2).prod ((PL.ite (PL.natEq' (PL.snd' pl2) (hb.comp_le pl1 fun _ => le_rfl))
      (ha.comp_le pl1 fun _ => le_rfl) (PL.snd' pl2)).congr fun q => by simp only [decide_eq_true_eq])
  refine (PL.mapW (f := fun y (q : ℕ × ℕ) => (q.1, if q.2 = b y then a y else q.2)) hst hf
    ⟨c + 2, fun y => ?_⟩).congr fun y => rfl
  have h1 := length_encSt_relabel (st y) (a y) (b y)
  have h2 := hc y
  have h3 := hsz y
  simp only [relabel] at h1
  dsimp only at h2 ⊢
  nlinarith
def aeM (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  s.1.length * (Turing.MultiTapeTM.encNat (max (labMax s.1) e.1)).length
open HypRecov.IMPL.ALG in
theorem PL.addEdgeW {s : Y → List (ℕ × ℕ) × List (ℕ × ℕ)} {e : Y → ℕ × ℕ}
    (hs : PL sz s encY eBS) (he : PL sz e encY eP) (hsz : ∀ y, aeM (s y) (e y) ≤ sz y) :
    PL sz (fun y => addEdge (s y) (e y)) encY eBS := by
  have hst : PL sz (fun y => (s y).1) encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := PL.fst' hs
  have hF : PL sz (fun y => (s y).2) encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := PL.snd' hs
  have h1 : PL sz (fun y => labOf (s y).1 (e y).1) encY Turing.MultiTapeTM.encNat := PL.labOfW hst (PL.fst' he)
  have h2 : PL sz (fun y => labOf (s y).1 (e y).2) encY Turing.MultiTapeTM.encNat := PL.labOfW hst (PL.snd' he)
  have hr := PL.relabelW hst h1 h2 fun y => by
    have := labOf_le (s y).1 (e y).1
    have := FLOW.length_bits_le_of_le' this
    have := hsz y
    unfold aeM at this
    simp only [encNat_apply] at *
    nlinarith
  refine (PL.ite (PL.natEq' h1 h2) hs (hr.prod (PL.snoc' hF he))).congr fun y => ?_
  unfold addEdge
  simp only [decide_eq_true_eq]
theorem sum_filter_le (D : List ℕ) (hD : D.Nodup) (st : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    (D.map (fun c => ((st.filter (fun q => q.2 = c)).map f).sum)).sum ≤ (st.map f).sum := by
  induction st with
  | nil => simp
  | cons q st ih =>
    have hsplit : ∀ c, ((List.filter (fun q => decide (q.2 = c)) (q :: st)).map f).sum =
        (if q.2 = c then f q else 0) + ((st.filter (fun q => q.2 = c)).map f).sum := by
      intro c
      by_cases h : q.2 = c <;> simp [h]
    simp only [hsplit, List.sum_map_add, List.map_cons, List.sum_cons]
    have h2 : (D.map (fun c => if q.2 = c then f q else 0)).sum ≤ f q := by
      have := sum_ite_eq_nodup' D hD q.2 (f q)
      rw [this]; split_ifs <;> omega
    omega
where
  sum_ite_eq_nodup' (D : List ℕ) (hD : D.Nodup) (a x : ℕ) :
      (D.map (fun c => if a = c then x else 0)).sum = if a ∈ D then x else 0 := by
    induction D with
    | nil => simp
    | cons c D ih =>
      rw [List.nodup_cons] at hD
      simp only [List.map_cons, List.sum_cons, ih hD.2, List.mem_cons]
      by_cases h1 : a = c
      · subst h1; simp [hD.1]
      · simp [h1]
theorem length_encParts_le (st : List (ℕ × ℕ)) :
    (encList (encList Turing.MultiTapeTM.encNat) (parts st)).length ≤ 3 * (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) st).length := by
  unfold parts
  rw [FLOW.length_encList', List.map_map]
  have hD := List.nodup_dedup (st.map (·.2))
  have hlenD : ((st.map (·.2)).dedup).length ≤ st.length :=
    (List.dedup_sublist _).length_le.trans (by simp)
  have h1 : (((st.map (·.2)).dedup).map ((fun x => 2 * (encList Turing.MultiTapeTM.encNat x).length + 1) ∘
      fun c => (st.filter (fun q => q.2 = c)).map (·.1))).sum ≤
      2 * (((st.map (·.2)).dedup).map (fun c =>
        ((st.filter (fun q => q.2 = c)).map (fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1)).sum)).sum +
        ((st.map (·.2)).dedup).length := by
    rw [← List.sum_map_mul_left]
    have : ∀ l : List ℕ, (l.map fun _ => 1).sum = l.length := by intro l; simp
    rw [← this ((st.map (·.2)).dedup), ← List.sum_map_add]
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun c _ => ?_))
    simp only [Function.comp_apply, FLOW.length_encList', List.map_map]
    rfl
  have h2 := sum_filter_le _ hD st (fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1)
  have h3 : (st.map (fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1)).sum ≤
      (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) st).length := by
    rw [FLOW.length_encList']
    exact List.sum_le_sum fun q _ => by rw [length_encPair]; omega
  have h4 := length_le_length_encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) st
  omega
open HypRecov.IMPL.ALG in
theorem PL.partsW {st : Y → List (ℕ × ℕ)} (hst : PL sz st encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) :
    PL sz (fun y => parts (st y)) encY (encList (encList Turing.MultiTapeTM.encNat)) := by
  obtain ⟨c, hc⟩ := hst.length_le
  have hlab : PL sz (fun y => (st y).map (·.2)) encY (encList Turing.MultiTapeTM.encNat) :=
    PL.mapW hst (PL.snd' pl2) ⟨c, fun y => by
      have : (encList Turing.MultiTapeTM.encNat ((st y).map (·.2))).length ≤ (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (st y)).length := by
        rw [FLOW.length_encList', FLOW.length_encList', List.map_map]
        exact List.sum_le_sum fun q _ => by simp only [Function.comp_apply, length_encPair]; omega
      have := hc y
      dsimp only at this ⊢
      nlinarith⟩
  have hD := PL.dedupW hlab
  have hfil : PL (fun q : Y × ℕ => sz q.1) (fun q => (st q.1).filter (fun r => r.2 = q.2))
      (encPair encY Turing.MultiTapeTM.encNat) (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
    (PL.filterW (hst.comp_le pl1 fun _ => le_rfl)
      (PL.natEq' (PL.snd' pl2) (PL.snd' (pl1 (β := ℕ × ℕ))))).congr fun q => rfl
  have hpart : PL (fun q : Y × ℕ => sz q.1) (fun q => ((st q.1).filter (fun r => r.2 = q.2)).map (·.1))
      (encPair encY Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) := by
    obtain ⟨c', hc'⟩ := hfil.length_le
    refine PL.mapW hfil (PL.fst' pl2) ⟨c' + 1, fun q => ?_⟩
    have : (encList Turing.MultiTapeTM.encNat (((st q.1).filter (fun r => r.2 = q.2)).map (·.1))).length ≤
        (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) ((st q.1).filter (fun r => r.2 = q.2))).length := by
      rw [FLOW.length_encList', FLOW.length_encList', List.map_map]
      exact List.sum_le_sum fun q _ => by simp only [Function.comp_apply, length_encPair]; omega
    have := hc' q
    dsimp only at this ⊢
    nlinarith
  refine (PL.mapW hD hpart ⟨3 * c, fun y => ?_⟩).congr fun y => rfl
  have := length_encParts_le (st y)
  have := hc y
  unfold parts at *
  dsimp only at *
  nlinarith
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.AGM
theorem length_encSt_le (st : List (ℕ × ℕ)) (K : ℕ) (h : ∀ q ∈ st, q.2 ≤ K) :
    (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) st).length ≤
      2 * (encList Turing.MultiTapeTM.encNat (st.map Prod.fst)).length + st.length * (2 * (Turing.MultiTapeTM.encNat K).length + 1) := by
  induction st with
  | nil => simp
  | cons q st ih =>
    have hq := FLOW.length_bits_le_of_le' (h q List.mem_cons_self)
    have := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, FLOW.length_encList', List.sum_cons, length_encPair, List.length_cons,
      encNat_apply] at this hq ⊢
    nlinarith
theorem length_encNL_fst_le (st : List (ℕ × ℕ)) :
    (encList Turing.MultiTapeTM.encNat (st.map Prod.fst)).length ≤ (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) st).length := by
  rw [FLOW.length_encList', FLOW.length_encList', List.map_map]
  exact List.sum_le_sum fun q _ => by simp only [Function.comp_apply, length_encPair]; omega
theorem length_encEdges_le (F : List (ℕ × ℕ)) (K : ℕ) (h : ∀ e ∈ F, e.1 ≤ K ∧ e.2 ≤ K) :
    (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) F).length ≤ F.length * (6 * (Turing.MultiTapeTM.encNat K).length + 3) := by
  have := length_encList_le (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) F (b := 3 * (Turing.MultiTapeTM.encNat K).length + 1) fun e he => by
    have h1 := FLOW.length_bits_le_of_le' (h e he).1
    have h2 := FLOW.length_bits_le_of_le' (h e he).2
    rw [length_encPair]; simp only [encNat_apply] at *; omega
  nlinarith
theorem length_encList_append' {α : Type} (enc : α ↪ List Bool) (a b : List α) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  rw [FLOW.length_encList', FLOW.length_encList', FLOW.length_encList', List.map_append, List.sum_append]
theorem phase_inv (q : List ℕ → Option (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (K : ℕ)
    (hq : ∀ C e, q C = some e → e.1 ≤ K) :
    (phase q s).1.map Prod.fst = s.1.map Prod.fst ∧ labMax (phase q s).1 ≤ max (labMax s.1) K ∧
      ∃ t, t.Sublist ((parts s.1).filterMap q) ∧ (phase q s).2 = s.2 ++ t := by
  obtain ⟨h1, h2, h3⟩ := foldl_addEdge_inv ((parts s.1).filterMap q) s
  refine ⟨h1, h2.trans (max_le_max le_rfl (foldr_max_le fun x hx => ?_)), h3⟩
  simp only [List.mem_map, List.mem_filterMap] at hx
  obtain ⟨e, ⟨C, -, hC⟩, rfl⟩ := hx
  exact hq C e hC
def BInv (U : List ℕ) (M i : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ))
    (s : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  s.1.map Prod.fst = U ∧ labMax s.1 ≤ M ∧ s.2.length ≤ i * U.length ∧
    ∀ e ∈ s.2, (e.1 ≤ M ∧ e.2 ≤ M) ∧ ∃ φ C, q φ C = some e
theorem boruvka_inv (U : List ℕ) (M : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ))
    (hM : ∀ u ∈ U, u ≤ M) (hqM : ∀ φ C e, q φ C = some e → e.1 ≤ M ∧ e.2 ≤ M) (L : ℕ) :
    BInv U M L q (boruvka U L q) := by
  induction L with
  | zero =>
    refine ⟨by simp [boruvka, initSt, List.map_map, Function.comp_def], labMax_le ?_, by simp [boruvka, initSt],
      by simp [boruvka, initSt]⟩
    intro r hr
    simp only [boruvka, List.range_zero, List.foldl_nil, initSt, List.mem_map] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact hM u hu
  | succ L ih =>
    have hb : boruvka U (L + 1) q = phase (q L) (boruvka U L q) := by
      simp only [boruvka, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hb]
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨h1, h2, t, ht, h3⟩ := phase_inv (q L) (boruvka U L q) M (fun C e he => (hqM L C e he).1)
    refine ⟨h1.trans i1, h2.trans (max_le i2 le_rfl), ?_, ?_⟩
    · rw [h3, List.length_append]
      have h4 := ht.length_le
      have h5 : ((parts (boruvka U L q).1).filterMap (q L)).length ≤ U.length := by
        refine (List.length_filterMap_le _ _).trans ((length_parts_le _).trans ?_)
        have := congrArg List.length i1
        simp only [List.length_map] at this
        omega
      rw [Nat.succ_mul]
      omega
    · intro e he
      rw [h3, List.mem_append] at he
      rcases he with he | he
      · exact i4 e he
      · have := ht.subset he
        rw [List.mem_filterMap] at this
        obtain ⟨C, -, hC⟩ := this
        exact ⟨hqM L C e hC, L, C, hC⟩
theorem phase_len (q : List ℕ → Option (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    (phase q s).1.length = s.1.length ∧ (phase q s).2.length ≤ s.2.length + s.1.length := by
  obtain ⟨h1, -, t, ht, h3⟩ := foldl_addEdge_inv ((parts s.1).filterMap q) s
  have e1 := congrArg List.length h1
  simp only [List.length_map] at e1
  refine ⟨e1, ?_⟩
  change ((parts s.1).filterMap q |>.foldl addEdge s).2.length ≤ _
  rw [h3, List.length_append]
  have := ht.length_le
  have := List.length_filterMap_le q (parts s.1)
  have := length_parts_le s.1
  omega
theorem length_boruvka_forest_le (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) :
    (boruvka U L q).2.length ≤ L * U.length := by
  suffices (boruvka U L q).1.length = U.length ∧ (boruvka U L q).2.length ≤ L * U.length from this.2
  induction L with
  | zero => simp [boruvka, initSt]
  | succ L ih =>
    have hb : boruvka U (L + 1) q = phase (q L) (boruvka U L q) := by
      simp only [boruvka, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hb]
    obtain ⟨a1, a2⟩ := phase_len (q L) (boruvka U L q)
    refine ⟨a1.trans ih.1, ?_⟩
    rw [Nat.succ_mul]
    omega
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
open HypRecov.IMPL.ALG in
theorem PL.phaseW {q : Y → List ℕ → Option (ℕ × ℕ)} {s : Y → List (ℕ × ℕ) × List (ℕ × ℕ)}
    (K : Y → ℕ)
    (hq : PL (fun z : Y × List ℕ => sz z.1) (fun z => q z.1 z.2) (encPair encY (encList Turing.MultiTapeTM.encNat))
      (encOption (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
    (hs : PL sz s encY eBS) (hK : ∀ y, labMax (s y).1 ≤ K y)
    (hqK : ∀ y C e, q y C = some e → e.1 ≤ K y ∧ e.2 ≤ K y)
    (hsz : ∀ y, ((s y).1.length + 1) * ((Turing.MultiTapeTM.encNat (K y)).length + 1) ≤ sz y) :
    PL sz (fun y => phase (q y) (s y)) encY eBS := by
  have hst : PL sz (fun y => (s y).1) encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := PL.fst' hs
  have hP := PL.partsW hst
  have hE : PL sz (fun y => (parts (s y).1).filterMap (q y)) encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
    PL.filterMapW (f := q) (0, 0) hP hq ⟨6, fun y => by
      have h1 := length_encEdges_le ((parts (s y).1).filterMap (q y)) (K y) fun e he => by
        rw [List.mem_filterMap] at he
        obtain ⟨C, -, hC⟩ := he
        exact hqK y C e hC
      have h2 := List.length_filterMap_le (q y) (parts (s y).1)
      have h3 := length_parts_le (s y).1
      have h4 := hsz y
      have h5 : ((parts (s y).1).filterMap (q y)).length * (6 * (Turing.MultiTapeTM.encNat (K y)).length + 3) ≤
          6 * (((s y).1.length + 1) * ((Turing.MultiTapeTM.encNat (K y)).length + 1)) := by
        have := Nat.mul_le_mul_right (6 * (Turing.MultiTapeTM.encNat (K y)).length + 3) (h2.trans h3)
        nlinarith
      nlinarith⟩
  have hstep : PL (fun z : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => aeM z.1 z.2)
      (fun z => addEdge z.1 z.2) (encPair eBS eP) eBS :=
    PL.addEdgeW pl1 pl2 fun _ => le_rfl
  obtain ⟨cs, hcs⟩ := hs.length_le
  obtain ⟨cE, hcE⟩ := hE.length_le
  refine (PL.foldl (encA := eP) (encL := encList eP) (encB := eBS)
    (list := fun y => (parts (s y).1).filterMap (q y)) (init := s) (step := addEdge) hE hs hstep
    ⟨2 * cs + cE + 5, fun y i _ => ?_⟩ ⟨1, fun y i hi => ?_⟩).congr fun y => rfl
  · obtain ⟨h1, h2, t, ht, h3⟩ := foldl_addEdge_inv (((parts (s y).1).filterMap (q y)).take i) (s y)
    have hlab : ∀ r ∈ ((((parts (s y).1).filterMap (q y)).take i).foldl addEdge (s y)).1, r.2 ≤ K y := by
      intro r hr
      refine (le_labMax hr).trans (h2.trans (max_le (hK y) (foldr_max_le fun x hx => ?_)))
      simp only [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have he' := List.mem_of_mem_take he
      rw [List.mem_filterMap] at he'
      obtain ⟨C, -, hC⟩ := he'
      exact (hqK y C e hC).1
    have a1 := length_encSt_le _ (K y) hlab
    rw [h1] at a1
    have e1 := congrArg List.length h1
    simp only [List.length_map] at e1
    rw [e1] at a1
    have a2 := length_encNL_fst_le (s y).1
    rw [length_encPair, h3, length_encList_append']
    have a3 := length_encList_sublist (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
      (ht.trans (List.take_sublist i ((parts (s y).1).filterMap (q y))))
    have a4 := hcs y
    have a5 := hcE y
    have a6 := hsz y
    have a7 : (encPair (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (s y)).length =
        2 * (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (s y).1).length + 1 +
          (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (s y).2).length := length_encPair _
    have a8 : (s y).1.length * (2 * (Turing.MultiTapeTM.encNat (K y)).length + 1) ≤ 2 * sz y := by nlinarith [a6]
    simp only [eBS] at a4 a5 ⊢
    linarith
  · obtain ⟨h1, h2, -⟩ := foldl_addEdge_inv (((parts (s y).1).filterMap (q y)).take i) (s y)
    have e1 := congrArg List.length h1
    simp only [List.length_map] at e1
    have hmem := List.getElem_mem hi
    rw [List.mem_filterMap] at hmem
    obtain ⟨C, -, hC⟩ := hmem
    have hb : max (labMax ((((parts (s y).1).filterMap (q y)).take i).foldl addEdge (s y)).1)
        ((parts (s y).1).filterMap (q y))[i].1 ≤ K y := by
      refine max_le (h2.trans (max_le (hK y) (foldr_max_le fun x hx => ?_))) (hqK y C _ hC).1
      simp only [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have he' := List.mem_of_mem_take he
      rw [List.mem_filterMap] at he'
      obtain ⟨C', -, hC'⟩ := he'
      exact (hqK y C' e hC').1
    have := FLOW.length_bits_le_of_le' hb
    have := hsz y
    unfold aeM
    rw [e1]
    simp only [encNat_apply] at *
    nlinarith
def borM (sz : Y → ℕ) (M : Y → ℕ) (z : (Y × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ) : ℕ :=
  sz z.1.1 + (z.1.2.1.length + 1) * ((Turing.MultiTapeTM.encNat (max (labMax z.1.2.1) (M z.1.1))).length + 1)
open HypRecov.IMPL.ALG in
theorem PL.boruvkaW {Us : Y → List ℕ} {L M : Y → ℕ} {q : Y → ℕ → List ℕ → Option (ℕ × ℕ)}
    (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat)) (hL : PL sz L encY Turing.MultiTapeTM.encNat)
    (hq : PL (fun z : Y × ℕ × List ℕ => sz z.1) (fun z => q z.1 z.2.1 z.2.2)
      (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) (encOption (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
    (hM : ∀ y, ∀ u ∈ Us y, u ≤ M y) (hqM : ∀ y φ C e, q y φ C = some e → e.1 ≤ M y ∧ e.2 ≤ M y)
    (hsz : ∀ y, (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + 1) ≤ sz y)
    (hLsz : ∀ y, (L y + 1) * ((L y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => boruvka (Us y) (L y) (q y)) encY eBS := by
  have hstep : PL (borM sz M) (fun z : (Y × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => phase (q z.1.1 z.2) z.1.2)
      (encPair (encPair encY eBS) Turing.MultiTapeTM.encNat) eBS := by
    refine PL.phaseW (sz := borM sz M) (q := fun z C => q z.1.1 z.2 C) (s := fun z => z.1.2)
      (fun z => max (labMax z.1.2.1) (M z.1.1)) ?_ (PL.snd' pl1) (fun _ => le_max_left _ _)
      (fun z C e he => ⟨(hqM _ _ _ _ he).1.trans (le_max_right _ _),
        (hqM _ _ _ _ he).2.trans (le_max_right _ _)⟩) (fun z => by unfold borM; omega)
    refine hq.comp_le (g := fun w : ((Y × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ) × List ℕ =>
      (w.1.1.1, w.1.2, w.2)) ((PL.fst' (PL.fst' pl1)).prod ((PL.snd' pl1).prod pl2)) fun w => ?_
    show sz w.1.1.1 ≤ _
    unfold borM; omega
  have hinit : PL sz (fun y => initSt (Us y)) encY eBS := by
    obtain ⟨c, hc⟩ := hU.length_le
    have hm : PL sz (fun y => (Us y).map fun u => (u, u)) encY (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
      PL.mapW (f := fun _ u => (u, u)) hU (pl2.prod pl2) ⟨3 * c, fun y => by
        have : (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) ((Us y).map fun u => (u, u))).length ≤
            3 * (encList Turing.MultiTapeTM.encNat (Us y)).length := by
          rw [FLOW.length_encList', FLOW.length_encList', List.map_map, ← List.sum_map_mul_left]
          exact List.sum_le_sum fun u _ => by simp only [Function.comp_apply, length_encPair]; omega
        have := hc y
        dsimp only at this ⊢
        nlinarith⟩
    exact (hm.prod (PL.const [])).congr fun y => rfl
  obtain ⟨cU, hcU⟩ := hU.length_le
  have hinv := fun y => boruvka_inv (Us y) (M y) (q y) (hM y) (hqM y)
  have htake : ∀ y i, i ≤ (List.range (L y)).length →
      ((List.range (L y)).take i).foldl (fun s φ => phase (q y φ) s) (initSt (Us y)) =
        boruvka (Us y) i (q y) := by
    intro y i hi
    rw [List.take_range, Nat.min_eq_left (by simpa using hi)]
    rfl
  refine (PL.foldlWith (par := fun y => y) (list := fun y => List.range (L y))
    (init := fun y => initSt (Us y)) (step := fun y s φ => phase (q y φ) s) PL.id
    (PL.range' hL hLsz) hinit hstep ⟨4 * cU + 20, fun y i hi => ?_⟩ ⟨3, fun y i hi => ?_⟩).congr
    fun y => rfl
  · rw [htake y i hi]
    obtain ⟨i1, i2, i3, i4⟩ := hinv y i
    have a1 := length_encSt_le _ (M y) fun r hr => (le_labMax hr).trans i2
    rw [i1] at a1
    have e1 := congrArg List.length i1
    simp only [List.length_map] at e1
    rw [e1] at a1
    have a2 := length_encEdges_le _ (M y) fun e he => (i4 e he).1
    have hi' : i ≤ L y := by simpa using hi
    have a3 : (boruvka (Us y) i (q y)).2.length * (6 * (Turing.MultiTapeTM.encNat (M y)).length + 3) ≤
        6 * ((L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + 1)) := by
      have := Nat.mul_le_mul_right (6 * (Turing.MultiTapeTM.encNat (M y)).length + 3)
        (i3.trans (Nat.mul_le_mul_right (Us y).length hi'))
      nlinarith
    have a4 := hsz y
    have a5 := hcU y
    have a6 : (Us y).length * (2 * (Turing.MultiTapeTM.encNat (M y)).length + 1) ≤
        2 * ((L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + 1)) := by nlinarith
    rw [length_encPair]
    dsimp only at a5 ⊢
    linarith
  · have hi' : i < L y := by simpa using hi
    rw [htake y i hi.le]
    obtain ⟨i1, i2, -, -⟩ := hinv y i
    have e1 := congrArg List.length i1
    simp only [List.length_map] at e1
    have := FLOW.length_bits_le_of_le' (max_le i2 le_rfl : max (labMax (boruvka (Us y) i (q y)).1) (M y) ≤ M y)
    have a4 := hsz y
    unfold borM
    dsimp only
    rw [e1]
    simp only [encNat_apply] at *
    have h5 : ((Us y).length + 1) * ((max (labMax (boruvka (Us y) i (q y)).1) (M y)).bits.length + 1) ≤
        ((Us y).length + 1) * ((M y).bits.length + 1) := Nat.mul_le_mul_left _ (by omega)
    have h6 : ((Us y).length + 1) * ((M y).bits.length + 1) ≤
        (L y + 1) * ((Us y).length + 1) * ((M y).bits.length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.AGM HypRecov.CACHE HypRecov.IMPL.AGM
theorem length_boruvka_st (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) :
    (boruvka U L q).1.length = U.length := by
  induction L with
  | zero => simp [boruvka, initSt]
  | succ L ih =>
    have hb : boruvka U (L + 1) q = phase (q L) (boruvka U L q) := by
      simp only [boruvka, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hb, (phase_len (q L) (boruvka U L q)).1, ih]
theorem length_logP_le {α : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)) :
    (logP U L q).length ≤ L * U.length := by
  unfold logP
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
    have h1 : ((List.flatMap (fun φ => (parts (boruvka U φ fun ψ C => (q ψ C).map Prod.fst).1).filterMap
        (q φ)) [L])).length ≤ U.length := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (List.length_filterMap_le _ _).trans ((length_parts_le _).trans ?_)
      rw [length_boruvka_st]
    omega
theorem mem_logP {α : Type} {U : List ℕ} {L : ℕ} {q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)}
    {o : (ℕ × ℕ) × α} (h : o ∈ logP U L q) : ∃ φ C, q φ C = some o := by
  unfold logP at h
  simp only [List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨φ, -, C, -, hC⟩ := h
  exact ⟨φ, C, hC⟩
def forestG {α : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)) :
    List ((ℕ × ℕ) × α) :=
  (boruvka U L (fun ψ C => (q ψ C).map Prod.fst)).2.filterMap
    (fun e => (logP U L q).find? (fun o => o.1 == e))
theorem forestDecodePN_eq_forestG {R : Type} (O : FOps R) (p n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN R)) :
    forestDecodePN O p n l L B m U seeds regs pregs =
      forestG U L (compQueryPN O p n l B m U seeds regs pregs) := rfl
theorem length_forestG_le {α : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)) :
    (forestG U L q).length ≤ L * U.length :=
  (List.length_filterMap_le _ _).trans (length_boruvka_forest_le U L _)
theorem mem_forestG {α : Type} {U : List ℕ} {L : ℕ} {q : ℕ → List ℕ → Option ((ℕ × ℕ) × α)}
    {o : (ℕ × ℕ) × α} (h : o ∈ forestG U L q) : ∃ φ C, q φ C = some o := by
  unfold forestG at h
  rw [List.mem_filterMap] at h
  obtain ⟨e, -, he⟩ := h
  exact mem_logP (List.mem_of_find?_eq_some he)
variable {Y α : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encA : α ↪ List Bool}
abbrev encR2 (encA : α ↪ List Bool) : (ℕ × ℕ) × α ↪ List Bool := encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encA
theorem optionMap_eq' {γ δ : Type} (o : Option γ) (g : γ → δ) (dflt : γ) :
    o.map g = if o.isSome then some (g (o.getD dflt)) else none := by
  cases o <;> rfl
open HypRecov.IMPL.ALG in
theorem PL.mapFstW [Inhabited α] {q : Y → Option ((ℕ × ℕ) × α)}
    (hq : PL sz q encY (encOption (encR2 encA))) :
    PL sz (fun y => (q y).map Prod.fst) encY (encOption (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
  (PL.ite (PL.isSome' hq) (PL.some' (PL.fst' (PL.getD' default hq))) (PL.const none)).congr
    fun y => (optionMap_eq' _ _ default).symm
theorem flatMap_take_sublist {β γ : Type} (l : List β) (f : β → List γ) (i : ℕ) :
    ((l.take i).flatMap f).Sublist (l.flatMap f) := by
  conv_rhs => rw [← List.take_append_drop i l]
  rw [List.flatMap_append]
  exact List.sublist_append_left _ _
theorem foldl_append_eq {β γ : Type} (f : β → List γ) : ∀ (l : List β) (acc : List γ),
    l.foldl (fun acc a => acc ++ f a) acc = acc ++ l.flatMap f
  | [], acc => by simp
  | a :: l, acc => by rw [List.foldl_cons, foldl_append_eq f l]; simp
def logM (sz : Y → ℕ) (Us : Y → List ℕ) (M Rb : Y → ℕ) (z : Y × ℕ) : ℕ :=
  sz z.1 + (z.2 + 1) * ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1) +
    (z.2 + 1) * (z.2.bits.length + 1)
theorem length_encR2_le {o : (ℕ × ℕ) × α} {M Rb : ℕ} (h1 : o.1.1 ≤ M) (h2 : o.1.2 ≤ M)
    (h3 : (encA o.2).length ≤ Rb) : (encR2 encA o).length ≤ 6 * (Turing.MultiTapeTM.encNat M).length + Rb + 3 := by
  have a1 := FLOW.length_bits_le_of_le' h1
  have a2 := FLOW.length_bits_le_of_le' h2
  simp only [encR2, length_encPair, encNat_apply] at *
  omega
open HypRecov.IMPL.ALG in
theorem PL.logPW [Inhabited α] {Us : Y → List ℕ} {L M Rb : Y → ℕ}
    {q : Y → ℕ → List ℕ → Option ((ℕ × ℕ) × α)}
    (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat)) (hL : PL sz L encY Turing.MultiTapeTM.encNat)
    (hq : PL (fun z : Y × ℕ × List ℕ => sz z.1) (fun z => q z.1 z.2.1 z.2.2)
      (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) (encOption (encR2 encA)))
    (hM : ∀ y, ∀ u ∈ Us y, u ≤ M y)
    (hqM : ∀ y φ C o, q y φ C = some o → o.1.1 ≤ M y ∧ o.1.2 ≤ M y ∧ (encA o.2).length ≤ Rb y)
    (hsz : ∀ y, (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) ≤ sz y)
    (hLsz : ∀ y, (L y + 1) * ((L y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => logP (Us y) (L y) (q y)) encY (encList (encR2 encA)) := by
  let S2 := logM sz Us M Rb
  have hle : ∀ z : Y × ℕ, sz z.1 ≤ S2 z := fun z => by simp only [S2, logM]; omega
  have hY : PL S2 (fun z : Y × ℕ => z.1) (encPair encY Turing.MultiTapeTM.encNat) encY := pl1
  have hq' : PL (fun w : (Y × ℕ) × ℕ × List ℕ => S2 w.1) (fun w => (q w.1.1 w.2.1 w.2.2).map Prod.fst)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) (encOption (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
    PL.mapFstW (encA := encA) (hq.comp_le (g := fun w : (Y × ℕ) × ℕ × List ℕ => (w.1.1, w.2.1, w.2.2))
      ((PL.fst' pl1).prod pl2) fun w => hle w.1)
  have hbor : PL S2 (fun z : Y × ℕ => boruvka (Us z.1) z.2 (fun ψ C => (q z.1 ψ C).map Prod.fst))
      (encPair encY Turing.MultiTapeTM.encNat) eBS :=
    PL.boruvkaW (M := fun z => M z.1) (hU.comp_le hY fun z => hle z) pl2 hq'
      (fun z => hM z.1) (fun z φ C e he => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨(hqM _ _ _ _ ho).1, (hqM _ _ _ _ ho).2.1⟩)
      (fun z => by
        simp only [S2, logM]
        have : (z.2 + 1) * ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + 1) ≤
            (z.2 + 1) * ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
      (fun z => by simp only [S2, logM]; omega)
  have hparts := PL.partsW (PL.fst' hbor)
  have hfq : PL (fun w : (Y × ℕ) × List ℕ => S2 w.1) (fun w => q w.1.1 w.1.2 w.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat)) (encOption (encR2 encA)) :=
    hq.comp_le (g := fun w : (Y × ℕ) × List ℕ => (w.1.1, w.1.2, w.2))
      ((PL.fst' pl1).prod ((PL.snd' pl1).prod pl2)) fun w => hle w.1
  have hph : PL S2 (fun z : Y × ℕ => (parts (boruvka (Us z.1) z.2
      (fun ψ C => (q z.1 ψ C).map Prod.fst)).1).filterMap (q z.1 z.2)) (encPair encY Turing.MultiTapeTM.encNat)
      (encList (encR2 encA)) :=
    PL.filterMapW (f := fun z => q z.1 z.2) default hparts hfq ⟨12, fun z => by
      have hb := length_encList_le (encR2 encA) ((parts (boruvka (Us z.1) z.2
        (fun ψ C => (q z.1 ψ C).map Prod.fst)).1).filterMap (q z.1 z.2))
        (b := 6 * (Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 3) fun o ho => by
          rw [List.mem_filterMap] at ho
          obtain ⟨C, -, hC⟩ := ho
          obtain ⟨a1, a2, a3⟩ := hqM _ _ _ _ hC
          exact length_encR2_le a1 a2 a3
      have hc : ((parts (boruvka (Us z.1) z.2 (fun ψ C => (q z.1 ψ C).map Prod.fst)).1).filterMap
          (q z.1 z.2)).length ≤ (Us z.1).length := by
        refine (List.length_filterMap_le _ _).trans ((length_parts_le _).trans ?_)
        rw [length_boruvka_st]
      have h2 := Nat.mul_le_mul_right (2 * (6 * (Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 3) + 1) hc
      have h3 : (Us z.1).length * (2 * (6 * (Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 3) + 1) ≤
          12 * ((z.2 + 1) * ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1)) := by
        have : (Us z.1).length * (2 * (6 * (Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 3) + 1) ≤
            12 * (((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1)) := by nlinarith
        have h4 : ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1) ≤
            (z.2 + 1) * ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1) := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h5 : (z.2 + 1) * ((Us z.1).length + 1) * ((Turing.MultiTapeTM.encNat (M z.1)).length + Rb z.1 + 1) ≤ S2 z := by
        simp only [S2, logM]; omega
      try dsimp only
      omega⟩
  have hlogle : ∀ y, (encList (encR2 encA) (logP (Us y) (L y) (q y))).length ≤ 12 * sz y := by
    intro y
    have hb := length_encList_le (encR2 encA) (logP (Us y) (L y) (q y))
      (b := 6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) fun o ho => by
        obtain ⟨φ, C, hC⟩ := mem_logP ho
        obtain ⟨a1, a2, a3⟩ := hqM _ _ _ _ hC
        exact length_encR2_le a1 a2 a3
    have hc := length_logP_le (Us y) (L y) (q y)
    have h2 := Nat.mul_le_mul_right (2 * (6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) + 1) hc
    have h3 : L y * (Us y).length * (2 * (6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) + 1) ≤
        12 * ((L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1)) := by
      have e1 : L y * (Us y).length ≤ (L y + 1) * ((Us y).length + 1) := by nlinarith
      have e2 := Nat.mul_le_mul e1 (show 2 * (6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) + 1 ≤
        12 * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) by omega)
      have e3 : (L y + 1) * ((Us y).length + 1) * (12 * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1)) =
          12 * ((L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1)) := by ring
      omega
    have := hsz y
    omega
  have hstep : PL (fun w : (Y × List ((ℕ × ℕ) × α)) × ℕ => S2 (w.1.1, w.2))
      (fun w => w.1.2 ++ (parts (boruvka (Us w.1.1) w.2
        (fun ψ C => (q w.1.1 ψ C).map Prod.fst)).1).filterMap (q w.1.1 w.2))
      (encPair (encPair encY (encList (encR2 encA))) Turing.MultiTapeTM.encNat) (encList (encR2 encA)) :=
    PL.append' (PL.snd' pl1) (hph.comp_le (g := fun w : (Y × List ((ℕ × ℕ) × α)) × ℕ => (w.1.1, w.2))
      ((PL.fst' pl1).prod pl2) fun _ => le_rfl)
  refine (PL.foldlWith (par := fun y => y) (list := fun y => List.range (L y)) (init := fun _ => [])
    (step := fun y acc φ => acc ++ (parts (boruvka (Us y) φ
      (fun ψ C => (q y ψ C).map Prod.fst)).1).filterMap (q y φ))
    PL.id (PL.range' hL hLsz) (PL.const []) hstep ⟨12, fun y i _ => ?_⟩ ⟨3, fun y i hi => ?_⟩).congr
    fun y => ?_
  · rw [foldl_append_eq, List.nil_append]
    have := length_encList_sublist (encR2 encA) (flatMap_take_sublist (List.range (L y))
      (fun φ => (parts (boruvka (Us y) φ (fun ψ C => (q y ψ C).map Prod.fst)).1).filterMap (q y φ)) i)
    have h := hlogle y
    unfold logP at h
    try dsimp only
    omega
  · have hi' : i < L y := by simpa using hi
    simp only [List.getElem_range, S2, logM]
    have a1 := hsz y
    have a2 := hLsz y
    have b1 : (i + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) ≤
        (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have b2 : (i + 1) * (i.bits.length + 1) ≤ (L y + 1) * ((L y).bits.length + 1) :=
      Nat.mul_le_mul (by omega) (by have := FLOW.length_bits_le_of_le' hi'.le; omega)
    omega
  · rw [foldl_append_eq, List.nil_append]; rfl
theorem find_fst_eq {β : Type} (l : List ((ℕ × ℕ) × β)) (e : ℕ × ℕ) :
    l.find? (fun o => o.1 == e) = l.findSome? (fun o => if o.1 = e then some o else none) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.findSome?_cons]
    by_cases h : a.1 = e
    · simp [h]
    · have h' : (a.1 == e) = false := by simp [h]
      simp only [h', h, if_false]
      exact ih
open HypRecov.IMPL.ALG in
theorem PL.forestGW [Inhabited α] {Us : Y → List ℕ} {L M Rb : Y → ℕ}
    {q : Y → ℕ → List ℕ → Option ((ℕ × ℕ) × α)}
    (hU : PL sz Us encY (encList Turing.MultiTapeTM.encNat)) (hL : PL sz L encY Turing.MultiTapeTM.encNat)
    (hq : PL (fun z : Y × ℕ × List ℕ => sz z.1) (fun z => q z.1 z.2.1 z.2.2)
      (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) (encOption (encR2 encA)))
    (hM : ∀ y, ∀ u ∈ Us y, u ≤ M y)
    (hqM : ∀ y φ C o, q y φ C = some o → o.1.1 ≤ M y ∧ o.1.2 ≤ M y ∧ (encA o.2).length ≤ Rb y)
    (hsz : ∀ y, (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) ≤ sz y)
    (hLsz : ∀ y, (L y + 1) * ((L y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => forestG (Us y) (L y) (q y)) encY (encList (encR2 encA)) := by
  have hq' : PL (fun z : Y × ℕ × List ℕ => sz z.1) (fun z => (q z.1 z.2.1 z.2.2).map Prod.fst)
      (encPair encY (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))) (encOption (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
    PL.mapFstW (encA := encA) hq
  have hbor : PL sz (fun y => boruvka (Us y) (L y) (fun ψ C => (q y ψ C).map Prod.fst)) encY eBS :=
    PL.boruvkaW hU hL hq' hM (fun y φ C e he => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨(hqM _ _ _ _ ho).1, (hqM _ _ _ _ ho).2.1⟩)
      (fun y => by
        have : (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + 1) ≤
            (L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have := hsz y
        omega) hLsz
  have hlog := PL.logPW hU hL hq hM hqM hsz hLsz
  have hfind : PL (fun z : Y × (ℕ × ℕ) => sz z.1)
      (fun z => (logP (Us z.1) (L z.1) (q z.1)).find? (fun o => o.1 == z.2))
      (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encOption (encR2 encA)) := by
    have ht : PL (fun w : (Y × (ℕ × ℕ)) × ((ℕ × ℕ) × α) => sz w.1.1)
        (fun w => if w.2.1 = w.1.2 then some w.2 else none)
        (encPair (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encR2 encA)) (encOption (encR2 encA)) :=
      (PL.ite (PL.eqL (PL.fst' pl2) (PL.snd' pl1)) (PL.some' pl2) (PL.const none)).congr
        fun w => by simp only [decide_eq_true_eq]
    exact (PL.findSomeW (f := fun (z : Y × (ℕ × ℕ)) (o : (ℕ × ℕ) × α) => if o.1 = z.2 then some o else none)
      (hlog.comp_le pl1 fun _ => le_rfl) ht).congr fun z => (find_fst_eq _ _).symm
  refine (PL.filterMapW (f := fun y e => (logP (Us y) (L y) (q y)).find? (fun o => o.1 == e)) default
    (PL.snd' hbor) hfind ⟨12, fun y => ?_⟩).congr fun y => rfl
  have hb := length_encList_le (encR2 encA) (forestG (Us y) (L y) (q y))
    (b := 6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) fun o ho => by
      obtain ⟨φ, C, hC⟩ := mem_forestG ho
      obtain ⟨a1, a2, a3⟩ := hqM _ _ _ _ hC
      exact length_encR2_le a1 a2 a3
  have hc := length_forestG_le (Us y) (L y) (q y)
  have h2 := Nat.mul_le_mul_right (2 * (6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) + 1) hc
  have h3 : L y * (Us y).length * (2 * (6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) + 1) ≤
      12 * ((L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1)) := by
    have e1 : L y * (Us y).length ≤ (L y + 1) * ((Us y).length + 1) := by nlinarith
    have e2 := Nat.mul_le_mul e1 (show 2 * (6 * (Turing.MultiTapeTM.encNat (M y)).length + Rb y + 3) + 1 ≤
      12 * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1) by omega)
    have e3 : (L y + 1) * ((Us y).length + 1) * (12 * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1)) =
        12 * ((L y + 1) * ((Us y).length + 1) * ((Turing.MultiTapeTM.encNat (M y)).length + Rb y + 1)) := by ring
    omega
  have := hsz y
  unfold forestG at hb hc h2
  omega
end HypRecov.IMPL.CACHE

end


