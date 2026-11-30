-- Prove2me | Definitions.hex_cd.hex_a9.Def_HRC_IMPL22
-- name    : HRC_IMPL22
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T21:03:27.844967+00:00
-- url     : https://prove2.me/theorems/cda9c197-f2c3-5d63-9e00-a735de505718
-- title:
--   Hypergraph recovery library, part IMPL22 (IMPL)
-- statement:
--   Part `HRC_IMPL22` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.CACHE.PPar1`: IMPL-CACHE-P / PPar1 — compositional certificates of the cache parameters (no stage index)
--
--   - `Solutions.IMPL.CACHE.PPar2`: IMPL-CACHE-P / PPar2 — stage-dependent parameters and prefix sums
--
--   - `Solutions.IMPL.CACHE.PMd`: IMPL-CACHE-P / PMd — the moduli list `mdN n r k p` (compositional certificate)
--
--   - `Solutions.IMPL.CACHE.PSize`: IMPL-CACHE-P / PSize — size classes of the cache parameters (valid for ALL `n r k`)
--
--   - `Solutions.IMPL.CACHE.PCoin`: IMPL-CACHE-P / PCoin — compositional certificates of the coin readers
--
--   - `Solutions.IMPL.CACHE.PCoin2`: IMPL-CACHE-P / PCoin2 — seed lists, tags, the prime (compositional certificates)
--
--   - `Solutions.IMPL.CACHE.G1`: IMPL-CACHE-G / G1 — semantics of the first-order register functionals
--
--   - `Solutions.IMPL.CACHE.B4`: IMPL-CACHE / B4 — certificates of the box coefficients (generic parameters)
--
--   - `Solutions.IMPL.CACHE.G2`: IMPL-CACHE-G / G2 — certificate of the scalar register functional `gS2N`
--
--   - `Solutions.IMPL.CACHE.G3`: IMPL-CACHE-G / G3 — certificate of the payload register functional `gP2N`
--
--   - `Solutions.IMPL.CACHE.B5`: IMPL-CACHE / B5 — certificates of the stage / final box coefficients
--
--   - `Solutions.IMPL.CACHE.G4`: IMPL-CACHE-G / G4 — certificates of one register block
--
--   - `Solutions.IMPL.CACHE.DCertR2`: IMPL-CACHE / DCertR2 — certificate of the completion step `csV` of the cache data
--
--   - `Solutions.IMPL.CACHE.B6`: IMPL-CACHE / B6 — certificates of the block readers and the erasure readers
--
--   - `Solutions.IMPL.CACHE.B7`: IMPL-CACHE / B7 — certificates of the register readers and the all-pairs decoder
--
--   - `Solutions.IMPL.CACHE.B8`: IMPL-CACHE / B8 — certificates of the all-pairs decoder, `flatMap` over a range, `dedupK`, and the sampled-certificate decoder from a class-decoder certificate
--
--   - `Solutions.IMPL.CACHE.DCertR3`: IMPL-CACHE / DCertR3 — the measure `BR` of the completion step is polylog-linear
--
--   It builds on the parts `HRC_IMPL13`, `HRC_IMPL14`, `HRC_IMPL21`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_03.hex_43.Def_HRC_IMPL13
import Definitions.hex_41.hex_9b.Def_HRC_IMPL14
import Definitions.hex_60.hex_29.Def_HRC_IMPL21

section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FC
def tF (n k : ℕ) : ℕ := Nat.log 2 (256 * (n * n * k + n + 2) ^ 2) + 1
theorem lvF_eq (n k : ℕ) : lvF n k = gfLevel (tF n k) := rfl
def ΨP (n r k : ℕ) : ℕ :=
  tF n k + wG (lvF n k) + (Nat.log 2 (4 * (n * n)) + 1) + wG (agmLevel n) + Nat.clog 2 k +
    2 * HypRecov.CACHE.eP n r k + SYN.Φq r (qid r k) + (Nat.clog 2 (r * k + 1) + 1)
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k : Y → ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y)
include hn hr hk hΨ
theorem tF_w : PL sz (fun y => tF (n y) (k y)) encY tNat :=
  (PL.natAdd' (PL.ls FC.LS.log2 (PL.natMul' (PL.const 256)
    (PL.natMul' (PL.natAdd' (PL.natAdd' (PL.natMul' (PL.natMul' hn hn) hk) hn) (PL.const 2))
      (PL.natAdd' (PL.natAdd' (PL.natMul' (PL.natMul' hn hn) hk) hn) (PL.const 2)))))
    (PL.const 1)).congr fun y => by simp only [tF, sq]
theorem lvF_w : PL sz (fun y => lvF (n y) (k y)) encY tNat :=
  SYN.gfLevel_pl.comp_le (tF_w hn hr hk hΨ) fun y => by
    have := hΨ y; unfold ΨP at this; unfold tF at *; omega
theorem dF_w : PL sz (fun y => d (lvF (n y) (k y))) encY tNat :=
  (PL.ls LS.natOfUnary (PL.dU.comp_le (lvF_w hn hr hk hΨ) fun y => by
    have := hΨ y; unfold ΨP at this; omega)).congr fun _ => rfl
theorem agmL_w' : PL sz (fun y => agmL (n y)) encY tNat :=
  (PL.natAdd' (PL.ls FC.LS.log2 hn) (PL.const 1)).congr fun _ => rfl
theorem agmLevel_w' : PL sz (fun y => agmLevel (n y)) encY tNat :=
  SYN.gfLevel_pl.comp_le
    ((PL.natAdd' (PL.ls FC.LS.log2 (PL.natMul' (PL.const 4) (PL.natMul' hn hn))) (PL.const 1)))
    fun y => by have := hΨ y; unfold ΨP at this; omega
theorem dA_w : PL sz (fun y => d (agmLevel (n y))) encY tNat :=
  (PL.ls LS.natOfUnary (PL.dU.comp_le (agmLevel_w' hn hr hk hΨ) fun y => by
    have := hΨ y; unfold ΨP at this; omega)).congr fun _ => rfl
theorem Mpow_w : PL sz (fun y => Mpow (k y)) encY tNat :=
  PL.pow_w 2 (PL.natSub' (PL.ls FC.LS.clog2 hk) (PL.const 1))
    fun y => by have := hΨ y; unfold ΨP at this; omega
theorem nSt_w : PL sz (fun y => nSt (k y)) encY tNat :=
  (PL.ls FC.LS.log2 (Mpow_w hn hr hk hΨ)).congr fun _ => rfl
theorem ZZ_w : PL sz (fun y => ZZ (n y) (k y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.const 512) (PL.natAdd' (nSt_w hn hr hk hΨ) (PL.const 1)))
    (PL.natAdd' hn (PL.const 1))).congr fun _ => rfl
theorem c0_w : PL sz (fun y => c0 (k y)) encY tNat :=
  (PL.natMul' (PL.const 512) (PL.natAdd' (nSt_w hn hr hk hΨ) (PL.const 1))).congr fun _ => rfl
theorem logZ_w : PL sz (fun y => Nat.log 2 (ZZ (n y) (k y)) + 1) encY tNat :=
  PL.natAdd' (PL.ls FC.LS.log2 (ZZ_w hn hr hk hΨ)) (PL.const 1)
theorem Amax_w : PL sz (fun y => Amax (n y) (k y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (PL.const 72) (PL.natMul' hn hn))
    (logZ_w hn hr hk hΨ)) (agmL_w' hn hr hk hΨ)) hn).congr fun _ => rfl
theorem BqP_w : PL sz (fun y => BqP (n y) (k y)) encY tNat :=
  (PL.natMul' (PL.const 4) (PL.ls FC.LS.clog2 (PL.natMul' (Amax_w hn hr hk hΨ) (c0_w hn hr hk hΨ)))).congr
    fun _ => rfl
theorem pminP_w : PL sz (fun y => pminP (n y) (k y)) encY tNat :=
  (PL.natAdd' (PL.natAdd' (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (PL.const 4)
    (BqP_w hn hr hk hΨ)) (PL.natAdd' (dA_w hn hr hk hΨ) (PL.const 1))) (PL.natMul' hn hn))
    (Amax_w hn hr hk hΨ)) (c0_w hn hr hk hΨ)) (PL.natMul' hn hn)) (PL.const 1)).congr fun _ => rfl
theorem Wt_w : PL sz (fun y => Wt (n y) (k y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' hn hn) hk) (PL.natAdd' (PL.natAdd' hn hk) (PL.const 1))).congr
    fun _ => rfl
theorem eP_w : PL sz (fun y => HypRecov.CACHE.eP (n y) (r y) (k y)) encY tNat :=
  (PL.natAdd' (PL.const 20) (PL.ls FC.LS.clog2 (PL.natAdd' (PL.natAdd' (PL.natAdd' (pminP_w hn hr hk hΨ)
    (PL.natMul' (PL.const 1024) (Wt_w hn hr hk hΨ))) hk) hr))).congr fun _ => rfl
theorem PP_w : PL sz (fun y => PP (n y) (r y) (k y)) encY tNat :=
  PL.pow_w 2 (PL.natMul' (PL.const 2) (eP_w hn hr hk hΨ))
    fun y => by have := hΨ y; unfold ΨP at this; omega
theorem BzP_w : PL sz (fun y => BzP (n y) (r y) (k y)) encY tNat :=
  (PL.ls IMPL.PR.lenP_ls (PP_w hn hr hk hΨ)).congr fun _ => rfl
theorem PB_w : PL sz (fun y => PB (n y) (r y) (k y)) encY tNat :=
  (PL.ls IMPL.PR.primeBits_ls (PP_w hn hr hk hΨ)).congr fun _ => rfl
theorem PT_w : PL sz (fun y => PT (n y) (r y) (k y)) encY tNat :=
  (PL.ls IMPL.PR.primeTrials_ls ((PP_w hn hr hk hΨ).prod (PL.ls IMPL.PR.lenP_ls (PP_w hn hr hk hΨ)))).congr
    fun _ => rfl
theorem offT_w : PL sz (fun y => offT (n y) (r y) (k y)) encY tNat :=
  (PL.natMul' (PT_w hn hr hk hΨ) (PB_w hn hr hk hΨ)).congr fun _ => rfl
theorem qid_w : PL sz (fun y => qid (r y) (k y)) encY tNat :=
  (PL.ite (PL.natLe' hr (PL.natAdd' (PL.const 1) (PL.ls FC.LS.clog2 hk))) hr
    (PL.natAdd' (PL.const 1) (PL.ls FC.LS.clog2 hk))).congr fun y => by
    unfold qid; rw [min_def]; split_ifs <;> simp_all
theorem liftA_w : PL sz (fun y => MEAS.liftA (r y) (qid (r y) (k y))) encY tNat :=
  (SYN.liftAN_pl.comp_le (g := fun y => (r y, qid (r y) (k y))) (hr.prod (qid_w hn hr hk hΨ))
    fun y => by have := hΨ y; unfold ΨP at this; dsimp only; omega).congr
    fun y => SYN.liftAN_eq _ _
theorem M2_w : PL sz (fun y => M2 (r y) (k y)) encY tNat :=
  (SYN.liftMod_pl.comp_le (g := fun y => (r y, qid (r y) (k y))) (hr.prod (qid_w hn hr hk hΨ))
    fun y => by have := hΨ y; unfold ΨP at this; dsimp only; omega).congr
    fun y => by dsimp only; rw [SYN.liftAN_eq]
theorem asL_w {h : Y → ℕ} (hh : PL sz h encY tNat) :
    PL sz (fun y => AS.asL (h y) (ZZ (n y) (k y))) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.const 72) hh) (logZ_w hn hr hk hΨ)).congr fun _ => rfl
theorem nSC_w : PL sz (fun y => nSC (agmLevel (n y)) (BzP (n y) (r y) (k y))) encY tNat :=
  (PL.natAdd' (PL.natAdd' (dA_w hn hr hk hΨ) (dA_w hn hr hk hΨ)) (BzP_w hn hr hk hΨ)).congr fun _ => rfl
theorem nAC_w : PL sz (fun y => nAC (agmL (n y)) (BqP (n y) (k y)) (agmLevel (n y)) (BzP (n y) (r y) (k y)))
    encY tNat :=
  (PL.natMul' (agmL_w' hn hr hk hΨ) (PL.natMul' (BqP_w hn hr hk hΨ) (nSC_w hn hr hk hΨ))).congr
    fun _ => rfl
theorem asRows_w {h : Y → ℕ} (hh : PL sz h encY tNat) :
    PL sz (fun y => asRows (n y) (h y) (k y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (asL_w hn hr hk hΨ hh) hn) (agmL_w' hn hr hk hΨ))
    (BqP_w hn hr hk hΨ)) (PL.natAdd' (dA_w hn hr hk hΨ) (PL.const 1))).congr fun _ => rfl
theorem nAS_w {h b : Y → ℕ} (hh : PL sz h encY tNat) (hb : PL sz b encY tNat) :
    PL sz (fun y => nAS (n y) (h y) (b y) (AS.asL (h y) (ZZ (n y) (k y))) (agmL (n y)) (BqP (n y) (k y))
      (agmLevel (n y)) (BzP (n y) (r y) (k y))) encY tNat :=
  (PL.natAdd' (PL.natMul' (asL_w hn hr hk hΨ hh) (PL.natMul' hn hb))
    (PL.natMul' (asL_w hn hr hk hΨ hh) (PL.natMul' hh (nAC_w hn hr hk hΨ)))).congr fun _ => rfl
theorem nFin_w : PL sz (fun y => nFin (n y) (r y) (k y)) encY tNat :=
  (PL.natAdd' (PL.const 0) (nAS_w hn hr hk hΨ (PL.const 2) (PL.const 1))).congr fun _ => rfl
theorem nSF_w : PL sz (fun y => nSF (n y) (r y) (k y)) encY tNat :=
  (PL.ite (PL.natLe' hn (PL.const 2)) (PL.natMul' hn hn)
    (PL.natMul' (asRows_w hn hr hk hΨ (PL.const 2)) (PL.const 3))).congr fun y => by
    unfold nSF; split_ifs <;> simp_all
end
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FC
theorem clog_hh_le (r k s : ℕ) : Nat.clog 2 (r * (k - 1) / 2 ^ s + 1) ≤ Nat.clog 2 (r * k + 1) := by
  apply Nat.clog_mono_right
  have h1 : r * (k - 1) / 2 ^ s ≤ r * (k - 1) := Nat.div_le_self _ _
  have h2 : r * (k - 1) ≤ r * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k s : Y → ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y) (hs : PL sz s encY tNat) (hsb : ∀ y, s y ≤ sz y)
include hn hr hk hΨ hs hsb
theorem cc_w : PL sz (fun y => cc (s y)) encY tNat :=
  (PL.natSub' (PL.natMul' (PL.const 2) (PL.pow_w 2 hs hsb)) (PL.const 1)).congr fun _ => rfl
theorem clogh_w : PL sz (fun y => Nat.clog 2 (r y * (k y - 1) / 2 ^ s y + 1)) encY tNat :=
  PL.ls FC.LS.clog2 (PL.natAdd' (PL.div' (PL.natMul' hr (PL.natSub' hk (PL.const 1)))
    (PL.pow_w 2 hs hsb)) (PL.const 1))
theorem hh_w : PL sz (fun y => hh (r y) (k y) (s y)) encY tNat :=
  PL.pow_w 2 (clogh_w hn hr hk hΨ hs hsb) fun y => by
    have := hΨ y; have := clog_hh_le (r y) (k y) (s y); unfold ΨP at *; omega
theorem hS_w : PL sz (fun y => hS (r y) (k y) (s y)) encY tNat :=
  (PL.ite (PL.natLe' (PL.const 2) (hh_w hn hr hk hΨ hs hsb)) (hh_w hn hr hk hΨ hs hsb) (PL.const 2)).congr
    fun y => by unfold hS; rw [max_def]; split_ifs <;> simp_all
theorem hA_w : PL sz (fun y => hA (n y) (r y) (k y) (s y)) encY tNat :=
  (PL.ite (PL.natLe' hn (hh_w hn hr hk hΨ hs hsb)) (PL.const 2) (hS_w hn hr hk hΨ hs hsb)).congr
    fun y => by unfold hA; split_ifs <;> simp_all
theorem bS_w : PL sz (fun y => bS (r y) (k y) (s y)) encY tNat :=
  (PL.ite (PL.natLe' (PL.const 1) (clogh_w hn hr hk hΨ hs hsb)) (clogh_w hn hr hk hΨ hs hsb)
    (PL.const 1)).congr fun y => by unfold bS; rw [max_def]; split_ifs <;> simp_all
theorem bA_w : PL sz (fun y => bA (n y) (r y) (k y) (s y)) encY tNat :=
  (PL.ite (PL.natLe' hn (hh_w hn hr hk hΨ hs hsb)) (PL.const 1) (bS_w hn hr hk hΨ hs hsb)).congr
    fun y => by unfold bA; split_ifs <;> simp_all
theorem asLA_w : PL sz (fun y => AS.asL (hA (n y) (r y) (k y) (s y)) (ZZ (n y) (k y))) encY tNat :=
  asL_w hn hr hk hΨ (hA_w hn hr hk hΨ hs hsb)
theorem nStS_w : PL sz (fun y => nStS (n y) (r y) (k y) (s y)) encY tNat :=
  (PL.natAdd' (PL.const 0) (nAS_w hn hr hk hΨ (hA_w hn hr hk hΨ hs hsb) (bA_w hn hr hk hΨ hs hsb))).congr
    fun _ => rfl
theorem nSN_w : PL sz (fun y => nSN (n y) (r y) (k y) (s y)) encY tNat :=
  (PL.ite (PL.natLe' hn (hh_w hn hr hk hΨ hs hsb)) (PL.natMul' hn hn)
    (PL.natMul' (asRows_w hn hr hk hΨ (hA_w hn hr hk hΨ hs hsb)) (PL.const 3))).congr fun y => by
    unfold nSN; split_ifs <;> simp_all
theorem nPN_w : PL sz (fun y => nPN (n y) (r y) (k y) (s y)) encY tNat :=
  (PL.ite (PL.natLe' hn (hh_w hn hr hk hΨ hs hsb))
    (PL.natMul' (PL.natMul' hn hn) (PL.natMul' (PL.const 4) (cc_w hn hr hk hΨ hs hsb)))
    (PL.natMul' (asRows_w hn hr hk hΨ (hA_w hn hr hk hΨ hs hsb))
      (PL.natMul' (PL.const 4) (cc_w hn hr hk hΨ hs hsb)))).congr fun y => by
    unfold nPN; split_ifs <;> simp_all
theorem blkLenN_w : PL sz (fun y => blkLenN (n y) (r y) (k y) (s y)) encY tNat :=
  (PL.natAdd' (nSN_w hn hr hk hΨ hs hsb)
    (PL.natMul' (nPN_w hn hr hk hΨ hs hsb) (dF_w hn hr hk hΨ))).congr fun _ => rfl
end
theorem foldl_add_mono (N : ℕ → ℕ) {i s : ℕ} (h : i ≤ s) :
    (List.range i).foldl (fun a j => a + N j) 0 ≤ (List.range s).foldl (fun a j => a + N j) 0 := by
  rw [foldl_add_range, foldl_add_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
theorem take_range' (s i : ℕ) : (List.range s).take i = List.range (min i s) := by
  rw [List.take_range]
theorem psum_w {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {s : Y → ℕ} {N : Y → ℕ → ℕ}
    (hs : PL sz s encY tNat)
    (hN : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1 + q.2) (fun q => q.1.2 + N q.1.1 q.2)
      (encPair (encPair encY tNat) tNat) tNat)
    (hb : ∀ y, (s y + 1) * (Nat.size (s y) + 1) +
      Nat.size ((List.range (s y)).foldl (fun a j => a + N y j) 0) ≤ sz y) :
    PL sz (fun y => (List.range (s y)).foldl (fun a j => a + N y j) 0) encY tNat := by
  have hrange : PL sz (fun y => List.range (s y)) encY (encList tNat) := FLOW.CS.range hs ⟨1, fun y => by
    have := hb y; rw [bits_length_eq_size]; omega⟩
  have h := PL.foldlWith (encP := encY) (encA := tNat) (encL := encList tNat) (encB := tNat)
    (par := fun y : Y => y) (list := fun y => List.range (s y)) (init := fun _ : Y => 0)
    (step := fun (y : Y) (a j : ℕ) => a + N y j) PL.id hrange (PL.const 0) hN
    ⟨1, fun y i _ => by
      rw [take_range']
      have h1 := foldl_add_mono (N y) (show min i (s y) ≤ s y from min_le_right _ _)
      have h2 := Nat.size_le_size h1
      have := hb y
      simp only [Turing.MultiTapeTM.encNat_apply, bits_length_eq_size] at *
      omega⟩
    ⟨2, fun y i hi => by
      have hl : (List.range (s y)).length = s y := List.length_range
      simp only [List.getElem_range]
      have := hb y
      have : s y ≤ (s y + 1) * (Nat.size (s y) + 1) := by nlinarith
      omega⟩
  exact h.congr fun y => rfl
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k s : Y → ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y) (hs : PL sz s encY tNat)
include hn hr hk hΨ hs
theorem stepN_w {N : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hN : ∀ {Z : Type} {szZ : Z → ℕ} {encZ : Z ↪ List Bool} {n' r' k' s' : Z → ℕ},
      PL szZ n' encZ tNat → PL szZ r' encZ tNat → PL szZ k' encZ tNat →
      (∀ z, ΨP (n' z) (r' z) (k' z) ≤ szZ z) → PL szZ s' encZ tNat → (∀ z, s' z ≤ szZ z) →
      PL szZ (fun z => N (n' z) (r' z) (k' z) (s' z)) encZ tNat) :
    PL (fun q : (Y × ℕ) × ℕ => sz q.1.1 + q.2) (fun q => q.1.2 + N (n q.1.1) (r q.1.1) (k q.1.1) q.2)
      (encPair (encPair encY tNat) tNat) tNat := by
  have hY : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1 + q.2) (fun q => q.1.1)
      (encPair (encPair encY tNat) tNat) encY := PL.fst' (PL.fst' PL.id)
  have le1 : ∀ q : (Y × ℕ) × ℕ, sz q.1.1 ≤ sz q.1.1 + q.2 := fun q => Nat.le_add_right _ _
  exact PL.natAdd' (PL.snd' (PL.fst' PL.id))
    (hN (hn.comp_le hY le1) (hr.comp_le hY le1) (hk.comp_le hY le1)
      (fun q => (hΨ q.1.1).trans (le1 q)) (PL.snd' PL.id) (fun q => Nat.le_add_left _ _))
theorem stLenN_w
    (hb : ∀ y, (s y + 1) * (Nat.size (s y) + 1) + Nat.size (stLenN (n y) (r y) (k y) (s y)) ≤ sz y) :
    PL sz (fun y => stLenN (n y) (r y) (k y) (s y)) encY tNat :=
  psum_w (N := fun y j => blkLenN (n y) (r y) (k y) j) hs
    (stepN_w hn hr hk hΨ hs (N := blkLenN) fun hn hr hk hΨ hs hsb => blkLenN_w hn hr hk hΨ hs hsb) hb
theorem offS_w
    (hb : ∀ y, (s y + 1) * (Nat.size (s y) + 1) + Nat.size (offS (n y) (r y) (k y) (s y)) ≤ sz y) :
    PL sz (fun y => offS (n y) (r y) (k y) (s y)) encY tNat := by
  have hsum := psum_w (N := fun y j => nStS (n y) (r y) (k y) j) hs
    (stepN_w hn hr hk hΨ hs (N := nStS) fun hn hr hk hΨ hs hsb => nStS_w hn hr hk hΨ hs hsb)
    fun y => by
      have := hb y
      have h2 : Nat.size ((List.range (s y)).foldl (fun a j => a + nStS (n y) (r y) (k y) j) 0) ≤
          Nat.size (offS (n y) (r y) (k y) (s y)) := Nat.size_le_size (by unfold offS; omega)
      omega
  exact (PL.natAdd' (PL.natAdd' (offT_w hn hr hk hΨ) (PL.natMul' hn (dF_w hn hr hk hΨ))) hsum).congr
    fun _ => rfl
end
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FC
def Tr (n r k : ℕ) : ℕ := stLenN n r k (nSt k) + nSF n r k
def mdBlk (n r k p s : ℕ) : List ℕ :=
  List.replicate (nSN n r k s) p ++ List.replicate (nPN n r k s * d (lvF n k)) (M2 r k)
theorem foldl_append_eq_flatMap {α : Type} (f : ℕ → List α) (S : ℕ) :
    (List.range S).foldl (fun acc s => acc ++ f s) [] = (List.range S).flatMap f := by
  induction S with
  | zero => rfl
  | succ S ih => rw [List.range_succ, List.foldl_append, ih, List.flatMap_append]; simp
theorem length_flatMap_mdBlk (n r k p S : ℕ) :
    ((List.range S).flatMap (mdBlk n r k p)).length = stLenN n r k S := by
  rw [← stLenN_eq n r k p S, stMd_eq]; rfl
theorem mem_flatMap_mdBlk {n r k p S a : ℕ} (h : a ∈ (List.range S).flatMap (mdBlk n r k p)) :
    a = p ∨ a = M2 r k := by
  simp only [List.mem_flatMap, mdBlk, List.mem_append, List.mem_replicate] at h
  obtain ⟨_, _, h | h⟩ := h
  · exact Or.inl h.2
  · exact Or.inr h.2
theorem stLenN_mono (n r k : ℕ) {i S : ℕ} (h : i ≤ S) : stLenN n r k i ≤ stLenN n r k S :=
  foldl_add_mono _ h
theorem blkLenN_le_stLenN (n r k : ℕ) {s S : ℕ} (h : s < S) : blkLenN n r k s ≤ stLenN n r k S := by
  unfold stLenN; rw [foldl_add_range]
  exact Finset.single_le_sum (f := fun j => blkLenN n r k j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 h)
theorem rep_le {m B x w : ℕ} (hm : m ≤ B) (hx : x ≤ w) :
    (m + 1) * (Nat.size m + 1) + m * (2 * x + 1) ≤ 2 * ((B + 1) * (Nat.size B + 1) * (2 * w + 1)) := by
  have h1 : (m + 1) * (Nat.size m + 1) ≤ (B + 1) * (Nat.size B + 1) :=
    Nat.mul_le_mul (by omega) (by have := Nat.size_le_size hm; omega)
  have h2 : (B + 1) * (Nat.size B + 1) ≤ (B + 1) * (Nat.size B + 1) * (2 * w + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h3 : m * (2 * x + 1) ≤ (B + 1) * (Nat.size B + 1) * (2 * w + 1) := by
    calc m * (2 * x + 1) ≤ (B + 1) * 1 * (2 * w + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega
theorem encList_le_of_mem {l : List ℕ} {w : ℕ} (h : ∀ a ∈ l, Nat.size a ≤ w) :
    (encList tNat l).length ≤ l.length * (2 * w + 1) :=
  FLOW.length_encList_le_unif tNat l w fun a ha => by
    rw [Turing.MultiTapeTM.encNat_apply, bits_length_eq_size]; exact h a ha
def wM (r k p : ℕ) : ℕ := Nat.size p + Nat.size (M2 r k)
theorem le_wM1 (r k p : ℕ) : Nat.size p ≤ wM r k p := Nat.le_add_right _ _
theorem le_wM2 (r k p : ℕ) : Nat.size (M2 r k) ≤ wM r k p := Nat.le_add_left _ _
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k p : Y → ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y) (hp : PL sz p encY tNat)
include hn hr hk hΨ hp
def szSt (sz : Y → ℕ) (n r k p : Y → ℕ) (q : (Y × List ℕ) × ℕ) : ℕ :=
  sz q.1.1 + q.2 + 2 * ((blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2 + 1) *
    (Nat.size (blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2) + 1) * (2 * wM (r q.1.1) (k q.1.1) (p q.1.1) + 1))
theorem mdStep_w : PL (szSt sz n r k p) (fun q : (Y × List ℕ) × ℕ => q.1.2 ++
      mdBlk (n q.1.1) (r q.1.1) (k q.1.1) (p q.1.1) q.2) (encPair (encPair encY (encList tNat)) tNat)
      (encList tNat) := by
  have hY : PL (szSt sz n r k p) (fun q : (Y × List ℕ) × ℕ => q.1.1)
      (encPair (encPair encY (encList tNat)) tNat) encY := PL.fst' (PL.fst' PL.id)
  have le1 : ∀ q, sz q.1.1 ≤ szSt sz n r k p q := fun q => by unfold szSt; omega
  have hn' := hn.comp_le hY le1
  have hr' := hr.comp_le hY le1
  have hk' := hk.comp_le hY le1
  have hp' := hp.comp_le hY le1
  have hΨ' : ∀ q, ΨP (n q.1.1) (r q.1.1) (k q.1.1) ≤ szSt sz n r k p q := fun q => (hΨ _).trans (le1 q)
  have hs' : PL (szSt sz n r k p) (fun q : (Y × List ℕ) × ℕ => q.2)
      (encPair (encPair encY (encList tNat)) tNat) tNat := PL.snd' PL.id
  have hsb : ∀ q : (Y × List ℕ) × ℕ, q.2 ≤ szSt sz n r k p q := fun q => by unfold szSt; omega
  have hX : ∀ q : (Y × List ℕ) × ℕ, 2 * ((blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2 + 1) *
      (Nat.size (blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2) + 1) *
      (2 * wM (r q.1.1) (k q.1.1) (p q.1.1) + 1)) ≤ szSt sz n r k p q := fun q => by unfold szSt; omega
  have hA := replW (nSN_w hn' hr' hk' hΨ' hs' hsb) hp'
    (fun q => by
      have := rep_le (show nSN (n q.1.1) (r q.1.1) (k q.1.1) q.2 ≤ blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2
        by unfold blkLenN; omega) (le_wM1 (r q.1.1) (k q.1.1) (p q.1.1))
      have := hX q; omega)
    (fun q => by
      have := rep_le (show nSN (n q.1.1) (r q.1.1) (k q.1.1) q.2 ≤ blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2
        by unfold blkLenN; omega) (le_wM1 (r q.1.1) (k q.1.1) (p q.1.1))
      have := hX q; omega)
  have hB := replW (PL.natMul' (nPN_w hn' hr' hk' hΨ' hs' hsb) (dF_w hn' hr' hk' hΨ'))
    (M2_w hn' hr' hk' hΨ')
    (fun q => by
      have := rep_le (show nPN (n q.1.1) (r q.1.1) (k q.1.1) q.2 * d (lvF (n q.1.1) (k q.1.1)) ≤
        blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2 by unfold blkLenN; omega)
        (le_wM2 (r q.1.1) (k q.1.1) (p q.1.1))
      have := hX q; omega)
    (fun q => by
      have := rep_le (show nPN (n q.1.1) (r q.1.1) (k q.1.1) q.2 * d (lvF (n q.1.1) (k q.1.1)) ≤
        blkLenN (n q.1.1) (r q.1.1) (k q.1.1) q.2 by unfold blkLenN; omega)
        (le_wM2 (r q.1.1) (k q.1.1) (p q.1.1))
      have := hX q; omega)
  exact (PL.append' (PL.snd' (PL.fst' PL.id)) (PL.append' hA hB)).congr fun _ => rfl
theorem mdN_w
    (hS : ∀ y, (nSt (k y) + 1) * (Nat.size (nSt (k y)) + 1) ≤ sz y)
    (hT : ∀ y, 2 * ((Tr (n y) (r y) (k y) + 1) * (Nat.size (Tr (n y) (r y) (k y)) + 1) *
      (2 * wM (r y) (k y) (p y) + 1)) ≤ sz y) :
    PL sz (fun y => mdN (n y) (r y) (k y) (p y)) encY (encList tNat) := by
  have hrng : PL sz (fun y => List.range (nSt (k y))) encY (encList tNat) :=
    FLOW.CS.range (nSt_w hn hr hk hΨ) ⟨1, fun y => by have := hS y; rw [bits_length_eq_size]; omega⟩
  have hTle : ∀ y, stLenN (n y) (r y) (k y) (nSt (k y)) ≤ Tr (n y) (r y) (k y) := fun y => by
    unfold Tr; omega
  have hTX : ∀ y, (Tr (n y) (r y) (k y) + 1) * (Nat.size (Tr (n y) (r y) (k y)) + 1) *
      (2 * wM (r y) (k y) (p y) + 1) ≥ Tr (n y) (r y) (k y) * (2 * wM (r y) (k y) (p y) + 1) := fun y =>
    Nat.mul_le_mul_right _ (by nlinarith)
  have hfold := PL.foldlWith (encP := encY) (encA := tNat) (encL := encList tNat) (encB := encList tNat)
    (szs := szSt sz n r k p) (par := fun y : Y => y) (list := fun y => List.range (nSt (k y)))
    (init := fun _ : Y => ([] : List ℕ))
    (step := fun (y : Y) (acc : List ℕ) (s : ℕ) => acc ++ mdBlk (n y) (r y) (k y) (p y) s)
    PL.id hrng (PL.const []) (mdStep_w hn hr hk hΨ hp)
    ⟨1, fun y i _ => by
      rw [take_range', foldl_append_eq_flatMap]
      have hl := length_flatMap_mdBlk (n y) (r y) (k y) (p y) (min i (nSt (k y)))
      have hm := stLenN_mono (n y) (r y) (k y) (show min i (nSt (k y)) ≤ nSt (k y) from min_le_right _ _)
      have he := encList_le_of_mem (l := (List.range (min i (nSt (k y)))).flatMap
          (mdBlk (n y) (r y) (k y) (p y))) (w := wM (r y) (k y) (p y)) fun a ha => by
        rcases mem_flatMap_mdBlk ha with rfl | rfl
        · exact le_wM1 _ _ _
        · exact le_wM2 _ _ _
      rw [hl] at he
      have h1 := Nat.mul_le_mul_right (2 * wM (r y) (k y) (p y) + 1) (hm.trans (hTle y))
      have := hTX y; have := hT y
      omega⟩
    ⟨3, fun y i hi => by
      simp only [List.length_range] at hi
      simp only [List.getElem_range]
      unfold szSt
      dsimp only
      have hB := blkLenN_le_stLenN (n y) (r y) (k y) hi
      have h1 : (blkLenN (n y) (r y) (k y) i + 1) * (Nat.size (blkLenN (n y) (r y) (k y) i) + 1) ≤
          (Tr (n y) (r y) (k y) + 1) * (Nat.size (Tr (n y) (r y) (k y)) + 1) :=
        Nat.mul_le_mul (by have := hTle y; omega)
          (by have := Nat.size_le_size (hB.trans (hTle y)); omega)
      have h2 := Nat.mul_le_mul_right (2 * wM (r y) (k y) (p y) + 1) h1
      have := hT y; have := hS y
      have : nSt (k y) ≤ (nSt (k y) + 1) * (Nat.size (nSt (k y)) + 1) := by nlinarith
      omega⟩
  have hF := replW (nSF_w hn hr hk hΨ) hp
    (fun y => by
      have := rep_le (show nSF (n y) (r y) (k y) ≤ Tr (n y) (r y) (k y) by unfold Tr; omega)
        (le_wM1 (r y) (k y) (p y))
      have := hT y; omega)
    (fun y => by
      have := rep_le (show nSF (n y) (r y) (k y) ≤ Tr (n y) (r y) (k y) by unfold Tr; omega)
        (le_wM1 (r y) (k y) (p y))
      have := hT y; omega)
  exact (PL.append' hfold hF).congr fun y => by
    show (List.range (nSt (k y))).foldl (fun acc s => acc ++ mdBlk (n y) (r y) (k y) (p y) s) [] ++ _ = _
    rw [foldl_append_eq_flatMap]; rfl
end
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.IMPL HypRecov.IMPL.FC
theorem size_k_le_lg (n r k : ℕ) : Nat.size k ≤ lg n r k := by
  unfold lg; have := size_mono (show k ≤ Mn n r k by have := k_le_Mn n r k; omega); omega
theorem size_r_le_lg (n r k : ℕ) : Nat.size r ≤ lg n r k := by
  unfold lg; have := size_mono (show r ≤ Mn n r k by have := r_le_Mn n r k; omega); omega
theorem clog_le_size (m : ℕ) : Nat.clog 2 m ≤ Nat.size m := by
  rw [clog_two_eq_size]; exact size_mono (Nat.sub_le _ _)
theorem Pp.clog {f : ℕ → ℕ → ℕ → ℕ} (hf : Pp f) : Lg (fun n r k => Nat.clog 2 (f n r k)) :=
  hf.size.mono fun _ _ _ => clog_le_size _
theorem clogk_Lg : Lg (fun _ _ k => Nat.clog 2 k) :=
  Lg.unit.mono fun n r k => (clog_le_size k).trans (size_k_le_lg n r k)
theorem nSt_eq (k : ℕ) : nSt k = Nat.clog 2 k - 1 := by
  unfold nSt Mpow; rw [Nat.log_pow (by norm_num)]
theorem nSt_le (k : ℕ) : nSt k ≤ Nat.clog 2 k := by rw [nSt_eq]; omega
theorem nSt_Lg : Lg (fun _ _ k => nSt k) := clogk_Lg.mono fun _ _ k => nSt_le k
theorem Mpow_le {k : ℕ} (hk : 1 ≤ k) : Mpow k ≤ k := by
  unfold Mpow
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this; simp
  · exact (Nat.pow_pred_clog_lt_self (by norm_num) h).le
theorem two_pow_lt_Mpow {k s : ℕ} (hs : s < nSt k) : 2 ^ s < Mpow k := by
  unfold nSt at hs
  have h := Nat.pow_log_le_self 2 (show Mpow k ≠ 0 by unfold Mpow; positivity)
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hs) h
theorem one_le_k_of_lt_nSt {k s : ℕ} (hs : s < nSt k) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [nSt, Mpow] at hs
  · exact h
theorem cc_add_one_le {k s : ℕ} (hs : s < nSt k) : cc s + 1 ≤ Mpow k := by
  have h1 := two_pow_lt_Mpow hs
  have h2 : 2 ^ (s + 1) ≤ Mpow k := by
    unfold Mpow at *
    have : s + 1 ≤ Nat.clog 2 k - 1 := by
      by_contra hc
      have : Nat.clog 2 k - 1 ≤ s := by omega
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
      omega
    exact Nat.pow_le_pow_right (by norm_num) this
  unfold cc; rw [pow_succ] at h2
  have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega
theorem cc_add_one_le_two {k s : ℕ} (hs : s < nSt k) : cc s + 1 ≤ 2 * Mpow k := by
  have := cc_add_one_le hs; omega
theorem two_pow_le_k {k s : ℕ} (hs : s < nSt k) : 2 ^ s ≤ k :=
  (two_pow_lt_Mpow hs).le.trans (Mpow_le (one_le_k_of_lt_nSt hs))
theorem tF_Lg : Lg (fun n _ k => tF n k) :=
  (((Pp.const 256).mul (((((Pp.n.mul Pp.n).mul Pp.k).add Pp.n).add (Pp.const 2)).pow 2)).log.add
    (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem dF_Lg : Lg (fun n _ k => d (lvF n k)) :=
  ((tF_Lg.mul (Lg.const 3)).add (Lg.const 3)).mono fun n _ k => by
    have := d_gfLevel_le (tF n k); rw [lvF_eq]; omega
theorem wGF_Lg : Lg (fun n _ k => wG (lvF n k)) :=
  (((Lg.const 3).mul dF_Lg).add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem logZ_Lg : Lg (fun n _ k => Nat.log 2 (ZZ n k) + 1) :=
  (((Pp.const 512).mul ((nSt_Lg.toPp.add (Pp.const 1)).mul (Pp.n.add (Pp.const 1)))).log.add
    (Lg.const 1)).mono fun _ _ _ => by unfold ZZ; exact le_of_eq (by ring_nf)
theorem ZZ_Pp : Pp (fun n _ k => ZZ n k) :=
  ((Pp.const 512).mul ((nSt_Lg.toPp.add (Pp.const 1)).mul (Pp.n.add (Pp.const 1)))).mono
    fun _ _ _ => by unfold ZZ; exact le_of_eq (by ring)
theorem c0_Pp : Pp (fun _ _ k => c0 k) :=
  ((Pp.const 512).mul (nSt_Lg.toPp.add (Pp.const 1))).mono fun _ _ _ => le_rfl
theorem Amax_Pp : Pp (fun n _ k => Amax n k) :=
  ((((Pp.const 72).mul (Pp.n.mul Pp.n)).mul logZ_Lg.toPp).mul (agmL_Lg.toPp.mul Pp.n)).mono
    fun _ _ _ => by unfold Amax; exact le_of_eq (by ring)
theorem BqP_Lg : Lg (fun n _ k => BqP n k) :=
  ((Lg.const 4).mul (Pp.clog (Amax_Pp.mul c0_Pp))).mono fun _ _ _ => le_rfl
theorem dA_Lg' : Lg (fun n _ _ => d (agmLevel n)) := d_Lg
theorem wGA_Lg' : Lg (fun n _ _ => wG (agmLevel n)) := wG_Lg
theorem agmL_Lg' : Lg (fun n _ _ => agmL n) := agmL_Lg
theorem pminP_Pp : Pp (fun n _ k => pminP n k) :=
  ((((((((Pp.const 4).mul BqP_Lg.toPp).mul (d_Lg.toPp.add (Pp.const 1))).mul (Pp.n.mul Pp.n)).mul
    Amax_Pp).mul c0_Pp).add (Pp.n.mul Pp.n)).add (Pp.const 1)).mono fun _ _ _ => le_rfl
theorem Wt_Pp : Pp (fun n _ k => Wt n k) :=
  (((Pp.n.mul Pp.n).mul Pp.k).mul ((Pp.n.add Pp.k).add (Pp.const 1))).mono fun _ _ _ => le_rfl
def eX (n r k : ℕ) : ℕ := pminP n k + 1024 * Wt n k + k + r
theorem eX_Pp : Pp eX :=
  (((pminP_Pp.add ((Pp.const 1024).mul Wt_Pp)).add Pp.k).add Pp.r).mono fun _ _ _ => le_rfl
theorem eP_Lg : Lg (fun n r k => HypRecov.CACHE.eP n r k) :=
  ((Lg.const 20).add (Pp.clog eX_Pp)).mono fun _ _ _ => le_rfl
theorem PP_le (n r k : ℕ) : PP n r k ≤ 2 ^ 40 * (2 * eX n r k) ^ 2 := by
  unfold PP HypRecov.CACHE.eP
  have h := two_pow_clog_le (eX n r k) (by unfold eX pminP; omega)
  unfold eX at h
  rw [show 2 * (20 + Nat.clog 2 (pminP n k + 1024 * Wt n k + k + r)) =
    40 + Nat.clog 2 (pminP n k + 1024 * Wt n k + k + r) * 2 by ring, pow_add, pow_mul]
  unfold eX
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
theorem PP_Pp : Pp (fun n r k => PP n r k) :=
  ((Pp.const (2 ^ 40)).mul (((Pp.const 2).mul eX_Pp).pow 2)).mono fun n r k => PP_le n r k
theorem sizePP_Lg : Lg (fun n r k => Nat.size (PP n r k)) := PP_Pp.size
theorem BzP_Lg : Lg (fun n r k => BzP n r k) := lenP_Lg PP_Pp
theorem PB_Lg : Lg (fun n r k => PB n r k) := primeBits_Lg PP_Pp
theorem PT_Lg : Lg (fun n r k => PT n r k) :=
  (((Lg.const 6).mul BzP_Lg).mul BzP_Lg).mono fun _ _ _ => le_rfl
theorem qid_le (r k : ℕ) : qid r k ≤ 1 + Nat.clog 2 k := min_le_right _ _
theorem Φq_Lg : Lg (fun _ r k => SYN.Φq r (qid r k)) :=
  ((((clogk_Lg.add (Lg.const 2))).mul (((clogk_Lg.add (Lg.const 1)).add Lg.unit).add (Lg.const 2))).mono
    fun n r k => by
      unfold SYN.Φq
      have h1 := qid_le r k
      have h2 : (qid r k).bits.length ≤ qid r k := by
        rw [bits_length_eq_size]; exact size_le_self _
      have h3 : r.bits.length ≤ lg n r k := by rw [bits_length_eq_size]; exact size_r_le_lg n r k
      exact Nat.mul_le_mul (by omega) (by omega))
theorem sizeM2_Lg : Lg (fun _ r k => Nat.size (M2 r k)) :=
  (Φq_Lg.add (Lg.const 1)).mono fun n r k => by
    have := SYN.liftAN_bits r (qid r k)
    rw [SYN.liftAN_eq] at this
    unfold M2; rw [Nat.size_pow]; omega
theorem clogrk_Lg : Lg (fun _ r k => Nat.clog 2 (r * k + 1) + 1) :=
  ((Pp.clog ((Pp.r.mul Pp.k).add (Pp.const 1))).add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem ΨP_Lg : Lg ΨP :=
  (((((((tF_Lg.add wGF_Lg).add E1_Lg).add wG_Lg).add clogk_Lg).add ((Lg.const 2).mul eP_Lg)).add
    Φq_Lg).add clogrk_Lg).mono fun _ _ _ => le_rfl
theorem ndF_Pl : Pl (fun n _ k => n * d (lvF n k)) := Pl.n.mul_Lg dF_Lg
def Qr (n k : ℕ) : ℕ := 72 * (Nat.log 2 (ZZ n k) + 1) * agmL n * BqP n k * (d (agmLevel n) + 1)
theorem asRows_eq (n h k : ℕ) : asRows n h k = h * n * Qr n k := by
  unfold asRows Qr AS.asL; ring
theorem Qr_Lg : Lg (fun n _ k => Qr n k) :=
  (((((Lg.const 72).mul logZ_Lg).mul agmL_Lg).mul BqP_Lg).mul (d_Lg.add (Lg.const 1))).mono
    fun _ _ _ => le_rfl
theorem hh_cc_le {r k s : ℕ} (hs : s < nSt k) : hh r k s * cc s ≤ 4 * (r * k) + 4 * k := by
  have h1 := hh_le r k s
  have h2 : cc s ≤ 2 * 2 ^ s := by unfold cc; omega
  have h3 := Nat.div_mul_le_self (r * (k - 1)) (2 ^ s)
  have h4 := two_pow_le_k hs
  have h5 : r * (k - 1) ≤ r * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc hh r k s * cc s ≤ (2 * (r * (k - 1) / 2 ^ s + 1)) * (2 * 2 ^ s) := Nat.mul_le_mul h1 h2
    _ = 4 * (r * (k - 1) / 2 ^ s * 2 ^ s) + 4 * 2 ^ s := by ring
    _ ≤ 4 * (r * k) + 4 * k := by omega
theorem hA_cc_le {n r k s : ℕ} (hs : s < nSt k) : hA n r k s * cc s ≤ 4 * (r * k) + 8 * k := by
  have h1 := hA_le_hh n r k s
  have h2 := hh_cc_le (r := r) hs
  have h3 : cc s ≤ 2 * 2 ^ s := by unfold cc; omega
  have h4 := two_pow_le_k hs
  calc hA n r k s * cc s ≤ (hh r k s + 2) * cc s := Nat.mul_le_mul_right _ h1
    _ = hh r k s * cc s + 2 * cc s := by ring
    _ ≤ _ := by omega
theorem one_le_cc (s : ℕ) : 1 ≤ cc s := by unfold cc; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
def Bblk (n r k : ℕ) : ℕ := n * (4 * (r * k) + 8 * k) * (Qr n k + 1) * (3 + 4 * d (lvF n k))
theorem blkLenN_le {n r k s : ℕ} (hs : s < nSt k) : blkLenN n r k s ≤ Bblk n r k := by
  have hc := one_le_cc s
  unfold blkLenN nSN nPN Bblk
  split_ifs with h
  · have hAc : n * cc s ≤ 4 * (r * k) + 8 * k := by
      have := hh_cc_le (r := r) hs
      have := Nat.mul_le_mul_right (cc s) h
      omega
    have e1 : n * n ≤ n * n * cc s := Nat.le_mul_of_pos_right _ hc
    calc n * n + n * n * (4 * cc s) * d (lvF n k) ≤ n * n * cc s * (3 + 4 * d (lvF n k)) := by
          nlinarith
      _ = n * (n * cc s) * (3 + 4 * d (lvF n k)) := by ring
      _ ≤ n * (4 * (r * k) + 8 * k) * (3 + 4 * d (lvF n k)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAc)
      _ ≤ n * (4 * (r * k) + 8 * k) * (Qr n k + 1) * (3 + 4 * d (lvF n k)) := by
          rw [Nat.mul_assoc (n * _) (Qr n k + 1)]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  · rw [asRows_eq]
    have hAc := hA_cc_le (n := n) (r := r) hs
    have e1 : hA n r k s * n * Qr n k * 3 ≤ hA n r k s * n * Qr n k * cc s * 3 :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
    calc hA n r k s * n * Qr n k * 3 + hA n r k s * n * Qr n k * (4 * cc s) * d (lvF n k)
        ≤ (hA n r k s * cc s) * n * Qr n k * (3 + 4 * d (lvF n k)) := by nlinarith
      _ ≤ (4 * (r * k) + 8 * k) * n * Qr n k * (3 + 4 * d (lvF n k)) := by gcongr
      _ ≤ n * (4 * (r * k) + 8 * k) * (Qr n k + 1) * (3 + 4 * d (lvF n k)) := by
          rw [Nat.mul_comm (4 * (r * k) + 8 * k) n]
          gcongr; omega
theorem stLenN_le (n r k : ℕ) : stLenN n r k (nSt k) ≤ nSt k * Bblk n r k := by
  unfold stLenN
  rw [foldl_add_range]
  calc ∑ j ∈ Finset.range (nSt k), blkLenN n r k j ≤ ∑ _j ∈ Finset.range (nSt k), Bblk n r k :=
        Finset.sum_le_sum fun j hj => blkLenN_le (Finset.mem_range.1 hj)
    _ = nSt k * Bblk n r k := by simp
theorem nSF_le (n r k : ℕ) : nSF n r k ≤ 4 + 6 * n * Qr n k := by
  unfold nSF
  split_ifs with h
  · have : n * n ≤ 2 * 2 := Nat.mul_le_mul h h; omega
  · rw [asRows_eq]; nlinarith
theorem rk_Pl : Pl (fun n r k => n * (4 * (r * k) + 8 * k)) :=
  ⟨12, 0, fun n r k => by
    simp only [pow_zero, Nat.mul_one]
    unfold Mn
    have e1 : 12 * ((n + 1) * (r + 1) * (k + 1)) = 12 * (n * r * k) + 12 * (n * r) + 12 * (n * k) +
      12 * n + 12 * (r * k) + 12 * r + 12 * k + 12 := by ring
    have e2 : n * (4 * (r * k) + 8 * k) = 4 * (n * r * k) + 8 * (n * k) := by ring
    omega⟩
theorem regs_Pl : Pl (fun n r k => stLenN n r k (nSt k) + nSF n r k) :=
  ((nSt_Lg.mul_Pl ((rk_Pl.mul_Lg (Qr_Lg.add (Lg.const 1))).mul_Lg
      ((Lg.const 3).add ((Lg.const 4).mul dF_Lg)))).add
    ((Pl.const 4).add (((Lg.const 6).mul_Pl Pl.n).mul_Lg Qr_Lg))).mono fun n r k => by
    have h1 := stLenN_le n r k
    have h2 := nSF_le n r k
    unfold Bblk at h1
    omega
theorem nSt_le_k (k : ℕ) : nSt k ≤ k := (nSt_le k).trans ((clog_le_size k).trans (size_le_self k))
theorem coinPL_Lg : Lg (fun n r k => coinPL n r k) :=
  (((Lg.const 72).mul logZ_Lg).mul ((clogrk_Lg.add
    (agmL_Lg.mul (BqP_Lg.mul ((d_Lg.add d_Lg).add BzP_Lg)))))).mono fun _ _ _ => by
    unfold coinPL nAC nSC; exact le_of_eq (by ring)
theorem nAll_Pl : Pl (fun n r k => nAll n r k) :=
  ((Pl.of_Lg ((Lg.const 6).mul (BzP_Lg.pow 3))).add (ndF_Pl.add
    (coinPL_Lg.mul_Pl (⟨20, 0, fun n r k => by
      simp only [pow_zero, Nat.mul_one]
      have h0 := nSt_le_k k
      have h1 := Nat.mul_le_mul_left n h0
      unfold Mn
      have e1 : 20 * ((n + 1) * (r + 1) * (k + 1)) = 20 * (n * r * k) + 20 * (n * r) + 20 * (n * k) +
        20 * n + 20 * (r * k) + 20 * r + 20 * k + 20 := by ring
      have e2 : (n + 2) * (4 * (r * k) + 4 * nSt k + 2) = 4 * (n * r * k) + 4 * (n * nSt k) + 2 * n +
        8 * (r * k) + 8 * nSt k + 4 := by ring
      omega⟩ : Pl (fun n r k => (n + 2) * (4 * (r * k) + 4 * nSt k + 2)))))).mono fun n r k => by
    have := nAll_le n r k
    have e : (cacheComp' n r k).N = nAll n r k := rfl
    rw [e] at this
    have e2 : coinPL n r k * (n + 2) * (4 * (r * k) + 4 * nSt k + 2) =
      coinPL n r k * ((n + 2) * (4 * (r * k) + 4 * nSt k + 2)) := by ring
    omega
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FC
theorem sl_eq (ρ : List Bool) (o L : ℕ) :
    sl ρ o L = (ρ.drop o).take L ++ List.replicate (L - ((ρ.drop o).take L).length) false := by
  apply List.ext_getElem
  · simp only [length_sl, List.length_append, List.length_replicate, List.length_take]; omega
  · intro i h1 h2
    rw [getElem_sl, List.getElem_append]
    simp only [length_sl] at h1
    split_ifs with h
    · simp only [List.length_take, List.length_drop] at h
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + i < ρ.length by omega)]
    · simp only [List.getElem_replicate]
      simp only [List.length_take, List.length_drop] at h
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]; rfl
theorem ag_d (ρ : List Bool) (a L : ℕ) : Ag (ρ.drop a) ρ a L := fun j _ => by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem natOfBits_sl (ρ : List Bool) (o b : ℕ) :
    natOfBits (sl ρ o b) = natOfBits ((ρ.drop o).take b) :=
  (natOfBits_take_eq_sl (ag_d ρ o b)).symm
theorem length_eB_sl (ρ : List Bool) (o L : ℕ) : (eB (sl ρ o L)).length = 3 * L := by
  rw [length_eB, length_sl]
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem slW {ρ : Y → List Bool} {o L : Y → ℕ} (hρ : PL sz ρ encY tBits) (ho : PL sz o encY tNat)
    (hL : PL sz L encY tNat) (hLb : ∀ y, L y ≤ sz y) :
    PL sz (fun y => sl (ρ y) (o y) (L y)) encY eB := by
  have ht : PL sz (fun y => ((ρ y).drop (o y)).take (L y)) encY eB :=
    PL.ls IMPL.LS.bitsToList (takeW (dropW hρ ho) hL)
  have hrep : PL sz (fun y => List.replicate (L y - (((ρ y).drop (o y)).take (L y)).length) false)
      encY eB :=
    PL.ls (IMPL.LS.replicateU false) (PL.natToUnary.comp_le (PL.natSub' hL (PL.length' ht))
      fun y => (Nat.sub_le _ _).trans (hLb y))
  exact (PL.append' ht hrep).congr fun y => (sl_eq _ _ _).symm
theorem colN_w {ρ : Y → List Bool} {o n h b g v : Y → ℕ} (hρ : PL sz ρ encY tBits)
    (ho : PL sz o encY tNat) (hn : PL sz n encY tNat) (hh : PL sz h encY tNat) (hb : PL sz b encY tNat)
    (hg : PL sz g encY tNat) (hv : PL sz v encY tNat) (hbb : ∀ y, b y ≤ sz y) :
    PL sz (fun y => colN (ρ y) (o y) (n y) (h y) (b y) (g y) (v y)) encY tNat := by
  have hoff := PL.natAdd' (PL.natAdd' ho (PL.natMul' hg (PL.natMul' hn hb))) (PL.natMul' hv hb)
  have hnob := PL.ls IMPL.PR.natOfBits_ls (takeW (dropW hρ hoff) hb)
  exact (PL.ls₂ HypRecov.LS.LS.natMod (PL.ls₂ HypRecov.LS.LS.natMod hnob (PL.pow_w 2 hb hbb)) hh).congr fun y => by
    unfold colN; rw [natOfBits_sl]
theorem colAtN_w {ρ : Y → List Bool} {o n h b LA g v : Y → ℕ} (hρ : PL sz ρ encY tBits)
    (ho : PL sz o encY tNat) (hn : PL sz n encY tNat) (hh : PL sz h encY tNat) (hb : PL sz b encY tNat)
    (hLA : PL sz LA encY tNat) (hg : PL sz g encY tNat) (hv : PL sz v encY tNat) (hbb : ∀ y, b y ≤ sz y) :
    PL sz (fun y => colAtN (ρ y) (o y) (n y) (h y) (b y) (LA y) (g y) (v y)) encY tNat :=
  (PL.ite (PL.and' (PL.natLt' hg hLA) (PL.natLt' hv hn)) (colN_w hρ ho hn hh hb hg hv hbb)
    (PL.const 0)).congr fun y => by
    unfold colAtN; split_ifs <;> simp_all
def seedOff (o n h b LA Lg Bq la Bz g c φ ρ' : ℕ) : ℕ :=
  o + LA * (n * b) + g * (h * nAC Lg Bq la Bz) + c * nAC Lg Bq la Bz + φ * (Bq * nSC la Bz) +
    ρ' * nSC la Bz
theorem seedN_w {ρ : Y → List Bool} {o n h b LA Lg Bq la Bz g c φ ρ' : Y → ℕ}
    (hρ : PL sz ρ encY tBits) (ho : PL sz o encY tNat) (hn : PL sz n encY tNat) (hh : PL sz h encY tNat)
    (hb : PL sz b encY tNat) (hLA : PL sz LA encY tNat) (hLg : PL sz Lg encY tNat)
    (hBq : PL sz Bq encY tNat) (hla : PL sz la encY tNat) (hBz : PL sz Bz encY tNat)
    (hg : PL sz g encY tNat) (hc : PL sz c encY tNat) (hφ : PL sz φ encY tNat) (hρ' : PL sz ρ' encY tNat)
    (hla_b : ∀ y, wG (la y) ≤ sz y) (hSC : ∀ y, nSC (la y) (Bz y) ≤ sz y) :
    PL sz (fun y => seedN (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y) (g y) (c y)
      (φ y) (ρ' y)) encY eB := by
  have hd : PL sz (fun y => d (la y)) encY tNat :=
    (PL.ls LS.natOfUnary (PL.dU.comp_le hla hla_b)).congr fun _ => rfl
  have hSCw : PL sz (fun y => nSC (la y) (Bz y)) encY tNat :=
    (PL.natAdd' (PL.natAdd' hd hd) hBz).congr fun _ => rfl
  have hAC : PL sz (fun y => nAC (Lg y) (Bq y) (la y) (Bz y)) encY tNat :=
    (PL.natMul' hLg (PL.natMul' hBq hSCw)).congr fun _ => rfl
  have hoff : PL sz (fun y => seedOff (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y) (g y)
      (c y) (φ y) (ρ' y)) encY tNat :=
    (PL.natAdd' (PL.natAdd' (PL.natAdd' (PL.natAdd' (PL.natAdd' ho (PL.natMul' hLA (PL.natMul' hn hb)))
      (PL.natMul' hg (PL.natMul' hh hAC))) (PL.natMul' hc hAC)) (PL.natMul' hφ (PL.natMul' hBq hSCw)))
      (PL.natMul' hρ' hSCw)).congr fun _ => rfl
  exact (slW hρ hoff hSCw hSC).congr fun _ => rfl
end
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FC
def SB (Lg Bq m : ℕ) : ℕ :=
  (Lg + 1) * (Nat.size Lg + 1) + (Bq + 1) * (Nat.size Bq + 1) + Bq * (6 * m + 1) +
    Lg * (2 * (Bq * (6 * m + 1)) + 1)
theorem length_seedRow_le (ρ : List Bool) (o n h b LA Lg Bq la Bz g c φ : ℕ) :
    (encList eB ((List.range Bq).map fun ρ' => seedN ρ o n h b LA Lg Bq la Bz g c φ ρ')).length ≤
      Bq * (6 * nSC la Bz + 1) := by
  have := FLOW.length_encList_le_unif eB ((List.range Bq).map fun ρ' => seedN ρ o n h b LA Lg Bq la Bz g c φ ρ')
    (3 * nSC la Bz) (fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      unfold seedN; rw [length_eB_sl])
  simp only [List.length_map, List.length_range] at this
  have e : 2 * (3 * nSC la Bz) + 1 = 6 * nSC la Bz + 1 := by ring
  rw [e] at this; exact this
theorem length_seeds_le (ρ : List Bool) (o n h b LA Lg Bq la Bz g c : ℕ) :
    (encList (encList eB) (seedsN ρ o n h b LA Lg Bq la Bz g c)).length ≤
      Lg * (2 * (Bq * (6 * nSC la Bz + 1)) + 1) := by
  have := FLOW.length_encList_le_unif (encList eB) (seedsN ρ o n h b LA Lg Bq la Bz g c)
    (Bq * (6 * nSC la Bz + 1)) (fun x hx => by
      unfold seedsN at hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact length_seedRow_le _ _ _ _ _ _ _ _ _ _ _ _ _)
  unfold seedsN at this ⊢
  simpa only [List.length_map, List.length_range] using this
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem liftQ {β : Type} {encB : β ↪ List Bool} {x : Y → β} (h : PL sz x encY encB) :
    PL (fun q : Y × ℕ => sz q.1) (fun q => x q.1) (encPair encY tNat) encB :=
  h.comp_le (PL.fst' PL.id) fun _ => le_rfl
theorem liftP {β : Type} {encB : β ↪ List Bool} {x : Y → β} (h : PL sz x encY encB) :
    PL (fun p : (Y × ℕ) × ℕ => sz p.1.1) (fun p => x p.1.1) (encPair (encPair encY tNat) tNat) encB :=
  h.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl
theorem seedsN_w {ρ : Y → List Bool} {o n h b LA Lg Bq la Bz g c : Y → ℕ}
    (hρ : PL sz ρ encY tBits) (ho : PL sz o encY tNat) (hn : PL sz n encY tNat) (hh : PL sz h encY tNat)
    (hb : PL sz b encY tNat) (hLA : PL sz LA encY tNat) (hLg : PL sz Lg encY tNat)
    (hBq : PL sz Bq encY tNat) (hla : PL sz la encY tNat) (hBz : PL sz Bz encY tNat)
    (hg : PL sz g encY tNat) (hc : PL sz c encY tNat)
    (hla_b : ∀ y, wG (la y) ≤ sz y) (hSC : ∀ y, nSC (la y) (Bz y) ≤ sz y)
    (hS : ∀ y, SB (Lg y) (Bq y) (nSC (la y) (Bz y)) ≤ sz y) :
    PL sz (fun y => seedsN (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y) (g y) (c y))
      encY (encList (encList eB)) := by
  have hrow : PL (fun q : Y × ℕ => sz q.1)
      (fun q => (List.range (Bq q.1)).map fun ρ' => seedN (ρ q.1) (o q.1) (n q.1) (h q.1) (b q.1) (LA q.1)
        (Lg q.1) (Bq q.1) (la q.1) (Bz q.1) (g q.1) (c q.1) q.2 ρ') (encPair encY tNat) (encList eB) := by
    have hrng : PL (fun q : Y × ℕ => sz q.1) (fun q => List.range (Bq q.1)) (encPair encY tNat)
        (encList tNat) := FLOW.CS.range (liftQ hBq) ⟨1, fun q => by
          have := hS q.1; unfold SB at this; rw [bits_length_eq_size]; omega⟩
    refine PL.mapW (f := fun (q : Y × ℕ) (ρ' : ℕ) => seedN (ρ q.1) (o q.1) (n q.1) (h q.1) (b q.1)
      (LA q.1) (Lg q.1) (Bq q.1) (la q.1) (Bz q.1) (g q.1) (c q.1) q.2 ρ') hrng ?_ ⟨1, fun q => by
        have := length_seedRow_le (ρ q.1) (o q.1) (n q.1) (h q.1) (b q.1) (LA q.1) (Lg q.1) (Bq q.1)
          (la q.1) (Bz q.1) (g q.1) (c q.1) q.2
        have := hS q.1; unfold SB at this
        omega⟩
    exact seedN_w (liftP hρ) (liftP ho) (liftP hn) (liftP hh) (liftP hb) (liftP hLA) (liftP hLg)
      (liftP hBq) (liftP hla) (liftP hBz) (liftP hg) (liftP hc) (PL.snd' (PL.fst' PL.id)) (PL.snd' PL.id)
      (fun p => hla_b p.1.1) (fun p => hSC p.1.1)
  have hrng : PL sz (fun y => List.range (Lg y)) encY (encList tNat) := FLOW.CS.range hLg ⟨1, fun y => by
    have := hS y; unfold SB at this; rw [bits_length_eq_size]; omega⟩
  exact PL.mapW (f := fun (y : Y) (φ : ℕ) => (List.range (Bq y)).map fun ρ' => seedN (ρ y) (o y) (n y)
      (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y) (g y) (c y) φ ρ') hrng hrow ⟨1, fun y => by
    have := length_seeds_le (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y) (g y) (c y)
    have := hS y; unfold SB at this
    unfold seedsN at *
    omega⟩
theorem seedsAtN_w {ρ : Y → List Bool} {o n h b LA Lg Bq la Bz g c : Y → ℕ}
    (hρ : PL sz ρ encY tBits) (ho : PL sz o encY tNat) (hn : PL sz n encY tNat) (hh : PL sz h encY tNat)
    (hb : PL sz b encY tNat) (hLA : PL sz LA encY tNat) (hLg : PL sz Lg encY tNat)
    (hBq : PL sz Bq encY tNat) (hla : PL sz la encY tNat) (hBz : PL sz Bz encY tNat)
    (hg : PL sz g encY tNat) (hc : PL sz c encY tNat)
    (hla_b : ∀ y, wG (la y) ≤ sz y) (hSC : ∀ y, nSC (la y) (Bz y) ≤ sz y)
    (hS : ∀ y, SB (Lg y) (Bq y) (nSC (la y) (Bz y)) ≤ sz y) :
    PL sz (fun y => seedsAtN (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y) (g y) (c y))
      encY (encList (encList eB)) :=
  (PL.ite (PL.and' (PL.natLt' hg hLA) (PL.natLt' hc hh))
    (seedsN_w hρ ho hn hh hb hLA hLg hBq hla hBz hg hc hla_b hSC hS) (PL.const [])).congr fun y => by
    unfold seedsAtN; split_ifs <;> simp_all
theorem dF_le_ΨP (n r k : ℕ) : d (lvF n k) ≤ ΨP n r k := by
  unfold ΨP wG; omega
theorem primeBlocks_eq (P b T : ℕ) (ρ : List Bool) :
    IMPL.PR.pickPrimeL P ((List.range T).map fun i => CORE.blk b i ρ) =
      IMPL.PR.pickPrimeL P ((List.range T).map fun t => sl ρ (t * b) b) := by
  unfold IMPL.PR.pickPrimeL
  rw [List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, cand, CORE.blk, natOfBits_sl]
section
variable {n r k : Y → ℕ} (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y)
include hn hr hk hΨ
theorem tagN_w {ρ : Y → List Bool} {v : Y → ℕ} (hρ : PL sz ρ encY tBits) (hv : PL sz v encY tNat) :
    PL sz (fun y => tagN (n y) (r y) (k y) (ρ y) (v y)) encY eB :=
  (slW hρ (PL.natAdd' (offT_w hn hr hk hΨ) (PL.natMul' hv (dF_w hn hr hk hΨ))) (dF_w hn hr hk hΨ)
    fun y => (dF_le_ΨP _ (r y) _).trans (hΨ y)).congr fun _ => rfl
theorem tagsN_w {ρ : Y → List Bool} (hρ : PL sz ρ encY tBits)
    (hT : ∀ y, (n y + 1) * (Nat.size (n y) + 1) + n y * (6 * d (lvF (n y) (k y)) + 1) ≤ sz y) :
    PL sz (fun y => tagsN (n y) (r y) (k y) (ρ y)) encY (encList eB) := by
  have hrng : PL sz (fun y => List.range (n y)) encY (encList tNat) := FLOW.CS.range hn ⟨1, fun y => by
    have := hT y; rw [bits_length_eq_size]; omega⟩
  refine PL.mapW (f := fun (y : Y) (v : ℕ) => tagN (n y) (r y) (k y) (ρ y) v) hrng
    (tagN_w (liftQ hn) (liftQ hr) (liftQ hk) (fun q => hΨ q.1) (liftQ hρ) (PL.snd' PL.id)) ⟨1, fun y => by
      have := FLOW.length_encList_le_unif eB ((List.range (n y)).map (fun v => tagN (n y) (r y) (k y) (ρ y) v))
        (3 * d (lvF (n y) (k y))) (fun x hx => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          unfold tagN; rw [length_eB_sl])
      simp only [List.length_map, List.length_range] at this
      have := hT y
      have e : n y * (2 * (3 * d (lvF (n y) (k y))) + 1) = n y * (6 * d (lvF (n y) (k y)) + 1) := by ring
      omega⟩
theorem primeN_w {ρ : Y → List Bool} (hρ : PL sz ρ encY tBits)
    (hMn : ∀ y, Mn (n y) (r y) (k y) ≤ sz y)
    (hPr : ∀ y, (PT (n y) (r y) (k y) + 1) * (Nat.size (PT (n y) (r y) (k y)) + 1) +
      PT (n y) (r y) (k y) * (2 * PB (n y) (r y) (k y) + 1) ≤ sz y) :
    PL sz (fun y => primeN (n y) (r y) (k y) (ρ y)) encY tNat := by
  obtain ⟨A, a, hA⟩ := PP_Pp
  have h := primeW hρ (PP_w hn hr hk hΨ) (PB_w hn hr hk hΨ) (PT_w hn hr hk hΨ)
    (fun y => by have := hPr y; omega) (fun y => by have := hPr y; omega)
    (fun y => by unfold PP; positivity) A a (fun y =>
      (hA (n y) (r y) (k y)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hMn y; omega) _)))
  exact h.congr fun y => by
    rw [pickPrime_blk, primeBlocks_eq]; rfl
end
end
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.MEAS
def selS (n r k m i : ℕ) : ℕ :=
  (List.range m).foldl (fun acc j => if stLenN n r k j ≤ i then j else acc) 0
theorem selS_succ (n r k m i : ℕ) :
    selS n r k (m + 1) i = if stLenN n r k m ≤ i then m else selS n r k m i := by
  unfold selS; rw [List.range_succ, List.foldl_append]; rfl
theorem selS_le (n r k m i : ℕ) : selS n r k m i ≤ m := by
  induction m with
  | zero => simp [selS]
  | succ m ih => rw [selS_succ]; split_ifs <;> omega
theorem gAllN_def (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) :
    gAllN n r k ρ i A =
      if i < stLenN n r k (nSt k) then
        stBlkGN n r k (primeN n r k ρ) ρ (selS n r k (nSt k) i)
          (i - stLenN n r k (selS n r k (nSt k) i)) A
      else finBlkGN n r k (primeN n r k ρ) ρ (i - stLenN n r k (nSt k)) A := rfl
section Scalar
variable {p : ℕ} [Fact p.Prime]
theorem zSum_val (l : List (ZMod p)) : zSum p (l.map ZMod.val) = l.sum.val := by
  unfold zSum
  rw [rSum_map (zHom p) l, rSum_field]
theorem gS2_eq (r q : ℕ) (c : ℕ × ℕ → ZMod p) (A : List ℕ) :
    gS2 p r q c A = gS2N p r q (fun f => (c f).val) A := by
  unfold gS2 gS2N pairSumL
  have hin : ∀ a, A.map (fun b => if a < b then (c (a, b)).val else 0) =
      (A.map (fun b => if a < b then c (a, b) else 0)).map ZMod.val := by
    intro a
    rw [List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  simp only [hin, zSum_val]
  rw [show A.map (fun a => ((A.map (fun b => if a < b then c (a, b) else 0)).sum).val) =
      (A.map (fun a => (A.map (fun b => if a < b then c (a, b) else 0)).sum)).map ZMod.val by
    rw [List.map_map]; rfl, zSum_val]
  have hc : SYN.chooseF (r - 2) (q - 2) % pm p = ((((r - 2).choose (q - 2) : ℕ) : ZMod p)).val := by
    rw [z_val_mk, SYN.chooseF_eq]; rfl
  rw [hc, ← (zHom p).inv, ← (zHom p).mul]
  rfl
end Scalar
theorem fP2N_map {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
    (n : ℕ) (elt : ℕ → R₁) (tl : List R₁) (c : ℕ) (cp1 : ℕ × ℕ → R₁) (j0 : ℕ) (C : List ℕ) :
    fP2N O₂ n (h ∘ elt) (tl.map h) c (h ∘ cp1) j0 C = h (fP2N O₁ n elt tl c cp1 j0 C) := by
  unfold fP2N
  rw [← rSum_map hh, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  rw [← rSum_map hh, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rw [hh.mul, rTripL_map hh, rMomN_map hh]
  · rw [hh.zero]
theorem fP2N_field {F : Type} [Field F] [DecidableEq F] (n : ℕ) (elt : ℕ → F) (tl : List F) (c : ℕ)
    (cp1 : ℕ × ℕ → F) (j0 : ℕ) (C : List ℕ) :
    fP2N (fieldOps F) n elt tl c cp1 j0 C =
      pairSumL C (fun f => cp1 f * momN c (tripL n elt tl f C) j0) := by
  unfold fP2N pairSumL
  rw [rSum_field]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [rSum_field]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  split_ifs
  · rw [rTripL_field, rMomN_field]; rfl
  · rfl
theorem toFinL_map (n : ℕ) (A : List ℕ) : (ORC.toFinL n A).map Fin.val = A.filter (· < n) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold ORC.toFinL at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    by_cases ha : a < n
    · simp only [ha, dif_pos, decide_true, if_true, List.map_cons, ih]
    · simp only [ha, dif_neg, not_false_eq_true, decide_false, Bool.false_eq_true, if_false, ih]
theorem decide_bitZ (b : Bool) : decide (SYN.bitZ b ≠ 0) = b := by
  cases b <;> decide
theorem gP2_eq {l n r q c m : ℕ} (tl : List (SYN.G l)) (cp : ℕ × ℕ → Fin m → SYN.G l)
    (cp1 : ℕ × ℕ → SYN.G l) (I : ℕ)
    (hcp : ∀ f (C : List ℕ), ∑ j : Fin m, cp f j * momN c (tripL n (SYN.gBeta l) tl f C) j =
      cp1 f * momN c (tripL n (SYN.gBeta l) tl f C) (I % m))
    (t : ℕ) (A : List ℕ) :
    gP2 n r q (SYN.gBits l) (SYN.gBeta l) tl c m cp t A =
      gP2N l n r q (tl.map Subtype.val) c m (fun f => (cp1 f).val) I t A := by
  unfold gP2 gP2N
  by_cases ht : t < d l
  · rw [dif_pos ht, if_pos ht, SYN.gLiftL_val, ← toFinL_map, SYN.liftValN_map]
    congr 1
    funext C
    have e1 : fP2N (gfOps l) n (eltN l) (tl.map Subtype.val) c (fun f => (cp1 f).val) (I % m)
        (C.map Fin.val) = (fP2N (fieldOps (SYN.G l)) n (SYN.gBeta l) tl c cp1 (I % m) (C.map Fin.val)).val :=
      fP2N_map (gfHom l) n (SYN.gBeta l) tl c cp1 (I % m) (C.map Fin.val)
    rw [e1, fP2N_field]
    unfold fP2
    have e2 : (fun f => ∑ j : Fin m, cp f j * momN c (tripL n (SYN.gBeta l) tl f (C.map Fin.val)) j) =
        (fun f => cp1 f * momN c (tripL n (SYN.gBeta l) tl f (C.map Fin.val)) (I % m)) :=
      funext fun f => hcp f _
    rw [e2]
    show decide (SYN.bitZ _ ≠ 0) = _
    rw [decide_bitZ]
  · rw [dif_neg ht, if_neg ht]
section Blocks
variable {n r k : ℕ} (ρ : List Bool)
theorem cc_pos (s : ℕ) : 0 < 4 * cc s := by
  unfold cc; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
theorem ofFn_getD_mom {F : Type} [Field F] {m : ℕ} (y : Fin m → F) (j : ℕ) (hj : j < m) :
    (List.ofFn y).getD j 0 = y ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hj]
theorem stBlk_eq (s : Fin (nSt k)) (i : ℕ) (A : List ℕ) :
    blkG (stBox n r k s) (primeOf n r k ρ) n r (qid r k) (SYN.gBits (lvF n k)) (eltF n k)
        (List.ofFn (parseAll n r k ρ).2.1) (cc s) ((parseAll n r k ρ).2.2.1 s) i A =
      stBlkGN n r k (primeN n r k ρ) ρ s i A := by
  have : Fact (primeOf n r k ρ).Prime := ⟨by rw [primeOf_eq]; exact pickPrime_prime _ _ _ _⟩
  unfold blkG stBlkGN
  rw [nSN_eq]
  split_ifs with hi
  · rw [gS2_eq]
    have : (fun f => ((stBox n r k s).cS (primeOf n r k ρ) ((parseAll n r k ρ).2.2.1 s) i f).val) =
        stCSN (primeOf n r k ρ) ρ n r k s i := funext fun f => stCS_eq ρ s i f
    rw [this, primeOf_eq_primeN]
  · have hm := cc_pos s
    rw [show eltF n k = SYN.gBeta (lvF n k) from rfl,
      gP2_eq (cp1 := stCP1N (fieldOps (FF n k)) ρ n r k s ((i - nSN n r k s) / d (lvF n k))),
      tags_eq]
    · congr 1
      funext f
      exact stCP1N_val _ ρ n r k s _ f
    · intro f C
      rw [stCP_eq ρ s _ f, ofFn_getD_mom _ _ (Nat.mod_lt _ hm)]
theorem finCP1N_zero {R : Type} (O : FOps R) (n r k i : ℕ) (f : ℕ × ℕ) :
    finCP1N O ρ n r k i f = O.zero := by
  unfold finCP1N apCP1N asCP1N
  simp only [lt_irrefl, false_and, if_false]
  split_ifs <;> rfl
theorem finBlk_eq (i : ℕ) (A : List ℕ) :
    blkG (finBox n r k) (primeOf n r k ρ) n r (qid r k) (SYN.gBits (lvF n k)) (eltF n k)
        (List.ofFn (parseAll n r k ρ).2.1) 0 (parseAll n r k ρ).2.2.2 i A =
      finBlkGN n r k (primeN n r k ρ) ρ i A := by
  have : Fact (primeOf n r k ρ).Prime := ⟨by rw [primeOf_eq]; exact pickPrime_prime _ _ _ _⟩
  unfold blkG finBlkGN
  rw [nSF_eq]
  split_ifs with hi
  · rw [gS2_eq]
    have : (fun f => ((finBox n r k).cS (primeOf n r k ρ) (parseAll n r k ρ).2.2.2 i f).val) =
        finCSN (primeOf n r k ρ) ρ n r k i := funext fun f => finCS_eq ρ i f
    rw [this, primeOf_eq_primeN]
  · rw [show eltF n k = SYN.gBeta (lvF n k) from rfl,
      gP2_eq (cp1 := finCP1N (fieldOps (FF n k)) ρ n r k ((i - nSF n r k) / d (lvF n k))),
      tags_eq]
    · congr 1
      funext f
      exact finCP1N_val _ ρ n r k _ f
    · intro f C
      simp only [Finset.univ_eq_empty, Finset.sum_empty, finCP1N_zero]
      exact (zero_mul _).symm
end Blocks
theorem stG_eq (n r k : ℕ) (ρ : List Bool) (A : List ℕ) :
    ∀ m, m ≤ nSt k → ∀ i, i < stLenN n r k m →
      stG n r k (primeOf n r k ρ) (List.ofFn (parseAll n r k ρ).2.1) (parseAll n r k ρ).2.2.1 m i A =
        stBlkGN n r k (primeN n r k ρ) ρ (selS n r k m i) (i - stLenN n r k (selS n r k m i)) A
  | 0, _, i, hi => by simp [stLenN] at hi
  | m + 1, hm, i, hi => by
    rw [stG, CORE.catG, stLenN_eq, selS_succ]
    by_cases h : i < stLenN n r k m
    · rw [if_pos h, if_neg (by omega)]
      exact stG_eq n r k ρ A m (by omega) i h
    · rw [if_neg h, if_pos (by omega), dif_pos (by omega)]
      exact stBlk_eq ρ ⟨m, by omega⟩ _ A
theorem gAllN_eq (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) :
    gAllN n r k ρ i A = (CORE.cacheComp n r k).g ρ i A := by
  show _ = gAll n r k (primeOf n r k ρ) (parseAll n r k ρ) i A
  rw [gAllN_def]
  unfold gAll
  rw [CORE.catG, stLenN_eq]
  split_ifs with h
  · exact (stG_eq n r k ρ A (nSt k) le_rfl i h).symm
  · exact (finBlk_eq ρ _ A).symm
theorem gfAdd_zero_zero (l : ℕ) : gfAdd (gfZero l) (gfZero l) = gfZero l := by
  unfold gfAdd gfZero
  induction d l with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.zipWith_cons_cons, ih]; rfl
theorem gfMulX_zero (l : ℕ) : gfMulX l (gfZero l) = gfZero l := by
  unfold gfMulX
  have h1 : (gfZero l).getD (d l - 1) false = false := by
    unfold gfZero; rw [List.getD_eq_getElem?_getD]; simp only [List.getElem?_replicate]
    split_ifs <;> rfl
  rw [h1, if_neg (by simp)]
  unfold gfZero
  have hd : 1 ≤ d l := by unfold d; have := Nat.one_le_pow l 3 (by norm_num); omega
  rw [List.take_replicate, Nat.min_eq_left (by omega), ← List.replicate_succ]
  congr 1; omega
theorem gfMul_zero_left (l : ℕ) (b : List Bool) : gfMul l (gfZero l) b = gfZero l := by
  unfold gfMul
  induction b with
  | nil => rfl
  | cons x b ih =>
    rw [List.foldr_cons, ih, gfMulX_zero]
    split_ifs <;> exact gfAdd_zero_zero l
theorem rSum_gfZero (l : ℕ) (L : List (List Bool)) (hL : ∀ x ∈ L, x = gfZero l) :
    rSum (gfOps l) L = gfZero l := by
  unfold rSum
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    rw [List.foldl_append, ih (fun y hy => hL y (by simp [hy])), hL x (by simp)]
    exact gfAdd_zero_zero l
theorem finCP1N_gf (ρ : List Bool) (l n r k i : ℕ) (f : ℕ × ℕ) :
    finCP1N (gfOps l) ρ n r k i f = gfZero l :=
  finCP1N_zero ρ (gfOps l) n r k i f
theorem fP2N_cp_zero (l n : ℕ) (elt : ℕ → List Bool) (tl : List (List Bool)) (c : ℕ)
    (cp1 : ℕ × ℕ → List Bool) (hcp : ∀ f, cp1 f = gfZero l) (j0 : ℕ) (C : List ℕ) :
    fP2N (gfOps l) n elt tl c cp1 j0 C = gfZero l := by
  unfold fP2N
  refine rSum_gfZero _ _ fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  refine rSum_gfZero _ _ fun y hy => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
  split_ifs
  · rw [hcp]; exact gfMul_zero_left _ _
  · rfl
theorem finBlkGN_eq (n r k p : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) :
    finBlkGN n r k p ρ i A = if i < nSF n r k then gS2N p r (qid r k) (finCSN p ρ n r k i) A else 0 := by
  unfold finBlkGN
  split_ifs with h
  · rfl
  · unfold gP2N
    split_ifs with ht
    · refine SYN.liftValN_false _ _ _ (fun C => ?_) _
      rw [fP2N_cp_zero _ _ _ _ _ _ (fun f => finCP1N_gf ρ _ n r k _ f)]
      unfold gfZero
      rw [List.getD_eq_getElem?_getD]
      simp only [List.getElem?_replicate]
      split_ifs <;> rfl
    · rfl
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
def sgnCodeC (n : ℕ) (col : ℕ → ℕ → ℕ) (g c a : ℕ) (f : ℕ × ℕ) : ℕ :=
  if f.1 < f.2 ∧ (f.1 < n ∧ col g f.1 = c) ∧ (f.2 < n ∧ col g f.2 = c) then
    (if a = f.1 then 1 else if a = f.2 then 2 else 0) else 0
theorem sgnCode_sampLN (n : ℕ) (col : ℕ → ℕ → ℕ) (g c a : ℕ) (f : ℕ × ℕ) :
    sgnCode (sampLN n col g c) a f = sgnCodeC n col g c a f := by
  unfold sgnCode sgnCodeC sampLN
  simp only [List.contains_iff_mem, List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem seedAt_seedsAtN (ρ : List Bool) (o n h b LA Lg Bq la Bz g c φ ρ' : ℕ) :
    seedAt (seedsAtN ρ o n h b LA Lg Bq la Bz g c) φ ρ' =
      if g < LA ∧ c < h ∧ φ < Lg ∧ ρ' < Bq then seedN ρ o n h b LA Lg Bq la Bz g c φ ρ' else [] := by
  unfold seedAt seedsAtN seedsN
  by_cases h1 : g < LA ∧ c < h
  · rw [if_pos h1]
    by_cases h2 : φ < Lg
    · by_cases h3 : ρ' < Bq
      · rw [if_pos ⟨h1.1, h1.2, h2, h3⟩]; simp [List.getD_eq_getElem?_getD, h2, h3]
      · rw [if_neg (by tauto)]; simp [List.getD_eq_getElem?_getD, h2, h3]
    · rw [if_neg (by tauto)]; simp [List.getD_eq_getElem?_getD, h2]
  · rw [if_neg h1, if_neg (by tauto)]; simp [List.getD_eq_getElem?_getD]
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem plDiv {a b : Y → ℕ} (ha : PL sz a encY tNat) (hb : PL sz b encY tNat) :
    PL sz (fun y => a y / b y) encY tNat := PL.ls₂ HypRecov.IMPL.AGM.LS.natDiv ha hb
theorem plMod {a b : Y → ℕ} (ha : PL sz a encY tNat) (hb : PL sz b encY tNat) :
    PL sz (fun y => a y % b y) encY tNat := PL.ls₂ HypRecov.LS.LS.natMod ha hb
theorem plPm {p : Y → ℕ} (hp : PL sz p encY tNat) : PL sz (fun y => pm (p y)) encY tNat :=
  PL.ls ls_pm hp
theorem plD {la : Y → ℕ} (hla : PL sz la encY tNat) (hw : ∀ y, wG (la y) ≤ sz y) :
    PL sz (fun y => d (la y)) encY tNat :=
  (PL.ls LS.natOfUnary (dU_w hla hw)).congr fun _ => rfl
theorem t3At_w {x : Y → T3} {t : Y → ℕ} (hx : PL sz x encY encT3) (ht : PL sz t encY tNat) :
    PL sz (fun y => t3At (x y) (t y)) encY tNat :=
  (PL.ite (PL.natEq' ht (PL.const 0)) (PL.fst' hx)
    (PL.ite (PL.natEq' ht (PL.const 1)) (PL.fst' (PL.snd' hx)) (PL.snd' (PL.snd' hx)))).congr
    fun y => by unfold t3At; split_ifs <;> simp_all
theorem sgnZ_w {p c x : Y → ℕ} (hp : PL sz p encY tNat) (hc : PL sz c encY tNat)
    (hx : PL sz x encY tNat) : PL sz (fun y => sgnZ (p y) (c y) (x y)) encY tNat :=
  (PL.ite (PL.natEq' hc (PL.const 1)) (plMod hx (plPm hp))
    (PL.ite (PL.natEq' hc (PL.const 2)) (plMod (PL.natSub' (plPm hp) (plMod hx (plPm hp))) (plPm hp))
      (PL.const 0))).congr
    fun y => by unfold sgnZ; split_ifs <;> simp_all
theorem sgnCodeC_w {n g c a : Y → ℕ} {f : Y → ℕ × ℕ} {c1 c2 : Y → ℕ}
    (hn : PL sz n encY tNat) (hc : PL sz c encY tNat) (ha : PL sz a encY tNat)
    (hf : PL sz f encY (encPair tNat tNat)) (hc1 : PL sz c1 encY tNat) (hc2 : PL sz c2 encY tNat)
    (col : Y → ℕ → ℕ → ℕ) (e1 : ∀ y, c1 y = col y (g y) (f y).1) (e2 : ∀ y, c2 y = col y (g y) (f y).2) :
    PL sz (fun y => sgnCodeC (n y) (col y) (g y) (c y) (a y) (f y)) encY tNat := by
  have h1 : PL sz (fun y => (f y).1) encY tNat := PL.fst' hf
  have h2 : PL sz (fun y => (f y).2) encY tNat := PL.snd' hf
  have hcond := PL.and' (PL.natLt' h1 h2) (PL.and' (PL.and' (PL.natLt' h1 hn) (PL.natEq' hc1 hc))
    (PL.and' (PL.natLt' h2 hn) (PL.natEq' hc2 hc)))
  refine (PL.ite hcond (PL.ite (PL.natEq' ha h1) (PL.const 1)
    (PL.ite (PL.natEq' ha h2) (PL.const 2) (PL.const 0))) (PL.const 0)).congr fun y => ?_
  unfold sgnCodeC
  rw [e1, e2]
  split_ifs <;> simp_all
theorem apCSN_w {p n i : Y → ℕ} {f : Y → ℕ × ℕ} (hp : PL sz p encY tNat) (hn : PL sz n encY tNat)
    (hi : PL sz i encY tNat) (hf : PL sz f encY (encPair tNat tNat)) :
    PL sz (fun y => apCSN (p y) (n y) (i y) (f y)) encY tNat :=
  (PL.ite (PL.natEq' hi (PL.natAdd' (PL.natMul' (PL.fst' hf) hn) (PL.snd' hf)))
    (plMod (PL.const 1) (plPm hp)) (PL.const 0)).congr fun y => by
    unfold apCSN pIdx; split_ifs <;> simp_all
theorem apCP1N_w {Fm : UFam} {par : Y → Fm.Par} {n m i : Y → ℕ} {f : Y → ℕ × ℕ}
    (hpar : PL sz par encY Fm.encPar) (hn : PL sz n encY tNat) (hm : PL sz m encY tNat)
    (hi : PL sz i encY tNat) (hf : PL sz f encY (encPair tNat tNat))
    (hw : ∀ y, Fm.w (par y) ≤ sz y) :
    PL sz (fun y => apCP1N (Fm.ops (par y)) (n y) (m y) (i y) (f y)) encY Fm.encR :=
  (PL.ite (PL.and' (PL.natLt' (PL.const 0) hm)
      (PL.natEq' (plDiv hi hm) (PL.natAdd' (PL.natMul' (PL.fst' hf) hn) (PL.snd' hf))))
    (UFam.oneC hpar hw) (UFam.zeroC hpar hw)).congr fun y => by
    unfold apCP1N pIdx; split_ifs <;> simp_all
section AS
variable {p o n h b LA Lg Bq la Bz i : Y → ℕ} {ρ : Y → List Bool} {f : Y → ℕ × ℕ}
  (hp : PL sz p encY tNat) (hρ : PL sz ρ encY tBits) (ho : PL sz o encY tNat)
  (hn : PL sz n encY tNat) (hh : PL sz h encY tNat) (hb : PL sz b encY tNat)
  (hLA : PL sz LA encY tNat) (hLg : PL sz Lg encY tNat) (hBq : PL sz Bq encY tNat)
  (hla : PL sz la encY tNat) (hBz : PL sz Bz encY tNat) (hi : PL sz i encY tNat)
  (hf : PL sz f encY (encPair tNat tNat))
  (hbb : ∀ y, b y ≤ sz y) (hlaw : ∀ y, wG (la y) ≤ sz y) (hSC : ∀ y, nSC (la y) (Bz y) ≤ sz y)
include hρ ho hn hh hb hLA hLg hBq hla hBz hi hf hbb hlaw hSC
theorem unR_w {x : Y → ℕ} (hx : PL sz x encY tNat) :
    PL sz (fun y => (unR (n y) (Lg y) (Bq y) (la y) (x y)).1) encY tNat ∧
    PL sz (fun y => (unR (n y) (Lg y) (Bq y) (la y) (x y)).2.1) encY tNat ∧
    PL sz (fun y => (unR (n y) (Lg y) (Bq y) (la y) (x y)).2.2.1) encY tNat ∧
    PL sz (fun y => (unR (n y) (Lg y) (Bq y) (la y) (x y)).2.2.2.1) encY tNat ∧
    PL sz (fun y => (unR (n y) (Lg y) (Bq y) (la y) (x y)).2.2.2.2) encY tNat := by
  have hD := PL.natAdd' (plD hla hlaw) (PL.const 1)
  have u1 := plDiv hx hD
  have u2 := plDiv u1 hBq
  have u3 := plDiv u2 hLg
  exact ⟨(plDiv u3 hn).congr fun _ => rfl, (plMod u3 hn).congr fun _ => rfl,
    (plMod u2 hLg).congr fun _ => rfl, (plMod u1 hBq).congr fun _ => rfl,
    (plMod hx hD).congr fun _ => rfl⟩
theorem seedRow_w {g c φ ρ' : Y → ℕ} (hg : PL sz g encY tNat) (hc : PL sz c encY tNat)
    (hφ : PL sz φ encY tNat) (hρ' : PL sz ρ' encY tNat) :
    PL sz (fun y => seedAt (seedsAtN (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y) (la y) (Bz y)
      (g y) (c y)) (φ y) (ρ' y)) encY eB :=
  (PL.ite (PL.and' (PL.natLt' hg hLA) (PL.and' (PL.natLt' hc hh) (PL.and' (PL.natLt' hφ hLg)
      (PL.natLt' hρ' hBq))))
    (seedN_w hρ ho hn hh hb hLA hLg hBq hla hBz hg hc hφ hρ' hlaw hSC) (PL.const [])).congr
    fun y => by rw [seedAt_seedsAtN]; split_ifs <;> simp_all
include hp in
theorem asCSN_w : PL sz (fun y => asCSN (p y) (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y)
    (la y) (Bz y) (i y) (f y)) encY tNat := by
  have hx := plDiv hi (PL.const 3)
  obtain ⟨q1, q2, q3, q4, q5⟩ := unR_w hρ ho hn hh hb hLA hLg hBq hla hBz hi hf hbb hlaw hSC hx
  have hcq := colAtN_w hρ ho hn hh hb hLA q1 q2 hbb
  have hsd := seedRow_w hρ ho hn hh hb hLA hLg hBq hla hBz hi hf hbb hlaw hSC q1 hcq q3 q4
  have hidx : PL sz (fun y => (f y).1 * n y + (f y).2) encY tNat :=
    PL.natAdd' (PL.natMul' (PL.fst' hf) hn) (PL.snd' hf)
  have hco := coefN_w hp hla hsd hidx q5 hlaw
  have ht := t3At_w hco (plMod hi (PL.const 3))
  have hc1 := colAtN_w hρ ho hn hh hb hLA q1 (PL.fst' hf) hbb
  have hc2 := colAtN_w hρ ho hn hh hb hLA q1 (PL.snd' hf) hbb
  have hcode := sgnCodeC_w (g := fun y => (unR (n y) (Lg y) (Bq y) (la y) (i y / 3)).1) hn hcq q2 hf hc1 hc2
    (fun y => colAtN (ρ y) (o y) (n y) (h y) (b y) (LA y)) (fun _ => rfl) (fun _ => rfl)
  refine (PL.ite (PL.and' (PL.natLt' q1 hLA) (PL.natLt' q2 hn)) (sgnZ_w hp hcode ht)
    (PL.const 0)).congr fun y => ?_
  simp only [asCSN, sgnCode_sampLN]
  split_ifs <;> simp_all
theorem asCP1N_w {Fm : UFam} {par : Y → Fm.Par} {m : Y → ℕ} (hpar : PL sz par encY Fm.encPar)
    (hm : PL sz m encY tNat) (hw : ∀ y, Fm.w (par y) ≤ sz y) :
    PL sz (fun y => asCP1N (Fm.ops (par y)) (ρ y) (o y) (n y) (h y) (b y) (LA y) (Lg y) (Bq y)
      (la y) (Bz y) (m y) (i y) (f y)) encY Fm.encR := by
  have hx := plDiv hi hm
  obtain ⟨q1, q2, q3, q4, q5⟩ := unR_w hρ ho hn hh hb hLA hLg hBq hla hBz hi hf hbb hlaw hSC hx
  have hcq := colAtN_w hρ ho hn hh hb hLA q1 q2 hbb
  have hsd := seedRow_w hρ ho hn hh hb hLA hLg hBq hla hBz hi hf hbb hlaw hSC q1 hcq q3 q4
  have hidx : PL sz (fun y => (f y).1 * n y + (f y).2) encY tNat :=
    PL.natAdd' (PL.natMul' (PL.fst' hf) hn) (PL.snd' hf)
  have hk := keep_w hla (seedA_w hla hsd hlaw) (seedB_w hla hsd hlaw) hidx q5 hlaw
  have hc1 := colAtN_w hρ ho hn hh hb hLA q1 (PL.fst' hf) hbb
  have hc2 := colAtN_w hρ ho hn hh hb hLA q1 (PL.snd' hf) hbb
  have hcode := sgnCodeC_w (g := fun y => (unR (n y) (Lg y) (Bq y) (la y) (i y / m y)).1) hn hcq q2 hf
    hc1 hc2 (fun y => colAtN (ρ y) (o y) (n y) (h y) (b y) (LA y)) (fun _ => rfl) (fun _ => rfl)
  have h0 := UFam.zeroC hpar hw
  have h1 := UFam.oneC hpar hw
  have hsgn : PL sz (fun y => sgnR (Fm.ops (par y)) (sgnCodeC (n y)
      (colAtN (ρ y) (o y) (n y) (h y) (b y) (LA y)) (unR (n y) (Lg y) (Bq y) (la y) (i y / m y)).1
      (colAtN (ρ y) (o y) (n y) (h y) (b y) (LA y) (unR (n y) (Lg y) (Bq y) (la y) (i y / m y)).1
        (unR (n y) (Lg y) (Bq y) (la y) (i y / m y)).2.1)
      (unR (n y) (Lg y) (Bq y) (la y) (i y / m y)).2.1 (f y))) encY Fm.encR :=
    (PL.ite (PL.natEq' hcode (PL.const 1)) h1
      (PL.ite (PL.natEq' hcode (PL.const 2)) (UFam.negC hpar h1 hw) h0)).congr
      fun y => by unfold sgnR; split_ifs <;> simp_all
  have hkb := PL.ite hk h1 h0
  have hmul := UFam.mulC hpar hsgn hkb hw
  refine (PL.ite (PL.natLt' (PL.const 0) hm) (PL.ite (PL.and' (PL.natLt' q1 hLA) (PL.natLt' q2 hn))
    hmul h0) h0).congr fun y => ?_
  simp only [asCP1N, sgnCode_sampLN]
  split_ifs <;> simp_all
end AS
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
theorem zSum_foldl {A : Type} (p : ℕ) (g : A → ℕ) (l : List A) :
    zSum p (l.map g) = l.foldl (fun acc a => (zOps p).add acc (g a)) 0 := by
  unfold zSum rSum; rw [List.foldl_map]; rfl
theorem foldl_zadd_lt {A : Type} (p : ℕ) (g : A → ℕ) :
    ∀ (l : List A) (acc : ℕ), acc < pm p → l.foldl (fun acc a => (zOps p).add acc (g a)) acc < pm p
  | [], acc, h => h
  | a :: l, acc, _ => foldl_zadd_lt p g l _ (Nat.mod_lt _ (pm_pos p))
theorem size_le_wZ {x p : ℕ} (h : x < pm p) : (tNat x).length ≤ wZ p := by
  have := length_bits_le_of_le h.le
  simp only [wZ, Turing.MultiTapeTM.encNat_apply] at this ⊢
  omega
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem zSumW {A : Type} {encA : A ↪ List Bool} {p : Y → ℕ} {list : Y → List A} {g : Y → A → ℕ}
    (hp : PL sz p encY tNat) (hlist : PL sz list encY (encList encA))
    (hg : PL (fun q : Y × A => sz q.1) (fun q => g q.1 q.2) (encPair encY encA) tNat)
    (hw : ∀ y, wZ (p y) ≤ sz y) :
    PL sz (fun y => zSum (p y) ((list y).map (g y))) encY tNat := by
  have hstep : PL (fun q : (Y × ℕ) × A => sz q.1.1)
      (fun q => (zOps (p q.1.1)).add q.1.2 (g q.1.1 q.2)) (encPair (encPair encY tNat) encA) tNat :=
    (plMod (PL.natAdd' (PL.snd' pl1) (lift_t hg)) (plPm (pull (PL.fst' pl1) hp))).congr
      fun q => rfl
  refine (PL.foldW (init := fun _ => 0) (step := fun y acc a => (zOps (p y)).add acc (g y a))
    hlist (PL.const 0) hstep ⟨1, fun y i _ => ?_⟩).congr fun y => (zSum_foldl _ _ _).symm
  have := size_le_wZ (foldl_zadd_lt (p y) (g y) ((list y).take i) 0 (pm_pos _))
  have := hw y
  omega
theorem gS2N_w {p r q : Y → ℕ} {cs : Y → ℕ × ℕ → ℕ} {A : Y → List ℕ}
    (hp : PL sz p encY tNat) (hr : PL sz r encY tNat) (hq : PL sz q encY tNat)
    (hcs : PL (fun z : Y × (ℕ × ℕ) => sz z.1) (fun z => cs z.1 z.2) (encPair encY (encPair tNat tNat)) tNat)
    (hA : PL sz A encY (encList tNat))
    (hw : ∀ y, wZ (p y) + SYN.Φq (r y - 2) (q y - 2) ≤ sz y) :
    PL sz (fun y => gS2N (p y) (r y) (q y) (cs y) (A y)) encY tNat := by
  have hcs2 : PL (fun z : (Y × ℕ) × ℕ => sz z.1.1) (fun z => cs z.1.1 (z.1.2, z.2))
      (encPair (encPair encY tNat) tNat) tNat :=
    hcs.comp_le (g := fun z : (Y × ℕ) × ℕ => (z.1.1, (z.1.2, z.2)))
      ((PL.fst' pl1).prod ((PL.snd' pl1).prod pl2)) fun _ => le_rfl
  have hin : PL (fun z : (Y × ℕ) × ℕ => sz z.1.1)
      (fun z => if z.1.2 < z.2 then cs z.1.1 (z.1.2, z.2) else 0)
      (encPair (encPair encY tNat) tNat) tNat :=
    (PL.ite (PL.natLt' (PL.snd' pl1) pl2) hcs2 (PL.const 0)).congr fun z => by
      by_cases h : z.1.2 < z.2 <;> simp [h]
  have hinner : PL (fun z : Y × ℕ => sz z.1)
      (fun z => zSum (p z.1) ((A z.1).map (fun b => if z.2 < b then cs z.1 (z.2, b) else 0)))
      (encPair encY tNat) tNat :=
    zSumW (g := fun (z : Y × ℕ) (b : ℕ) => if z.2 < b then cs z.1 (z.2, b) else 0)
      (pull pl1 hp) (pull pl1 hA) hin (fun z => (Nat.le_add_right _ _).trans (hw z.1))
  have hS : PL sz (fun y => zSum (p y) ((A y).map (fun a =>
      zSum (p y) ((A y).map (fun b => if a < b then cs y (a, b) else 0))))) encY tNat :=
    zSumW (g := fun (y : Y) (a : ℕ) => zSum (p y) ((A y).map (fun b => if a < b then cs y (a, b) else 0)))
      hp hA hinner (fun y => (Nat.le_add_right _ _).trans (hw y))
  have hch : PL sz (fun y => SYN.chooseF (r y - 2) (q y - 2)) encY tNat :=
    SYN.chooseF_pl.comp_le (g := fun y => (r y - 2, q y - 2))
      ((PL.natSub' hr (PL.const 2)).prod (PL.natSub' hq (PL.const 2)))
      fun y => (Nat.le_add_left _ _).trans (hw y)
  have hwz : ∀ y, zFam.w (p y) ≤ sz y := fun y => (Nat.le_add_right _ _).trans (hw y)
  have hinv : PL sz (fun y => (zFam.ops (p y)).inv (SYN.chooseF (r y - 2) (q y - 2) % pm (p y)))
      encY zFam.encR :=
    UFam.invC (U := zFam) hp (plMod hch (plPm hp)) hwz
  exact (UFam.mulC (U := zFam) hp hS hinv hwz).congr fun y => rfl
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
section F
variable {U : UFam} {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {par : Y → U.Par}
theorem fP2N_w {n c j0 : Y → ℕ} {elt : Y → ℕ → U.R} {tl : Y → List U.R}
    {cp1 : Y → ℕ × ℕ → U.R} {C : Y → List ℕ}
    (hpar : PL sz par encY U.encPar) (hn : PL sz n encY tNat)
    (helt : PL (fun q : Y × ℕ => sz q.1) (fun q => elt q.1 q.2) (encPair encY tNat) U.encR)
    (htl : PL sz tl encY U.eL) (hc : PL sz c encY tNat)
    (hcp : PL (fun q : Y × (ℕ × ℕ) => sz q.1) (fun q => cp1 q.1 q.2)
      (encPair encY (encPair tNat tNat)) U.encR)
    (hj : PL sz j0 encY tNat) (hC : PL sz C encY (encList tNat))
    (hev : ∀ y i, U.valid (par y) (elt y i)) (htv : ∀ y, ∀ a ∈ tl y, U.valid (par y) a)
    (hcv : ∀ y f, U.valid (par y) (cp1 y f))
    (hw : ∀ y, U.w (par y) ≤ sz y) (hjw : ∀ y, j0 y ≤ sz y) :
    PL sz (fun y => fP2N (U.ops (par y)) (n y) (elt y) (tl y) (c y) (cp1 y) (j0 y) (C y))
      encY U.encR := by
  have hP2 : PL (fun z : (Y × ℕ) × ℕ => sz z.1.1) (fun z => z.1.1)
      (encPair (encPair encY tNat) tNat) encY := PL.fst' pl1
  have hpar2 := pull hP2 hpar
  have hf2 : PL (fun z : (Y × ℕ) × ℕ => sz z.1.1) (fun z => (z.1.2, z.2))
      (encPair (encPair encY tNat) tNat) (encPair tNat tNat) := (PL.snd' pl1).prod pl2
  have hcp2 : PL (fun z : (Y × ℕ) × ℕ => sz z.1.1) (fun z => cp1 z.1.1 (z.1.2, z.2))
      (encPair (encPair encY tNat) tNat) U.encR :=
    hcp.comp_le (g := fun z : (Y × ℕ) × ℕ => (z.1.1, (z.1.2, z.2))) (hP2.prod hf2) fun _ => le_rfl
  have helt2 : PL (fun w : ((Y × ℕ) × ℕ) × ℕ => sz w.1.1.1) (fun w => elt w.1.1.1 w.2)
      (encPair (encPair (encPair encY tNat) tNat) tNat) U.encR :=
    helt.comp_le (g := fun w : ((Y × ℕ) × ℕ) × ℕ => (w.1.1.1, w.2)) ((PL.fst' (PL.fst' pl1)).prod pl2)
      fun _ => le_rfl
  have htrip := rTripL_pl (par := fun z : (Y × ℕ) × ℕ => par z.1.1) hpar2 (pull hP2 hn) (pull hP2 htl)
    hf2 (pull hP2 hC) helt2 (fun z i => hev _ i) (fun z => htv _) (fun z => hw _)
  have hmom := rMomN_pl (par := fun z : (Y × ℕ) × ℕ => par z.1.1) hpar2 (pull hP2 hc) htrip
    (pull hP2 hj) (fun z => rTripL_valid (U.closed _) _ _ (hev _) _ (htv _) _ _) (fun z => hw _)
    (fun z => hjw _)
  have hsum : PL (fun z : (Y × ℕ) × ℕ => sz z.1.1)
      (fun z => if z.1.2 < z.2 then (U.ops (par z.1.1)).mul (cp1 z.1.1 (z.1.2, z.2))
        (rMomN (U.ops (par z.1.1)) (c z.1.1) (rTripL (U.ops (par z.1.1)) (n z.1.1) (elt z.1.1)
          (tl z.1.1) (z.1.2, z.2) (C z.1.1)) (j0 z.1.1)) else (U.ops (par z.1.1)).zero)
      (encPair (encPair encY tNat) tNat) U.encR :=
    (PL.ite (PL.natLt' (PL.snd' pl1) pl2) (UFam.mulC hpar2 hcp2 hmom fun z => hw _)
      (UFam.zeroC hpar2 fun z => hw _)).congr fun z => by
      by_cases h : z.1.2 < z.2 <;> simp [h]
  have hvs : ∀ (z : Y × ℕ), ∀ b ∈ C z.1, U.valid (par z.1)
      (if z.2 < b then (U.ops (par z.1)).mul (cp1 z.1 (z.2, b))
        (rMomN (U.ops (par z.1)) (c z.1) (rTripL (U.ops (par z.1)) (n z.1) (elt z.1)
          (tl z.1) (z.2, b) (C z.1)) (j0 z.1)) else (U.ops (par z.1)).zero) := by
    intro z b _
    split_ifs
    · exact (U.closed _).mul _ _ (hcv _ _)
        (rMomN_valid (U.closed _) _ _ (rTripL_valid (U.closed _) _ _ (hev _) _ (htv _) _ _) _)
    · exact (U.closed _).zero
  have hinner := sumMapW (par := fun z : Y × ℕ => par z.1)
    (f := fun (z : Y × ℕ) (b : ℕ) => if z.2 < b then (U.ops (par z.1)).mul (cp1 z.1 (z.2, b))
        (rMomN (U.ops (par z.1)) (c z.1) (rTripL (U.ops (par z.1)) (n z.1) (elt z.1)
          (tl z.1) (z.2, b) (C z.1)) (j0 z.1)) else (U.ops (par z.1)).zero)
    (pull pl1 hpar) (pull pl1 hC) hsum hvs (fun z => hw z.1)
  have houter := sumMapW (par := par)
    (f := fun (y : Y) (a : ℕ) => rSum (U.ops (par y)) ((C y).map (fun b =>
      if a < b then (U.ops (par y)).mul (cp1 y (a, b))
        (rMomN (U.ops (par y)) (c y) (rTripL (U.ops (par y)) (n y) (elt y) (tl y) (a, b) (C y)) (j0 y))
      else (U.ops (par y)).zero)))
    hpar hC hinner (fun y a _ => rSum_valid (U.closed _) _ fun e he => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      exact hvs (y, a) b hb) hw
  exact houter.congr fun y => rfl
end F
section P
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem ΦL_le_ΦF (n r q : ℕ) (A : List ℕ) (h : (A.filter (· < n)).length ≤ q) :
    SYN.ΦL r q (A.filter (· < n)) ≤ SYN.ΦF n r q := by
  unfold SYN.ΦL SYN.ΦF
  have h1 := SYN.encNL_filter_le n A
  have h2 : (A.filter (· < n)).length * (2 * n.bits.length + 1) ≤
      (q + 1) * (2 * n.bits.length + 3) := Nat.mul_le_mul (by omega) (by omega)
  have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  exact Nat.add_le_add_left (Nat.mul_le_mul h3 (by omega)) _
theorem gP2N_w {l n r q c m I t : Y → ℕ} {tl : Y → List (List Bool)} {cp1 : Y → ℕ × ℕ → List Bool}
    {A : Y → List ℕ}
    (hl : PL sz l encY tNat) (hn : PL sz n encY tNat) (hr : PL sz r encY tNat)
    (hq : PL sz q encY tNat) (htl : PL sz tl encY (encList eB)) (hc : PL sz c encY tNat)
    (hm : PL sz m encY tNat)
    (hcp : PL (fun z : Y × (ℕ × ℕ) => sz z.1) (fun z => cp1 z.1 z.2) (encPair encY (encPair tNat tNat)) eB)
    (hI : PL sz I encY tNat) (ht : PL sz t encY tNat) (hA : PL sz A encY (encList tNat))
    (htv : ∀ y, ∀ a ∈ tl y, gfValid (l y) a) (hcv : ∀ y f, gfValid (l y) (cp1 y f))
    (hguard : ∀ y, ((A y).filter (· < n y)).length ≤ q y)
    (hw : ∀ y, wG (l y) + I y % m y + SYN.ΦF (n y) (r y) (q y) ≤ sz y) :
    PL sz (fun y => gP2N (l y) (n y) (r y) (q y) (tl y) (c y) (m y) (cp1 y) (I y) (t y) (A y))
      encY tNat := by
  have hwG : ∀ y, wG (l y) ≤ sz y := fun y => by have := hw y; omega
  have hj : ∀ y, I y % m y ≤ sz y := fun y => by have := hw y; omega
  have hf := fP2N_w (U := gfFam) (Y := Y × List ℕ) (sz := fun z => sz z.1)
    (par := fun z : Y × List ℕ => l z.1) (n := fun z => n z.1) (c := fun z => c z.1)
    (j0 := fun z => I z.1 % m z.1) (elt := fun z => eltN (l z.1)) (tl := fun z => tl z.1)
    (cp1 := fun z => cp1 z.1) (C := fun z => z.2)
    (pull pl1 hl) (pull pl1 hn) (eltN_pl (pull pl1 hl) fun z => hwG z.1) (pull pl1 htl) (pull pl1 hc)
    (hcp.comp_le (g := fun w : (Y × List ℕ) × (ℕ × ℕ) => (w.1.1, w.2)) ((PL.fst' pl1).prod pl2)
      fun _ => le_rfl)
    (plMod (pull pl1 hI) (pull pl1 hm)) pl2 (fun z i => eltN_valid _ _) (fun z => htv z.1)
    (fun z f => hcv z.1 f) (fun z => hwG z.1) (fun z => hj z.1)
  have hbit : PL (fun z : Y × List ℕ => sz z.1)
      (fun z => (fP2N (gfOps (l z.1)) (n z.1) (eltN (l z.1)) (tl z.1) (c z.1) (cp1 z.1)
        (I z.1 % m z.1) z.2).getD (t z.1) false) (encPair encY SYN.encNL) encBool :=
    getDW hf (pull pl1 ht) (PL.const false)
  have hA' : PL sz (fun y => (A y).filter (· < n y)) encY SYN.encNL := SYN.filterLt_pl hn hA
  have hlift := SYN.liftValN_pl (bit := fun (y : Y) (C : List ℕ) =>
      (fP2N (gfOps (l y)) (n y) (eltN (l y)) (tl y) (c y) (cp1 y) (I y % m y) C).getD (t y) false)
    hr hq hA' hbit fun y => (ΦL_le_ΦF _ _ _ _ (hguard y)).trans (by have := hw y; omega)
  exact (PL.ite (PL.natLt' ht (plD hl hwG)) hlift (PL.const 0)).congr fun y => by
    unfold gP2N
    by_cases h : t y < d (l y) <;> simp [h]
end P
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
theorem bA_le_ΨP (n r k s : ℕ) : bA n r k s ≤ ΨP n r k := by
  have h1 := clog_hh_le r k s
  have h2 : bA n r k s ≤ Nat.clog 2 (r * k + 1) + 1 := by
    unfold bA bS; split_ifs
    · omega
    · rw [max_def]; split_ifs <;> omega
  unfold ΨP; omega
theorem wGA_le_ΨP (n r k : ℕ) : wG (agmLevel n) ≤ ΨP n r k := by unfold ΨP; omega
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k s p i : Y → ℕ} {ρ : Y → List Bool}
  {f : Y → ℕ × ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y)
  (hp : PL sz p encY tNat) (hρ : PL sz ρ encY tBits) (hi : PL sz i encY tNat)
  (hf : PL sz f encY (encPair tNat tNat))
  (hSC : ∀ y, nSC (agmLevel (n y)) (BzP (n y) (r y) (k y)) ≤ sz y)
include hn hr hk hΨ hρ hi hf hSC
section St
variable (hs : PL sz s encY tNat) (hsb : ∀ y, s y ≤ sz y)
  (hoff : ∀ y, (s y + 1) * (Nat.size (s y) + 1) + Nat.size (offS (n y) (r y) (k y) (s y)) ≤ sz y)
include hs hsb hoff
include hp in
theorem stCSN_w : PL sz (fun y => stCSN (p y) (ρ y) (n y) (r y) (k y) (s y) (i y) (f y)) encY tNat :=
  (PL.ite (PL.natLe' hn (hh_w hn hr hk hΨ hs hsb)) (apCSN_w hp hn hi hf)
    (asCSN_w hp hρ (offS_w hn hr hk hΨ hs hoff) hn (hA_w hn hr hk hΨ hs hsb) (bA_w hn hr hk hΨ hs hsb)
      (asLA_w hn hr hk hΨ hs hsb) (agmL_w' hn hr hk hΨ) (BqP_w hn hr hk hΨ) (agmLevel_w' hn hr hk hΨ)
      (BzP_w hn hr hk hΨ) hi hf (fun y => (bA_le_ΨP _ _ _ _).trans (hΨ y))
      (fun y => (wGA_le_ΨP _ _ _).trans (hΨ y)) hSC)).congr fun y => by
    unfold stCSN; split_ifs <;> simp_all
theorem stCP1N_w {Fm : UFam} {par : Y → Fm.Par} (hpar : PL sz par encY Fm.encPar)
    (hw : ∀ y, Fm.w (par y) ≤ sz y) :
    PL sz (fun y => stCP1N (Fm.ops (par y)) (ρ y) (n y) (r y) (k y) (s y) (i y) (f y)) encY Fm.encR := by
  have hm : PL sz (fun y => 4 * cc (s y)) encY tNat := PL.natMul' (PL.const 4) (cc_w hn hr hk hΨ hs hsb)
  exact (PL.ite (PL.natLe' hn (hh_w hn hr hk hΨ hs hsb)) (apCP1N_w hpar hn hm hi hf hw)
    (asCP1N_w hρ (offS_w hn hr hk hΨ hs hoff) hn (hA_w hn hr hk hΨ hs hsb) (bA_w hn hr hk hΨ hs hsb)
      (asLA_w hn hr hk hΨ hs hsb) (agmL_w' hn hr hk hΨ) (BqP_w hn hr hk hΨ) (agmLevel_w' hn hr hk hΨ)
      (BzP_w hn hr hk hΨ) hi hf (fun y => (bA_le_ΨP _ _ _ _).trans (hΨ y))
      (fun y => (wGA_le_ΨP _ _ _).trans (hΨ y)) hSC hpar hm hw)).congr fun y => by
    unfold stCP1N; split_ifs <;> simp_all
end St
section Fin
variable (hoff : ∀ y, (nSt (k y) + 1) * (Nat.size (nSt (k y)) + 1) + Nat.size (offF (n y) (r y) (k y)) ≤ sz y)
include hoff
theorem offF_wB : PL sz (fun y => offF (n y) (r y) (k y)) encY tNat :=
  offS_w hn hr hk hΨ (nSt_w hn hr hk hΨ) hoff
include hp in
theorem finCSN_w : PL sz (fun y => finCSN (p y) (ρ y) (n y) (r y) (k y) (i y) (f y)) encY tNat :=
  (PL.ite (PL.natLe' hn (PL.const 2)) (apCSN_w hp hn hi hf)
    (asCSN_w hp hρ (offF_wB hn hr hk hΨ hρ hi hf hSC hoff) hn (PL.const 2) (PL.const 1)
      (asL_w hn hr hk hΨ (PL.const 2)) (agmL_w' hn hr hk hΨ) (BqP_w hn hr hk hΨ)
      (agmLevel_w' hn hr hk hΨ) (BzP_w hn hr hk hΨ) hi hf
      (fun y => le_trans (by unfold ΨP; omega) (hΨ y))
      (fun y => (wGA_le_ΨP _ _ _).trans (hΨ y)) hSC)).congr fun y => by
    unfold finCSN; split_ifs <;> simp_all
theorem finCP1N_w {Fm : UFam} {par : Y → Fm.Par} (hpar : PL sz par encY Fm.encPar)
    (hw : ∀ y, Fm.w (par y) ≤ sz y) :
    PL sz (fun y => finCP1N (Fm.ops (par y)) (ρ y) (n y) (r y) (k y) (i y) (f y)) encY Fm.encR :=
  (PL.ite (PL.natLe' hn (PL.const 2)) (apCP1N_w hpar hn (PL.const 0) hi hf hw)
    (asCP1N_w hρ (offF_wB hn hr hk hΨ hρ hi hf hSC hoff) hn (PL.const 2) (PL.const 1)
      (asL_w hn hr hk hΨ (PL.const 2)) (agmL_w' hn hr hk hΨ) (BqP_w hn hr hk hΨ)
      (agmLevel_w' hn hr hk hΨ) (BzP_w hn hr hk hΨ) hi hf
      (fun y => le_trans (by unfold ΨP; omega) (hΨ y))
      (fun y => (wGA_le_ΨP _ _ _).trans (hΨ y)) hSC hpar (PL.const 0) hw)).congr fun y => by
    unfold finCP1N; split_ifs <;> simp_all
end Fin
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
theorem tagsN_valid (n r k : ℕ) (ρ : List Bool) : ∀ a ∈ tagsN n r k ρ, gfValid (lvF n k) a := by
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  exact length_sl _ _ _
theorem stCP1N_valid (ρ : List Bool) (n r k s i : ℕ) (f : ℕ × ℕ) :
    gfValid (lvF n k) (stCP1N (gfOps (lvF n k)) ρ n r k s i f) := by
  rw [← stCP1N_val]; exact (stCP1N (fieldOps (SYN.G (lvF n k))) ρ n r k s i f).2
def gI (n r k s i : ℕ) : ℕ := (i - nSN n r k s) / d (lvF n k)
def gT (n r k s i : ℕ) : ℕ := (i - nSN n r k s) % d (lvF n k)
def BG (n r k p s : ℕ) : ℕ :=
  wZ p + SYN.Φq (r - 2) (qid r k - 2) + wG (lvF n k) + 4 * cc s + SYN.ΦF n r (qid r k) +
    ((n + 1) * (Nat.size n + 1) + n * (6 * d (lvF n k) + 1))
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k p s i : Y → ℕ} {ρ : Y → List Bool}
  {A : Y → List ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, ΨP (n y) (r y) (k y) ≤ sz y)
  (hp : PL sz p encY tNat) (hρ : PL sz ρ encY tBits) (hi : PL sz i encY tNat)
  (hA : PL sz A encY (encList tNat))
  (hSC : ∀ y, nSC (agmLevel (n y)) (BzP (n y) (r y) (k y)) ≤ sz y)
include hn hr hk hΨ hp hρ hi hA hSC
theorem stBlkGN_w (hs : PL sz s encY tNat) (hsb : ∀ y, s y ≤ sz y)
    (hoff : ∀ y, (s y + 1) * (Nat.size (s y) + 1) + Nat.size (offS (n y) (r y) (k y) (s y)) ≤ sz y)
    (hguard : ∀ y, ((A y).filter (· < n y)).length ≤ qid (r y) (k y))
    (hB : ∀ y, BG (n y) (r y) (k y) (p y) (s y) ≤ sz y) :
    PL sz (fun y => stBlkGN (n y) (r y) (k y) (p y) (ρ y) (s y) (i y) (A y)) encY tNat := by
  have hq := qid_w hn hr hk hΨ
  have hl := lvF_w hn hr hk hΨ
  have hd := dF_w hn hr hk hΨ
  have hnS := nSN_w hn hr hk hΨ hs hsb
  have hP : PL (fun z : Y × (ℕ × ℕ) => sz z.1) (fun z => z.1) (encPair encY (encPair tNat tNat)) encY :=
    pl1
  have hΨ' : ∀ z : Y × (ℕ × ℕ), ΨP (n z.1) (r z.1) (k z.1) ≤ sz z.1 := fun z => hΨ z.1
  have hcs := stCSN_w (n := fun z : Y × (ℕ × ℕ) => n z.1) (r := fun z => r z.1) (k := fun z => k z.1)
    (s := fun z => s z.1) (p := fun z => p z.1) (i := fun z => i z.1) (ρ := fun z => ρ z.1)
    (f := fun z => z.2)
    (hn := pull hP hn) (hr := pull hP hr) (hk := pull hP hk) (hΨ := hΨ') (hp := pull hP hp)
    (hρ := pull hP hρ) (hi := pull hP hi) (hf := pl2) (hSC := fun z => hSC z.1) (hs := pull hP hs)
    (hsb := fun z => hsb z.1) (hoff := fun z => hoff z.1)
  have hscal := gS2N_w (cs := fun y f => stCSN (p y) (ρ y) (n y) (r y) (k y) (s y) (i y) f)
    hp hr hq hcs hA fun y => by have := hB y; unfold BG at this; omega
  have hI : PL sz (fun y => gI (n y) (r y) (k y) (s y) (i y)) encY tNat :=
    (plDiv (PL.natSub' hi hnS) hd).congr fun _ => rfl
  have hT : PL sz (fun y => gT (n y) (r y) (k y) (s y) (i y)) encY tNat :=
    (plMod (PL.natSub' hi hnS) hd).congr fun _ => rfl
  have hI' : PL (fun z : Y × (ℕ × ℕ) => sz z.1) (fun z => gI (n z.1) (r z.1) (k z.1) (s z.1) (i z.1))
      (encPair encY (encPair tNat tNat)) tNat :=
    pull (g := fun z : Y × (ℕ × ℕ) => z.1) (f := fun y => gI (n y) (r y) (k y) (s y) (i y)) hP hI
  have hcp := stCP1N_w (Fm := gfFam) (par := fun z : Y × (ℕ × ℕ) => lvF (n z.1) (k z.1))
    (n := fun z : Y × (ℕ × ℕ) => n z.1) (r := fun z => r z.1) (k := fun z => k z.1)
    (s := fun z => s z.1) (i := fun z => gI (n z.1) (r z.1) (k z.1) (s z.1) (i z.1))
    (ρ := fun z => ρ z.1) (f := fun z => z.2)
    (hn := pull hP hn) (hr := pull hP hr) (hk := pull hP hk) (hΨ := hΨ')
    (hρ := pull hP hρ) (hi := hI') (hf := pl2) (hSC := fun z => hSC z.1) (hs := pull hP hs)
    (hsb := fun z => hsb z.1) (hoff := fun z => hoff z.1) (hpar := pull (g := fun z : Y × (ℕ × ℕ) => z.1) (f := fun y => lvF (n y) (k y)) hP hl)
    (hw := fun z => by have := hB z.1; unfold BG at this; show wG _ ≤ _; omega)
  have htl := tagsN_w hn hr hk hΨ hρ fun y => by have := hB y; unfold BG at this; omega
  have hc := cc_w hn hr hk hΨ hs hsb
  have hpay := gP2N_w (l := fun y => lvF (n y) (k y)) (q := fun y => qid (r y) (k y))
    (c := fun y => cc (s y)) (m := fun y => 4 * cc (s y))
    (cp1 := fun y f => stCP1N (gfOps (lvF (n y) (k y))) (ρ y) (n y) (r y) (k y) (s y)
      (gI (n y) (r y) (k y) (s y) (i y)) f)
    hl hn hr hq htl hc (PL.natMul' (PL.const 4) hc) hcp hI hT hA
    (fun y => tagsN_valid _ _ _ _) (fun y f => stCP1N_valid _ _ _ _ _ _ f) hguard
    fun y => by
      have h1 := hB y; unfold BG at h1
      have h2 := Nat.mod_lt (gI (n y) (r y) (k y) (s y) (i y)) (cc_pos (s y))
      omega
  exact (PL.ite (PL.natLt' hi hnS) hscal hpay).congr fun y => by
    unfold stBlkGN gI gT
    by_cases h : i y < nSN (n y) (r y) (k y) (s y) <;> simp [h]
theorem finBlkGN_w
    (hoff : ∀ y, (nSt (k y) + 1) * (Nat.size (nSt (k y)) + 1) + Nat.size (offF (n y) (r y) (k y)) ≤ sz y)
    (hB : ∀ y, wZ (p y) + SYN.Φq (r y - 2) (qid (r y) (k y) - 2) ≤ sz y) :
    PL sz (fun y => finBlkGN (n y) (r y) (k y) (p y) (ρ y) (i y) (A y)) encY tNat := by
  have hq := qid_w hn hr hk hΨ
  have hP : PL (fun z : Y × (ℕ × ℕ) => sz z.1) (fun z => z.1) (encPair encY (encPair tNat tNat)) encY :=
    pl1
  have hcs := finCSN_w (n := fun z : Y × (ℕ × ℕ) => n z.1) (r := fun z => r z.1) (k := fun z => k z.1)
    (p := fun z => p z.1) (i := fun z => i z.1) (ρ := fun z => ρ z.1) (f := fun z => z.2)
    (hn := pull hP hn) (hr := pull hP hr) (hk := pull hP hk) (hΨ := fun z => hΨ z.1) (hp := pull hP hp)
    (hρ := pull hP hρ) (hi := pull hP hi) (hf := pl2) (hSC := fun z => hSC z.1)
    (hoff := fun z => hoff z.1)
  have hscal := gS2N_w (cs := fun y f => finCSN (p y) (ρ y) (n y) (r y) (k y) (i y) f)
    hp hr hq hcs hA hB
  have hnS := nSF_w hn hr hk hΨ
  exact (PL.ite (PL.natLt' hi hnS) hscal (PL.const 0)).congr fun y => by
    rw [finBlkGN_eq]
    by_cases h : i y < nSF (n y) (r y) (k y) <;> simp [h]
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FC
abbrev encCDT : CDT ↪ List Bool :=
  encPair tNat (encPair tNat (encPair (encList tNat) (encPair (encList (eAR gfFam))
    (encPair (encList (eCR gfFam)) (encList eB)))))
abbrev YC : Type := (CDT × ℕ × ℕ × ℕ) × List ℕ × List (List ℕ)
abbrev encYC : YC ↪ List Bool :=
  encPair (encPair encCDT (encPair tNat (encPair tNat tNat))) (encPair (encList tNat) eDL)
def BR (n r k : ℕ) : ℕ :=
  ΨP n r k + (wG (lvF n k) * (12 * (Mpow k - 1) + 13) + 2 * d (lvF n k) +
    (4 * (Mpow k - 1) + 3) * ((4 * (Mpow k - 1) + 3).bits.length + 1)) +
  (n + 1) * (n.bits.length + 1) + (k + 1) * (k.bits.length + 1) +
  (min r n + 1) * (n.bits.length + 1) + wG (lvF n k) * ((min r n + 2) * (min r n + 2))
def lvY (y : YC) : ℕ := lvF y.1.2.1 y.1.2.2.2
def dY (y : YC) : ℕ := d (lvY y)
abbrev parY (y : YC) : ℕ := lvF y.1.2.1 y.1.2.2.2
abbrev fixY (y : YC) : CDT := fixV y.1.2.1 y.1.2.2.2 y.1.1
abbrev QC : Type := YC × List (List ℕ) × ℕ × ℕ
abbrev encQC : QC ↪ List Bool := encPair encYC (encPair eDL (encPair tNat tNat))
section Cert
variable {sz : YC → ℕ} (hB : ∀ y : YC, BR y.1.2.1 y.1.2.2.1 y.1.2.2.2 ≤ sz y)
include hB
theorem fixV_pl :
    PL sz (fun y : YC => fixV y.1.2.1 y.1.2.2.2 y.1.1) encYC encCDT := by
  have hn : PL sz (fun y : YC => y.1.2.1) encYC tNat := PL.fst' (PL.snd' pl1)
  have hr : PL sz (fun y : YC => y.1.2.2.1) encYC tNat := PL.fst' (PL.snd' (PL.snd' pl1))
  have hk : PL sz (fun y : YC => y.1.2.2.2) encYC tNat := PL.snd' (PL.snd' (PL.snd' pl1))
  have hΨ : ∀ y : YC, ΨP y.1.2.1 y.1.2.2.1 y.1.2.2.2 ≤ sz y := fun y => by
    have := hB y; unfold BR at this; omega
  have hl := lvF_w hn hr hk hΨ
  have hc : PL sz (fun y : YC => Mpow y.1.2.2.2 - 1) encYC tNat :=
    PL.natSub' (Mpow_w hn hr hk hΨ) (PL.const 1)
  have hdl : PL sz dY encYC tNat := dF_w hn hr hk hΨ
  have hcd : PL sz (fun y : YC => y.1.1) encYC encCDT := PL.fst' pl1
  have hdq : PL (fun q : YC × List Bool => sz q.1) (fun q => dY q.1)
      (encPair encYC eB) tNat := pull (f := dY) pl1 hdl
  have ht1 : PL sz (fun y : YC => y.1.1.2.2.2.2.2.all
      (fun a => decide (a.length = dY y))) encYC encBool :=
    PL.allW (t := fun y a => decide (a.length = dY y))
      (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hcd)))))
      (PL.natEq' (PL.length' pl2) hdq)
  have hdq2 : PL (fun q : (YC × CRecN) × List Bool => sz q.1.1)
      (fun q => dY q.1.1) (encPair (encPair encYC (eCR gfFam)) eB) tNat :=
    pull (f := dY) (g := fun q : (YC × CRecN) × List Bool => q.1.1) (PL.fst' pl1) hdl
  have hl2 : PL (fun q : YC × CRecN => sz q.1) (fun q => q.2.2.2) (encPair encYC (eCR gfFam))
      (encList eB) := PL.snd' (PL.snd' pl2)
  have hq2 : PL (fun q : (YC × CRecN) × List Bool => sz q.1.1)
      (fun q => decide (q.2.length = dY q.1.1)) (encPair (encPair encYC (eCR gfFam)) eB) encBool :=
    PL.natEq' (PL.length' (encA := encBool) pl2) hdq2
  have hi2 : PL (fun q : YC × CRecN => sz q.1) (fun q => q.2.2.2.all
      (fun a => decide (a.length = dY q.1))) (encPair encYC (eCR gfFam)) encBool :=
    PL.allW (t := fun q a => decide (a.length = dY q.1)) hl2 hq2
  have hl2' : PL sz (fun y : YC => y.1.1.2.2.2.2.1) encYC (encList (eCR gfFam)) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hcd))))
  have ht2 : PL sz (fun y : YC => y.1.1.2.2.2.2.1.all (fun cr => cr.2.2.all
      (fun a => decide (a.length = dY y)))) encYC encBool :=
    PL.allW (t := fun y cr => cr.2.2.all (fun a => decide (a.length = dY y))) hl2' hi2
  have hdq3 : PL (fun q : (YC × ARecN) × (List Bool × List Bool × List Bool) => sz q.1.1)
      (fun q => dY q.1.1) (encPair (encPair encYC (eAR gfFam)) (encPair eB (encPair eB eB))) tNat :=
    pull (f := dY) (g := fun q : (YC × ARecN) × (List Bool × List Bool × List Bool) => q.1.1)
      (PL.fst' pl1) hdl
  have hx3 : PL (fun q : (YC × ARecN) × (List Bool × List Bool × List Bool) => sz q.1.1)
      (fun q => decide (q.2.1.length = dY q.1.1) && decide (q.2.2.1.length = dY q.1.1) &&
        decide (q.2.2.2.length = dY q.1.1))
      (encPair (encPair encYC (eAR gfFam)) (encPair eB (encPair eB eB))) encBool :=
    PL.and' (PL.and' (PL.natEq' (PL.length' (encA := encBool) (PL.fst' pl2)) hdq3)
      (PL.natEq' (PL.length' (encA := encBool) (PL.fst' (PL.snd' pl2))) hdq3))
      (PL.natEq' (PL.length' (encA := encBool) (PL.snd' (PL.snd' pl2))) hdq3)
  have hl3 : PL (fun q : YC × ARecN => sz q.1) (fun q => q.2.2.2) (encPair encYC (eAR gfFam))
      (encList (encPair eB (encPair eB eB))) := PL.snd' (PL.snd' pl2)
  have hi3 : PL (fun q : YC × ARecN => sz q.1) (fun q => q.2.2.2.all (fun x =>
      decide (x.1.length = dY q.1) && decide (x.2.1.length = dY q.1) &&
        decide (x.2.2.length = dY q.1))) (encPair encYC (eAR gfFam)) encBool :=
    PL.allW (t := fun q x => decide (x.1.length = dY q.1) && decide (x.2.1.length = dY q.1) &&
        decide (x.2.2.length = dY q.1)) hl3 hx3
  have hl3' : PL sz (fun y : YC => y.1.1.2.2.2.1) encYC (encList (eAR gfFam)) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' hcd)))
  have ht3 : PL sz (fun y : YC => y.1.1.2.2.2.1.all (fun a => a.2.2.all (fun x =>
      decide (x.1.length = dY y) && decide (x.2.1.length = dY y) &&
        decide (x.2.2.length = dY y)))) encYC encBool :=
    PL.allW (t := fun y a => a.2.2.all (fun x =>
      decide (x.1.length = dY y) && decide (x.2.1.length = dY y) &&
        decide (x.2.2.length = dY y))) hl3' hi3
  have hv : PL sz (fun y : YC => VCD (lvF y.1.2.1 y.1.2.2.2, y.1.1.2)) encYC encBool :=
    (PL.and' (PL.and' ht1 ht2) ht3).congr fun y => by unfold VCD dY lvY; dsimp only
  have hcond := PL.and' (PL.and' (PL.natEq' (PL.fst' hcd) hl) (PL.natEq' (PL.fst' (PL.snd' hcd)) hc)) hv
  have hdef : PL sz (fun y : YC => ((lvF y.1.2.1 y.1.2.2.2, Mpow y.1.2.2.2 - 1, [], [], [], []) : CDT))
      encYC encCDT := hl.prod (hc.prod (PL.const _))
  exact (PL.ite hcond hcd hdef).congr fun y => rfl
theorem crdF_cert : CCert gfFam sz encYC parY (fun y : YC => crdN y.1.2.1 (fixY y)) := by
  have hn : PL sz (fun y : YC => y.1.2.1) encYC tNat := PL.fst' (PL.snd' pl1)
  have hr : PL sz (fun y : YC => y.1.2.2.1) encYC tNat := PL.fst' (PL.snd' (PL.snd' pl1))
  have hk : PL sz (fun y : YC => y.1.2.2.2) encYC tNat := PL.snd' (PL.snd' (PL.snd' pl1))
  have hΨ : ∀ y : YC, ΨP y.1.2.1 y.1.2.2.1 y.1.2.2.2 ≤ sz y := fun y => by
    have := hB y; unfold BR at this; omega
  have hl : PL sz parY encYC tNat := lvF_w hn hr hk hΨ
  have hf : PL sz fixY encYC encCDT := fixV_pl hB
  have hfl : PL sz (fun y : YC => (fixY y).1) encYC tNat := PL.fst' hf
  have hfc : PL sz (fun y : YC => (fixY y).2.1) encYC tNat := PL.fst' (PL.snd' hf)
  have hfP : PL sz (fun y : YC => (fixY y).2.2.1) encYC (encList tNat) :=
    PL.fst' (PL.snd' (PL.snd' hf))
  have hfA : PL sz (fun y : YC => (fixY y).2.2.2.1) encYC (encList (eAR gfFam)) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' hf)))
  have hfC : PL sz (fun y : YC => (fixY y).2.2.2.2.1) encYC (encList (eCR gfFam)) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hf))))
  have hft : PL sz (fun y : YC => (fixY y).2.2.2.2.2) encYC (encList eB) :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hf))))
  have hwl : ∀ y : YC, wG (fixY y).1 ≤ sz y := fun y => by
    rw [fixV_fst]; have := hB y; unfold BR at this
    have : wG (lvF y.1.2.1 y.1.2.2.2) ≤ wG (lvF y.1.2.1 y.1.2.2.2) * (12 * (Mpow y.1.2.2.2 - 1) + 13) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have qfl : PL (fun q : QC => sz q.1) (fun q => (fixY q.1).1) encQC tNat :=
    pull (f := fun y : YC => (fixY y).1) (g := fun q : QC => q.1) pl1 hfl
  have qn : PL (fun q : QC => sz q.1) (fun q => q.1.1.2.1) encQC tNat :=
    pull (f := fun y : YC => y.1.2.1) (g := fun q : QC => q.1) pl1 hn
  have qfc : PL (fun q : QC => sz q.1) (fun q => (fixY q.1).2.1) encQC tNat :=
    pull (f := fun y : YC => (fixY y).2.1) (g := fun q : QC => q.1) pl1 hfc
  have qft : PL (fun q : QC => sz q.1) (fun q => (fixY q.1).2.2.2.2.2) encQC (encList eB) :=
    pull (f := fun y : YC => (fixY y).2.2.2.2.2) (g := fun q : QC => q.1) pl1 hft
  have qfA : PL (fun q : QC => sz q.1) (fun q => (fixY q.1).2.2.2.1) encQC (encList (eAR gfFam)) :=
    pull (f := fun y : YC => (fixY y).2.2.2.1) (g := fun q : QC => q.1) pl1 hfA
  have qfC : PL (fun q : QC => sz q.1) (fun q => (fixY q.1).2.2.2.2.1) encQC
      (encList (eCR gfFam)) :=
    pull (f := fun y : YC => (fixY y).2.2.2.2.1) (g := fun q : QC => q.1) pl1 hfC
  have qD : PL (fun q : QC => sz q.1) (fun q => q.2.1) encQC eDL := PL.fst' pl2
  have qu : PL (fun q : QC => sz q.1) (fun q => q.2.2.1) encQC tNat := PL.fst' (PL.snd' pl2)
  have qv : PL (fun q : QC => sz q.1) (fun q => q.2.2.2) encQC tNat := PL.snd' (PL.snd' pl2)
  refine
    { hpar := hl
      P0 := hfP.congr fun y => rfl
      cnt := ?_
      link := ?_
      pole := ?_
      pt := ?_
      vlink := ?_
      vpole := ?_
      vpt := ?_
      hw := fun y => (hwl y).trans_eq' (by rw [fixV_fst]; rfl) }
  · have h := cntN_pl (α := List (List Bool × List Bool × List Bool)) (β := List (List Bool))
      (encα := encList (eT3 gfFam)) (encβ := gfFam.eL)
      (A := fun q : QC => (fixY q.1).2.2.2.1) (Cp := fun q : QC => (fixY q.1).2.2.2.2.1)
      (D := fun q : QC => q.2.1) (u := fun q : QC => q.2.2.1) (v := fun q : QC => q.2.2.2)
      qfA qfC qD qu qv
    exact h.congr fun q => rfl
  · have h := rLinkF_gf (trHyp gfFam) (l := fun q : QC => (fixY q.1).1) (n := fun q : QC => q.1.1.2.1)
      (c := fun q : QC => (fixY q.1).2.1) (t := fun q : QC => (fixY q.1).2.2.2.2.2)
      (A := fun q : QC => (fixY q.1).2.2.2.1) (Cp := fun q : QC => (fixY q.1).2.2.2.2.1)
      (D := fun q : QC => q.2.1) (u := fun q : QC => q.2.2.1) (v := fun q : QC => q.2.2.2)
      qfl qn qfc qft qfA qfC qD qu qv
      (fun q a ha => by
        rw [fixV_fst]; exact (fixV_valid q.1.1.2.1 q.1.1.2.2.2 q.1.1.1).1 a ha)
      (fun q cr hcr a ha => by
        rw [fixV_fst]; exact (fixV_valid q.1.1.2.1 q.1.1.2.2.2 q.1.1.1).2.1 cr hcr a ha)
      (fun q => by
        rw [fixV_fst, fixV_c]; have := hB q.1; unfold BR at this; omega)
    exact h.congr fun q => rfl
  · exact (eltN_pl (l := fun y : YC => (fixY y).1) hfl hwl).congr fun q => rfl
  · have he := eltN_pl (l := fun y : YC => (fixY y).1) hfl hwl
    have hidx : PL (fun q : YC × ℕ × ℕ × ℕ => sz q.1)
        (fun q => ptIdx q.1.1.2.1 q.2.1 q.2.2.1 q.2.2.2)
        (encPair encYC (encPair tNat (encPair tNat tNat))) tNat :=
      ptIdx_pl (pull (f := fun y : YC => y.1.2.1) (g := fun q : YC × ℕ × ℕ × ℕ => q.1) pl1 hn)
        (PL.fst' pl2) (PL.fst' (PL.snd' pl2)) (PL.snd' (PL.snd' pl2))
    exact PL.comp_le (sz' := fun q : YC × ℕ => sz q.1)
      (f := fun q : YC × ℕ => eltN (fixY q.1).1 q.2) he
      (g := fun q : YC × ℕ × ℕ × ℕ => (q.1, ptIdx q.1.1.2.1 q.2.1 q.2.2.1 q.2.2.2)) (pl1.prod hidx)
      (fun _ => le_rfl)
  · intro y D u v t ht
    have hv := fixV_valid y.1.2.1 y.1.2.2.2 y.1.1
    have hcl := gfOps_closed (fixY y).1
    have := rLinkF_valid hcl y.1.2.1 (fixY y).2.1 (d (fixY y).1) (d (fixY y).1) (gRootN (fixY y).1)
      (eltN (fixY y).1) (fixY y).2.2.2.2.2 (fixY y).2.2.2.1 (fixY y).2.2.2.2.1
      (fun a ha x hx => by
        unfold gfValid; rw [fixV_fst]; exact hv.2.2 a ha x hx) D u v t ht
    unfold gfValid at this
    rw [fixV_fst] at this
    exact this
  · intro y w
    show gfValid _ (eltN (fixY y).1 w)
    rw [fixV_fst]; exact eltN_valid _ _
  · intro y a b ℓ
    show gfValid _ (eltN (fixY y).1 _)
    rw [fixV_fst]; exact eltN_valid _ _
theorem csV_pl : PL sz (fun y : YC => csV y.1 y.2.1 y.2.2) encYC (encOption eNL) := by
  have hn : PL sz (fun y : YC => y.1.2.1) encYC tNat := PL.fst' (PL.snd' pl1)
  have hr : PL sz (fun y : YC => y.1.2.2.1) encYC tNat := PL.fst' (PL.snd' (PL.snd' pl1))
  have hk : PL sz (fun y : YC => y.1.2.2.2) encYC tNat := PL.snd' (PL.snd' (PL.snd' pl1))
  have hm : PL sz (fun y : YC => min y.1.2.2.1 y.1.2.1) encYC tNat :=
    (PL.ite (PL.natLe' hr hn) hr hn).congr fun y => by
      simp only [min_def, decide_eq_true_eq]
  have hcs : CSH gfFam sz encYC parY (fun y : YC => crdN y.1.2.1 (fixY y)) (RR.rrRaw gfFam)
      (fun y => y.1.2.1) (fun y => min y.1.2.2.1 y.1.2.1) (fun y => y.1.2.2.2) (fun y => y.2.1)
      (fun y => y.2.2) :=
    { hC := crdF_cert hB
      hrr := RR.rrCert gfFam
      hn := hn
      hr := hm
      hk := hk
      hP := PL.fst' pl2
      hD := PL.snd' pl2
      hΦn := fun y => by have := hB y; unfold BR at this; omega
      hΦk := fun y => by have := hB y; unfold BR at this; omega
      hΦr := fun y => by have := hB y; unfold BR at this; omega
      hΦw := fun y => by
        have := hB y; unfold BR at this
        show wG (lvF y.1.2.1 y.1.2.2.2) * ((min y.1.2.2.1 y.1.2.1 + 2) * (min y.1.2.2.1 y.1.2.1 + 2))
          ≤ sz y
        omega }
  have h := PL.rComplStepW hcs
  refine (PL.ite (PL.natLe' hr hn) h (PL.const none)).congr fun y => ?_
  unfold csV
  by_cases hle : y.1.2.2.1 ≤ y.1.2.1
  · simp only [hle, decide_true, if_true, min_eq_left hle]
    rfl
  · simp only [hle, decide_false]
    rfl
end Cert
theorem P0R_pl {s : CDT → ℕ} : PL s P0R encCDT (encList tNat) :=
  (PL.fst' (PL.snd' (PL.snd' PL.id))).congr fun _ => rfl
theorem cntR_pl {s : CDT × List (List ℕ) × ℕ × ℕ → ℕ} :
    PL s (fun q => cntR q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encCDT (encPair eDL (encPair tNat tNat))) tNat := by
  have h := cntN_pl (α := List (List Bool × List Bool × List Bool)) (β := List (List Bool))
    (encα := encList (eT3 gfFam)) (encβ := gfFam.eL)
    (A := fun q : CDT × List (List ℕ) × ℕ × ℕ => q.1.2.2.2.1)
    (Cp := fun q : CDT × List (List ℕ) × ℕ × ℕ => q.1.2.2.2.2.1)
    (D := fun q => q.2.1) (u := fun q => q.2.2.1) (v := fun q => q.2.2.2)
    (sz := s) (encIn := encPair encCDT (encPair eDL (encPair tNat tNat)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' pl1)))) (PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1)))))
    (PL.fst' pl2) (PL.fst' (PL.snd' pl2)) (PL.snd' (PL.snd' pl2))
  exact h.congr fun q => rfl
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
abbrev encRc {R : Type} (encP : List R ↪ List Bool) : RecN R ↪ List Bool :=
  encPair (encPair tNat tNat) (encPair tNat encP)
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem svN_w {p nS i : Y → ℕ} {vb : Y → List ℕ} (hp : PL sz p encY tNat) (hnS : PL sz nS encY tNat)
    (hvb : PL sz vb encY (encList tNat)) (hi : PL sz i encY tNat) :
    PL sz (fun y => svN (p y) (nS y) (vb y) (i y)) encY tNat :=
  (PL.ite (PL.natLt' hi hnS) (plMod (PL.ls₂ (K2.getD_ls 0) hvb hi) (plPm hp)) (PL.const 0)).congr
    fun y => by unfold svN; split_ifs <;> simp_all
theorem pvN_w {l nS nP M i : Y → ℕ} {vb : Y → List ℕ} (hl : PL sz l encY tNat)
    (hnS : PL sz nS encY tNat) (hnP : PL sz nP encY tNat) (hM : PL sz M encY tNat)
    (hvb : PL sz vb encY (encList tNat)) (hi : PL sz i encY tNat) (hw : ∀ y, wG (l y) ≤ sz y)
    (hr : ∀ y, (d (l y) + 1) * ((d (l y)).bits.length + 1) ≤ sz y) :
    PL sz (fun y => pvN (l y) (nS y) (nP y) (M y) (vb y) (i y)) encY eB := by
  have hd := plD hl hw
  have hrange := PL.range' hd hr
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY tNat) encY := pl1
  have hidx : PL S2 (fun q : Y × ℕ => nS q.1 + i q.1 * d (l q.1) + q.2) (encPair encY tNat) tNat :=
    PL.natAdd' (PL.natAdd' (hnS.comp_le hY fun _ => le_rfl)
      (PL.natMul' (hi.comp_le hY fun _ => le_rfl) (hd.comp_le hY fun _ => le_rfl))) pl2
  have hel : PL S2 (fun q : Y × ℕ => decide ((vb q.1).getD (nS q.1 + i q.1 * d (l q.1) + q.2) 0 % M q.1 ≠ 0))
      (encPair encY tNat) encBool :=
    (PL.not' (PL.natEq' (plMod (PL.ls₂ (K2.getD_ls 0) (hvb.comp_le hY fun _ => le_rfl) hidx)
      (hM.comp_le hY fun _ => le_rfl)) (PL.const 0))).congr fun q => by simp
  have hmap := PL.mapW (f := fun y t => decide ((vb y).getD (nS y + i y * d (l y) + t) 0 % M y ≠ 0))
    hrange hel ⟨3, fun y => by
      have := length_eB ((List.range (d (l y))).map
        (fun t => decide ((vb y).getD (nS y + i y * d (l y) + t) 0 % M y ≠ 0)))
      simp only [List.length_map, List.length_range] at this
      have := d_le_wG (l y); have := hw y
      show (eB _).length ≤ _
      omega⟩
  exact (PL.ite (PL.natLt' hi hnP) hmap (gfZero_pl.comp_le hl hw)).congr fun y => by
    unfold pvN; split_ifs <;> simp_all
section Er
variable {R : Type} {encP : List R ↪ List Bool}
theorem zmul_lt (p a b : ℕ) : (zOps p).mul a b < pm p := Nat.mod_lt _ (pm_pos p)
theorem erSN_w {p i : Y → ℕ} {sv : Y → ℕ → ℕ} {cS : Y → ℕ → ℕ × ℕ → ℕ} {recs : Y → List (RecN R)}
    (hp : PL sz p encY tNat) (hi : PL sz i encY tNat)
    (hsv : PL (fun q : Y × ℕ => sz q.1) (fun q => sv q.1 q.2) (encPair encY tNat) tNat)
    (hcS : PL (fun q : Y × ℕ × (ℕ × ℕ) => sz q.1) (fun q => cS q.1 q.2.1 q.2.2)
      (encPair encY (encPair tNat (encPair tNat tNat))) tNat)
    (hrecs : PL sz recs encY (encList (encRc encP))) (hw : ∀ y, wZ (p y) ≤ sz y) :
    PL sz (fun y => erSN (p y) (sv y) (cS y) (recs y) (i y)) encY tNat := by
  let S2 : Y × RecN R → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × RecN R => q.1) (encPair encY (encRc encP)) encY := pl1
  have hp2 : PL S2 (fun q : Y × RecN R => p q.1) (encPair encY (encRc encP)) tNat :=
    hp.comp_le hY fun _ => le_rfl
  have hc : PL S2 (fun q : Y × RecN R => cS q.1 (i q.1) q.2.1) (encPair encY (encRc encP)) tNat :=
    hcS.comp_le (g := fun q : Y × RecN R => (q.1, i q.1, q.2.1))
      (hY.prod ((hi.comp_le hY fun _ => le_rfl).prod (PL.fst' pl2))) fun _ => le_rfl
  have hv : PL S2 (fun q : Y × RecN R => q.2.2.1 % pm (p q.1)) (encPair encY (encRc encP)) tNat :=
    plMod (PL.fst' (PL.snd' pl2)) (plPm hp2)
  have hf : PL S2 (fun q : Y × RecN R => (zFam.ops (p q.1)).mul (cS q.1 (i q.1) q.2.1)
      (q.2.2.1 % pm (p q.1))) (encPair encY (encRc encP)) zFam.encR :=
    UFam.mulC (U := zFam) hp2 hc hv fun q => hw q.1
  have hsum := sumMapW (U := zFam) (par := p) (list := recs)
    (f := fun y c => (zFam.ops (p y)).mul (cS y (i y) c.1) (c.2.1 % pm (p y))) hp hrecs hf
    (fun y c _ => zmul_lt _ _ _) hw
  have hsvi : PL sz (fun y => sv y (i y)) encY tNat :=
    hsv.comp_le (g := fun y => (y, i y)) (PL.id.prod hi) fun _ => le_rfl
  exact (UFam.subC (U := zFam) hp hsvi hsum hw).congr fun y => rfl
theorem erPN_w {Fm : UFam} {par : Y → Fm.Par} {m i : Y → ℕ} {pv : Y → ℕ → Fm.R}
    {cP1 : Y → ℕ → ℕ × ℕ → Fm.R} {recs : Y → List (RecN Fm.R)}
    (hpar : PL sz par encY Fm.encPar) (hm : PL sz m encY tNat) (hi : PL sz i encY tNat)
    (hpv : PL (fun q : Y × ℕ => sz q.1) (fun q => pv q.1 q.2) (encPair encY tNat) Fm.encR)
    (hcP : PL (fun q : Y × ℕ × (ℕ × ℕ) => sz q.1) (fun q => cP1 q.1 q.2.1 q.2.2)
      (encPair encY (encPair tNat (encPair tNat tNat))) Fm.encR)
    (hrecs : PL sz recs encY (encList (encRc Fm.eL)))
    (hcv : ∀ y f, Fm.valid (par y) (cP1 y (i y) f))
    (hrv : ∀ y, ∀ c ∈ recs y, ∀ e ∈ c.2.2, Fm.valid (par y) e) (hw : ∀ y, Fm.w (par y) ≤ sz y) :
    PL sz (fun y => erPN (Fm.ops (par y)) (m y) (pv y) (cP1 y) (recs y) (i y)) encY Fm.encR := by
  let S2 : Y × RecN Fm.R → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × RecN Fm.R => q.1) (encPair encY (encRc Fm.eL)) encY := pl1
  have hpar2 : PL S2 (fun q : Y × RecN Fm.R => par q.1) (encPair encY (encRc Fm.eL)) Fm.encPar :=
    hpar.comp_le hY fun _ => le_rfl
  have hc : PL S2 (fun q : Y × RecN Fm.R => cP1 q.1 (i q.1) q.2.1) (encPair encY (encRc Fm.eL)) Fm.encR :=
    hcP.comp_le (g := fun q : Y × RecN Fm.R => (q.1, i q.1, q.2.1))
      (hY.prod ((hi.comp_le hY fun _ => le_rfl).prod (PL.fst' pl2))) fun _ => le_rfl
  have hg : PL S2 (fun q : Y × RecN Fm.R => q.2.2.2.getD (i q.1 % m q.1) (Fm.ops (par q.1)).zero)
      (encPair encY (encRc Fm.eL)) Fm.encR :=
    getDW (PL.snd' (PL.snd' pl2)) (plMod (hi.comp_le hY fun _ => le_rfl) (hm.comp_le hY fun _ => le_rfl))
      (UFam.zeroC hpar2 fun q => hw q.1)
  have hf : PL S2 (fun q : Y × RecN Fm.R => (Fm.ops (par q.1)).mul (cP1 q.1 (i q.1) q.2.1)
      (q.2.2.2.getD (i q.1 % m q.1) (Fm.ops (par q.1)).zero)) (encPair encY (encRc Fm.eL)) Fm.encR :=
    UFam.mulC hpar2 hc hg fun q => hw q.1
  have hsum := sumMapW (U := Fm) (par := par) (list := recs)
    (f := fun y c => (Fm.ops (par y)).mul (cP1 y (i y) c.1) (c.2.2.getD (i y % m y) (Fm.ops (par y)).zero))
    hpar hrecs hf (fun y c hc' => (Fm.closed _).mul _ _ (hcv y c.1)
      (getD_valid (Fm.closed _) _ (hrv y c hc') _ _ (Fm.closed _).zero)) hw
  have hpvi : PL sz (fun y => pv y (i y)) encY Fm.encR :=
    hpv.comp_le (g := fun y => (y, i y)) (PL.id.prod hi) fun _ => le_rfl
  exact (UFam.subC hpar hpvi hsum hw).congr fun y => rfl
end Er
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encList_le length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
def lvB (L E : ℕ) : ℕ := (L + 1) * (L.bits.length + 1) + L * (2 * E + 1)
def lvE (L E : ℕ) : ℕ := L * (2 * E + 1)
theorem mapRange_len {B : Type} (encB : B ↪ List Bool) (L E : ℕ) (F : ℕ → B)
    (hE : ∀ j, (encB (F j)).length ≤ E) : ((encList encB) ((List.range L).map F)).length ≤ lvE L E := by
  have := length_encList_le encB ((List.range L).map F) (b := E) (by
    intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact hE j)
  simp only [List.length_map, List.length_range] at this
  exact this
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem mapRangeW {B : Type} {encB : B ↪ List Bool} {L E : Y → ℕ} {F : Y → ℕ → B}
    (hL : PL sz L encY tNat)
    (hF : PL (fun q : Y × ℕ => sz q.1) (fun q => F q.1 q.2) (encPair encY tNat) encB)
    (hE : ∀ y j, (encB (F y j)).length ≤ E y) (hsz : ∀ y, lvB (L y) (E y) ≤ sz y) :
    PL sz (fun y => (List.range (L y)).map (F y)) encY (encList encB) :=
  PL.mapW (PL.range' hL fun y => by have := hsz y; unfold lvB at this; omega) hF
    ⟨1, fun y => by
      have := mapRange_len encB (L y) (E y) (F y) (hE y)
      have := hsz y; unfold lvB lvE at *; omega⟩
def rdB (L1 L2 L3 E : ℕ) : ℕ := lvB L1 (lvE L2 (lvE L3 E)) + lvB L2 (lvE L3 E) + lvB L3 E
def rdB4 (L1 L2 L3 L4 E : ℕ) : ℕ := rdB L1 L2 L3 (lvE L4 E) + lvB L4 E
theorem length_encT3_le (x : T3) (A : ℕ) (h1 : (tNat x.1).length ≤ A) (h2 : (tNat x.2.1).length ≤ A)
    (h3 : (tNat x.2.2).length ≤ A) : (encT3 x).length ≤ 5 * A + 2 := by
  simp only [encT3, length_encPair] at *
  omega
def rrRow (aN : ℕ → ℕ) (n Lg Bq la g a φ ρ : ℕ) : List T3 :=
  (List.range (d la + 1)).map fun j =>
    (aN (ixS n Lg Bq la g a φ ρ j 0), aN (ixS n Lg Bq la g a φ ρ j 1), aN (ixS n Lg Bq la g a φ ρ j 2))
def rrRep (aN : ℕ → ℕ) (n Lg Bq la g a φ : ℕ) : List (List T3) :=
  (List.range Bq).map (rrRow aN n Lg Bq la g a φ)
theorem readRegsN_eq (aN : ℕ → ℕ) (n Lg Bq la g a : ℕ) :
    readRegsN aN n Lg Bq la g a = (List.range Lg).map (rrRep aN n Lg Bq la g a) := rfl
theorem readRegsN_w {aN : Y → ℕ → ℕ} {n Lg Bq la g a A : Y → ℕ}
    (haN : PL (fun q : Y × ℕ => sz q.1) (fun q => aN q.1 q.2) (encPair encY tNat) tNat)
    (hn : PL sz n encY tNat) (hLg : PL sz Lg encY tNat) (hBq : PL sz Bq encY tNat)
    (hla : PL sz la encY tNat) (hg : PL sz g encY tNat) (ha : PL sz a encY tNat)
    (hlaw : ∀ y, wG (la y) ≤ sz y) (hA : ∀ y j, (tNat (aN y j)).length ≤ A y)
    (hsz : ∀ y, rdB (Lg y) (Bq y) (d (la y) + 1) (5 * A y + 2) ≤ sz y) :
    PL sz (fun y => readRegsN (aN y) (n y) (Lg y) (Bq y) (la y) (g y) (a y)) encY encRegs := by
  let Z := ((Y × ℕ) × ℕ) × ℕ
  let eZ : Z ↪ List Bool := encPair (encPair (encPair encY tNat) tNat) tNat
  let sZ : Z → ℕ := fun q => sz q.1.1.1
  have hYZ : PL sZ (fun q : Z => q.1.1.1) eZ encY := PL.fst' (PL.fst' pl1)
  have lift : ∀ {u : Y → ℕ}, PL sz u encY tNat → PL sZ (fun q : Z => u q.1.1.1) eZ tNat :=
    fun hu => hu.comp_le hYZ fun _ => le_rfl
  have hD : PL sZ (fun q : Z => d (la q.1.1.1) + 1) eZ tNat :=
    PL.natAdd' (lift (plD hla hlaw)) (PL.const 1)
  have hR : PL sZ (fun q : Z => ixR (n q.1.1.1) (Lg q.1.1.1) (Bq q.1.1.1) (la q.1.1.1) (g q.1.1.1)
      (a q.1.1.1) q.1.1.2 q.1.2 q.2) eZ tNat :=
    (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (PL.natAdd'
      (PL.natMul' (lift hg) (lift hn)) (lift ha)) (lift hLg)) (PL.snd' (PL.fst' pl1))) (lift hBq))
      (PL.snd' pl1)) hD) pl2).congr fun _ => rfl
  have hent : ∀ t : ℕ, PL sZ (fun q : Z => aN q.1.1.1 (ixS (n q.1.1.1) (Lg q.1.1.1) (Bq q.1.1.1)
      (la q.1.1.1) (g q.1.1.1) (a q.1.1.1) q.1.1.2 q.1.2 q.2 t)) eZ tNat := fun t =>
    haN.comp_le (g := fun q : Z => (q.1.1.1, ixS (n q.1.1.1) (Lg q.1.1.1) (Bq q.1.1.1)
      (la q.1.1.1) (g q.1.1.1) (a q.1.1.1) q.1.1.2 q.1.2 q.2 t))
      (hYZ.prod ((PL.natAdd' (PL.natMul' hR (PL.const 3)) (PL.const t)).congr fun _ => rfl))
      fun _ => le_rfl
  have hE3 : ∀ y φ ρ j, (encT3 ((aN y (ixS (n y) (Lg y) (Bq y) (la y) (g y) (a y) φ ρ j 0),
      aN y (ixS (n y) (Lg y) (Bq y) (la y) (g y) (a y) φ ρ j 1),
      aN y (ixS (n y) (Lg y) (Bq y) (la y) (g y) (a y) φ ρ j 2)) : T3)).length ≤ 5 * A y + 2 :=
    fun y φ ρ j => length_encT3_le _ _ (hA _ _) (hA _ _) (hA _ _)
  have hE2 : ∀ y φ ρ, ((encList encT3) (rrRow (aN y) (n y) (Lg y) (Bq y) (la y) (g y) (a y) φ ρ)).length ≤
      lvE (d (la y) + 1) (5 * A y + 2) := fun y φ ρ => mapRange_len encT3 _ _ _ fun j => hE3 y φ ρ j
  have hE1 : ∀ y φ, ((encList (encList encT3)) (rrRep (aN y) (n y) (Lg y) (Bq y) (la y) (g y) (a y) φ)).length ≤
      lvE (Bq y) (lvE (d (la y) + 1) (5 * A y + 2)) := fun y φ =>
    mapRange_len (encList encT3) _ _ _ fun ρ => hE2 y φ ρ
  have h3 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => rrRow (aN q.1.1) (n q.1.1) (Lg q.1.1) (Bq q.1.1) (la q.1.1) (g q.1.1) (a q.1.1) q.1.2 q.2)
      (encPair (encPair encY tNat) tNat) (encList encT3) :=
    (mapRangeW (sz := fun q : (Y × ℕ) × ℕ => sz q.1.1) (encB := encT3)
      (L := fun q => d (la q.1.1) + 1) (E := fun q => 5 * A q.1.1 + 2)
      (F := fun q j => ((aN q.1.1 (ixS (n q.1.1) (Lg q.1.1) (Bq q.1.1) (la q.1.1) (g q.1.1) (a q.1.1)
        q.1.2 q.2 j 0), aN q.1.1 (ixS (n q.1.1) (Lg q.1.1) (Bq q.1.1) (la q.1.1) (g q.1.1) (a q.1.1)
        q.1.2 q.2 j 1), aN q.1.1 (ixS (n q.1.1) (Lg q.1.1) (Bq q.1.1) (la q.1.1) (g q.1.1) (a q.1.1)
        q.1.2 q.2 j 2)) : T3))
      (PL.natAdd' ((plD hla hlaw).comp_le (PL.fst' pl1) fun _ => le_rfl) (PL.const 1))
      ((hent 0).prod ((hent 1).prod (hent 2)))
      (fun q j => hE3 _ _ _ _)
      (fun q => by have := hsz q.1.1; unfold rdB at this; omega)).congr fun _ => rfl
  have h2 : PL (fun q : Y × ℕ => sz q.1)
      (fun q => rrRep (aN q.1) (n q.1) (Lg q.1) (Bq q.1) (la q.1) (g q.1) (a q.1) q.2)
      (encPair encY tNat) (encList (encList encT3)) :=
    (mapRangeW (sz := fun q : Y × ℕ => sz q.1) (encB := encList encT3) (L := fun q => Bq q.1)
      (E := fun q => lvE (d (la q.1) + 1) (5 * A q.1 + 2))
      (F := fun q ρ => rrRow (aN q.1) (n q.1) (Lg q.1) (Bq q.1) (la q.1) (g q.1) (a q.1) q.2 ρ)
      (hBq.comp_le pl1 fun _ => le_rfl) h3 (fun q ρ => hE2 _ _ _)
      (fun q => by have := hsz q.1; unfold rdB at this; omega)).congr fun _ => rfl
  exact (mapRangeW (encB := encList (encList encT3)) (L := Lg)
    (E := fun y => lvE (Bq y) (lvE (d (la y) + 1) (5 * A y + 2)))
    (F := fun y φ => rrRep (aN y) (n y) (Lg y) (Bq y) (la y) (g y) (a y) φ) hLg h2
    (fun y φ => hE1 _ _) (fun y => by have := hsz y; unfold rdB at this; omega)).congr fun _ => rfl
def prRow {R : Type} (bN : ℕ → R) (n m Lg Bq la g a φ ρ j : ℕ) : List R :=
  (List.range m).map fun t => bN (ixP n m Lg Bq la g a φ ρ j t)
def prLev {R : Type} (bN : ℕ → R) (n m Lg Bq la g a φ ρ : ℕ) : List (List R) :=
  (List.range (d la + 1)).map (prRow bN n m Lg Bq la g a φ ρ)
def prRep {R : Type} (bN : ℕ → R) (n m Lg Bq la g a φ : ℕ) : List (List (List R)) :=
  (List.range Bq).map (prLev bN n m Lg Bq la g a φ)
theorem readPRegsN_w {Fm : UFam} {bN : Y → ℕ → Fm.R} {n m Lg Bq la g a W : Y → ℕ}
    (hbN : PL (fun q : Y × ℕ => sz q.1) (fun q => bN q.1 q.2) (encPair encY tNat) Fm.encR)
    (hn : PL sz n encY tNat) (hm : PL sz m encY tNat) (hLg : PL sz Lg encY tNat)
    (hBq : PL sz Bq encY tNat) (hla : PL sz la encY tNat) (hg : PL sz g encY tNat)
    (ha : PL sz a encY tNat) (hlaw : ∀ y, wG (la y) ≤ sz y)
    (hW : ∀ y j, (Fm.encR (bN y j)).length ≤ W y)
    (hsz : ∀ y, rdB4 (Lg y) (Bq y) (d (la y) + 1) (m y) (W y) ≤ sz y) :
    PL sz (fun y => readPRegsN (bN y) (n y) (m y) (Lg y) (Bq y) (la y) (g y) (a y)) encY (encPR Fm) := by
  let Z := (((Y × ℕ) × ℕ) × ℕ) × ℕ
  let eZ : Z ↪ List Bool := encPair (encPair (encPair (encPair encY tNat) tNat) tNat) tNat
  let sZ : Z → ℕ := fun q => sz q.1.1.1.1
  have hYZ : PL sZ (fun q : Z => q.1.1.1.1) eZ encY := PL.fst' (PL.fst' (PL.fst' pl1))
  have lift : ∀ {u : Y → ℕ}, PL sz u encY tNat → PL sZ (fun q : Z => u q.1.1.1.1) eZ tNat :=
    fun hu => hu.comp_le hYZ fun _ => le_rfl
  have hD : PL sZ (fun q : Z => d (la q.1.1.1.1) + 1) eZ tNat :=
    PL.natAdd' (lift (plD hla hlaw)) (PL.const 1)
  have hR : PL sZ (fun q : Z => ixR (n q.1.1.1.1) (Lg q.1.1.1.1) (Bq q.1.1.1.1) (la q.1.1.1.1)
      (g q.1.1.1.1) (a q.1.1.1.1) q.1.1.1.2 q.1.1.2 q.1.2) eZ tNat :=
    (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (PL.natAdd'
      (PL.natMul' (lift hg) (lift hn)) (lift ha)) (lift hLg)) (PL.snd' (PL.fst' (PL.fst' pl1))))
      (lift hBq)) (PL.snd' (PL.fst' pl1))) hD) (PL.snd' pl1)).congr fun _ => rfl
  have hent : PL sZ (fun q : Z => bN q.1.1.1.1 (ixP (n q.1.1.1.1) (m q.1.1.1.1) (Lg q.1.1.1.1)
      (Bq q.1.1.1.1) (la q.1.1.1.1) (g q.1.1.1.1) (a q.1.1.1.1) q.1.1.1.2 q.1.1.2 q.1.2 q.2)) eZ
      Fm.encR :=
    hbN.comp_le (hYZ.prod ((PL.natAdd' (PL.natMul' hR (lift hm)) pl2).congr fun _ => rfl))
      fun _ => le_rfl
  have hE3 : ∀ y φ ρ j, (Fm.eL (prRow (bN y) (n y) (m y) (Lg y) (Bq y) (la y) (g y) (a y) φ ρ j)).length ≤
      lvE (m y) (W y) := fun y φ ρ j => mapRange_len Fm.encR _ _ _ fun t => hW _ _
  have hE2 : ∀ y φ ρ, ((encList Fm.eL) (prLev (bN y) (n y) (m y) (Lg y) (Bq y) (la y) (g y) (a y) φ ρ)).length ≤
      lvE (d (la y) + 1) (lvE (m y) (W y)) := fun y φ ρ => mapRange_len Fm.eL _ _ _ fun j => hE3 y φ ρ j
  have hE1 : ∀ y φ, ((encList (encList Fm.eL)) (prRep (bN y) (n y) (m y) (Lg y) (Bq y) (la y) (g y) (a y) φ)).length ≤
      lvE (Bq y) (lvE (d (la y) + 1) (lvE (m y) (W y))) := fun y φ =>
    mapRange_len (encList Fm.eL) _ _ _ fun ρ => hE2 y φ ρ
  have h4 : PL (fun q : ((Y × ℕ) × ℕ) × ℕ => sz q.1.1.1)
      (fun q => prRow (bN q.1.1.1) (n q.1.1.1) (m q.1.1.1) (Lg q.1.1.1) (Bq q.1.1.1) (la q.1.1.1)
        (g q.1.1.1) (a q.1.1.1) q.1.1.2 q.1.2 q.2) (encPair (encPair (encPair encY tNat) tNat) tNat) Fm.eL :=
    (mapRangeW (sz := fun q : ((Y × ℕ) × ℕ) × ℕ => sz q.1.1.1) (encB := Fm.encR) (L := fun q => m q.1.1.1)
      (E := fun q => W q.1.1.1)
      (F := fun q t => bN q.1.1.1 (ixP (n q.1.1.1) (m q.1.1.1) (Lg q.1.1.1) (Bq q.1.1.1) (la q.1.1.1)
        (g q.1.1.1) (a q.1.1.1) q.1.1.2 q.1.2 q.2 t))
      (hm.comp_le (PL.fst' (PL.fst' pl1)) fun _ => le_rfl) hent (fun q j => hW _ _)
      (fun q => by have := hsz q.1.1.1; unfold rdB4 at this; omega)).congr fun _ => rfl
  have h3 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => prLev (bN q.1.1) (n q.1.1) (m q.1.1) (Lg q.1.1) (Bq q.1.1) (la q.1.1) (g q.1.1)
        (a q.1.1) q.1.2 q.2) (encPair (encPair encY tNat) tNat) (encList Fm.eL) :=
    (mapRangeW (sz := fun q : (Y × ℕ) × ℕ => sz q.1.1) (encB := Fm.eL)
      (L := fun q => d (la q.1.1) + 1) (E := fun q => lvE (m q.1.1) (W q.1.1))
      (F := fun q j => prRow (bN q.1.1) (n q.1.1) (m q.1.1) (Lg q.1.1) (Bq q.1.1) (la q.1.1) (g q.1.1)
        (a q.1.1) q.1.2 q.2 j)
      (PL.natAdd' ((plD hla hlaw).comp_le (PL.fst' pl1) fun _ => le_rfl) (PL.const 1)) h4
      (fun q j => hE3 _ _ _ _)
      (fun q => by have := hsz q.1.1; unfold rdB4 rdB at this; omega)).congr fun _ => rfl
  have h2 : PL (fun q : Y × ℕ => sz q.1)
      (fun q => prRep (bN q.1) (n q.1) (m q.1) (Lg q.1) (Bq q.1) (la q.1) (g q.1) (a q.1) q.2)
      (encPair encY tNat) (encList (encList Fm.eL)) :=
    (mapRangeW (sz := fun q : Y × ℕ => sz q.1) (encB := encList Fm.eL) (L := fun q => Bq q.1)
      (E := fun q => lvE (d (la q.1) + 1) (lvE (m q.1) (W q.1)))
      (F := fun q ρ => prLev (bN q.1) (n q.1) (m q.1) (Lg q.1) (Bq q.1) (la q.1) (g q.1) (a q.1) q.2 ρ)
      (hBq.comp_le pl1 fun _ => le_rfl) h3 (fun q ρ => hE2 _ _ _)
      (fun q => by have := hsz q.1; unfold rdB4 rdB at this; omega)).congr fun _ => rfl
  exact (mapRangeW (encB := encList (encList Fm.eL)) (L := Lg)
    (E := fun y => lvE (Bq y) (lvE (d (la y) + 1) (lvE (m y) (W y))))
    (F := fun y φ => prRep (bN y) (n y) (m y) (Lg y) (Bq y) (la y) (g y) (a y) φ) hLg h2
    (fun y φ => hE1 _ _) (fun y => by have := hsz y; unfold rdB4 rdB at this; omega)).congr fun _ => rfl
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encList_le length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
theorem range_mul_map (n : ℕ) (hn : 0 < n) : ∀ k : ℕ,
    (List.range (k * n)).map (fun x => (x / n, x % n)) =
      (List.range k).flatMap (fun u => (List.range n).map (fun v => (u, v)))
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, range_mul_map n hn k, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hv' : v < n := List.mem_range.1 hv
    simp only [Function.comp_apply, Prod.mk.injEq]
    exact ⟨div_of_mul_add hv', by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv']⟩
theorem filterMap_lt_eq (u : ℕ) (l : List ℕ) :
    l.filterMap (fun v => if u < v then some (u, v) else none) =
      (l.map (fun v => (u, v))).filter (fun f => decide (f.1 < f.2)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases h : u < v
    · simp [List.filterMap_cons, h, ih]
    · simp [List.filterMap_cons, h, ih]
theorem pairsL_eq (n : ℕ) :
    pairsL n = ((List.range (n * n)).filter (fun x => decide (x / n < x % n))).map
      (fun x => (x / n, x % n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pairsL]
  rw [show ((List.range (n * n)).filter (fun x => decide (x / n < x % n))).map (fun x => (x / n, x % n)) =
      ((List.range (n * n)).map (fun x => (x / n, x % n))).filter (fun f => decide (f.1 < f.2)) from by
    rw [List.filter_map]; rfl, range_mul_map n hn n, List.filter_flatMap]
  unfold pairsL
  congr 1
  funext u
  exact filterMap_lt_eq u _
theorem filter_filterMap_ite {β : Type} (P : ℕ → Bool) (c : ℕ → Prop) [DecidablePred c] (G : ℕ → β)
    (l : List ℕ) :
    (l.filter P).filterMap (fun x => if c x then none else some (G x)) =
      (l.filter (fun x => P x && !decide (c x))).map G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hP : P a = true
    · by_cases hc : c a
      · simp [List.filter_cons, hP, hc, ih]
      · simp [List.filter_cons, hP, hc, ih]
    · simp [List.filter_cons, hP, ih]
theorem apDecN_eq {R : Type} (n m : ℕ) (aN : ℕ → ℕ) (bN : ℕ → R) :
    apDecN n m aN bN = ((List.range (n * n)).filter
      (fun x => decide (x / n < x % n) && !decide (aN x = 0))).map
      (fun x => ((x / n, x % n), aN x, (List.range m).map (fun j => bN (x * m + j)))) := by
  unfold apDecN
  rw [pairsL_eq, List.filterMap_map]
  have e : ∀ x : ℕ, pIdx n (x / n, x % n) = x := fun x => by unfold pIdx; exact Nat.div_add_mod' x n
  simp only [Function.comp_apply, e]
  exact filter_filterMap_ite _ (fun x => aN x = 0) _ _
open Turing.MultiTapeTM in
theorem len_encList_sublist_b {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [encList_cons, length_frame, List.length_append] at *; omega
  | cons_cons a _ ih => simp only [encList_cons, length_frame, List.length_append] at *; omega
theorem foldl_dedup_sublist {α : Type} : ∀ (L acc : List ((ℕ × ℕ) × α)),
    (L.foldl (fun acc o => if acc.any (fun o' => o'.1 == o.1) then acc else acc ++ [o]) acc).Sublist
      (acc ++ L)
  | [], acc => by simp
  | o :: L, acc => by
    rw [List.foldl_cons]
    refine (foldl_dedup_sublist L _).trans ?_
    split_ifs
    · exact List.Sublist.append_left (List.sublist_cons_self o L) acc
    · simp
theorem dedupK_sublist {α : Type} (L : List ((ℕ × ℕ) × α)) : (dedupK L).Sublist L := by
  have := foldl_dedup_sublist L []
  unfold dedupK
  simpa using this
section W
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
def apErec (n A m W : ℕ) : ℕ := 6 * (n.bits.length + 1) + 2 * A + 4 + lvE m W
theorem apDecN_w {Fm : UFam} {n m A W : Y → ℕ} {aN : Y → ℕ → ℕ} {bN : Y → ℕ → Fm.R}
    (hn : PL sz n encY tNat) (hm : PL sz m encY tNat)
    (haN : PL (fun q : Y × ℕ => sz q.1) (fun q => aN q.1 q.2) (encPair encY tNat) tNat)
    (hbN : PL (fun q : Y × ℕ => sz q.1) (fun q => bN q.1 q.2) (encPair encY tNat) Fm.encR)
    (hA : ∀ y j, (tNat (aN y j)).length ≤ A y) (hW : ∀ y j, (Fm.encR (bN y j)).length ≤ W y)
    (hsz : ∀ y, lvB (n y * n y) (apErec (n y) (A y) (m y) (W y)) + lvB (m y) (W y) ≤ sz y) :
    PL sz (fun y => apDecN (n y) (m y) (aN y) (bN y)) encY (encList (encRc Fm.eL)) := by
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY tNat) encY := pl1
  have lift : ∀ {u : Y → ℕ}, PL sz u encY tNat → PL S2 (fun q : Y × ℕ => u q.1) (encPair encY tNat) tNat :=
    fun hu => hu.comp_le hY fun _ => le_rfl
  have hrange := PL.range' (PL.natMul' hn hn) fun y => by have := hsz y; unfold lvB at this; omega
  have htest : PL S2 (fun q : Y × ℕ => decide (q.2 / n q.1 < q.2 % n q.1) && !decide (aN q.1 q.2 = 0))
      (encPair encY tNat) encBool :=
    PL.and' (PL.natLt' (plDiv pl2 (lift hn)) (plMod pl2 (lift hn)))
      (PL.not' (PL.natEq' haN (PL.const 0)))
  have hfil := PL.filterW (t := fun y x => decide (x / n y < x % n y) && !decide (aN y x = 0)) hrange htest
  have hpay : PL S2 (fun q : Y × ℕ => (List.range (m q.1)).map (fun j => bN q.1 (q.2 * m q.1 + j)))
      (encPair encY tNat) Fm.eL :=
    mapRangeW (sz := S2) (encB := Fm.encR) (L := fun q => m q.1) (E := fun q => W q.1)
      (F := fun q j => bN q.1 (q.2 * m q.1 + j)) (lift hm)
      (hbN.comp_le (g := fun q' : (Y × ℕ) × ℕ => (q'.1.1, q'.1.2 * m q'.1.1 + q'.2))
        ((PL.fst' pl1).prod (PL.natAdd' (PL.natMul' (PL.snd' pl1)
          (hm.comp_le (PL.fst' pl1) fun _ => le_rfl)) pl2)) fun _ => le_rfl)
      (fun q j => hW _ _) (fun q => by have := hsz q.1; show _ ≤ sz q.1; unfold lvB at this ⊢; omega)
  have hrec : PL S2 (fun q : Y × ℕ => (((q.2 / n q.1, q.2 % n q.1), aN q.1 q.2,
      (List.range (m q.1)).map (fun j => bN q.1 (q.2 * m q.1 + j))) : RecN Fm.R))
      (encPair encY tNat) (encRc Fm.eL) :=
    ((plDiv pl2 (lift hn)).prod (plMod pl2 (lift hn))).prod (haN.prod hpay)
  refine (PL.mapW hfil hrec ⟨1, fun y => ?_⟩).congr fun y => (apDecN_eq _ _ _ _).symm
  have hE : ∀ x ∈ (List.range (n y * n y)).filter
      (fun x => decide (x / n y < x % n y) && !decide (aN y x = 0)),
      ((encRc Fm.eL) (((x / n y, x % n y), aN y x,
        (List.range (m y)).map (fun j => bN y (x * m y + j))) : RecN Fm.R)).length ≤
        apErec (n y) (A y) (m y) (W y) := by
    intro x hx
    have hx' : x < n y * n y := List.mem_range.1 (List.mem_filter.1 hx).1
    have hnp : 0 < n y := by rcases Nat.eq_zero_or_pos (n y) with h | h <;> simp_all
    have h1 : (tNat (x / n y)).length ≤ (n y).bits.length := by
      show (Nat.bits _).length ≤ _; exact length_bits_le_of_le (Nat.div_le_of_le_mul (by nlinarith))
    have h2 : (tNat (x % n y)).length ≤ (n y).bits.length := by
      show (Nat.bits _).length ≤ _; exact length_bits_le_of_le (Nat.mod_lt _ hnp).le
    have h3 := hA y x
    have h4 := mapRange_len Fm.encR (m y) (W y) (fun j => bN y (x * m y + j)) fun j => hW _ _
    simp only [encRc, length_encPair, apErec, UFam.eL] at *
    omega
  have := length_encList_le (encRc Fm.eL) (b := apErec (n y) (A y) (m y) (W y))
    (l := ((List.range (n y * n y)).filter
      (fun x => decide (x / n y < x % n y) && !decide (aN y x = 0))).map
      (fun x => ((x / n y, x % n y), aN y x, (List.range (m y)).map (fun j => bN y (x * m y + j)))))
    (by intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact hE x hx)
  have hl : (((List.range (n y * n y)).filter
      (fun x => decide (x / n y < x % n y) && !decide (aN y x = 0))).map
      (fun x => (((x / n y, x % n y), aN y x, (List.range (m y)).map (fun j => bN y (x * m y + j))) :
        RecN Fm.R))).length ≤ n y * n y := by
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have := Nat.mul_le_mul_right (2 * apErec (n y) (A y) (m y) (W y) + 1) hl
  have := hsz y
  unfold lvB at *
  nlinarith
theorem foldl_append_eq_b {B : Type} (F : ℕ → List B) : ∀ (l : List ℕ) (acc : List B),
    l.foldl (fun acc j => acc ++ F j) acc = acc ++ l.flatMap F
  | [], acc => by simp
  | j :: l, acc => by rw [List.foldl_cons, foldl_append_eq_b F l]; simp
theorem flatMapW {B : Type} {encB : B ↪ List Bool} {L : Y → ℕ} {F : Y → ℕ → List B}
    (hL : PL sz L encY tNat)
    (hF : PL (fun q : Y × ℕ => sz q.1) (fun q => F q.1 q.2) (encPair encY tNat) (encList encB))
    (hr : ∀ y, (L y + 1) * ((L y).bits.length + 1) ≤ sz y)
    (hall : ∀ y, ((encList encB) ((List.range (L y)).flatMap (F y))).length ≤ sz y) :
    PL sz (fun y => (List.range (L y)).flatMap (F y)) encY (encList encB) := by
  have hstep : PL (fun q : (Y × List B) × ℕ => sz q.1.1) (fun q => q.1.2 ++ F q.1.1 q.2)
      (encPair (encPair encY (encList encB)) tNat) (encList encB) :=
    PL.append' (PL.snd' pl1) (lift_t hF)
  refine (PL.foldW (list := fun y => List.range (L y)) (init := fun _ => [])
    (step := fun y acc j => acc ++ F y j) (PL.range' hL hr) (PL.const []) hstep
    ⟨1, fun y i _ => ?_⟩).congr fun y => by rw [foldl_append_eq_b, List.nil_append]
  rw [foldl_append_eq_b, List.nil_append]
  have hsub : (((List.range (L y)).take i).flatMap (F y)).Sublist ((List.range (L y)).flatMap (F y)) := by
    conv_rhs => rw [← List.take_append_drop i (List.range (L y))]
    rw [List.flatMap_append]
    exact List.sublist_append_left _ _
  have := len_encList_sublist_b encB hsub
  have := hall y
  omega
theorem dedupKW {α : Type} {encA : α ↪ List Bool} {L : Y → List ((ℕ × ℕ) × α)}
    (hL : PL sz L encY (encList (encPair (encPair tNat tNat) encA))) :
    PL sz (fun y => dedupK (L y)) encY (encList (encPair (encPair tNat tNat) encA)) := by
  let eR := encPair (encPair tNat tNat) encA
  obtain ⟨c, hc⟩ := hL.length_le
  let Y' := (Y × List ((ℕ × ℕ) × α)) × ((ℕ × ℕ) × α)
  have htest : PL (fun q : Y' × ((ℕ × ℕ) × α) => sz q.1.1.1)
      (fun q => q.2.1 == q.1.2.1) (encPair (encPair (encPair encY (encList eR)) eR) eR) encBool :=
    (PL.eqL (PL.fst' pl2) (PL.fst' (PL.snd' pl1))).congr fun q => (beq_eq_decide _ _).symm
  have hany : PL (fun q : Y' => sz q.1.1) (fun q => q.1.2.any (fun o' => o'.1 == q.2.1))
      (encPair (encPair encY (encList eR)) eR) encBool :=
    PL.anyW (list := fun q : Y' => q.1.2) (t := fun q o' => o'.1 == q.2.1) (PL.snd' pl1) htest
  have hstep : PL (fun q : Y' => sz q.1.1)
      (fun q => if q.1.2.any (fun o' => o'.1 == q.2.1) then q.1.2 else q.1.2 ++ [q.2])
      (encPair (encPair encY (encList eR)) eR) (encList eR) :=
    PL.ite hany (PL.snd' pl1) (PL.snoc' (PL.snd' pl1) pl2)
  refine (PL.foldW (list := L) (init := fun _ => [])
    (step := fun y acc o => if acc.any (fun o' => o'.1 == o.1) then acc else acc ++ [o]) hL
    (PL.const []) hstep ⟨c, fun y i _ => ?_⟩).congr fun y => rfl
  have h1 := foldl_dedup_sublist ((L y).take i) []
  simp only [List.nil_append] at h1
  have h2 := len_encList_sublist_b (encPair (encPair tNat tNat) encA) h1
  have h3 := len_encList_sublist_b (encPair (encPair tNat tNat) encA) (List.take_sublist i (L y))
  have h4 := hc y
  dsimp only at h4
  omega
def allRecs {R : Type} (O : FOps R) (p n m h LA Lg Bq la : ℕ) (col : ℕ → ℕ → ℕ)
    (seeds : ℕ → ℕ → List (List (List Bool))) (aN : ℕ → ℕ) (bN : ℕ → R) : List (RecN R) :=
  (List.range LA).flatMap fun g => (List.range h).flatMap fun c =>
    classRecsN O p n m h LA Lg Bq la col seeds aN bN g c
theorem asDecN_eq_allRecs {R : Type} (O : FOps R) (p n m h LA Lg Bq la : ℕ) (col : ℕ → ℕ → ℕ)
    (seeds : ℕ → ℕ → List (List (List Bool))) (aN : ℕ → ℕ) (bN : ℕ → R) :
    asDecN O p n m h LA Lg Bq la col seeds aN bN =
      dedupK (allRecs O p n m h LA Lg Bq la col seeds aN bN) := rfl
theorem asDecN_w {Fm : UFam} {par : Y → Fm.Par} {p n m h LA Lg Bq la : Y → ℕ}
    {col : Y → ℕ → ℕ → ℕ} {seeds : Y → ℕ → ℕ → List (List (List Bool))} {aN : Y → ℕ → ℕ}
    {bN : Y → ℕ → Fm.R} (hh : PL sz h encY tNat) (hLA : PL sz LA encY tNat)
    (hcls : PL (fun q : Y × ℕ × ℕ => sz q.1)
      (fun q => classRecsN (Fm.ops (par q.1)) (p q.1) (n q.1) (m q.1) (h q.1) (LA q.1) (Lg q.1) (Bq q.1)
        (la q.1) (col q.1) (seeds q.1) (aN q.1) (bN q.1) q.2.1 q.2.2)
      (encPair encY (encPair tNat tNat)) (encList (encRc Fm.eL)))
    (hrh : ∀ y, (h y + 1) * ((h y).bits.length + 1) ≤ sz y)
    (hrLA : ∀ y, (LA y + 1) * ((LA y).bits.length + 1) ≤ sz y)
    (hinner : ∀ y g, ((encList (encRc Fm.eL)) ((List.range (h y)).flatMap fun c =>
      classRecsN (Fm.ops (par y)) (p y) (n y) (m y) (h y) (LA y) (Lg y) (Bq y) (la y) (col y) (seeds y)
        (aN y) (bN y) g c)).length ≤ sz y)
    (hall : ∀ y, ((encList (encRc Fm.eL)) (allRecs (Fm.ops (par y)) (p y) (n y) (m y) (h y) (LA y)
      (Lg y) (Bq y) (la y) (col y) (seeds y) (aN y) (bN y))).length ≤ sz y) :
    PL sz (fun y => asDecN (Fm.ops (par y)) (p y) (n y) (m y) (h y) (LA y) (Lg y) (Bq y) (la y)
      (col y) (seeds y) (aN y) (bN y)) encY (encList (encRc Fm.eL)) := by
  have hin : PL (fun q : Y × ℕ => sz q.1) (fun q => (List.range (h q.1)).flatMap fun c =>
      classRecsN (Fm.ops (par q.1)) (p q.1) (n q.1) (m q.1) (h q.1) (LA q.1) (Lg q.1) (Bq q.1)
        (la q.1) (col q.1) (seeds q.1) (aN q.1) (bN q.1) q.2 c) (encPair encY tNat)
      (encList (encRc Fm.eL)) :=
    flatMapW (sz := fun q : Y × ℕ => sz q.1) (L := fun q => h q.1)
      (F := fun q c => classRecsN (Fm.ops (par q.1)) (p q.1) (n q.1) (m q.1) (h q.1) (LA q.1) (Lg q.1)
        (Bq q.1) (la q.1) (col q.1) (seeds q.1) (aN q.1) (bN q.1) q.2 c)
      (hh.comp_le pl1 fun _ => le_rfl)
      (hcls.comp_le (g := fun q' : (Y × ℕ) × ℕ => (q'.1.1, q'.1.2, q'.2))
        ((PL.fst' pl1).prod ((PL.snd' pl1).prod pl2)) fun _ => le_rfl)
      (fun q => hrh q.1) (fun q => hinner q.1 q.2)
  have hout := flatMapW (L := LA) hLA hin hrLA hall
  exact (dedupKW (encA := encPair tNat Fm.eL) hout).congr fun y => rfl
end W
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
open HypRecov.IMPL HypRecov.IMPL.FC
theorem Pl_of_le {f : ℕ → ℕ → ℕ → ℕ} (C : ℕ) (h : ∀ n r k, f n r k ≤ C * Mn n r k) : Pl f :=
  ⟨C, 0, fun n r k => by simpa using h n r k⟩
theorem Mpow_sub_le (k : ℕ) : Mpow k - 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Mpow]
  · have := Mpow_le hk; omega
theorem size_le_lgP {f : ℕ → ℕ → ℕ → ℕ} (hf : Pp f) : Lg (fun n r k => Nat.size (f n r k) + 1) :=
  hf.size.add (Lg.const 1)
theorem BR_Pl : Pl BR := by
  have hk1 : ∀ n r k, k + 1 ≤ Mn n r k := k_le_Mn
  have hn1 : ∀ n r k, n + 1 ≤ Mn n r k := n_le_Mn
  have t1 : Pl (fun n r k => ΨP n r k) := Pl.of_Lg ΨP_Lg
  have t2 : Pl (fun n r k => wG (lvF n k) * (12 * (Mpow k - 1) + 13)) :=
    Lg.mul_Pl wGF_Lg (Pl_of_le 25 fun n r k => by
      have := Mpow_sub_le k; have := hk1 n r k; omega)
  have t3 : Pl (fun n r k => 2 * d (lvF n k)) := Pl.of_Lg ((dF_Lg.add dF_Lg).mono fun _ _ _ => by omega)
  have hP4 : Pp (fun n r k => 4 * (Mpow k - 1) + 3) := Pp.of_Pl (Pl_of_le (f := fun n r k => 4 * (Mpow k - 1) + 3) 7 fun n r k => by
      have := Mpow_sub_le k; have := hk1 n r k; omega)
  have t4 : Pl (fun n r k => (4 * (Mpow k - 1) + 3) * ((4 * (Mpow k - 1) + 3).bits.length + 1)) :=
    ((Pl_of_le (f := fun n r k => 4 * (Mpow k - 1) + 3) 7 fun n r k => by
      have := Mpow_sub_le k; have := hk1 n r k; omega).mul_Lg (size_le_lgP hP4)).mono
      fun n r k => by rw [bits_length_eq_size]
  have hPn : Pp (fun n _ _ => n) := Pp.n
  have hPk : Pp (fun _ _ k => k) := Pp.k
  have t5 : Pl (fun n r k => (n + 1) * (n.bits.length + 1)) :=
    ((Pl_of_le (f := fun n r k => n + 1) 1 fun n r k => by have := hn1 n r k; omega).mul_Lg (size_le_lgP hPn)).mono
      fun n r k => by rw [bits_length_eq_size]
  have t6 : Pl (fun n r k => (k + 1) * (k.bits.length + 1)) :=
    ((Pl_of_le (f := fun n r k => k + 1) 1 fun n r k => by have := hk1 n r k; omega).mul_Lg (size_le_lgP hPk)).mono
      fun n r k => by rw [bits_length_eq_size]
  have t7 : Pl (fun n r k => (min r n + 1) * (n.bits.length + 1)) :=
    ((Pl_of_le (f := fun n r k => min r n + 1) 1 fun n r k => by
      have := hn1 n r k; have := min_le_right r n; omega).mul_Lg
      (size_le_lgP hPn)).mono fun n r k => by rw [bits_length_eq_size]
  have t8 : Pl (fun n r k => wG (lvF n k) * ((min r n + 2) * (min r n + 2))) :=
    Lg.mul_Pl wGF_Lg (Pl_of_le 4 fun n r k => by
      have h1 : (min r n + 2) * (min r n + 2) ≤ (r + 2) * (n + 2) :=
        Nat.mul_le_mul (by have := min_le_left r n; omega) (by have := min_le_right r n; omega)
      have h2 : (r + 2) * (n + 2) ≤ 4 * ((n + 1) * (r + 1)) := by nlinarith
      have h3 : (n + 1) * (r + 1) ≤ Mn n r k := by
        unfold Mn; exact Nat.le_mul_of_pos_right _ (by omega)
      omega)
  exact ((((((t1.add ((t2.add t3).add t4)).add t5).add t6).add t7).add t8)).mono
    fun n r k => le_of_eq (by unfold BR; rfl)
end HypRecov.IMPL.CACHE

end


