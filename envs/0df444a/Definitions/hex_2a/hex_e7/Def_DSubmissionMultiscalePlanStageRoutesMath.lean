-- Prove2me | Definitions.hex_2a.hex_e7.Def_DSubmissionMultiscalePlanStageRoutesMath
-- name    : DSubmissionMultiscalePlanStageRoutesMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:59:45.391373+00:00
-- url     : https://prove2.me/theorems/2ae79f4f-1b98-5a60-b8f3-e17d15e93585
-- title:
--   D module Submission.Multiscale.PlanStageRoutesMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_01.hex_fb.Def_DSubmissionMultiscalePlanStageSpectra
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_08.hex_37.Def_DSubmissionMultiscalePlanStageSpectraValue
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-! # B2 helper: the route charts as numeric column tables

Pure mathematics for `PlanStageRoutes.stage_routes'`:

* **letter codes of coset labels** (`letN`, `cosetLabel_loc`): the letter code of
  `cosetLabel σ c (unpackLocal ell x)` at `p` is a digit sum of the coset bits `cbitN` (pivot
  bit `flip + c + dot`, the other bits `Coset.spread` of the coordinates, as in
  `PlanStageSpectra.diff_bit` with colour `c`) on `D`, and of the bits of the common label code
  off `D`;
* **the route table of a local label** (`RS`, `RD`): for a realized key, query `j < m` and a local
  label `l < 2^ell`, the source (destination) route chart of the red source `srcLoc` (blue
  destination `dstLoc`) is the column lift of `RS k e j l` (`RD k e j l`), a numeric column table
  built from the key encoding, the parameter tables and the letter tape `vlT` of the label
  (`src_route_entry`, `dst_route_entry`, `freeRoutes_eq`). Blue bits are `colourNat` of the key
  colouring (`ChartDigits.blueOf_iff`). -/

namespace Multiscale.PlanStageRoutes
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.ChartDigits
open Multiscale.PlanStageSpectra (sN pivN pivot_eq spread_val letter_wbit)
noncomputable section

/-! ## Letter codes of coset labels -/

/-- Bit `i` of the coset letter `Coset.ins ℓ (φ + c) (part …)`, `fc` the code of `ℓ`, `fl = φ`,
`cn = c`. -/
def cbitN (fc fl cn x ell dO rp i : ℕ) : ℕ :=
  if i = pivN fc rp then (fl + cn + ∑ i' ∈ range rp, wbit fc i' * sN x ell dO rp (pivN fc rp) i') % 2
  else sN x ell dO rp (pivN fc rp) i

/-- Letter code at a position: coset bits on `D` (`dmb = 1`), common bits (code `cc`, offset `oP`)
off `D`. -/
def letN (dmb fc fl cn x ell dO rp oP cc : ℕ) : ℕ :=
  ∑ i ∈ range rp, (if dmb = 1 then cbitN fc fl cn x ell dO rp i else wbit cc (oP + i)) * 2 ^ i

theorem cbitN_lt (fc fl cn x ell dO rp i : ℕ) : cbitN fc fl cn x ell dO rp i < 2 := by
  unfold cbitN
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · have := PlanStageSpectra.sN_le x ell dO rp (pivN fc rp) i; omega

theorem letN_lt (dmb fc fl cn x ell dO rp oP cc : ℕ) : letN dmb fc fl cn x ell dO rp oP cc < 2 ^ rp :=
  PlanStageEnds.digits_lt _ (fun i => by
    split_ifs
    · exact cbitN_lt _ _ _ _ _ _ _ _
    · exact wbit_lt _ _) rp

section Coset
variable {S : Shape} (B : S.Banks) (σ : S.Key)

theorem coset_bit (c : F) (x : ℕ) (hx : x < 2 ^ S.ell σ) (p : Fin S.L) (hp : p ∈ σ.D) (b : Fin (S.r p)) :
    (S.cosetLabel B σ c (Shape.unpackLocal (S.ell σ) x) p b).val =
      cbitN ((bits (S.r p)).loc ((B.keyColouring σ).form p)) ((B.keyColouring σ).flip p).val c.val x
        (S.ell σ) (S.dOff σ p) (S.r p) b.val := by
  simp only [Shape.cosetLabel, hp, ↓reduceIte]
  unfold Coset.ins cbitN
  rw [← pivot_eq]
  split_ifs with h
  · have hd : (Binary.dot ((B.keyColouring σ).form p)
        (Coset.spread (Coset.pivot ((B.keyColouring σ).form p))
          (S.part σ (Shape.unpackLocal (S.ell σ) x) p))).val =
        (∑ i ∈ range (S.r p), wbit ((bits (S.r p)).loc ((B.keyColouring σ).form p)) i *
          sN x (S.ell σ) (S.dOff σ p) (S.r p) (Coset.pivot ((B.keyColouring σ).form p)) i) % 2 := by
      unfold Binary.dot
      have he : ∀ i : Fin (S.r p), (B.keyColouring σ).form p i *
          Coset.spread (Coset.pivot ((B.keyColouring σ).form p))
            (S.part σ (Shape.unpackLocal (S.ell σ) x) p) i =
          ((((B.keyColouring σ).form p i).val : ℕ) : F) *
            Coset.spread (Coset.pivot ((B.keyColouring σ).form p))
              (S.part σ (Shape.unpackLocal (S.ell σ) x) p) i := fun i => by
        rw [ZMod.natCast_zmod_val]
      rw [Fintype.sum_congr _ _ he, ChartDigits.val_lin]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => wbit ((bits (S.r p)).loc ((B.keyColouring σ).form p)) i *
        sN x (S.ell σ) (S.dOff σ p) (S.r p) (Coset.pivot ((B.keyColouring σ).form p)) i)]
      refine Fintype.sum_congr _ _ fun i => ?_
      rw [spread_val σ x hx p hp, letter_wbit]
    rw [ZMod.val_add, ZMod.val_add, hd]
    generalize ∑ i ∈ range (S.r p), wbit ((bits (S.r p)).loc ((B.keyColouring σ).form p)) i *
          sN x (S.ell σ) (S.dOff σ p) (S.r p) (Coset.pivot ((B.keyColouring σ).form p)) i = A
    omega
  · exact spread_val σ x hx p hp _ b

/-- The letter code of a coset label, from numeric tables. -/
theorem cosetLabel_loc (c : F) (x : ℕ) (hx : x < 2 ^ S.ell σ) (dm cc : ℕ)
    (hD : ∀ q : Fin S.L, q ∈ σ.D ↔ wbit dm q.val = 1) (hcc : cc = S.labelCode σ.common)
    (p : Fin S.L) :
    letN (wbit dm p.val) ((bits (S.r p)).loc ((B.keyColouring σ).form p)) ((B.keyColouring σ).flip p).val
        c.val x (S.ell σ) (S.dOff σ p) (S.r p) (S.off p) cc =
      (bits (S.r p)).loc (S.cosetLabel B σ c (Shape.unpackLocal (S.ell σ) x) p) := by
  unfold letN
  symm
  apply loc_eq
  intro b
  by_cases hp : p ∈ σ.D
  · rw [if_pos ((hD p).1 hp)]
    exact coset_bit B σ c x hx p hp b
  · have h0 : wbit dm p.val ≠ 1 := fun h => hp ((hD p).2 h)
    rw [if_neg h0, hcc]
    simp only [Shape.cosetLabel, hp, ↓reduceIte]
    exact PlanStageSpectra.labelCode_bit S σ.common p b

end Coset

/-! ## The tables of width `k` -/

section Plan
open PlannerSpec WidthPlan PlanStageEnds
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)

/-- Letter widths, offsets and out offsets. -/
def rT (k : ℕ) : Tape ℕ := PlanStageSpectra.rTk k
def offT (k : ℕ) : Tape ℕ := (codes k).1.1
def ooT (k : ℕ) : Tape ℕ := (codes k).1.2
/-- More fields of the key encoding. -/
def ccE (k e : ℕ) : ℕ := (KE k e).1.2.1
def psE (k e : ℕ) : ℕ := (KE k e).2.2.1.2.1
def ddT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.1.2.2
def fcT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.2.1
def flT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.2.2

/-- The letter tape of the coset label with colour `c` and local word `l` of key `e`. -/
def vlT (k e c l : ℕ) : Tape ℕ :=
  Tape.tab (Policy.L k) fun P => letN (wbit (dmE k e) P) (lk (fcT k e) P) (lk (flT k e) P) c l (ellE k e)
    (lk (ddT k e) P) (lk (rT k) P) (lk (offT k) P) (ccE k e)

/-- Blue bits of the key colouring. -/
def blN (k e : ℕ) : ℕ → ℕ → ℕ := colourNat (lk (rT k)) (lk (fcT k e)) (lk (flT k e))

/-- Number of column words. -/
abbrev NC (k : ℕ) : ℕ := 2 ^ (2 * (m k + a k))

/-- The source route column table of query `j`, local label `l` of key `e`. -/
def RS (k e j l : ℕ) : Tape (ℕ × ℕ) :=
  if hsE k e = 0 then
    Tape.tab (NC k) fun w =>
      (routeSrcNat (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k))
        (plainKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (ppT k))
          (blN k e) true 0)
        (plainKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (ppT k))
          (blN k e) true 0) w,
       routeSignNat (m k) (a k) j
        (plainSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (ppT k))
          (blN k e) true)
        (plainSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (ppT k))
          (blN k e) true) w)
  else
    Tape.tab (NC k) fun w =>
      (routeSrcNat (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k))
        (srcKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (spT k e))
          (blN k e) (dmE k e) (ptE k e) (psE k e))
        (srcKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (spT k e))
          (blN k e) (dmE k e) (ptE k e) (psE k e)) w,
       routeSignNat (m k) (a k) j
        (srcSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (spT k e))
          (blN k e) (dmE k e) (ptE k e))
        (srcSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 0 l)) (lk (spT k e))
          (blN k e) (dmE k e) (ptE k e)) w)

/-- The destination route column table of query `j`, local label `l` of key `e`. -/
def RD (k e j l : ℕ) : Tape (ℕ × ℕ) :=
  if hsE k e = 0 then
    Tape.tab (NC k) fun w =>
      (routeDstNat (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k))
        (plainKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (ppT k))
          (blN k e) false 0)
        (plainKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (ppT k))
          (blN k e) false 0) w,
       routeSignNat (m k) (a k) j
        (plainSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (ppT k))
          (blN k e) false)
        (plainSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (ppT k))
          (blN k e) false) w)
  else
    Tape.tab (NC k) fun w =>
      (routeDstNat (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k))
        (dstKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (dpT k e))
          (blN k e) (dmE k e) (ptE k e))
        (dstKap (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (dpT k e))
          (blN k e) (dmE k e) (ptE k e)) w,
       routeSignNat (m k) (a k) j
        (dstSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (dpT k e))
          (blN k e) (dmE k e) (ptE k e))
        (dstSig (m k) (a k) (Policy.L k) 0 j (lk (rT k)) (lk (ooT k)) (lk (vlT k e 1 l)) (lk (dpT k e))
          (blN k e) (dmE k e) (ptE k e)) w)

variable (k e : ℕ)

theorem rr_eq (p : Fin (Sh k).L) : lk (rT k) p.val = (Sh k).r p := by
  unfold lk rT; exact PlanStageSpectra.rTk_look k p.val p.isLt

theorem oo_eq (p : Fin (Sh k).L) : lk (ooT k) p.val = (Sh k).outOffset p := finTab_lk _ _ p
theorem off_eq (p : Fin (Sh k).L) : lk (offT k) p.val = (Sh k).off p := finTab_lk _ _ p
theorem ps_eq : ((Sh k).psOf (key k e)).val = psE k e := by simp only [psE, KE, keyEnc]
theorem cc_eq : ccE k e = (Sh k).labelCode (key k e).common := by simp only [ccE, KE, keyEnc]
theorem dd_eq (p : Fin (Sh k).L) : lk (ddT k e) p.val = (Sh k).dOff (key k e) p := by
  simp only [ddT, KE, keyEnc]; exact finTab_lk _ _ p
theorem fc_eq (p : Fin (Sh k).L) :
    lk (fcT k e) p.val = (bits ((Sh k).r p)).loc (((Bk k).keyColouring (key k e)).form p) := by
  simp only [fcT, KE, keyEnc]; exact finTab_lk _ (fun p => (bits ((Sh k).r p)).loc _) p
theorem fl_eq (p : Fin (Sh k).L) : lk (flT k e) p.val = (((Bk k).keyColouring (key k e)).flip p).val := by
  simp only [flT, KE, keyEnc]; exact finTab_lk _ (fun p => (((Bk k).keyColouring (key k e)).flip p).val) p

theorem bl_iff (P : Fin (Sh k).L) (l : (Sh k).Letter P) :
    (Sh k).blueOf (Bk k) (key k e) ⟨P, l⟩ ↔ blN k e P.val ((bits ((Sh k).r P)).loc l) = 1 :=
  blueOf_iff (Bk k) (key k e) _ _ _ (rr_eq k) (fc_eq k e) (fl_eq k e) P l

/-- Letter codes of the coset labels of key `e`. -/
theorem vl_eq (c : F) (l : ℕ) (hl : l < 2 ^ ell k e) (p : Fin (Sh k).L) :
    lk (vlT k e c.val l) p.val =
      (bits ((Sh k).r p)).loc ((Sh k).cosetLabel (Bk k) (key k e) c (Shape.unpackLocal (ell k e) l) p) := by
  have h := cosetLabel_loc (Bk k) (key k e) c l hl (dmE k e) (ccE k e) (dm_iff k e) (cc_eq k e) p
  refine Eq.trans ?_ h
  have e1 : lk (vlT k e c.val l) p.val = letN (wbit (dmE k e) p.val) (lk (fcT k e) p.val)
      (lk (flT k e) p.val) c.val l (ellE k e) (lk (ddT k e) p.val) (lk (rT k) p.val) (lk (offT k) p.val)
      (ccE k e) := by
    unfold vlT; simp only [lk, Tape.look_tab]; exact if_pos p.isLt
  rw [e1, fc_eq k e p, fl_eq k e p, dd_eq k e p, rr_eq k p, off_eq k p, ell_eq]; rfl

theorem src_vl (l : ℕ) (hl : l < 2 ^ ell k e) (p : Fin (Sh k).L) :
    lk (vlT k e 0 l) p.val = (bits ((Sh k).r p)).loc (srcLoc k e l p) :=
  vl_eq k e 0 l hl p

theorem dst_vl (l : ℕ) (hl : l < 2 ^ ell k e) (p : Fin (Sh k).L) :
    lk (vlT k e 1 l) p.val = (bits ((Sh k).r p)).loc (dstLoc k e l p) :=
  vl_eq k e 1 l hl p

/-- **Source route chart of every query and local label** of a realized key. -/
theorem src_route_entry (he : e < nK k) (j : ℕ) (hj : j < m k) (l : ℕ) (hl : l < 2 ^ ell k e) :
    ((Sh k).srcRouteOf (m k) (f k) (srcE k e l) ⟨j, hj⟩).tape = liftColumns (RS k e j l) (f k) := by
  have hσ := key_mem k e he
  have hs := Shape.srcLabel_src (Bk k) (key k e) hσ (Shape.unpackLocal (ell k e) l)
  have hiff := src_exists_iff (Bk k) (hL k) (key k e) hσ (srcLoc k e l) hs.1
  have hred := (hiff.2 fun p hp => Shape.src_red (Bk k) (key k e) _ hs p hp)
  by_cases hU : (key k e).D = univ
  · have hs0 : hsE k e = 0 := by rw [← hs_eq]; simp [Shape.hsOf, hU]
    rw [if_pos hU] at hred
    unfold RS; rw [if_pos hs0]
    exact srcRouteOf_plain_tape (Bk k) (key k e) _ _ (rr_eq k) (oo_eq k) _ _ _ _ hU hred ⟨j, hj⟩ 0 rfl
      (fun i => (pp_lk k i)) (src_vl k e l hl) (bl_iff k e)
  · have hs0 : hsE k e ≠ 0 := by rw [← hs_eq]; simp [Shape.hsOf, hU]
    rw [if_neg hU] at hred
    unfold RS; rw [if_neg hs0]
    exact srcRouteOf_src_tape (Bk k) (key k e) _ _ (rr_eq k) (oo_eq k) _ _ _ _ hU hred ⟨j, hj⟩ _ _ _
      (dm_iff k e) (pt_eq k e) (ps_eq k e) (sp_lk k e) (src_vl k e l hl) (bl_iff k e)

/-- **Destination route chart of every query and local label** of a realized key. -/
theorem dst_route_entry (he : e < nK k) (j : ℕ) (hj : j < m k) (l : ℕ) (hl : l < 2 ^ ell k e) :
    ((Sh k).dstRouteOf (m k) (f k) (dstE k e l) ⟨j, hj⟩).tape = liftColumns (RD k e j l) (f k) := by
  have hσ := key_mem k e he
  have hd : (Bk k).Dst (key k e) (dstLoc k e l) :=
    Shape.dstLabel_dst (Bk k) (key k e) hσ (Shape.unpackLocal (ell k e) l)
  have hiff := dst_exists_iff (Bk k) (hL k) (key k e) hσ (dstLoc k e l) hd.1
  have hblue := hiff.2 fun p hp => by unfold Shape.blueOf; dsimp only; exact hd.2 p hp
  by_cases hU : (key k e).D = univ
  · have hs0 : hsE k e = 0 := by rw [← hs_eq]; simp [Shape.hsOf, hU]
    rw [if_pos hU] at hblue
    unfold RD; rw [if_pos hs0]
    exact dstRouteOf_plain_tape (Bk k) (key k e) _ _ (rr_eq k) (oo_eq k) _ _ _ _ hU hblue ⟨j, hj⟩ 0 rfl
      (fun i => (pp_lk k i)) (dst_vl k e l hl) (bl_iff k e)
  · have hs0 : hsE k e ≠ 0 := by rw [← hs_eq]; simp [Shape.hsOf, hU]
    rw [if_neg hU] at hblue
    unfold RD; rw [if_neg hs0]
    exact dstRouteOf_dst_tape (Bk k) (key k e) _ _ (rr_eq k) (oo_eq k) _ _ _ _ hU hblue ⟨j, hj⟩ _ _
      (dm_iff k e) (pt_eq k e) (dp_lk k e) (dst_vl k e l hl) (bl_iff k e)

/-- The route stage value as column lifts of the numeric tables. -/
theorem freeRoutes_eq (k : ℕ) : freeRoutes k = Tape.tab (nK k) fun e =>
    (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l => liftColumns (RS k e j l) (f k),
     Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l => liftColumns (RD k e j l) (f k)) := by
  unfold freeRoutes
  refine PlanCanList.tab_congr fun e he => ?_
  have h1 : (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
      if h : j < m k then ((Sh k).srcRouteOf (m k) (f k) (srcE k e l) ⟨j, h⟩).tape else Tape.empty _) =
      Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l => liftColumns (RS k e j l) (f k) :=
    PlanCanList.tab_congr fun j hj => PlanCanList.tab_congr fun l hl => by
      rw [dif_pos hj]; exact src_route_entry k e he j hj l hl
  have h2 : (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
      if h : j < m k then ((Sh k).dstRouteOf (m k) (f k) (dstE k e l) ⟨j, h⟩).tape else Tape.empty _) =
      Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l => liftColumns (RD k e j l) (f k) :=
    PlanCanList.tab_congr fun j hj => PlanCanList.tab_congr fun l hl => by
      rw [dif_pos hj]; exact dst_route_entry k e he j hj l hl
  rw [h1, h2]

end Plan

end
end Multiscale.PlanStageRoutes


