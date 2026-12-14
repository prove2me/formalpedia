-- Prove2me | Definitions.hex_37.hex_b7.Def_DSubmissionMultiscalePlanStageRoutesGen
-- name    : DSubmissionMultiscalePlanStageRoutesGen
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:05:09.478406+00:00
-- url     : https://prove2.me/theorems/37b76c77-c4d0-5dc3-99ef-03d17f81bce8
-- title:
--   D module Submission.Multiscale.PlanStageRoutesGen
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d0.hex_68.Def_DSubmissionMultiscalePlanStageRoutesTab
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_2d.hex_11.Def_DSubmissionMultiscalePlanStageEndsRAM
import Definitions.hex_08.hex_37.Def_DSubmissionMultiscalePlanStageSpectraValue
import Definitions.hex_01.hex_fb.Def_DSubmissionMultiscalePlanStageSpectra
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B2 helper: one route chart on any bench

`RSp`/`RDp`: the route column tables `RS`/`RD` of `PlanStageRoutesMath` as functions of plain numbers
and tapes (`RS_eq`, `RD_eq` by `rfl`), so that the RAM derivation never unfolds the key list.
`route_src_moves` / `route_dst_moves`: on a bench where the numeric key data, the parameter tables and
the local word are free, one source (destination) route chart costs `N^f + f + poly`
(`N = 2^(2(m+a))`): the column table is `Dry` (`RSp_dry`, `RDp_dry`, built from the letter tape
`vlTp_dry` and the route context `RC`), it is bound, then lifted once by `PlannerPoC.lift_moves`. -/

namespace Multiscale.PlanStageRoutes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.ChartDigits
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
open Multiscale.PlanStageEnds (Bd G_eq G_ite G_wbit G_mod2 lk)
open Multiscale.PlanStageSpectra (sN pivN sG pivG wbitG)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns bounded)
noncomputable section

/-! ## Parametric tables -/

/-- The letter tape of a coset label from plain data. -/
def vlTp (L dm cn x ell cc : ℕ) (rT offT ddT fcT flT : Tape ℕ) : Tape ℕ :=
  Tape.tab L fun P => letN (wbit dm P) (lk fcT P) (lk flT P) cn x ell (lk ddT P) (lk rT P) (lk offT P) cc

/-- `RS` from plain data. -/
def RSp (m a L j x ell dm pt ps hs cc : ℕ) (rT offT ooT ppT spT ddT fcT flT : Tape ℕ) : Tape (ℕ × ℕ) :=
  if hs = 0 then
    Tape.tab (2 ^ (2 * (m + a))) fun w =>
      (routeSrcNat m a L 0 j (lk rT) (lk ooT)
        (plainKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) true 0)
        (plainKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) true 0) w,
       routeSignNat m a j
        (plainSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) true)
        (plainSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) true) w)
  else
    Tape.tab (2 ^ (2 * (m + a))) fun w =>
      (routeSrcNat m a L 0 j (lk rT) (lk ooT)
        (srcKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk spT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt ps)
        (srcKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk spT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt ps) w,
       routeSignNat m a j
        (srcSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk spT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt)
        (srcSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 0 x ell cc rT offT ddT fcT flT)) (lk spT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt) w)

/-- `RD` from plain data. -/
def RDp (m a L j x ell dm pt hs cc : ℕ) (rT offT ooT ppT dpT ddT fcT flT : Tape ℕ) : Tape (ℕ × ℕ) :=
  if hs = 0 then
    Tape.tab (2 ^ (2 * (m + a))) fun w =>
      (routeDstNat m a L 0 j (lk rT) (lk ooT)
        (plainKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) false 0)
        (plainKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) false 0) w,
       routeSignNat m a j
        (plainSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) false)
        (plainSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk ppT)
          (colourNat (lk rT) (lk fcT) (lk flT)) false) w)
  else
    Tape.tab (2 ^ (2 * (m + a))) fun w =>
      (routeDstNat m a L 0 j (lk rT) (lk ooT)
        (dstKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk dpT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt)
        (dstKap m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk dpT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt) w,
       routeSignNat m a j
        (dstSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk dpT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt)
        (dstSig m a L 0 j (lk rT) (lk ooT) (lk (vlTp L dm 1 x ell cc rT offT ddT fcT flT)) (lk dpT)
          (colourNat (lk rT) (lk fcT) (lk flT)) dm pt) w)

section Plan
open PlannerSpec WidthPlan PlanStageEnds

theorem RS_eq (k e j l : ℕ) : RS k e j l = RSp (m k) (a k) (Policy.L k) j l (ellE k e) (dmE k e) (ptE k e)
    (psE k e) (hsE k e) (ccE k e) (rT k) (offT k) (ooT k) (ppT k) (spT k e) (ddT k e) (fcT k e) (flT k e) :=
  rfl

theorem RD_eq (k e j l : ℕ) : RD k e j l = RDp (m k) (a k) (Policy.L k) j l (ellE k e) (dmE k e) (ptE k e)
    (hsE k e) (ccE k e) (rT k) (offT k) (ooT k) (ppT k) (dpT k e) (ddT k e) (fcT k e) (flT k e) :=
  rfl

end Plan

/-! ## Lengths and bounds -/

theorem routeSrcNat_lt (m a L p0 j : ℕ) (rr oo : ℕ → ℕ) (KL KR : (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (hL : ∀ z P l, KL z P l ≤ 1) (hR : ∀ z P l, KR z P l ≤ 1) (w : ℕ) :
    routeSrcNat m a L p0 j rr oo KL KR w < 2 ^ (2 * (m + a)) :=
  PlanStageEnds.digits_lt _ (fun q => Nat.lt_succ_iff.2 (by
    split_ifs
    · exact encBitK_le _ _ _ _ _ _ _ _ (fun _ => wbit_le _ _) (fun _ _ => hL _ _ _) _
    · exact encBitK_le _ _ _ _ _ _ _ _ (fun _ => wbit_le _ _) (fun _ _ => hR _ _ _) _)) _

theorem routeDstNat_lt (m a L p0 j : ℕ) (rr oo : ℕ → ℕ) (KL KR : (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (hL : ∀ z P l, KL z P l ≤ 1) (hR : ∀ z P l, KR z P l ≤ 1) (w : ℕ) :
    routeDstNat m a L p0 j rr oo KL KR w < 2 ^ (2 * (m + a)) :=
  PlanStageEnds.digits_lt _ (fun q => Nat.lt_succ_iff.2 (by
    split_ifs
    · exact encBitK_le _ _ _ _ _ _ _ _ (fun _ => wbit_le _ _) (fun _ _ => hR _ _ _) _
    · exact encBitK_le _ _ _ _ _ _ _ _ (fun _ => wbit_le _ _) (fun _ _ => hL _ _ _) _)) _

theorem kap_le (m a j : ℕ) (pk g h : ℕ → ℕ) (gs : ℕ) (isStar tinv : ℕ → ℕ → ℕ) (z : ℕ → ℕ) (P l : ℕ) :
    kapK m a j pk g h gs isStar tinv z P l ≤ 1 := Nat.lt_succ_iff.1 (kapK_lt _ _ _ _ _ _ _ _ _ _ _ _)

theorem sign_lt (m a j : ℕ) (gL gR : (ℕ → ℕ) → ℕ) (w : ℕ) : routeSignNat m a j gL gR w < 2 :=
  Nat.mod_lt _ (by norm_num)

theorem RSp_len (m a L j x ell dm pt ps hs cc : ℕ) (rT offT ooT ppT spT ddT fcT flT : Tape ℕ) :
    (RSp m a L j x ell dm pt ps hs cc rT offT ooT ppT spT ddT fcT flT).len = 2 ^ (2 * (m + a)) := by
  unfold RSp; split_ifs <;> rfl

theorem RDp_len (m a L j x ell dm pt hs cc : ℕ) (rT offT ooT ppT dpT ddT fcT flT : Tape ℕ) :
    (RDp m a L j x ell dm pt hs cc rT offT ooT ppT dpT ddT fcT flT).len = 2 ^ (2 * (m + a)) := by
  unfold RDp; split_ifs <;> rfl

theorem RSp_bounded (m a L j x ell dm pt ps hs cc : ℕ) (rT offT ooT ppT spT ddT fcT flT : Tape ℕ) :
    bounded (RSp m a L j x ell dm pt ps hs cc rT offT ooT ppT spT ddT fcT flT) := by
  intro i hi
  rw [RSp_len] at hi
  unfold RSp
  split_ifs
  · simp only [Tape.look_tab, if_pos hi, Tape.len_tab]
    exact ⟨routeSrcNat_lt _ _ _ _ _ _ _ _ _ (kap_le _ _ _ _ _ _ _ _ _) (kap_le _ _ _ _ _ _ _ _ _) _,
      sign_lt _ _ _ _ _ _⟩
  · simp only [Tape.look_tab, if_pos hi, Tape.len_tab]
    exact ⟨routeSrcNat_lt _ _ _ _ _ _ _ _ _ (kap_le _ _ _ _ _ _ _ _ _) (kap_le _ _ _ _ _ _ _ _ _) _,
      sign_lt _ _ _ _ _ _⟩

theorem RDp_bounded (m a L j x ell dm pt hs cc : ℕ) (rT offT ooT ppT dpT ddT fcT flT : Tape ℕ) :
    bounded (RDp m a L j x ell dm pt hs cc rT offT ooT ppT dpT ddT fcT flT) := by
  intro i hi
  rw [RDp_len] at hi
  unfold RDp
  split_ifs
  · simp only [Tape.look_tab, if_pos hi, Tape.len_tab]
    exact ⟨routeDstNat_lt _ _ _ _ _ _ _ _ _ (kap_le _ _ _ _ _ _ _ _ _) (kap_le _ _ _ _ _ _ _ _ _) _,
      sign_lt _ _ _ _ _ _⟩
  · simp only [Tape.look_tab, if_pos hi, Tape.len_tab]
    exact ⟨routeDstNat_lt _ _ _ _ _ _ _ _ _ (kap_le _ _ _ _ _ _ _ _ _) (kap_le _ _ _ _ _ _ _ _ _) _,
      sign_lt _ _ _ _ _ _⟩

end
end Multiscale.PlanStageRoutes


