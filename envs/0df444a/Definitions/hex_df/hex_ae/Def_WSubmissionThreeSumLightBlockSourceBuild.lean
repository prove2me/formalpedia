-- Prove2me | Definitions.hex_df.hex_ae.Def_WSubmissionThreeSumLightBlockSourceBuild
-- name    : WSubmissionThreeSumLightBlockSourceBuild
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:55:42.620739+00:00
-- url     : https://prove2.me/theorems/dfaefcea-9d85-55b1-880e-038903ec0e81
-- title:
--   W module Submission.ThreeSum.LightBlockSourceBuild
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_12.hex_4a.Def_WSubmissionThreeSumLightSourceBuild
import Definitions.hex_d2.hex_c3.Def_WSubmissionThreeSumLightBlockSourceHashes
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Original block-source multiplicities from the costed constructor

These contracts specialize the actual histogram-and-gather program to the
unchanged block encoding. Endpoint bounds follow from the constructed
coefficient rows; they are not extra semantic assumptions about the encoder.
The original input enumeration explicitly retains individual incidences.
-/

namespace ThreeSum.LightBlockSourceBuild

open Light BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds

set_option maxHeartbeats 1500000

def endpointBound (h J : ℕ) : ℕ := J*(512*h)*(localPrime h^J*localPrime h)

theorem flat_bound {h J : ℕ} (o : Occurrences h J) (b : Bool) {i : ℕ}
    (hi : i < J*(512*h)) :
    flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h b) i ≤
      localPrime h^J*localPrime h := by
  exact flat_le (localPrime_pos h) (fun _ hj => occurrenceIndices_lt o hj)
    (fun _ hs _ hk => mapRow_le b hs hk) hi

theorem endpointLeft_abs_le {h J : ℕ} (o : Occurrences h J)
    (S : Finset (BlockRows.Coord J (512*h))) :
    |endpointLeft o S| ≤ (endpointBound h J : ℤ) := by
  rw [← eval_left o S,Int.abs_natCast]
  exact Int.ofNat_le.mpr (OneHotMask.eval_le
    (fun _ hi => flat_bound o false hi) (fun _ hi => flat_bound o true hi))

theorem endpointRight_abs_le {h J : ℕ} (o : Occurrences h J)
    (S : Finset (BlockRows.Coord J (512*h))) :
    |endpointRight o S| ≤ (endpointBound h J : ℤ) := by
  rw [← eval_right o S,Int.abs_natCast]
  exact Int.ofNat_le.mpr (OneHotMask.eval_le
    (fun _ hi => flat_bound o true hi) (fun _ hi => flat_bound o false hi))

theorem left_value {β : Type*} [DecidableEq β] {h J N : ℕ}
    (o : Occurrences h J) (p : ℕ) (B : Finset β) (b : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (values : ℕ → ℤ)
    (e : Fin N ≃ B) (hvalues : ∀ i : Fin N, values i.val = b (e i)) (i : ℕ) :
    LightSourceGather.value (modulus h J) (fun i => endpointLeft o (sets i))
      (fun i => if LeftAllowed o (sets i) then 1 else 0)
      (fun r => LightHistogram.count
        (fun j => LightSourceResidues.key p (modulus h J) 0 (values j)) r N) i =
      leftWeights o (p : ℤ) B b (sets i) := by
  rw [leftWeights_eq_histogram o p B b (sets i) values e hvalues]
  unfold LightSourceGather.value
  by_cases ha : LeftAllowed o (sets i) <;> simp [ha]

theorem right_value {β : Type*} [DecidableEq β] {h J N : ℕ}
    (o : Occurrences h J) (p : ℕ) (shift : ℤ) (C : Finset β) (c : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (values : ℕ → ℤ)
    (e : Fin N ≃ C) (hvalues : ∀ i : Fin N, values i.val = c (e i)) (i : ℕ) :
    LightSourceGather.value (modulus h J) (fun i => endpointRight o (sets i))
      (fun i => if RightAllowed o (sets i) then 1 else 0)
      (fun r => LightHistogram.count
        (fun j => LightSourceResidues.key p (modulus h J) shift (values j)) r N) i =
      rightWeights o (p : ℤ) shift C c (sets i) := by
  rw [rightWeights_eq_histogram o p shift C c (sets i) values e hvalues]
  unfold LightSourceGather.value
  by_cases ha : RightAllowed o (sets i) <;> simp [ha]

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_left {β : Type*} [DecidableEq β] {pMain : ℕ}
    (S : LightSourceBuild.Procs P pMain)
    {μ : ℕ → ℤ} {h J src N raw flags n p hist dst codes work U : ℕ}
    (o : Occurrences h J) (B : Finset β) (b : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 0 < p)
    (hsrc : src+N ≤ hist) (hraw : raw+n ≤ hist) (hflags : flags+n ≤ hist)
    (hhist : hist+modulus h J ≤ dst) (hdst : dst+n ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : LightSourceBuild.space work p U 0 (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceBuild.word p (modulus h J) U 0 (endpointBound h J) : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hinput : ∀ i : Fin N, μ (src+i.val) = b (e i))
    (hrawRead : ∀ i < n, μ (raw+i) = endpointLeft o (sets i))
    (hflagRead : ∀ i < n, μ (flags+i) = (if LeftAllowed o (sets i) then 1 else 0 : ℕ)) :
    Meets lim P pMain d [src,N,raw,flags,n,p,modulus h J,hist,dst,codes,work,0]
      μ (LightSourceBuild.time N n p (modulus h J) U 0 (endpointBound h J))
      (fun _ ν => (∀ i < n, ν (dst+i) = (leftWeights o (p : ℤ) B b (sets i) : ℤ)) ∧
        Kept μ ν hist) := by
  have run := S.meets (d := d) (μ := μ) (src := src) (N := N) (raw := raw)
    (flags := flags) (n := n) (p := p) (m := modulus h J) (hist := hist) (dst := dst)
    (codes := codes) (work := work) (U := U) (D := 0) (E := endpointBound h J) (shift := 0)
    (fun i => endpointLeft o (sets i)) (fun i => if LeftAllowed o (sets i) then 1 else 0)
    hw hd hp (modulus_pos h J) hsrc hraw hflags hhist hdst hcodes hspace (by simp)
    hword hvalues hrawRead (fun i _ => endpointLeft_abs_le o (sets i)) hflagRead
    (fun i _ => by split <;> omega)
  refine run.mono le_rfl ?_
  rintro r ν ⟨out,_,kept⟩
  refine ⟨?_,kept⟩
  intro i hi
  rw [out i hi,left_value o p B b sets (fun j => μ (src+j)) e hinput i]

theorem meets_right {β : Type*} [DecidableEq β] {pMain : ℕ}
    (S : LightSourceBuild.Procs P pMain)
    {μ : ℕ → ℤ} {h J src N raw flags n p hist dst codes work U D : ℕ} {shift : ℤ}
    (o : Occurrences h J) (C : Finset β) (c : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (e : Fin N ≃ C)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 0 < p)
    (hsrc : src+N ≤ hist) (hraw : raw+n ≤ hist) (hflags : flags+n ≤ hist)
    (hhist : hist+modulus h J ≤ dst) (hdst : dst+n ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : LightSourceBuild.space work p U D (endpointBound h J) ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceBuild.word p (modulus h J) U D (endpointBound h J) : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hinput : ∀ i : Fin N, μ (src+i.val) = c (e i))
    (hrawRead : ∀ i < n, μ (raw+i) = endpointRight o (sets i))
    (hflagRead : ∀ i < n, μ (flags+i) = (if RightAllowed o (sets i) then 1 else 0 : ℕ)) :
    Meets lim P pMain d [src,N,raw,flags,n,p,modulus h J,hist,dst,codes,work,shift]
      μ (LightSourceBuild.time N n p (modulus h J) U D (endpointBound h J))
      (fun _ ν => (∀ i < n, ν (dst+i) = (rightWeights o (p : ℤ) shift C c (sets i) : ℤ)) ∧
        Kept μ ν hist) := by
  have run := S.meets (d := d) (μ := μ) (src := src) (N := N) (raw := raw)
    (flags := flags) (n := n) (p := p) (m := modulus h J) (hist := hist) (dst := dst)
    (codes := codes) (work := work) (U := U) (D := D) (E := endpointBound h J) (shift := shift)
    (fun i => endpointRight o (sets i)) (fun i => if RightAllowed o (sets i) then 1 else 0)
    hw hd hp (modulus_pos h J) hsrc hraw hflags hhist hdst hcodes hspace hshift
    hword hvalues hrawRead (fun i _ => endpointRight_abs_le o (sets i)) hflagRead
    (fun i _ => by split <;> omega)
  refine run.mono le_rfl ?_
  rintro r ν ⟨out,_,kept⟩
  refine ⟨?_,kept⟩
  intro i hi
  rw [out i hi,right_value o p shift C c sets (fun j => μ (src+j)) e hinput i]

end ThreeSum.LightBlockSourceBuild
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


