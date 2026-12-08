-- Prove2me | Definitions.hex_33.hex_03.Def_BorderPrefix433D03
-- name    : BorderPrefix433D03
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:08:33.738081+00:00
-- url     : https://prove2.me/theorems/33035112-12f0-587e-b33d-5b6d897f353a
-- title:
--   Bank and address checks for signed routing
-- statement:
--   The address checks and broadcast model describe how an indexed bank, label row and cube supply the literal routing data. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/RoutingISACellBankProof.lean

import Mathlib
import Definitions.hex_8c.hex_ef.Def_BorderPrefix433D02
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CubeMeanFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {z : ℕ}

/-- A single endpoint has probability numerator one while free and zero or the full
denominator after its label is pinned. -/
def factor (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℕ :=
  if c ∈ s then if x c = v then z+1 else 0 else 1

/-- The endpoint numerator fits the common one-symbol denominator. -/
theorem factor_le (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor s x c v ≤ z+1 := by unfold factor; split_ifs <;> omega

/-- Fixing an unrelated cell leaves this endpoint's probability unchanged. -/
theorem factor_unaffected (s : Finset C) (x : C → Fin (z+1)) (c k : C) (v t : Fin (z+1)) (hk : k ≠ c) :
    factor (insert c s) (Function.update x c v) k t = factor s x k t := by simp [factor,hk]

theorem one_sdiff (s : Finset C) (c : C) :
    ({c} \ s : Finset C) = if c ∈ s then ∅ else {c} := by
  ext i; by_cases hc : c ∈ s <;> simp [hc] <;> aesop

variable [Fintype C]

/-- The data numerator represents exactly the conditioned one-endpoint probability. -/
theorem factor_datum (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    (factor s x c v : ℝ) = (z+1 : ℝ)*pinnedChance (datum (fun _ : Unit => c) v ()) s x := by
  by_cases hc : c ∈ s <;> by_cases hv : x c = v <;>
    simp [factor,pinnedChance,datum,one_sdiff,hc,hv] <;> field_simp

/-- The two endpoint numerators represent the conditioned joint cable probability
even when the two requested labels coincide. Only the cable's cells must be distinct. -/
theorem factor_cable (s : Finset C) (x : C → Fin (z+1)) (a b : C) (u v : Fin (z+1)) (hne : a ≠ b) :
    (factor s x a u * factor s x b v : ℕ) = (z+1 : ℝ)^2*
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
  have dis : Disjoint (datum (fun _ : Unit => a) u ()).sites (datum (fun _ : Unit => b) v ()).sites := by
    simp [datum,hne]
  have together := pinned_independent (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x dis
  have hit_product (y : C → Fin (z+1)) :
      hit (datum (fun _ : Unit => a) u ()) y * hit (datum (fun _ : Unit => b) v ()) y =
      hit (cable (fun _ : Unit => a) (fun _ => b) u v ()) y := by
    by_cases hu : y a = u <;> by_cases hv : y b = v <;> simp [hit,datum,cable,hne.symm,hu,hv]
  have combined : jointChance (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x =
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
    rw [← expect_pinned_product,← expect_pinned_hit]; simp_rw [hit_product]
  rw [Nat.cast_mul,factor_datum s x a u,factor_datum s x b v,← combined,together]
  ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACheckLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Running register interpretation after `i` low coordinates have been scanned. -/
structure Prefix (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  key : z.reg 9 = q
  axis : z.reg 20 = i
  place : z.reg 21 = l.d^i
  pairPlace : z.reg 22 = (l.d*l.d)^i
  vertexPlace : z.reg 23 = 2^(i-1)
  flag : z.reg 24 = kind l.d (q/l.Z) (q%l.Z) i
  rank : z.reg 25 = cubeRank l.d (q/l.Z) (q%l.Z) i
  orient : z.reg 26 = orientation l.d (q/l.Z) (q%l.Z) i
  vertex : z.reg 27 = vertexNo l.d (q/l.Z) (q%l.Z) i
  left : z.reg 28 = q/l.Z
  right : z.reg 29 = q%l.Z
  memory : z.mem = orig

theorem sort_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    sortDigits.evalNat p m r = Function.update (Function.update (Function.update r 32 (min (r 30) (r 31)))
      33 (max (r 30) (r 31))) 34 (if r 31 < r 30 then r 1 else r 0) := by
  by_cases h : r 31 < r 30
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_right h.le,max_eq_left h.le]
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_left (le_of_not_gt h),max_eq_right (le_of_not_gt h)]

theorem flag_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateFlag.evalNat p m r = Function.update r 24 (if r 30 = r 31 then r 0 else r 24) := by
  by_cases h : r 30 = r 31 <;> simp [updateFlag,Code.evalNat,h]

theorem vertex_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateVertex.evalNat p m r =
      Function.update (Function.update (Function.update (Function.update r
        26 (if r 20 = r 0 then r 34 else r 26))
        35 (if r 20 = r 0 then r 35 else r 34*r 23))
        27 (if r 20 = r 0 then r 27 else r 27+r 34*r 23))
        23 (if r 20 = r 0 then r 23 else r 23+r 23) := by
  funext j
  by_cases h : r 20 = r 0 <;> by_cases h26 : j=26 <;> by_cases h35 : j=35 <;>
    by_cases h27 : j=27 <;> by_cases h23 : j=23 <;>
    simp_all (config := {decide := true}) [updateVertex,Code.block,Code.evalNat,addressOp,Function.update]

theorem accumulate_fields (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    let out := accumulate.evalNat p m s
    out 20 = s 20+s 1 ∧ out 21 = s 21*s 3 ∧ out 22 = s 22*s 10 ∧
    out 23 = (if s 20=s 0 then s 23 else s 23+s 23) ∧
    out 24 = (if s 30=s 31 then s 0 else s 24) ∧ out 25 = s 25+s 32*s 22 ∧
    out 26 = (if s 20=s 0 then s 34 else s 26) ∧
    out 27 = (if s 20=s 0 then s 27 else s 27+s 34*s 23) ∧ out 28 = s 28 ∧ out 29 = s 29 := by
  dsimp only
  simp only [accumulate,Code.block,Code.evalNat,flag_eval,vertex_eval,addressOp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sort_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    sortDigits.safeReadOnly w p m r := by
  simp [sortDigits,Code.block,Code.safeReadOnly]

theorem flag_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateFlag.safeReadOnly w p m r := by simp [updateFlag,Code.safeReadOnly]

theorem vertex_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateVertex.safeReadOnly w p m r ↔ r 20 ≠ r 0 →
      r 34*r 23 < 2^w ∧ r 27+r 34*r 23 < 2^w ∧ r 23+r 23 < 2^w := by
  by_cases h : r 20 = r 0 <;> simp (config := {decide := true}) [updateVertex,Code.block,
    Code.evalNat,addressOp,addressOpFits,Code.safeReadOnly,h,Function.update]

theorem sumVertex_succ (d u v i : ℕ) (hi : i ≠ 0) :
    vertexNo d u v (i+1) = vertexNo d u v i + flip d u v i * 2^(i-1) := by
  simp [vertexNo,Finset.sum_range_succ,hi]

theorem sumRank_succ (d u v i : ℕ) :
    cubeRank d u v (i+1) = cubeRank d u v i + pairDigit d u v i * (d*d)^i := by
  simp [cubeRank,Finset.sum_range_succ]

theorem flip_eq (d u v i : ℕ) : flip d u v i = if digit d v i < digit d u i then 1 else 0 := by
  by_cases h : digit d v i < digit d u i <;> simp [flip,h]

theorem vertexPlace_succ {i : ℕ} (h : i ≠ 0) : 2^(i-1)+2^(i-1) = 2^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ]
  simp; omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem body_spec (p : Arg → ℕ) (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState)
    (st : Prefix l q i orig z) {w : ℕ} (fit : l.Fits w) (hi : i < l.axes) :
    body.safeReadOnly w p z.mem z.reg ∧ Prefix l q (i+1) orig ⟨body.evalNat p z.mem z.reg,z.mem⟩ := by
  let u := q/l.Z
  let v := q%l.Z
  have r0 : z.reg 0 = 0 := st.ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r3 : z.reg 3 = l.d := st.ready 3 (by decide) (by decide)
  have r10 : z.reg 10 = l.d*l.d := st.ready 10 (by decide) (by decide)
  have hp : 0 < l.d^i := pow_pos fit.positive _
  have hsq : (l.d*l.d)^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_right (Nat.mul_pos fit.positive fit.positive) hi).trans_lt
    rw [l.radixPower]
    have := fit.directory
    omega
  have hplace : l.d^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fit.positive) (i+1)).trans_lt hsq
  have hrank := (cubeRank_lt l.d u v (i+1) fit.positive).trans hsq
  have hv' := (vertexNo_lt l.d u v (i+1)).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit.vertices)
  have hpair := (pairDigit_lt l.d u v i fit.positive).trans fit.radix
  have hsucc := fit.axes
  have hsum : cubeRank l.d u v i + pairDigit l.d u v i * (l.d*l.d)^i < 2^w := sumRank_succ .. ▸ hrank
  have hterm : pairDigit l.d u v i * (l.d*l.d)^i < 2^w := (Nat.le_add_left ..).trans_lt hsum
  have hmin : min (digit l.d u i) (digit l.d v i)*l.d < 2^w := (Nat.le_add_right ..).trans_lt hpair
  have hplace' : l.d^i*l.d < 2^w := by simpa only [pow_succ] using hplace
  have hsq' : (l.d*l.d)^i*(l.d*l.d) < 2^w := by simpa only [pow_succ] using hsq
  have hincr : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt fit.axes
  have bits (h : i ≠ 0) : flip l.d u v i * 2^(i-1) < 2^w ∧
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) < 2^w ∧ 2^(i-1)+2^(i-1) < 2^w := by
    rw [sumVertex_succ _ _ _ _ h] at hv'
    exact ⟨(Nat.le_add_left ..).trans_lt hv', hv', (vertexPlace_succ h) ▸
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans_lt fit.vertices⟩
  have deq (x : ℕ) : x / l.d^i % l.d = digit l.d x i := rfl
  have peq : min (digit l.d u i) (digit l.d v i) * l.d + max (digit l.d u i) (digit l.d v i) = pairDigit l.d u v i := rfl
  have keep := body.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  have or0 : orientation l.d u v (i+1) = if i=0 then flip l.d u v i else orientation l.d u v i := by
    by_cases h : i=0 <;> simp [orientation,h]
  have vnext : vertexNo l.d u v (i+1) = if i=0 then vertexNo l.d u v i else
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) := by
    by_cases h : i=0 <;> simp [vertexNo,Finset.sum_range_succ,h]
  let r := prepare.evalNat p z.mem z.reg
  have kept (j : Reg) (hj : j.val < 30) : r j = z.reg j := prepare.evalNat_protected _ _ _ (by decide) j hj
  have hl : z.reg 28 = u := st.left
  have hr : z.reg 29 = v := st.right
  have prepOK : prepare.safeReadOnly w p z.mem z.reg := by
    simp (disch := decide) only [prepare,Code.block,Code.safeReadOnly,Code.evalNat,sort_safe,sort_eval,
      Function.update_self,Function.update_of_ne,addressOpFits,addressOp,st.place,hl,hr,r3,deq,
      hp,fit.positive,hmin,peq,hpair,and_true]
  have r30 : r 30 = digit l.d u i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,r3,deq]
  have r31 : r 31 = digit l.d v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hr,r3,deq]
  have r32 : r 32 = pairDigit l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r3,deq,peq]
  have r34 : r 34 = flip l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r0,r1,r3,deq,flip_eq]
  change (prepare.safeReadOnly w p z.mem z.reg ∧ accumulate.safeReadOnly w p z.mem r) ∧
    Prefix l q (i+1) orig ⟨accumulate.evalNat p z.mem r,z.mem⟩
  have rf : r 24 = kind l.d u v i := (kept _ (by decide)).trans st.flag
  have rr : r 25 = cubeRank l.d u v i := (kept _ (by decide)).trans st.rank
  have ro : r 26 = orientation l.d u v i := (kept _ (by decide)).trans st.orient
  have rv : r 27 = vertexNo l.d u v i := (kept _ (by decide)).trans st.vertex
  have r20 := (kept 20 (by decide)).trans st.axis
  have r21 := (kept 21 (by decide)).trans st.place
  have r22 := (kept 22 (by decide)).trans st.pairPlace
  have r23 := (kept 23 (by decide)).trans st.vertexPlace
  have rr0 := (kept 0 (by decide)).trans r0
  have rr1 := (kept 1 (by decide)).trans r1
  have rr3 := (kept 3 (by decide)).trans r3
  have rr10 := (kept 10 (by decide)).trans r10
  constructor
  · refine ⟨prepOK,?_⟩
    simp (disch := decide) only [accumulate,Code.block,Code.evalNat,Code.safeReadOnly,flag_eval,vertex_eval,
      flag_safe,vertex_safe,addressOp,addressOpFits,Function.update_self,Function.update_of_ne,
      r20,r21,r22,r23,r32,r34,rr,rv,rr0,rr1,rr3,rr10,hterm,hsum,hsq',hplace',hincr,true_and,and_true]
    exact bits
  · obtain ⟨f20,f21,f22,f23,f24,f25,f26,f27,f28,f29⟩ := accumulate_fields p z.mem r
    refine ⟨fun j hj hj' => (keep j (by omega)).trans (st.ready j hj hj'),(keep 9 (by decide)).trans st.key,
      ?_,?_,?_,?_,?_,?_,?_,?_,f28.trans ((kept _ (by decide)).trans st.left),
      f29.trans ((kept _ (by decide)).trans st.right),st.memory⟩
    · simpa only [r20,rr1] using f20
    · simpa only [r21,rr3,pow_succ] using f21
    · simpa only [r22,rr10,pow_succ] using f22
    · rw [r20,rr0,r23] at f23
      by_cases e : i=0
      · simpa [e] using f23
      · simpa only [ite_eq_right e,vertexPlace_succ e,Nat.add_sub_cancel] using f23
    · simpa only [r30,r31,rr0,rf,kind] using f24
    · simpa only [rr,r32,r22,sumRank_succ] using f25
    · rw [r20,rr0,r34,ro] at f26
      exact f26.trans or0.symm
    · rw [r20,rr0,rv,r34,r23] at f27
      exact f27.trans vnext.symm

theorem start_spec (p : Arg → ℕ) (l : Layout) (q : ℕ) (z : NatState)
    (ready : l.Ready z) (key : z.reg 9 = q) {w : ℕ} (fit : l.Fits w) :
    start.safeReadOnly w p z.mem z.reg ∧ Prefix l q 0 z.mem ⟨start.evalNat p z.mem z.reg,z.mem⟩ := by
  have r0 : z.reg 0 = 0 := ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide) (by decide)
  have r5 : z.reg 5 = l.Z := ready 5 (by decide) (by decide)
  have hp : 0 < l.Z := pow_pos fit.positive _
  have keep := start.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  constructor
  · simp (disch := decide) [start,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,r5,hp]
  · refine ⟨fun j hj hj' => (keep j (by omega)).trans (ready j hj hj'), (keep 9 (by decide)).trans key, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) [start,Code.block,Code.evalNat,addressOp,cubeRank,vertexNo,kind,orientation,r0,r1,r5,key]

/-- The completed native scan returns the kind, cube rank, orientation and
vertex number, leaving every shared-memory word intact. -/
theorem run_kernel {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (ready : l.Ready (.ofWords s m))
    (key : readings s 9 = q) :
    BoundedRun pub mac kernel s m (start.slots+l.axes*(body.slots+1)+1)
      (Prefix l q l.axes (readings m)) := by
  obtain ⟨safe,out⟩ := start_spec (readings pub) l q (.ofWords s m) ready key fit
  obtain ⟨es,t,hr,hc,hread⟩ := start.runReadOnly pub mac m s safe
  have init : BoundedRun pub mac start s m start.slots (Prefix l q 0 (readings m)) :=
    ⟨es,t,m,hr,hc,by change Prefix l q 0 _ ⟨readings t,readings m⟩; rw [hread]; exact out⟩
  have step (i : ℕ) (hi : i < l.axes) (u : Bank w) (mu : Memory w) (st : Prefix l q i (readings m) (.ofWords u mu)) :
      BoundedRun pub mac body u mu body.slots (Prefix l q (i+1) (readings m)) := by
    obtain ⟨fits,hout⟩ := body_spec (readings pub) l q i (readings m) (.ofWords u mu) st fit hi
    obtain ⟨fs,y,run,hcap,hy⟩ := body.runReadOnly pub mac mu u fits
    exact ⟨fs,y,mu,run,hcap,by change Prefix l q (i+1) _ ⟨readings y,readings mu⟩; rw [hy]; exact hout⟩
  have loop (u : Bank w) (mu : Memory w) (st : Prefix l q 0 (readings m) (.ofWords u mu)) :=
    run_counted_loop pub mac 20 4 body l.axes body.slots (fun i => Prefix l q i (readings m))
      (fun _ _ h => ⟨h.axis,h.ready 4 (by decide) (by decide)⟩) step 0 (Nat.zero_le _) u mu st
  simpa only [kernel, Nat.sub_zero, Nat.add_assoc] using init.seq loop

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- All addresses and cumulative values actually used by a row fit the physical word. -/
def Phase.room (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) : Prop :=
  let B := 2^w
  match p with
  | .clear => l.heads+i < B ∧ l.data+i < B
  | .cable =>
    let b := l.cables+i*3
    b+2 < B ∧ l.heads+a.mem b < B ∧ l.heads+a.mem (b+1) < B ∧
      l.nodes+(i*2+1)*4+3 < B ∧ i*2+2 < B ∧ a.cableTotal+a.mem (b+2) < B
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+a.mem (b+4)
    b+6 < B ∧ dest < B ∧ a.mem dest+a.mem (b+6) < B ∧ a.dataTotal+a.mem (b+6) < B
  | .cableBins => l.cableMean+i < B
  | .dataBins => l.dataMean+i < B ∧ a.dataTotal*l.labels < B

set_option maxHeartbeats 4000000 in
/-- The native row preserves the cursor and configuration, and implements the
linked insertion, width aggregation or bin write exactly. -/
theorem Phase.row_eval (p : Phase) (l : Layout) (a : Acc) (z : NatState) (pub : Arg → ℕ)
    (i : ℕ) (h : Ready l a z) (hc : z.reg 20 = i) :
    let t := p.row.fixedEval pub z
    Ready l (p.step l i a) t ∧ t.reg 20 = i := by
  obtain ⟨params,ct,dt,mem⟩ := h
  constructor
  · constructor
    · intro j hj
      exact (Code.fixedEval_protected _ _ _ (lo := 18) (by cases p <;> decide) _ hj).trans (params j hj)
    · cases p <;>
        simp (config := { decide := true }) [Phase.step, Phase.row, insertNode, push, Code.block,
          Code.fixedEval,Code.evalNat,addressOp,params,Layout.param,ct,dt,mem,hc,Nat.add_assoc]; split <;> simp_all
  · cases p <;> simp (config := { decide := true }) [Phase.row, insertNode, Code.block,Code.fixedEval,Code.evalNat,hc]; split <;> simp_all

set_option maxHeartbeats 4000000 in
/-- The natural address and volume bounds imply every primitive operation of the row
is valid on the actual finite word bank. -/
theorem Phase.row_safe (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) (z : NatState)
    (pub : Arg → ℕ) (h : Ready l a z) (hc : z.reg 20 = i) (bounds : p.room l w i a) :
    p.row.fixedSafe w pub z := by
  obtain ⟨params,ct,dt,mem⟩ := h
  cases p <;>
    simp (config := { decide := true }) [Phase.row,insertNode,Code.block, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      params,Layout.param,ct,dt,mem,hc,Nat.add_assoc] <;>
    simp [Phase.room,Nat.add_assoc] at bounds <;> omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Current cell, candidate, ordered bin and two directory bases. -/
structure Query where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Cell being assigned. -/
  cell : ℕ
  /-- Candidate label. -/
  cand : ℕ
  /-- Source bin. -/
  src : ℕ
  /-- Destination bin. -/
  dst : ℕ
  /-- Labels array address. -/
  labels : ℕ
  /-- Incidence-node array address. -/
  nodes : ℕ

/-- The physical parameters that are common to every cable in a bin. -/
def Query.loaded (q : Query) (z : NatState) := z.reg 0 = q.Z ∧ z.reg 1 = q.cell ∧
  z.reg 2 = q.cand ∧ z.reg 3 = q.src ∧ z.reg 4 = q.dst ∧ z.reg 20 = 1 ∧
  z.reg 21 = q.labels ∧ z.reg 23 = 0 ∧ z.reg 29 = q.nodes ∧ z.reg 30 = 4

/-- The two incident contributions read from the label of the opposite endpoint. -/
def Query.weights (q : Query) (m : ℕ → ℕ) (e : Incident) : ℕ × ℕ :=
  let otherBin := if e.dir = 0 then q.dst else q.src
  let ownBin := if e.dir = 0 then q.src else q.dst
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) otherBin e.width
  (old, edgeAfter q.Z q.cand ownBin old)

/-- Bounds for each visited row address and its indirectly read label. -/
def Query.room (q : Query) (w : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → Prop
  | _, [] => True
  | ptr, e :: es => nodeAddr q.nodes ptr + 3 < 2^w ∧ q.labels+e.other < 2^w ∧
      e.width * q.Z^2 < 2^w ∧ q.room w m (m (nodeAddr q.nodes ptr)) es

/-- The two sums of all rows in this incident list. -/
def Query.sums (q : Query) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  ((es.map (fun e => (q.weights m e).1)).sum, (es.map (fun e => (q.weights m e).2)).sum)

theorem stable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m tr t mt} (r : Runs pub macros c s m tr t mt) (q : Query)
    (h : q.loaded (.ofWords s m))
    (keep : ∀ k ∈ ([0,1,2,3,4,20,21,23,29,30] : List Reg), c.keeps k = true) :
    q.loaded (.ofWords t mt) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩
  unfold Query.loaded NatState.ofWords readings at *
  simp only [r.keepsReg (keep 0 (by decide)),r.keepsReg (keep 1 (by decide)),
    r.keepsReg (keep 2 (by decide)),r.keepsReg (keep 3 (by decide)),
    r.keepsReg (keep 4 (by decide)),r.keepsReg (keep 20 (by decide)),r.keepsReg (keep 21 (by decide)),
    r.keepsReg (keep 23 (by decide)),r.keepsReg (keep 29 (by decide)),r.keepsReg (keep 30 (by decide))]
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩

theorem cost_append {w : ℕ} (a b : List (TeamRAM.Event w)) :
    traceCost (a++b) = traceCost a + traceCost b := VPVNP.RAMBuckets.cost_append ..

theorem same_memory {w : ℕ} {a b : Memory w} (h : readings a = readings b) : a = b := by
  funext k; exact Fin.ext (congrFun h k)

theorem row_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    (e : Incident) (ptr : ℕ) (hp : (s 24).val = ptr) (live : 0 < ptr)
    (dir : readings m (nodeAddr q.nodes ptr+1) = e.dir)
    (other : readings m (nodeAddr q.nodes ptr+2) = e.other)
    (width : readings m (nodeAddr q.nodes ptr+3) = e.width)
    (room : nodeAddr q.nodes ptr + 3 < 2^w) (lab : q.labels+e.other < 2^w)
    (mass : e.width*q.Z^2 < 2^w)
    (lo : (s 26).val + (q.weights (readings m) e).1 < 2^w)
    (hi : (s 27).val + (q.weights (readings m) e).2 < 2^w) :
    ∃ tr t, Runs pub macros scanStep s m tr t m ∧ traceCost tr ≤ 23 ∧
      q.loaded (.ofWords t m) ∧ (t 24).val = readings m (nodeAddr q.nodes ptr) ∧
      (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
  let z := NatState.ofWords s m
  have hzload : q.loaded z := h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,_,h₂₉,h₃₀⟩ := hzload
  change z.mem _ = _ at dir other width
  have hptr : z.reg 24 = ptr := hp
  have safe := readNode_safe w (readings pub) z h₂₀ h₃₀ (hptr ▸ live)
    (by simpa only [h₂₉,hptr] using room) (by simpa only [h₂₁,h₂₉,hptr,other] using lab)
  obtain ⟨gs,b,mb,read,rcost,he⟩ := readNode.runFixed pub macros s m safe
  obtain ⟨next,hd,ho,hw,hl,hm,_⟩ := readNode_eval (readings pub) z h₂₀ h₃₀
  rw [← he] at next hd ho hw hl hm
  have me : mb = m := same_memory hm
  subst mb
  rw [h₂₉,hptr] at next hd ho hw hl
  rw [h₂₁,other] at hl
  rw [dir] at hd
  rw [other] at ho
  rw [width] at hw
  have hb := stable read q h (by decide)
  obtain ⟨b₀,b₁,b₂,b₃,b₄,_⟩ := hb
  obtain ⟨u,edge,old,new,_⟩ := edgeContrib_run (pub := pub) (macros := macros) (m := m) b
    (by change 0 < (NatState.ofWords b m).reg 0; simpa only [b₀] using hz)
    (by change (NatState.ofWords b m).reg 8 * (NatState.ofWords b m).reg 0 ^ 2 < _; simpa only [hw,b₀] using mass)
  change (b 0).val = _ at b₀
  change (b 1).val = _ at b₁
  change (b 2).val = _ at b₂
  change (b 3).val = _ at b₃
  change (b 4).val = _ at b₄
  change (b 5).val = _ at hd
  change (b 6).val = _ at ho
  change (b 7).val = _ at hl
  change (b 8).val = _ at hw
  change (b 24).val = _ at next
  simp only [b₀,b₁,b₂,b₃,b₄,hd,ho,hl,hw] at old new
  have a : (u 9).val = (q.weights (readings m) e).1 := old
  have d : (u 10).val = (q.weights (readings m) e).2 := new
  have e26 : u 26 = s 26 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have e27 : u 27 = s 27 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have usafe : addWeights.fixedSafe w (readings pub) (.ofWords u m) := by
    simpa [addWeights, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
      addressOpFits, NatState.ofWords, readings, Function.update, a,d,e26,e27] using And.intro lo hi
  obtain ⟨fs,t,mt,add,acost,ae⟩ := addWeights.runFixed pub macros u m usafe
  have mt' : mt = m := same_memory (congrArg NatState.mem ae)
  subst mt
  have values : (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
    have eqr := congrArg NatState.reg ae
    simpa [addWeights, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, readings,
      Function.update, a,d,e26,e27] using And.intro (congrFun eqr 26) (congrFun eqr 27)
  have rr : Runs pub macros scanStep s m _ t m := read.seq (edge.seq add)
  have ce := edge.deterministic_cost edgeContrib_deterministic
  simp only [List.length_replicate] at ce
  refine ⟨_,t,rr,?_,stable rr q h (by decide),?_,values⟩
  ·
    rw [cost_append,cost_append]
    change traceCost gs ≤ 12 at rcost
    change traceCost fs ≤ 2 at acost
    omega
  · rw [add.keepsReg (k := 24) (by decide),edge.keepsReg (k := 24) (by decide)]
    exact next

/-- The actual loop returns the sum of the old and new scaled contributions in
registers 26 and 27. Each visited node costs at most 24 ticks including its guard. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    {ptr : ℕ} {es : List Incident} (hp : (s 24).val = ptr)
    (chain : Chain (readings m) q.nodes ptr es) (room : q.room w (readings m) ptr es)
    (lo : (s 26).val + (q.sums (readings m) es).1 < 2^w)
    (hi : (s 27).val + (q.sums (readings m) es).2 < 2^w) :
    ∃ tr t, Runs pub macros scan s m tr t m ∧ traceCost tr ≤ 24*es.length+1 ∧
      (t 26).val = (s 26).val + (q.sums (readings m) es).1 ∧
      (t 27).val = (s 27).val + (q.sums (readings m) es).2 := by
  induction chain generalizing s with
  | nil =>
    have hz' := h.2.2.2.2.2.2.2.1
    exact ⟨_,s,.whileDone (show ¬ (s 23).val < (s 24).val by omega),by change 1 ≤ 24*0+1; decide,
      by simp [Query.sums], by simp [Query.sums]⟩
  | @cons ptr e es live hd ho hw _ ih =>
    rcases room with ⟨hr,hl,hm,rest⟩
    have sums : q.sums (readings m) (e::es) =
      ((q.weights (readings m) e).1+(q.sums (readings m) es).1,
       (q.weights (readings m) e).2+(q.sums (readings m) es).2) := by simp [Query.sums]
    rw [sums] at lo hi ⊢
    obtain ⟨gs,b,run,cost,loaded,next,old,new⟩ := row_run pub macros q hz s m h e ptr hp
      live hd ho hw hr hl hm (by omega) (by omega)
    obtain ⟨fs,t,tail,tc,t₁,t₂⟩ := ih b loaded next rest (by omega) (by omega)
    have zero : (s 23).val = 0 := h.2.2.2.2.2.2.2.1
    refine ⟨_,t,.whileStep (show (s 23).val < (s 24).val by omega) run tail,?_,by omega,by omega⟩
    change 1+traceCost (gs++fs) ≤ _
    rw [cost_append,List.length_cons,Nat.mul_succ]
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

/-- Interface between the cell loop and the fitted scoring and cache fragments.
The two memory images describe the state before a cell and immediately after
committing its cache. Writing its selected label links the latter to the next cell. -/
structure AssignmentPass (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a b : Code) (cells base : ℕ) (trialCost commitCost : ℕ → ℕ) (f : ℕ → Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) (Image Committed : ℕ → Memory w → Prop) : Prop where
  /-- Fixed bound, unit increment and base address of the label array. -/
  values : ∀ s, Ready s → (s 19).val = cells ∧ (s 20).val = 1 ∧ (s 21).val = base
  /-- Scratch assignments of the outer loop preserve the static parameters. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 1 ∨ r = 2 ∨ r = 22 → ∀ v, Ready (Function.update s r v)
  /-- Each label store fits in the word-addressed array. -/
  room : ∀ c < cells, base+c < 2^w
  /-- Every trial at the current physical cache computes the corresponding score. -/
  trial : ∀ c < cells, ∀ m, Image c m →
    SelectionTrial pub macros m a (trialCost c) (f c) (fun s => Ready s ∧ (s 1).val = c)
  /-- The bin commit leaves the current ordinal and winning label in place. -/
  keeps : b.keeps 1 = true ∧ b.keeps 17 = true
  /-- Committing the winner updates the cache and preserves already assigned label words. -/
  commit : ∀ c < cells, ∀ s m, Ready s → (s 1).val = c → Image c m →
    (s 2).val = (Cube.firstMinimum (f c)).val →
    ∃ es t mt, Runs pub macros b s m es t mt ∧ traceCost es ≤ commitCost c ∧
      Ready t ∧ Committed c mt ∧ ∀ j < c, mt (base+j) = m (base+j)
  /-- The single label store produces the next mathematical prefix and cache image. -/
  advance : ∀ c < cells, ∀ m, Committed c m → ∀ v : Word w, v.val = (Cube.firstMinimum (f c)).val →
    Image (c+1) (Function.update m (base+c) v)

/-- Prefix of the public labels already realized at their true word addresses. -/
def Prefix (base : ℕ) (f : ℕ → Fin (z+1) → ℕ) (c : ℕ) (m : Memory w) : Prop :=
  ∀ j < c, (m (base+j)).val = (Cube.firstMinimum (f j)).val

theorem append_prefix {m m' : Memory w} {c : ℕ} (h : Prefix base f c m)
    (old : ∀ j < c, m' (base+j) = m (base+j)) {v : Word w}
    (hv : v.val = (Cube.firstMinimum (f c)).val) :
    Prefix base f (c+1) (Function.update m' (base+c) v) := by
  intro j hj
  by_cases he : j = c
  · simpa [he] using hv
  · have hl : j < c := by omega
    rw [Function.update_of_ne (show base+j ≠ base+c by omega),old j hl]
    exact h j hl

theorem store_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) :
    ∃ es t, Runs pub macros storeLabel s m es t (Function.update m (base+c) (s 17)) ∧
      traceCost es = 3 ∧ Ready t ∧ (t 1).val = c+1 := by
  let addr := s 21 + s 1
  let u := Function.update s 22 addr
  have rv : Runs pub macros (.binary .add 22 21 1) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu : Ready u := ctx.write _ hr 22 (by simp) _
  have huaddr : (u 22).val = base+c := by
    simp only [u,Function.update_self,addr,Fin.val_add,(ctx.values s hr).2.2,h₁,
      Nat.mod_eq_of_lt (ctx.room c hc)]
  have huword : u 17 = s 17 := Function.update_of_ne (by decide) ..
  have sw := Runs.store pub macros 22 17 u m
  rw [huaddr,huword] at sw
  let t := Function.update u 1 (u 1 + u 20)
  let m' := Function.update m (base+c) (s 17)
  have inc : Runs pub macros (.binary .add 1 1 20) u m' [tick w] t m' := Runs.localStep m' rfl rfl
  have hu₁ : (u 1).val = c := by simpa (config := {decide := true}) [u] using h₁
  have fit : cells < 2^w := (ctx.values s hr).1 ▸ (s 19).isLt
  refine ⟨_,t,rv.seq (sw.seq inc),rfl,ctx.write _ hu 1 (by simp) _,?_⟩
  simp only [t,Function.update_self,Fin.val_add,hu₁,(ctx.values u hu).2.1,
    Nat.mod_eq_of_lt (show c+1 < 2^w by omega)]

/-- One cell's native trace establishes the next cache image and the extended
prefix of least-minimum labels. The allowance includes its enclosing loop guard. -/
theorem step_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (step a b) s m es t mt ∧
      1+traceCost es ≤ cellTicks z trialCost commitCost c ∧ Ready t ∧
      (t 1).val = c+1 ∧ Image (c+1) mt ∧ Prefix base f (c+1) mt := by
  obtain ⟨es,u,sel,et,⟨hu,hu₁⟩,hwin,_⟩ := select_run (ctx.trial c hc m image) s ⟨hr,h₁⟩
  let v := Function.update u 2 (u 17)
  have copy : Runs pub macros (.copy 2 17) u m [tick w] v m := Runs.localStep m rfl rfl
  have hv := ctx.write u hu 2 (by simp) (u 17)
  have hv₁ : (v 1).val = c := by simpa (config := {decide := true}) [v] using hu₁
  have hv₂ : (v 2).val = (Cube.firstMinimum (f c)).val := by simpa [v] using hwin
  obtain ⟨fs,p,mp,com,ft,hp,im',old⟩ := ctx.commit c hc v m hv hv₁ image hv₂
  have hp₁ := (congrArg Fin.val (com.keepsReg ctx.keeps.1)).trans hv₁
  have hp₁₇ : (p 17).val = (Cube.firstMinimum (f c)).val := by
    rw [com.keepsReg ctx.keeps.2]
    simpa (config := {decide := true}) [v] using hwin
  obtain ⟨gs,t,st,gt,ht,ht₁⟩ := store_run ctx hc p mp hp hp₁
  refine ⟨_,t,_,sel.seq (copy.seq (com.seq st)),?_,ht,ht₁,ctx.advance c hc mp im' _ hp₁₇,
    append_prefix pre old hp₁₇⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1+(traceCost es + (1+(traceCost fs + traceCost gs))) ≤ _
  unfold cellTicks
  omega

/-- The outer program returns after the last cell. Readback at each address is
exactly the first minimizing label for that stage's score, with the final cache
image present in the same memory. Its total work is the sum of the actual
per-cell allowances and the terminating guard. -/
theorem assign_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c ≤ cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (assign a b) s m es t mt ∧
      traceCost es ≤ (∑ j ∈ Finset.Ico c cells, cellTicks z trialCost commitCost j)+1 ∧
      Ready t ∧ (t 1).val = cells ∧ Image cells mt ∧ Prefix base f cells mt := by
  by_cases live : c < cells
  · have guard : s 1 < s 19 := Fin.lt_def.mpr (by simpa only [h₁,(ctx.values s hr).1] using live)
    obtain ⟨es,u,mu,one,et,hu,hu₁,im',pre'⟩ := step_run ctx live s m hr h₁ image pre
    obtain ⟨fs,t,mt,rest,ft,ht,ht₁,im'',pre''⟩ := assign_run ctx live u mu hu hu₁ im' pre'
    refine ⟨_,t,mt,Runs.whileStep guard one rest,?_,ht,ht₁,im'',pre''⟩
    change 1+traceCost (es++fs) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,Finset.sum_eq_sum_Ico_succ_bot live]
    change 1+(traceCost es + traceCost fs) ≤ _
    change traceCost fs ≤ (∑ j ∈ Finset.Ico (c+1) cells, cellTicks z trialCost commitCost j)+1 at ft
    omega
  · obtain rfl : c = cells := by omega
    have guard : ¬ s 1 < s 19 := by simp only [Fin.lt_def,h₁,(ctx.values s hr).1,lt_self_iff_false,not_false_eq_true]
    exact ⟨_,s,m,Runs.whileDone guard,by simp; rfl,hr,h₁,image,pre⟩
termination_by cells-c

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def PrefixBest {r : ℕ} (f : Fin (r+1) → ℕ) (i : ℕ) (b : Fin (r+1)) : Prop :=
  b.val < i ∧ ∀ j : Fin (r+1), j.val < i → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

theorem prefix_step {r i : ℕ} (f : Fin (r+1) → ℕ) {b : Fin (r+1)}
    (hi : i < r+1) (h : PrefixBest f i b) :
    PrefixBest f (i+1) (if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b) := by
  by_cases hc : f ⟨i,hi⟩ < f b
  · rw [ite_eq_left hc]
    refine ⟨Nat.lt_succ_self _, fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hj' := (h.2 j (by omega)).1
      exact ⟨hc.le.trans hj',fun hz => False.elim (hc.not_ge (hj'.trans hz))⟩
  · rw [ite_eq_right hc]
    refine ⟨h.1.trans (Nat.lt_succ_self _), fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_of_not_gt hc, fun _ => h.1.le⟩
    · exact h.2 j (by omega)

/-- Exact native cost and output of the team minimum search. -/
theorem run_teamMinimum {w r : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base : ℕ) (f : Fin (r+1) → ℕ)
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (h3 : readings s 3 = r+1)
    (h6 : readings s 6 = base) (hm : ∀ j, readings m (base+j.val) = f j)
    (hb : ∀ j : Fin (r+1), base+j.val < 2^w) :
    BoundedRun pub macros teamMinimum s m (12*(r+1)) (fun z =>
      (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧ z.mem = readings m ∧
        z.reg 10 = (firstMinimum f).val ∧ z.reg 11 = f (firstMinimum f)) := by
  let P (i : ℕ) (z : NatState) := (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧
    z.mem = readings m ∧ z.reg 9 = i ∧ ∃ b : Fin (r+1),
      z.reg 10 = b.val ∧ z.reg 11 = f b ∧ PrefixBest f i b
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = r+1 :=
    ⟨h.2.2.1, (h.1 3 (by decide)).trans h3⟩
  have step (i : ℕ) (hi : i < r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros minimumStep u mu 9 (P (i+1)) := by
    let z := NatState.ofWords u mu
    obtain ⟨hs,hm',h9,b,h10,h11,hbest⟩ := h
    change z.reg 9 = i at h9
    change z.reg 10 = b.val at h10
    change z.reg 11 = f b at h11
    have h1' : z.reg 1 = 1 := (hs 1 (by decide)).trans h1
    have h6' : z.reg 6 = base := (hs 6 (by decide)).trans h6
    have hval : z.mem (base+i) = f ⟨i,hi⟩ := (congrFun hm' (base+i)).trans (hm ⟨i,hi⟩)
    have haddr : base+i < 2^w := hb ⟨i,hi⟩
    have hR : r+1 < 2^w := h3 ▸ (show readings s 3 < _ from (s 3).isLt)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi hR
    have hsaf : minimumStep.fixedSafe w (readings pub) z := by
      by_cases hc : f ⟨i,hi⟩ < f b <;>
        simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, h1', h6', h9,h11,
          haddr,hval,inc,hc]
    apply (minimumStep.runFixed pub macros u mu hsaf).mono (by decide)
    rintro y rfl
    refine ⟨fun j hj => (minimumStep.fixedEval_protected _ z (by decide) j hj).trans (hs j hj), ?_⟩
    refine ⟨?_,?_,(if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b), ?_, ?_, prefix_step f hi hbest⟩ <;>
      by_cases hc : f ⟨i,hi⟩ < f b <;>
      simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, ← show z = NatState.ofWords u mu from rfl, h9,h10,h11,h1',h6',hm ⟨i,hi⟩,hc,
        show z.mem = readings m from hm']
  have start := minimumStart.runFixed pub macros s m (by
    simp [minimumStart, Code.block, Code.fixedSafe, Code.safeReadOnly])
  have run := start.seq (b := .whileLt 9 3 minimumStep) (t := (r+1-1)*(9+1)+1)
    (Q := P (r+1)) (fun u mu hu => run_counted_loop pub macros 9 3 minimumStep (r+1) 9
      P regs step 1 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => minimumStart.fixedEval_protected _ _ (by decide) j hj, rfl, ?_, 0, ?_, ?_, ?_⟩
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h1]
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h0]
        · simpa (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h6] using hm 0
        · refine ⟨by simp, fun j hj => ?_⟩
          obtain rfl : j = 0 := Fin.ext (by simpa using hj)
          exact ⟨le_rfl,fun _ => le_rfl⟩))
  apply run.mono (by change 3+(r+1-1)*(9+1)+1 ≤ 12*(r+1); omega)
  rintro z ⟨hs,hm',_,b,h10,h11,hb'⟩
  have he := (firstMinimum_eq_iff f b).2
    ⟨fun j => (hb'.2 j j.isLt).1, fun j => (hb'.2 j j.isLt).2⟩
  exact ⟨hs,hm',he.symm ▸ h10, he.symm ▸ h11⟩

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- Prefix of the `j`-th column in the row-major claimed table. -/
def sumAt (mem : ℕ → ℕ) (base dim j k : ℕ) : ℕ :=
  ∑ l ∈ range k, mem (base+l*dim+j)

/-- Shared memory after storing the first `columns` totals. -/
def image (mem : ℕ → ℕ) (base target dim rows columns : ℕ) (x : ℕ) :=
  if target ≤ x ∧ x < target+columns then sumAt mem base dim (x-target) rows else mem x

theorem store_image (mem : ℕ → ℕ) (base target dim rows j : ℕ) :
    Function.update (image mem base target dim rows j) (target+j) (sumAt mem base dim j rows) =
      image mem base target dim rows (j+1) := by
  funext x
  by_cases he : x = target+j
  · subst x
    simp [image]
  · rw [Function.update_of_ne he]
    have same : (target ≤ x ∧ x < target+j) ↔ (target ≤ x ∧ x < target+(j+1)) := by omega
    simp only [image, same]

def ready (base target dim rows : ℕ) (z : NatState) :=
  z.reg 30 = base ∧ z.reg 31 = target ∧ z.reg 32 = dim ∧ z.reg 33 = rows ∧ z.reg 36 = 1

theorem ready_keep {base target dim rows : ℕ} {z : NatState} {c : Code} (env : Arg → ℕ)
    (h : ready base target dim rows z) (pr : c.protects 37 = true) :
    ready base target dim rows (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected _ z pr 30 (by decide)).trans h.1,
    (c.fixedEval_protected _ z pr 31 (by decide)).trans h.2.1,
    (c.fixedEval_protected _ z pr 32 (by decide)).trans h.2.2.1,
    (c.fixedEval_protected _ z pr 33 (by decide)).trans h.2.2.2.1,
    (c.fixedEval_protected _ z pr 36 (by decide)).trans h.2.2.2.2⟩

/-- Execute the complete sparse public header pass. Every claimed word is
read exactly once and each returned total is the corresponding mathematical
column sum, including when the column or row count is zero. -/
theorem run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base target dim rows cap : ℕ)
    (rb : (r 30).val = base) (rt : (r 31).val = target) (rd : (r 32).val = dim)
    (rr : (r 33).val = rows) (one : 1 < 2^w)
    (srcRoom : base+rows*dim ≤ 2^w) (dstRoom : target+dim ≤ 2^w)
    (sep : base+rows*dim ≤ target ∨ target+dim ≤ base)
    (wordRoom : rows*cap < 2^w)
    (bounded : ∀ j < dim, ∀ k < rows, readings m (base+k*dim+j) ≤ cap) :
    BoundedRun pub mac program r m (cost dim rows) fun z =>
      z.mem = image (readings m) base target dim rows dim := by
  let sums := sumAt (readings m) base dim
  let img := image (readings m) base target dim rows
  let P j z := ready base target dim rows z ∧ z.reg 37 = j ∧ z.mem = img j
  have preg j z (h : P j z) : z.reg 37 = j ∧ z.reg 32 = dim := ⟨h.2.1,h.1.2.2.1⟩
  have pstep j (hj : j < dim) (u : Bank w) (mm : Memory w) (hz : P j (.ofWords u mm)) :
      BoundedRun pub mac column u mm (7*rows+6) (P (j+1)) := by
    let Q k z := P j z ∧ z.reg 38 = k ∧ z.reg 39 = sums j k
    have qreg k z (h : Q k z) : z.reg 38 = k ∧ z.reg 33 = rows := ⟨h.2.1,h.1.1.2.2.2.1⟩
    have qstep k (hk : k < rows) (v : Bank w) (mv : Memory w) (hq : Q k (.ofWords v mv)) :
        BoundedRun pub mac entry v mv 6 (Q (k+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,h38,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have stride : k*dim+j < rows*dim :=
        (Nat.add_lt_add_left hj _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right dim hk)
      have addr : base+k*dim+j < 2^w := by omega
      have keep : img j (base+k*dim+j) = readings m (base+k*dim+j) := by
        unfold img image
        rw [ite_eq_right (by omega)]
      have load : (NatState.ofWords v mv).mem (base+k*dim+j) = readings m (base+k*dim+j) := (congrFun hm _).trans keep
      have next : sums j (k+1) = sums j k + readings m (base+k*dim+j) := sum_range_succ ..
      have sumFit : sums j (k+1) < 2^w := by
        calc
          _ ≤ ∑ _ ∈ range (k+1), cap :=
            sum_le_sum fun l hl => bounded j hj l ((mem_range.mp hl).trans_le hk)
          _ = (k+1)*cap := by simp
          _ ≤ rows*cap := Nat.mul_le_mul_right cap hk
          _ < _ := wordRoom
      have safe : entry.fixedSafe w (readings pub) z := by
        have vfit : k+1 < 2^w := Nat.lt_of_le_of_lt hk (rr ▸ (r 33).isLt)
        simp (config := {decide := true}) [entry,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h30,h32,h36,h37,h38,h39,load]
        omega
      apply (entry.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),
        (entry.fixedEval_protected _ z (by decide : entry.protects 38 = true) 37 (by decide)).trans h37,hm⟩,?_,?_⟩ <;>
        simp (config := {decide := true}) [entry,Code.block,Code.fixedEval,Code.evalNat,addressOp,
          h30,h32,h36,h37,h38,h39,load,next]
    have start := beginColumn.runFixed pub mac u mm (by
      simp [beginColumn,Code.block,Code.fixedSafe,Code.safeReadOnly])
    have initQ (v : Bank w) (mv : Memory w) (h : NatState.ofWords v mv =
        beginColumn.fixedEval (readings pub) (.ofWords u mm)) : Q 0 (.ofWords v mv) := by
      rw [h]
      refine ⟨⟨ready_keep _ hz.1 (by decide),
        (beginColumn.fixedEval_protected _ _ (by decide : beginColumn.protects 38 = true) 37 (by decide)).trans hz.2.1,
        hz.2.2⟩,?_,?_⟩ <;> simp (config := {decide := true}) [beginColumn,Code.block,Code.fixedEval,Code.evalNat,sums,sumAt]
    have finish (v : Bank w) (mv : Memory w) (hq : Q rows (.ofWords v mv)) :
        BoundedRun pub mac endColumn v mv 3 (P (j+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,_,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have safe : endColumn.fixedSafe w (readings pub) z := by
        have inc : j+1 < 2^w := Nat.lt_of_le_of_lt hj (rd ▸ (r 32).isLt)
        simp (config := {decide := true}) [endColumn,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h31,h36,h37]
        omega
      apply (endColumn.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),?_,?_⟩
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h36,h37]
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h31,h37,h39,hm,
          img,sums,store_image]
    have stage := start.seq fun v mv hh => (run_counted_loop pub mac 38 33 entry rows 6 Q qreg qstep 0
      (Nat.zero_le _) v mv (initQ v mv hh)).seq finish
    exact stage.mono (by change 2+((rows-0)*(6+1)+1+3) ≤ _; omega) fun _ h => h
  have initial := init.runFixed pub mac r m (by
    change 1 < 2^w ∧ 0 < 2^w
    omega)
  have p0 (u : Bank w) (mm : Memory w) (he : NatState.ofWords u mm = init.fixedEval (readings pub) (.ofWords r m)) :
      P 0 (.ofWords u mm) := by
    rw [he]
    refine ⟨?_,?_,?_⟩
    · simp (config := {decide := true}) [ready,init,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,rb,rt,rd,rr]
    · simp (config := {decide := true}) [init,Code.block,Code.fixedEval,Code.evalNat]
    · funext x
      simp [init,Code.block,Code.fixedEval,Code.evalNat,img,image,NatState.ofWords]
  have stage := initial.seq fun u mm he => run_counted_loop pub mac 37 32 column dim (7*rows+6) P
    preg pstep 0 (Nat.zero_le _) u mm (p0 u mm he)
  exact stage.mono (by unfold cost; change 2+((dim-0)*(7*rows+6+1)+1) ≤ _; rw [Nat.sub_zero]; exact le_of_eq (by ring)) fun _ h => h.2.2

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Prefix memory is the input cache on a trial and the updated cache on a commit. -/
def PassBins.memory (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if commit then b.image m i else m

/-- Register 16 accumulates the trial sum and is preserved during commit. -/
def PassBins.total (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (score i : ℕ) : ℕ :=
  if commit then score else score + b.score m i

/-- Arithmetic requirements of the cache-update instructions at the current bin. -/
def PassBins.fits (b : PassBins) (commit : Bool) (w : ℕ) (m : ℕ → ℕ) (score i : ℕ) : Prop :=
  if commit then
    b.before i ≤ b.image m i (b.addr i) ∧
      b.image m i (b.addr i) - b.before i + b.after i < 2^w
  else score + b.score m i + m (b.addr i) * b.after i < 2^w

theorem update_result (b : PassBins) (commit : Bool) (env : Arg → ℕ)
    (m : ℕ → ℕ) (z : NatState) (w score i : ℕ)
    (hm : z.mem = b.memory commit m i) (hs : z.reg 16 = b.total commit m score i)
    (hi : z.reg 37 = i) (ho : z.reg 20 = 1) (ha : z.reg 31 = b.addr i)
    (hb : z.reg 26 = b.before i) (hn : z.reg 27 = b.after i)
    (fit : b.fits commit w m score i) (inc : i+1 < 2^w) :
    (passUpdate commit).fixedSafe w env z ∧
    let out := (passUpdate commit).fixedEval env z
    out.reg 37 = i+1 ∧ out.reg 16 = b.total commit m score (i+1) ∧
      out.mem = b.memory commit m (i+1) := by
  cases commit <;> simp only [PassBins.fits, PassBins.total, PassBins.memory,
    Bool.false_eq_true, ite_false, ite_true] at hm hs fit ⊢
  · have prod : m (b.addr i) * b.after i < 2^w := by omega
    simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,fit,inc,
      prod,PassBins.score_succ,← Nat.add_assoc]
  · simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,hb,
      fit.1,fit.2,inc,PassBins.image]

theorem pass_kept (commit : Bool) (bin : Code) (k : Reg) (keep : (pass commit bin).keeps k) :
    k ≠ 37 ∧ bin.keeps k = true ∧ (passUpdate commit).keeps k = true := by
  simpa [pass,Code.keeps] using keep

/-- Register 20 supplies one and register 39 supplies the directory length. -/
theorem pass_control_keeps (commit : Bool) (bin : Code) (k : Reg)
    (which : k = 20 ∨ k = 39) (hb : bin.keeps k = true) : (pass commit bin).keeps k = true := by
  rcases which with rfl | rfl <;> cases commit <;> simp (config := {decide := true})
    [pass,passUpdate,Code.block,Code.keeps,hb]

/-- Execute the physical bin pass from a word bank. The bin evaluator is invoked only
with the actual memory image of the previously visited ordinals. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (bin : Code) (b : PassBins) (s : Bank w) (m : Memory w)
    (G cost : ℕ) (bound : (s 39).val = G) (one : (s 20).val = 1)
    (control : ∀ k ∈ ([16,20,37,39] : List Reg), bin.keeps k = true)
    (kernel : ∀ i < G, ∀ (t : Bank w) (mt : Memory w),
      (∀ k, (pass commit bin).keeps k = true → t k = s k) →
      (t 37).val = i → readings mt = b.memory commit (readings m) i →
      ∃ es u, Runs pub macros bin t mt es u mt ∧ traceCost es ≤ cost ∧
        (u 26).val = b.before i ∧ (u 27).val = b.after i ∧ (u 31).val = b.addr i)
    (fit : ∀ i < G, b.fits commit w (readings m) (s 16).val i) :
    ∃ es t mt, Runs pub macros (pass commit bin) s m es t mt ∧
      traceCost es ≤ G*(cost+6)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let P i (z : NatState) := (∀ k, (pass commit bin).keeps k = true → z.reg k = (s k).val) ∧
    z.reg 37 = i ∧ z.reg 16 = b.total commit (readings m) (s 16).val i ∧
    z.mem = b.memory commit (readings m) i
  have regs i z (h : P i z) : z.reg 37 = i ∧ z.reg 39 = G :=
    ⟨h.2.1,(h.1 39 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans bound⟩
  let body := Code.seq bin (passUpdate commit)
  have step (i : ℕ) (hi : i < G) (t : Bank w) (mt : Memory w) (h : P i (.ofWords t mt)) :
      BoundedRun pub macros body t mt (cost+5) (P (i+1)) := by
    obtain ⟨es,u,ru,cu,ub,un,ua⟩ := kernel i hi t mt (fun k hk => Fin.ext (h.1 k hk)) h.2.1 h.2.2.2
    have kept (k : Reg) (hk : k ∈ ([16,20,37,39] : List Reg)) : u k = t k :=
      ru.keepsReg (control k hk)
    have tOne := (h.1 20 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans one
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (bound ▸ (s 39).isLt)
    obtain ⟨safe,next⟩ := update_result b commit (readings pub) (readings m) (.ofWords u mt) w (s 16).val i
      h.2.2.2 ((congrArg Fin.val (kept 16 (by decide))).trans h.2.2.1)
      ((congrArg Fin.val (kept 37 (by decide))).trans h.2.1)
      ((congrArg Fin.val (kept 20 (by decide))).trans tOne) ua ub un (fit i hi) inc
    obtain ⟨fs,v,mv,rv,cv,ev⟩ := (passUpdate commit).runFixed pub macros u mt safe
    have rr : Runs pub macros body t mt (es++fs) v mv := ru.seq rv
    refine ⟨_,v,mv,rr,?_,?_,?_⟩
    · have slots : (passUpdate commit).slots ≤ 5 := by cases commit <;> decide
      exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cu (cv.trans slots))
    · intro k hk
      have keep := pass_kept commit bin k hk
      exact (congrArg Fin.val (rr.keepsReg (Bool.and_eq_true_iff.mpr keep.2))).trans (h.1 k hk)
    · rw [ev]
      exact next
  let init := Function.update s (37 : Reg) (0 : Word w)
  have initRun : Runs pub macros (.constant 37 0) s m [tick w] init m := Runs.localStep m rfl rfl
  have initState : P 0 (.ofWords init m) := by
    refine ⟨fun k hk => congrArg Fin.val (Function.update_of_ne (pass_kept commit bin k hk).1 ..),?_,?_,?_⟩
    · simp [init,NatState.ofWords,readings]
    · cases commit <;> simp (config := {decide := true})
        [init,NatState.ofWords,readings,PassBins.total,PassBins.score]
    · cases commit <;> rfl
  obtain ⟨es,t,mt,run,hc,h⟩ := run_counted_loop pub macros 37 39 body G (cost+5)
    P regs step 0 (Nat.zero_le _) init m initState
  refine ⟨_,t,mt,initRun.seq run,?_,h.2⟩
  change 1 + traceCost es ≤ _
  simp only [Nat.sub_zero] at hc
  change traceCost es ≤ G*(cost+6)+1 at hc
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public, ordered endpoint view of the shared list. -/
def Layout.view (l : Layout) (s t : ℕ) := l.banks + l.stride*(s*l.groups+t)

/-- The crossing width read from the declared row at the chosen coordinate. -/
def Layout.crossWidth (l : Layout) (m : ℕ → ℕ) (s t : ℕ) :=
  m (l.lengths+(s*l.groups+t)*l.axes+l.axis)

/-- All seven words in the actual shared record. Its kind and source-base fields are zero. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (s t : ℕ) : Fin 7 → ℕ :=
  ![0,m (l.owners+s),m (l.owners+t),l.selectors+l.crossWidth m s t,0,l.view s t,l.view t s]

/-- Count of completed rows before visiting ordered inner index `s` in outer group `t`. -/
def Layout.rowIndex (l : Layout) (s t : ℕ) := l.dataCount + t.choose 2 + s

/-- Base word address of an output record. -/
def Layout.address (l : Layout) (i : ℕ) := l.records+7*i

/-- Seven actual scalar word stores for a descriptor. -/
def writeRow (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m a (f 0)) (a+1) (f 1)) (a+2) (f 2)) (a+3) (f 3))
    (a+4) (f 4)) (a+5) (f 5)) (a+6) (f 6)

/-- Read back any of the seven words after the native store sequence. -/
theorem writeRow_inside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (j : Fin 7) :
    writeRow m a f (a+j.val) = f j := by
  fin_cases j <;> simp [writeRow]

/-- The store sequence changes no memory outside its single output record. -/
theorem writeRow_outside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (x : ℕ) (h : x < a ∨ a+7 ≤ x) :
    writeRow m a f x = m x := by
  unfold writeRow
  repeat rw [Function.update_of_ne (by omega)]

/-- Persistent frame registers throughout emission. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => l.groups | 4 => l.axes | 5 => l.axis | 6 => l.owners
  | 7 => l.lengths | 8 => l.selectors | 9 => l.banks | 10 => l.stride | 11 => l.records
  | 12 => l.dataCount | _ => 0

/-- Public setup fields are resident in registers zero through twelve. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → z.reg j = l.regValue j.val

/-- Scratch-only row operations preserve the loaded frame. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Square addresses and the extent of the compact descriptor array fit the word size.
Input words are outside the output region. The view stride covers every declared list. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame and the secondary declaration header are addressable. -/
  headers : l.frame+86 < 2^w ∧ l.header+6 < 2^w
  /-- Group count fits the outer loop counter. -/
  groupFit : l.groups < 2^w
  /-- The chosen axis is a legal coordinate. -/
  axisFit : l.axis < l.axes
  /-- Numeric pair indices fit. -/
  square : l.groups^2 < 2^w
  /-- The entire declared width matrix is addressable. -/
  lengthsFit : l.lengths+l.groups^2*l.axes ≤ 2^w
  /-- The group-owner map is addressable. -/
  ownersFit : l.owners+l.groups ≤ 2^w
  /-- The width of one shared list fits and does not exceed its reserved stride. -/
  widthFit : ∀ t < l.groups, ∀ s < t, l.selectors + l.crossWidth before s t ≤ l.stride
  /-- Each possible ordered endpoint buffer is addressable. -/
  viewsFit : l.banks+l.stride*l.groups^2 ≤ 2^w
  /-- Output record count and byte extent. -/
  countFit : l.dataCount+l.groups.choose 2 < 2^w
  /-- Seven consecutive words are reserved for every data and shared row. -/
  recordsFit : l.address (l.dataCount+l.groups.choose 2) ≤ 2^w
  /-- All width, owner and frame words needed during emission are outside the output records. -/
  separate : ∀ t < l.groups, ∀ s < t, ∀ x ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13],
    x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x

/-- Every completed output row is correct and addresses outside the completed prefix
retain their original values, including the input data records. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (next : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The seven actual fields of each completed pair. -/
  rows : ∀ t < l.groups, ∀ s < t, l.rowIndex s t < next → ∀ j : Fin 7,
    mem (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- All words outside the completed interval. -/
  outside : ∀ x, x < l.address l.dataCount ∨ l.address next ≤ x → mem x = before x

/-- Distinct oriented pairs occupy distinct compact descriptor indices. -/
theorem Layout.rowIndex_inj {l : Layout} {s t s' t' : ℕ} (hs : s < t) (hs' : s' < t')
    (he : l.rowIndex s t = l.rowIndex s' t') : s = s' ∧ t = t' := by
  dsimp [rowIndex] at he
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
    · exact h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
  subst t'
  exact ⟨by omega,rfl⟩

/-- Completed rows and outside words remain exact after emitting the next pair. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {s t : ℕ} (ht : t < l.groups) (hs : s < t)
    (h : l.Image before (l.rowIndex s t) mem) :
    l.Image before (l.rowIndex s t+1) (writeRow mem (l.address (l.rowIndex s t)) (l.row before s t)) := by
  constructor
  · intro t' _ s' hs' hnext j
    by_cases he : l.rowIndex s' t' = l.rowIndex s t
    · obtain ⟨rfl,rfl⟩ := l.rowIndex_inj hs' hs he
      exact writeRow_inside ..
    · rw [writeRow_outside]
      · exact h.rows t' (by assumption) s' hs' (by omega) j
      · left
        dsimp [Layout.address]
        have := j.isLt
        omega
  · intro x hx
    have hge : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    rw [writeRow_outside]
    · apply h.outside
      dsimp [Layout.address] at *
      omega
    · dsimp [Layout.address] at *
      omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Numeric contents of the group-assignment frame. -/
structure Layout.Frame (l : Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop where
  teamCount : mem (frame+1) = l.r+1
  groupCount : mem (frame+74) = l.groups
  weightBase : mem (frame+75) = l.weights
  totalBase : mem (frame+76) = l.totals
  ownerBase : mem (frame+77) = l.owners

/-- Every parameter used by the scheduler is read from its physical frame. -/
theorem run_loadTeamLayout {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (fit : readings pub 0+77 < 2^w) (h : l.Frame (readings pub 0) (readings m)) :
    BoundedRun pub macros loadTeamLayout s m loadTeamLayout.slots
      (fun z => l.Ready z ∧ z.mem = readings m) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 77) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by omega)
  apply (loadTeamLayout.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedEval,
        readFrame_fixedEval,Code.evalNat,NatState.ofWords,h.teamCount,h.groupCount,
        h.weightBase,h.totalBase,h.ownerBase]
  · simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedSafe,Code.safeReadOnly,
      safe _ _ _ (by decide : (1 : Word 8).val ≤ 77), safe _ _ _ (by decide : (74 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (75 : Word 8).val ≤ 77), safe _ _ _ (by decide : (76 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (77 : Word 8).val ≤ 77)]
    by_contra he; subst w; simp at fit

/-- Initialization produces precisely the empty group prefix, preserving all
addresses outside the team-total array. -/
theorem run_clearTotals {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub macros clearTotals s m (4*(l.r+1)+2)
      (fun z => l.Ready z ∧ Tables l ws (readings m) 0 z.mem) := by
  let b := Code.block [.binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 9 = i ∧
    z.mem = zeroPrefix l.totals i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = l.r+1 :=
    ⟨h.2.1,h.1.teamCount⟩
  have step (i : ℕ) (hi : i < l.r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1.zeroReg
    have h1 : z.reg 1 = 1 := h.1.oneReg
    have h6 : z.reg 6 = l.totals := h.1.totalBase
    have h9 : z.reg 9 = i := h.2.1
    have hf : l.totals+i < 2^w := al.totalsFit ⟨i,hi⟩
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.1.teamCount ▸ (u 3).isLt)
    have safe : b.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [b,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
        Code.safeReadOnly,addressOpFits,h6,h9,h1,hf,inc]
    apply (b.runFixed pub macros u mu safe).mono (by decide)
    rintro y rfl
    refine ⟨h.1.congr (fun j hj => b.fixedEval_protected _ _ (by decide) j hj),?_,?_⟩
    · change (b.fixedEval _ z).reg 9 = i+1
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h9,h1]
    · change (b.fixedEval _ z).mem = _
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h6,h9,h0]
      rw [show z.mem = _ from h.2.2,extend_zeroPrefix]
  have run := ((Code.copy 9 0).runFixed pub macros s m trivial).seq (b := .whileLt 9 3 b)
    (t := (l.r+1-0)*(3+1)+1) (Q := P (l.r+1)) (fun u mu hu =>
    run_counted_loop pub macros 9 3 b (l.r+1) 3 P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj),?_,?_⟩
      · simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg
      · funext a
        simp [zeroPrefix,Code.fixedEval,NatState.ofWords]))
  apply run.mono (by change 1+(l.r+1-0)*(3+1)+1 ≤ 4*(l.r+1)+2; omega)
  rintro z ⟨hz,_,hm⟩
  rw [hm]
  refine ⟨hz,⟨?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩⟩
  · intro j
    simp [zeroPrefix,loads,j.isLt]
  · intro a ht _
    have hn : ¬ (l.totals ≤ a ∧ a < l.totals+(l.r+1)) := by
      rintro ⟨hlo,hhi⟩
      exact ht ⟨a-l.totals,by omega⟩ (by dsimp; omega)
    simp [zeroPrefix,hn]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamBudgetFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public frame words read at entry. -/
structure Layout.Fields (l : Layout) (frame : ℕ) (m : ℕ → ℕ) : Prop where
  teams : m (frame+1) = l.teams
  X₀ : m (frame+31) = l.X₀
  totals : m (frame+76) = l.totals

/-- Word bounds for preparing limits and addressing all the total words. -/
structure Layout.Fits (l : Layout) (frame w : ℕ) : Prop where
  frameFit : frame+76 < 2^w
  million : 1000000 < 2^w
  scaled : 1000000*l.X₀ < 2^w
  allScaled : 1000000*l.X₀*l.teams < 2^w
  address : ∀ i < l.teams, l.totals+i < 2^w

/-- Sum of the initial segment of actual team-total words. -/
def Layout.prefix (l : Layout) (mem : ℕ → ℕ) (i : ℕ) := ∑ k ∈ Finset.range i, mem (l.totals+k)

/-- Successful scan state, including exact remaining budget and all memory words. -/
structure Prefix (l : Layout) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  mem : z.mem = m
  cursor : z.reg 0 = i
  one : z.reg 1 = 1
  teams : z.reg 2 = l.teams
  totals : z.reg 3 = l.totals
  limit : z.reg 4 = l.teamLimit
  remaining : z.reg 5 = l.totalLimit - l.prefix m i
  within : l.prefix m i ≤ l.totalLimit

/-- Actual frame reads return both integer caps and the empty prefix. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (h : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    BoundedRun pub macros setup s m setup.slots (Prefix l (readings m) 0) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 76) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by have := fit.frameFit; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    constructor <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
        Code.evalNat,addressOp,NatState.ofWords,Layout.teamLimit,Layout.totalLimit,Layout.prefix,
        h.teams,h.totals,h.X₀]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,readFrame_fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,
      safe _ _ _ (by decide : (1:Word 8).val ≤ 76),safe _ _ _ (by decide : (76:Word 8).val ≤ 76),
      safe _ _ _ (by decide : (31:Word 8).val ≤ 76), h.teams,h.X₀,fit.million,fit.scaled,fit.allScaled]
    have hv := fit.million
    have hw : w ≠ 0 := by rintro rfl; simp at hv
    omega

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

/-- Sum of the first rows in one column of a physical row-major array. -/
def columnPrefix (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) : ℕ :=
  ∑ r ∈ range k, mem (l.claimed + (r*l.coordinates+j))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Summed width of a descriptor prefix, before any division into bits. -/
def sumWidth (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWidth f i + f i

/-- Allocation of disjoint output intervals after both public input tables. -/
structure Allocated (l : Layout) : Prop where
  /-- Cable input finishes before chooser scratch. -/
  cables : l.cables+l.cableCount*3 ≤ l.heads
  /-- Data input finishes before chooser scratch. -/
  deliveries : l.deliveries+l.deliveryCount*7 ≤ l.heads
  /-- End of the per-cell heads. -/
  heads : l.heads+l.cells ≤ l.nodes
  /-- End of the paired four-word incidence nodes. -/
  nodes : l.nodes+l.cableCount*8 ≤ l.data
  /-- End of the per-cell demand words. -/
  data : l.data+l.cells ≤ l.cableMean
  /-- End of the directed-pair mean table. -/
  cableMean : l.cableMean+l.labels*l.labels ≤ l.dataMean

/-- The two source tables agree with the unmodified input. -/
def Inputs (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ k < l.heads, mem k = before k

/-- The three decoded cable columns survive all scratch writes. -/
theorem Inputs.cable {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.cableCount) : cableAt l t i = cableAt l m i := by
  dsimp only [cableAt]
  have b := al.cables
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

/-- The two delivery columns used for aggregation survive all scratch writes. -/
theorem Inputs.delivery {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.deliveryCount) : deliveryAt l t i = deliveryAt l m i := by
  dsimp only [deliveryAt]
  have b := al.deliveries
  rw [h _ (by omega),h _ (by omega)]

/-- State of the directory after clearing a prefix of cells, processing cable and
delivery prefixes, and filling prefixes of the two mean arrays. -/
structure View (l : Layout) (m : ℕ → ℕ) (a : Acc) (cells cables deliveries pairs bins : ℕ) : Prop where
  /-- Unmodified source region. -/
  input : Inputs l m a.mem
  /-- The list at each initialized head has the specified incident rows. -/
  lists : ∀ c < cells, Linked a.mem l.nodes (2*cables) (a.mem (l.heads+c))
    (incidents (cableAt l m) c cables)
  /-- Total deliveries to each initialized cell. -/
  data : ∀ c < cells, a.mem (l.data+c) = sumWidth
    (fun i => if (deliveryAt l m i).1 = c then (deliveryAt l m i).2 else 0) deliveries
  /-- Original total of live cable widths. -/
  cableTotal : a.cableTotal = sumWidth (liveWidth ∘ cableAt l m) cables
  /-- Original total of delivery widths. -/
  dataTotal : a.dataTotal = sumWidth (Prod.snd ∘ deliveryAt l m) deliveries
  /-- Initialized cable bins scaled by the common denominator. -/
  pairs : ∀ k < pairs, a.mem (l.cableMean+k) = a.cableTotal
  /-- Initialized data bins scaled by the common denominator. -/
  bins : ∀ k < bins, a.mem (l.dataMean+k) = a.dataTotal*l.labels

/-- Empty directories satisfy all prefix claims before initialization. -/
theorem View.empty (l : Layout) (m : ℕ → ℕ) : View l m ⟨m,0,0⟩ 0 0 0 0 0 :=
  ⟨fun _ _ => rfl,by simp,by simp,rfl,rfl,by simp,by simp⟩

/-- Zeroing both words of the next cell initializes its head and its data demand. -/
theorem View.clear {l m a i} (v : View l m a i 0 0 0 0) (al : Allocated l) (hi : i < l.cells) :
    View l m (Phase.clear.step l i a) (i+1) 0 0 0 0 := by
  have sep := al.heads
  have nn := al.nodes
  constructor
  · intro k hk
    simpa only [Phase.step,Function.update_of_ne (show k ≠ l.data+i by omega),
      Function.update_of_ne (show k ≠ l.heads+i by omega)] using v.input k hk
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.heads+k) = 0
    rw [Function.update_of_ne (by omega)]
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega)]
      exact v.lists k (by omega)
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.data+k) = 0
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact v.data k (by omega)
  · exact v.cableTotal
  · exact v.dataTotal
  · simp
  · simp

theorem view_push_input {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t)
    (al : Allocated l) (c n : ℕ) (e : Incident) :
    Inputs l m (push t l.heads l.nodes n c e.dir e.other e.width) := by
  intro k hk
  have sep := al.heads
  exact (push_outside _ _ _ _ _ _ _ _ _ (by omega) (Or.inl (by omega))).trans (h k hk)

/-- One live cable is added to exactly its two cells in the correct orientations.
An absorbed cable leaves the lists and volumes intact. -/
theorem View.cable {l m a i} (v : View l m a l.cells i 0 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.cableCount) :
    View l m (Phase.cable.step l i a) l.cells (i+1) 0 0 0 := by
  let e := cableAt l m i
  have same := v.input.cable al hi
  have s : a.mem (l.cables+i*3) = e.src := congrArg Cable.src same
  have d : a.mem (l.cables+i*3+1) = e.dst := congrArg Cable.dst same
  have w : a.mem (l.cables+i*3+2) = e.width := congrArg Cable.width same
  have endpoints := ep.cables i hi
  change e.src < l.cells ∧ e.dst < l.cells at endpoints
  by_cases eq : e.src = e.dst
  · simp only [Phase.step,s,d,ite_eq_left eq]
    refine ⟨v.input,?_,v.data,?_,v.dataTotal,by simp,by simp⟩
    · intro c hc
      simp only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_left eq]
      exact (v.lists c hc).copy (by omega) (fun _ _ _ => rfl)
    · simpa only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,ite_eq_left eq,Nat.add_zero] using v.cableTotal
  · let m1 := push a.mem l.heads l.nodes (i*2) e.src 0 e.dst e.width
    let m2 := push m1 l.heads l.nodes (i*2+1) e.dst 1 e.src e.width
    simp only [Phase.step,s,d,w,ite_eq_right eq]
    refine ⟨view_push_input (view_push_input v.input al e.src (i*2) ⟨0,e.dst,e.width⟩)
      al e.dst (i*2+1) ⟨1,e.src,e.width⟩,?_,?_,?_,v.dataTotal,by simp,by simp⟩
    · let ls c := incidents (cableAt l m) c i
      have old : ∀ k < l.cells, Linked a.mem l.nodes (i*2) (a.mem (l.heads+k)) (ls k) := by
        simpa only [Nat.mul_comm i 2] using v.lists
      let e1 : Incident := ⟨0,e.dst,e.width⟩
      let e2 : Incident := ⟨1,e.src,e.width⟩
      have added := push_lists e1 old al.heads endpoints.1
      intro c hc
      have twice := push_lists e2 added al.heads endpoints.2 c hc
      simpa only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_right eq,
        show 2*(i+1) = i*2+1+1 by omega] using twice
    · intro c hc
      have hh := al.heads
      have nn := al.nodes
      have outside1 : m1 (l.data+c) = a.mem (l.data+c) := by apply push_outside <;> omega
      have outside2 : m2 (l.data+c) = m1 (l.data+c) := by apply push_outside <;> omega
      exact outside2.trans (outside1.trans (v.data c hc))
    · simp only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,
        ite_eq_right eq,v.cableTotal]

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM

/-- Register contents for the entries which survive both size computations. -/
structure Static (l : Inputs) (r : Reg → ℕ) : Prop where
  /-- Cursor increment. -/
  one : r 1 = 1
  /-- Initial output cursor. -/
  header : r 20 = l.header
  /-- Computed rows. -/
  actual : r 21 = l.header+13
  /-- Declared rows. -/
  claimed : r 22 = l.header+13+l.entries
  /-- Length of each row array. -/
  entries : r 23 = l.entries
  /-- Start of the directional totals. -/
  totals : r 24 = l.header+13+2*l.entries
  /-- Direction count. -/
  a : r 25 = l.a
  /-- Initial coordinate value. -/
  chosen : r 26 = 0
  /-- Number of blocks. -/
  blocks : r 28 = l.blocks
  /-- Packet-bank base. -/
  bank : r 29 = l.packetBase
  /-- Geometry prefix. -/
  profile : r 30 = l.profile
  /-- Declaration cap. -/
  cap : r 33 = l.cap

/-- Scratch registers are outside the static output fields. -/
theorem Static.congr {l : Inputs} {r s : Reg → ℕ} (hs : Static l r)
    (keep : ∀ j : Reg, j.val ≤ 33 → j ≠ 27 → j ≠ 31 → j ≠ 32 → s j = r j) : Static l s := by
  rcases hs with ⟨h1,h20,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
  constructor <;> first | exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans (by assumption)

set_option maxHeartbeats 1800000 in
/-- The physical reads return the bank layout and initialize both accumulators. -/
theorem setup_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac setup s m setup.slots (fun z => Static l z.reg ∧ z.reg 40 = 2*l.blocks ∧
      z.reg 36 = l.d.choose 2 ∧ z.reg 27 = 0 ∧ z.reg 45 = l.a ∧ z.mem = readings m) := by
  rcases loaded with ⟨hh,hd,ha,hb,hp,hc⟩
  simp only [frameField] at hh hd ha hb hp hc
  have sz : l.d ≤ l.d*l.d := Nat.le_mul_self l.d
  have sub : l.d*l.d-l.d = l.d*(l.d-1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have pair : 2*l.blocks < 2^w := (show 2*l.blocks ≤ 2*l.blocks*max 1 ((l.d.choose 2)^n) by
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..))).trans_lt fit.packets
  have hbank := fit.bank
  simp only [Inputs.packetBase,Inputs.entries] at hbank
  have ff (dst : Reg) (f : Word 8) (st : NatState) (bound : f.val ≤ 111) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st :=
    readFrame_fixedSafe _ _ _ _ _ (lt_of_le_of_lt (Nat.add_le_add_left bound _) fit.primary)
  have square := fit.square
  apply (Code.runFixed setup pub mac s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,
        Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,
        Inputs.entries,Inputs.packetBase,two_mul,Nat.add_assoc]
    all_goals simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,sub,Nat.choose_two_right]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,hh,hd,ha,hb,hp,hc,
      ff _ _ _ (by decide : (63 : Word 8).val ≤ 111),ff _ _ _ (by decide : (59 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (60 : Word 8).val ≤ 111),ff _ _ _ (by decide : (109 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (110 : Word 8).val ≤ 111),ff _ _ _ (by decide : (111 : Word 8).val ≤ 111),
      square,sz,pair]
    have hw : w ≠ 0 := by rintro rfl; simp at hbank
    omega

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem repeat_effect (w : ℕ) (pub : Arg → ℕ) (z : NatState) (op : BinaryOp) (x y : Reg)
    (sep : y ≠ x) (f : ℕ → ℕ) (start : f 0 = z.reg x) (step : ∀ i, f (i+1) = addressOp op (f i) (z.reg y))
    (k : ℕ) (fits : ∀ i < k, addressOpFits w op (f i) (z.reg y)) :
    (repeatOp op x y k).fixedSafe w pub z ∧
    (repeatOp op x y k).fixedEval pub z = ⟨Function.update z.reg x (f k), z.mem⟩ := by
  induction k with
  | zero => simp [repeatOp,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,start]
  | succ k ih =>
    obtain ⟨safe,out⟩ := ih (fun i hi => fits i (by omega))
    simp only [repeatOp,Code.fixedSafe,Code.fixedEval,out,safe,true_and,Code.safeReadOnly,
      Code.evalNat,Function.update_self,Function.update_of_ne sep,Function.update_idem,← step]
    exact ⟨fits k (by omega),trivial⟩

/-- The fixed unrolling realizes the accumulator recurrence with exactly its final
natural value, preserving every other register and all of memory. -/
theorem repeatOp_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (op : BinaryOp) (x y : Reg) (sep : y ≠ x) (k : ℕ)
    (f : ℕ → ℕ) (start : f 0 = readings s x)
    (step : ∀ i, f (i+1) = addressOp op (f i) (readings s y))
    (fits : ∀ i < k, addressOpFits w op (f i) (readings s y)) :
    BoundedRun pub mac (repeatOp op x y k) s m (k+1) (fun z =>
      z.reg = Function.update (readings s) x (f k) ∧ z.mem = readings m) := by
  obtain ⟨safe,out⟩ := repeat_effect w (readings pub) (.ofWords s m) op x y sep f start step k fits
  have slots (i : ℕ) : (repeatOp op x y i).slots = i+1 := by
    induction i with
    | zero => rfl
    | succ j ih => simp [repeatOp,Code.slots,ih]
  apply (Code.runFixed _ pub mac s m safe).mono (slots k).le
  rintro _ rfl
  rw [out]
  exact ⟨rfl,rfl⟩

theorem pow_le_max {i n : ℕ} (x : ℕ) (hi : i ≤ n) : x^i ≤ max 1 (x^n) := by
  by_cases hx : 0 < x
  · exact (pow_le_pow_right' hx hi).trans (le_max_right ..)
  · obtain rfl : x = 0 := by omega
    cases i <;> simp

/-- The fixed program returns the selector volume without a large immediate operand. -/
theorem volumeCode_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (p40 : readings s 40 = 2*l.blocks) (p36 : readings s 36 = l.d.choose 2) (p27 : readings s 27 = 0) :
    BoundedRun pub mac (volumeCode n bits) s m ((n+1)+(bits+1)) (fun z =>
      z.reg 27 = l.volume n bits ∧ (∀ j : Reg, j ≠ 27 → j ≠ 40 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let f (k : ℕ) := 2*l.blocks*(l.d.choose 2)^k
  have recur (i : ℕ) : f (i+1) = addressOp .mul (f i) (readings s 36) := by
    simp [f,p36,addressOp,pow_succ,Nat.mul_assoc]
  have prefixFit (i : ℕ) (hi : i < n) : addressOpFits w .mul (f i) (readings s 36) := by
    change addressOp .mul (f i) (readings s 36) < _
    rw [← recur]
    exact (Nat.mul_le_mul_left _ (pow_le_max _ hi)).trans_lt fit.packets
  have first := repeatOp_run pub mac s m .mul 40 36 (by decide) n f (by simp [f,p40]) recur prefixFit
  apply first.seq
  rintro t mt ⟨regs,mem⟩
  have t40 : readings t 40 = f n := by rw [show readings t = _ from regs,Function.update_self]
  have t27 : readings t 27 = 0 := by rw [show readings t = _ from regs,Function.update_of_ne (by decide : (27:Reg) ≠ 40),p27]
  let g (k : ℕ) := f n * k
  have recg (i : ℕ) : g (i+1) = addressOp .add (g i) (readings t 40) := by
    simp [g,t40,addressOp,Nat.mul_succ]
  have bound (i : ℕ) (hi : i < bits) : addressOpFits w .add (g i) (readings t 40) := by
    change addressOp .add (g i) (readings t 40) < _
    rw [← recg]
    exact (Nat.mul_le_mul_left _ hi).trans_lt fit.volume
  apply (repeatOp_run pub mac t mt .add 27 40 (by decide) bits g (by simp [g,t27]) recg bound).mono le_rfl
  rintro z ⟨rz,mz⟩
  refine ⟨by rw [rz,Function.update_self]; rfl,?_,mz.trans mem⟩
  intro j j27 j40
  rw [rz,Function.update_of_ne j27,show readings t = _ from regs,Function.update_of_ne j40]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellBankProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros setup s m setup.slots (fun z ↦ l.Ready z 0 ∧ z.mem = readings m) := by
  obtain ⟨cells,groups,labels,owners,dest,powers,header,controls,axis,place,start,stride⟩ := fields
  have next : l.controls+9+1 = l.controls+10 := by omega
  have fr := fit.frameRoom
  have hw : w ≠ 0 := by rintro rfl; simp at fr
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [frame]; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    simp (config := {decide:=true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
      addressOp,requireLt,Layout.Ready,NatState.ofWords,frame,cells,groups,labels,owners,dest,
      powers,header,controls,axis,place,start,stride,next,fit.positive,fit.divisor]
  · have cr := fit.controlRoom
    have hh := fit.headerRoom
    have pow := fit.powerRoom
    simp (disch := decide) [setup,Code.block,Code.fixedSafe,readFrame_fixedEval,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,requireLt,fs,
      NatState.ofWords,frame,cells,groups,labels,owners,dest,powers,header,controls,
      axis,place,start,stride,next,fit.positive,fit.divisor]
    omega

theorem step_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (fit : l.Fits w) {i : ℕ} (hi : i < l.cells)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m) i)
    (memory : readings m = l.written orig i) :
    BoundedRun pub macros step s m step.slots
      (fun z ↦ l.Ready z (i+1) ∧ z.mem = l.written orig (i+1)) := by
  let z := NatState.ofWords s m
  change z.mem = l.written orig i at memory
  change l.Ready z i at ready
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := ready
  have g : l.group orig i < l.groups := Nat.mod_lt _ fit.positive
  have oldL : z.mem (l.labels+i) = orig (l.labels+i) := by
    rw [memory]
    apply l.written_outside
    obtain h | h := fit.labelsOff <;> omega
  have oldO : z.mem (l.owners+l.group orig i) = l.owner orig i := by
    rw [memory,Layout.owner]
    apply l.written_outside
    obtain h | h := fit.ownersOff <;> omega
  have gExpr : (orig (l.labels+i)/l.place)%l.groups = l.group orig i := rfl
  have imul : i*2 = 2*i := Nat.mul_comm ..
  have lab := fit.labelRoom
  have own := fit.ownerRoom
  have tab := fit.tableRoom
  have bank := fit.bankRoom
  have prod := Nat.mul_le_mul_right l.stride hi.le
  apply (step.runFixed pub macros s m ?_).mono le_rfl
  · rintro u rfl
    change l.Ready (step.fixedEval _ z) (i+1) ∧ (step.fixedEval _ z).mem = l.written orig (i+1)
    simp (config := {decide:=true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Layout.Ready,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,oldO,imul]
    rw [memory,Layout.written]
    rfl
  · change step.fixedSafe w (readings pub) z
    simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,imul,
      fit.divisor,fit.positive]
    omega

/-- The actual native code visits each cell once and installs its chosen owner
and bank address. The exact memory image includes preservation of every word
outside the two-word-per-cell table. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros install s m (setup.slots+l.cells*15+1)
      (fun z ↦ z.mem = l.written (readings m) l.cells) := by
  let I (i : ℕ) (z : NatState) := l.Ready z i ∧ z.mem = l.written (readings m) i
  have first := setup_run pub macros l s m frame fields fit
  have tail (t : Bank w) (mt : Memory w) (h : l.Ready (.ofWords t mt) 0 ∧ readings mt = readings m) :=
    run_counted_loop pub macros 11 3 step l.cells step.slots I
      (fun _ _ hz ↦ ⟨hz.1.2.2.2.2.2.2.2.2.2.2.2,hz.1.2.2.2.1⟩)
      (fun i hi u mu hu ↦ step_run pub macros l (readings m) fit hi u mu hu.1 hu.2)
      0 (Nat.zero_le _) t mt h
  exact (first.seq tail).mono (by change _ + ((l.cells-0)*15+1) ≤ _; omega) (fun _ h ↦ h.2)

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical frame values for the directory pass. Blocks are loaded indirectly
from the eighth word of the declaration header. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  alphabet : m (l.frame+56) = l.Z
  symbols : m (l.frame+59) = l.d
  axes : m (l.frame+60) = l.axes
  header : m (l.frame+63) = l.header
  blocks : m (l.header+7) = l.blocks
  table : m (l.frame+91) = l.table

set_option maxHeartbeats 2000000 in
/-- The fixed setup returns the exact ABI used by the pair loops and leaves
the shared memory unchanged. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (dst : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 91) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [hp]; have := fit.frame; omega)
  have hc : l.Z*l.Z < 2^w := by change l.count < _; have := fit.directory; omega
  have h7 : 7 < 2^w := by have := fit.header; omega
  have h2 : 2 < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have h0 : 0 < 2^w := Nat.two_pow_pos _
  apply (setup.runFixed pub mac s m ?_).mono le_rfl
  · rintro z rfl
    constructor
    · intro j hj hn
      rcases j with ⟨j, hj'⟩
      change j ≤ 10 at hj
      change j ≠ 9 at hn
      interval_cases j <;> simp_all (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,readFrame_fixedEval,NatState.ofWords,Layout.param,Layout.count,fields.symbols,fields.axes,
        fields.alphabet,fields.header,fields.table,fields.blocks]
    · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,readFrame_fixedEval,NatState.ofWords,hp,fields.header,fields.alphabet,fields.symbols,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 91), fs _ _ _ (by decide : (60 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (56 : Word 8).val ≤ 91), fs _ _ _ (by decide : (63 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (91 : Word 8).val ≤ 91),fit.header,fit.radix,hc,h7,h2,h1,h0]

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubePowers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubePowers

open VPVNP.BurstRAM

/-- The exact table after the first k consecutive powers have been stored. -/
def image (d base k : ℕ) (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a-base < k then d^(a-base) else m a

theorem image_succ (d base i : ℕ) (m : ℕ → ℕ) :
    Function.update (image d base i m) (base+i) (d^i) = image d base (i+1) m := by
  funext a
  by_cases e : a=base+i
  · subst a; simp [image]
  · rw [Function.update_of_ne e]
    unfold image
    split_ifs <;> first | rfl | omega

/-- On a real fitted primary frame the fixed program writes the entire base-d
power table, retains the outside words, and uses at most 16+5a ticks. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d a base : ℕ)
    (hd : readings m (readings pub 0+59)=d) (ha : readings m (readings pub 0+60)=a)
    (hb : readings m (readings pub 0+62)=base) (dpos : 1 ≤ d)
    (fr : readings pub 0+62 < 2^w) (room : base+a < 2^w) (count : d^a < 2^w) :
    BoundedRun pub mac install s m (16+5*a) (fun z ↦ z.mem=image d base a (readings m)) := by
  let I (i : ℕ) (z : NatState) :=
    z.reg 30=d ∧ z.reg 31=a ∧ z.reg 32=base ∧ z.reg 33=i ∧ z.reg 34=d^i ∧ z.reg 35=1 ∧
      z.mem=image d base i (readings m)
  have hw : 1 < 2^w := by omega
  have fs (k : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 62) :
      (readFrame k 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by omega)
  have start : BoundedRun pub mac setup s m setup.slots (I 0) := by
    apply (setup.runFixed pub mac s m ?_).mono le_rfl
    · rintro z rfl
      simp (config := {decide:=true}) [I,setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
        NatState.ofWords,hd,ha,hb]
      funext addr; simp [image]
    · simp (disch := decide) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,fs,hw]
  have body (i : ℕ) (hi : i<a) (t : Bank w) (mt : Memory w) (inv : I i (.ofWords t mt)) :
      BoundedRun pub mac step t mt step.slots (I (i+1)) := by
    let z := NatState.ofWords t mt
    change I i z at inv
    obtain ⟨r30,r31,r32,r33,r34,r35,mem⟩ := inv
    have powFit : d^i*d < 2^w := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ dpos hi).trans_lt count
    apply (step.runFixed pub mac t mt ?_).mono le_rfl
    · rintro z' rfl
      change I (i+1) (step.fixedEval _ z)
      simp (config := {decide:=true}) [I,step,Code.block,Code.fixedEval,Code.evalNat,addressOp,r30,
        r31,r32,r33,r34,r35,mem,pow_succ,image_succ]
    · change step.fixedSafe w _ z
      simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,r30,r32,r33,r34,r35,powFit]
      omega
  have run := start.seq (fun t mt init ↦ run_counted_loop pub mac 33 31 step a step.slots I
    (fun _ _ hz ↦ ⟨hz.2.2.2.1,hz.2.1⟩) body 0 (Nat.zero_le _) t mt init)
  exact run.mono (by change 15+((a-0)*5+1) ≤ _; omega) fun _ h ↦ h.2.2.2.2.2.2

end RoutingISA.CubePowers

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightSemantic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA.CubeLengths Finset

variable {l : Layout} {mem : ℕ → ℕ} {n blocks K h : ℕ}

/-- Public dimensions and table contents consumed by the three weight scans. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (blocks b K h : ℕ)
    (D : LengthDeclaration n l.groups) (label : Fin l.cells → Label (n+1) l.groups)
    {A : Type*} [Fintype A] (recv : A → Fin l.cells) (w : A → ℕ) : Prop where
  /-- Number of cube coordinates and the ordinal selected in the declaration. -/
  axes : l.axes = n+1
  axis : l.axis = D.1.val
  /-- The same crossing table as the physical length checks. -/
  rows : StoredRows mem l.rows D.2
  /-- Header length of the fixed-format selectors in one strict row. -/
  selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
    VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- Public padding dimensions. -/
  alphabet : l.alphabet = l.groups^(n+1)
  blockCount : l.blocks = blocks
  blockWidth : l.blockWidth = h*b
  /-- The actual little-endian product label of each packed cell. -/
  labels : ∀ c, mem (l.labels+c.val) = (finFunctionFinEquiv (label c)).val
  /-- Every incoming delivery contributes its actual width at its receiving cell. -/
  demands : ∀ c : Fin l.cells, mem (l.demands+c.val) = ∑ a, if recv a = c then w a else 0

variable {A : Type*} [Fintype A] {b : ℕ} {D : LengthDeclaration n l.groups}
variable {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
variable (image : PhysicalImage l mem blocks b K h D label recv w)
include image

theorem row_word (s t : Fin l.groups) :
    mem (l.rowAddr s.val t.val) = D.2 (Sym2.mk s t) D.1 := by
  by_cases he : s ≤ t
  · have eq := image.rows s t D.1
    rw [entryOrder_val,ite_eq_left he] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_left (show s.val ≤ t.val from he),max_eq_right (show s.val ≤ t.val from he)] using eq
  · have hle := le_of_not_ge he
    have eq := image.rows t s D.1
    rw [entryOrder_val,ite_eq_left hle] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_right (show t.val ≤ s.val from hle),max_eq_left (show t.val ≤ s.val from hle),
      (show Sym2.mk t s = Sym2.mk s t from Sym2.eq_swap)] using eq

theorem selector_word (s t : Fin l.groups) (hne : s ≠ t) :
    l.selectors = rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s t) := by
  rw [image.selectors]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Owned.strict_rowSelectorBits K h D.1 ⟨(s,t),hlt⟩).symm
  · rw [(show Sym2.mk s t = Sym2.mk t s from Sym2.eq_swap)]
    exact (Owned.strict_rowSelectorBits K h D.1 ⟨(t,s),hgt⟩).symm

/-- All ordered row reads directed into one symbol give exactly the incident lists. -/
theorem PhysicalImage.shared_eq (s : Fin l.groups) :
    l.sharedTotal mem (l.groups*l.groups) s.val = incidentWidth blocks K h D s := by
  let value := fun p : Fin l.groups × Fin l.groups => if p.1 = s ∧ s ≠ p.2 then
    D.2 (Sym2.mk s p.2) D.1 + rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s p.2) else 0
  have read (q : Fin (l.groups*l.groups)) :
      l.rowCharge mem q.val s.val = value (finProdFinEquiv.symm q) := by
    let p : Fin l.groups × Fin l.groups := finProdFinEquiv.symm q
    have hf : p.1.val = q.val / l.groups := rfl
    have hs : p.2.val = q.val % l.groups := rfl
    change _ = value p
    simp only [Layout.rowCharge,← hf,← hs,ne_eq,Fin.val_inj,value]
    split
    · exact congrArg₂ Nat.add (row_word image s p.2) (selector_word image s p.2 ‹_ ∧ _›.2)
    · rfl
  calc
    l.sharedTotal mem (l.groups*l.groups) s.val = ∑ q : Fin (l.groups*l.groups), l.rowCharge mem q.val s.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ p, value p := Fintype.sum_equiv finProdFinEquiv.symm _ _ read
    _ = incidentWidth blocks K h D s := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single s]
      · apply sum_congr rfl
        intro t _
        by_cases hst : s = t <;> simp [value,hst]
      · intro t ht
        simp [value,ht]

/-- The native division and remainder read the chosen coordinate of the actual label. -/
theorem PhysicalImage.symbol_eq (c : Fin l.cells) :
    l.symbol mem c.val = (label c D.1).val := by
  rw [Layout.symbol,image.labels,Layout.place,image.axis]
  exact congrArg (fun f : Label (n+1) l.groups => (f D.1).val)
    (finFunctionFinEquiv.symm_apply_apply (label c))

/-- All cell-demand reads for a group count exactly the bits delivered to it. -/
theorem PhysicalImage.data_eq (s : Fin l.groups) :
    l.dataTotal mem l.cells s.val = incomingWidth label recv w D.1 s := by
  change (∑ c ∈ range l.cells, l.dataCharge mem c s.val) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Layout.dataCharge,image.symbol_eq,Fin.val_inj,image.demands]
  have summands (c : Fin l.cells) :
      (if label c D.1 = s then ∑ a, if recv a = c then w a else 0 else 0) =
        ∑ a, if recv a = c then (if label (recv a) D.1 = s then w a else 0) else 0 := by
    by_cases hc : label c D.1 = s
    · rw [ite_eq_left hc]
      apply sum_congr rfl
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
  simp_rw [summands]
  rw [sum_comm]
  simp [incomingWidth]

/-- Closed header arithmetic counts the actual padded wires touching the symbol. -/
theorem PhysicalImage.raw_eq (s : Fin l.groups) :
    l.raw = groupRaw (blocks*(h*b)) D.1 s := by
  have hd : 0 < l.groups := Nat.zero_lt_of_lt s.isLt
  have cancel : l.groups^(n+1)/l.groups = l.groups^n := by
    rw [pow_succ, Nat.mul_div_cancel _ hd]
  rw [Layout.raw,image.alphabet,image.blockCount,image.blockWidth,cancel,groupRaw_eq]

/-- The millionfold native weight equals the paper's three actual costs. -/
theorem PhysicalImage.weight_eq (s : Fin l.groups) :
    l.weight mem s.val = TeamNative.scaledWeight (incidentWidth blocks K h D s)
      (incomingWidth label recv w D.1 s) (groupRaw (blocks*(h*b)) D.1 s) := by
  rw [Layout.weight,image.shared_eq,image.data_eq,image.raw_eq s]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Inputs read from the main frame, the declaration header and the table of powers. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  groups : mem (l.frame+59) = l.groups
  axes : mem (l.frame+60) = l.axes
  header : mem (l.frame+63) = l.header
  weights : mem (l.frame+75) = l.weights
  cells : mem (l.frame+11) = l.cells
  labels : mem (l.frame+48) = l.labels
  demands : mem (l.frame+51) = l.demands
  powers : mem (l.frame+62) = l.powers
  alphabet : mem (l.frame+56) = l.alphabet
  blockWidth : mem (l.frame+61) = l.blockWidth
  axis : mem (l.header+5) = l.axis
  rows : mem (l.header+1) = l.rows
  selectors : mem (l.header+6) = l.selectors
  blocks : mem (l.header+7) = l.blocks
  place : mem (l.powers+l.axis) = l.place

/-- Bounds on the addresses and on the actual unsigned intermediate products. -/
structure Layout.SetupRoom (l : Layout) (w : ℕ) : Prop where
  frame : l.frame+75 < 2^w
  header : l.header+7 < 2^w
  place : l.powers+l.axis < 2^w
  positive : 0 < l.groups
  scale : 1000000 < 2^w
  square : l.groups*l.groups < 2^w
  twice : 2*l.alphabet < 2^w
  packet : l.blocks*l.blockWidth < 2^w
  oneEnd : l.blocks*l.blockWidth*(l.alphabet/l.groups) < 2^w
  bothEnds : l.raw < 2^w

/-- For a nonempty product of alphabets, the final weight bound controls every
multiplication used in the raw-wire calculation, including at zero block width. -/
theorem Layout.setupRoom_of_fits {l : Layout} {w : ℕ} {mem : ℕ → ℕ} (fit : l.Fits w mem)
    (alphabet : l.alphabet = l.groups^l.axes) (axes : 0 < l.axes)
    (frame : l.frame+75 < 2^w) (header : l.header+7 < 2^w) (place : l.powers+l.axis < 2^w)
    (scale : 1000000 < 2^w) (twice : 2*l.alphabet < 2^w) : l.SetupRoom w := by
  have le : l.groups ≤ l.alphabet := alphabet ▸ Nat.le_self_pow axes.ne' _
  have qpos := Nat.div_pos le fit.positive
  have rest : 0 < 2*l.alphabet-l.alphabet/l.groups := by
    have := Nat.div_le_self l.alphabet l.groups
    have := fit.positive
    omega
  have raw : l.raw < 2^w :=
    (Nat.le_add_left l.raw _).trans_lt (fit.weightsFit 0 fit.positive)
  have oneEnd := (Nat.le_mul_of_pos_right (l.blocks*l.blockWidth*(l.alphabet/l.groups)) rest).trans_lt raw
  exact ⟨frame,header,place,fit.positive,scale,fit.square,twice,
    (Nat.le_mul_of_pos_right _ qpos).trans_lt oneEnd,oneEnd,raw⟩

def fieldParam (l : Layout) : ℕ → ℕ
  | 3 => l.groups | 4 => l.axes | 27 => l.header | 8 => l.weights | 9 => l.cells
  | 10 => l.labels | 11 => l.demands | 21 => l.powers | 20 => l.alphabet
  | 17 => l.blockWidth | _ => 0

def Loaded (l : Layout) (z : NatState) :=
  ∀ j ∈ ([3,4,27,8,9,10,11,21,20,17] : List Reg), z.reg j = fieldParam l j.val

def headerParam (l : Layout) : ℕ → ℕ
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 16 => l.blocks | 12 => l.place
  | j => fieldParam l j

def HeaderLoaded (l : Layout) (z : NatState) :=
  ∀ j ∈ ([3,4,5,6,7,8,9,10,11,12,16,17,20] : List Reg), z.reg j = headerParam l j.val

theorem run_fields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hf : (pub 0).val = l.frame) :
    BoundedRun pub macros loadFields s m loadFields.slots (fun z => Loaded l z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have safe (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 75) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := room.frame; omega)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,by simp [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst j <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        NatState.ofWords,hp,h.groups,h.axes,h.header,h.weights,h.cells,h.labels,h.demands,h.powers,
        h.alphabet,h.blockWidth,fieldParam]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,safe]

theorem run_header {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hl : Loaded l (.ofWords s m)) :
    BoundedRun pub macros loadHeader s m loadHeader.slots (fun z => HeaderLoaded l z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have hdr : z.reg 27 = l.header := hl _ (by decide)
  have pw : z.reg 21 = l.powers := hl _ (by decide)
  have ax : z.mem (l.header+5) = l.axis := h.axis
  have rb : z.mem (l.header+1) = l.rows := h.rows
  have sc : z.mem (l.header+6) = l.selectors := h.selectors
  have bl : z.mem (l.header+7) = l.blocks := h.blocks
  have pl : z.mem (l.powers+l.axis) = l.place := h.place
  have safe : loadHeader.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadHeader,SharedRows.indirect,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,hdr,pw,ax,room.place]
    have := room.header
    have hn : w ≠ 0 := by rintro rfl; norm_num at this
    omega
  apply (loadHeader.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,by simp [loadHeader,SharedRows.indirect,Code.block,Code.fixedEval,NatState.ofWords]⟩
  intro j hj
  change (loadHeader.fixedEval _ z).reg j = _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst j <;>
    simp (config := {decide := true}) [loadHeader,SharedRows.indirect,Code.block,Code.fixedEval,
      Code.evalNat,addressOp,hdr,pw,ax,rb,sc,bl,pl,headerParam] <;> exact hl _ (by decide)

theorem run_calculate {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (room : l.SetupRoom w)
    (hl : HeaderLoaded l (.ofWords s m)) :
    BoundedRun pub macros calculate s m calculate.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have d : z.reg 3 = l.groups := hl _ (by decide)
  have b : z.reg 16 = l.blocks := hl _ (by decide)
  have bw : z.reg 17 = l.blockWidth := hl _ (by decide)
  have alph : z.reg 20 = l.alphabet := hl _ (by decide)
  have hd : l.alphabet/l.groups ≤ 2*l.alphabet := by
    rw [two_mul]
    exact (Nat.div_le_self ..).trans (Nat.le_add_right ..)
  have safe : calculate.fixedSafe w (readings pub) z := by
    have raw := room.bothEnds
    simp only [Layout.raw] at raw
    have hn : w ≠ 0 := by rintro rfl; have := room.scale; norm_num at this
    have hs := room.scale
    simp (config := {decide := true}) [calculate,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,d,b,bw,alph,hd,room.positive,room.square,
      room.packet,room.oneEnd,raw,← two_mul,room.twice,hn]
    omega
  apply (calculate.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,by simp [calculate,Code.block,Code.fixedEval,NatState.ofWords]⟩
  intro j hj
  change (calculate.fixedEval _ z).reg j = _
  rcases j with ⟨j,hj'⟩
  change j < 15 at hj
  interval_cases j <;> simp (config := {decide := true}) [calculate,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,d,b,bw,alph,Layout.param,Layout.raw,two_mul] <;> exact hl _ (by decide)

/-- The native setup loads the grouping coordinate and histogram inputs and computes
the raw-wire charge. All shared memory survives the sixty-six instructions. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hf : (pub 0).val = l.frame) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  apply (run_fields pub macros l s m h room hf).seq
  rintro s' m' ⟨hl,hm⟩
  change readings m' = readings m at hm
  apply (run_header pub macros l s' m' (hm ▸ h) room hl).seq
  rintro s'' m'' ⟨hh,hm'⟩
  change readings m'' = readings m' at hm'
  exact (run_calculate pub macros l s'' m'' room hh).mono le_rfl fun z hz =>
    ⟨hz.1,hz.2.trans (hm'.trans hm)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

theorem pairKey_lt {d s t : ℕ} (hs : s < d) (ht : t < d) :
    s*d+t < d*d := calc
  _ < s*d+d := Nat.add_lt_add_left ht _
  _ = (s+1)*d := (Nat.succ_mul _ _).symm
  _ ≤ d*d := Nat.mul_le_mul_right _ hs

theorem sharedWidth_run {l : Layout} {orig : ℕ → ℕ} {w : ℕ} (pub : Arg → ℕ)
    (z : NatState) (ready : l.Ready z) (fit : l.Fits w orig) {s t : ℕ} (hs : s < l.groups)
    (ht : t < l.groups) (h21 : z.reg 21 = s) (h22 : z.reg 22 = t)
    (he : z.mem (l.rowAddr s t) = orig (l.rowAddr s t))
    (hwidth : orig (l.rowAddr s t)+l.selectors < 2^w) :
    sharedWidth.fixedSafe w pub z ∧
      (sharedWidth.fixedEval pub z).reg 26 = orig (l.rowAddr s t)+l.selectors ∧
      (sharedWidth.fixedEval pub z).reg 21 = s ∧ (sharedWidth.fixedEval pub z).mem = z.mem := by
  have h3 : z.reg 3 = l.groups := ready 3 (by decide)
  have h4 : z.reg 4 = l.axes := ready 4 (by decide)
  have h5 : z.reg 5 = l.axis := ready 5 (by decide)
  have h6 : z.reg 6 = l.rows := ready 6 (by decide)
  have h7 : z.reg 7 = l.selectors := ready 7 (by decide)
  have ha := fit.rows s hs t ht
  have sq := fit.square
  by_cases hst : s < t
  · have key := pairKey_lt hs ht
    simp only [Layout.rowAddr,min_eq_left hst.le,max_eq_right hst.le] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega
  · have key := pairKey_lt ht hs
    have hts := le_of_not_gt hst
    simp only [Layout.rowAddr,min_eq_right hts,max_eq_left hts] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega

/-- With the actual memory image, every word operation in the physical read fits
and the target and charge coincide with the semantic histogram update. -/
theorem Phase.readRow_sound (p : Phase) (hp : p ≠ .init) {w : ℕ} (pub : Arg → ℕ)
    (l : Layout) (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    p.readRow.fixedSafe w pub z ∧
      (p.readRow.fixedEval pub z).reg 21 = p.target l orig i ∧
      1000000*(p.readRow.fixedEval pub z).reg 26 = p.delta l orig i ∧
      (p.readRow.fixedEval pub z).mem = z.mem := by
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have hd := fit.positive
  cases p with
  | init => contradiction
  | data =>
    have r10 : z.reg 10 = l.labels := ready 10 (by decide)
    have r11 : z.reg 11 = l.demands := ready 11 (by decide)
    have r12 : z.reg 12 = l.place := ready 12 (by decide)
    have hplace : 0 < l.place := pow_pos hd _
    have hl := im.outside _ (fit.labelSep i hi)
    have hw := im.outside _ (fit.dataSep i hi)
    simp (config := {decide := true}) [Phase.readRow,Phase.target,Phase.delta,Layout.symbol,
      Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      r3,r10,r11,r12,hc,hd,hplace,hl,hw,fit.labels i hi,fit.demands i hi]
  | shared =>
    let s := i/l.groups
    let t := i%l.groups
    have hs : s < l.groups := (Nat.div_lt_iff_lt_mul hd).2 hi
    have ht : t < l.groups := Nat.mod_lt _ hd
    let before := Code.block [.binary .div 21 20 3,.binary .mod 22 20 3]
    let mid := before.fixedEval pub z
    have mid21 : mid.reg 21 = s := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,s]
    have mid22 : mid.reg 22 = t := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,t]
    have midready : l.Ready mid := fun a ha =>
      (before.fixedEval_protected _ _ (by decide) a ha).trans (ready a ha)
    have beforeSafe : before.fixedSafe w pub z := by
      simp (config := {decide := true}) [before,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOpFits,r3,hd]
    have he := im.outside _ (fit.rowSep s hs t ht)
    have hm : mid.mem = z.mem := rfl
    by_cases hs' : s = t
    · have r0 : mid.reg 0 = 0 := midready 0 (by decide)
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      exact ⟨⟨beforeSafe.1,beforeSafe.2,by simp [Code.fixedSafe,Code.safeReadOnly,mid21,mid22,hs']⟩,
        by simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,mid21,mid22,hs'],
        by simp [Code.fixedEval,Code.evalNat,mid21,mid22,hs',r0,Phase.delta,Layout.rowCharge,
          show i/l.groups = i%l.groups from hs'],
        by simp [Code.fixedEval,mid21,mid22,hs',hm]⟩
    · have hwidth : orig (l.rowAddr s t)+l.selectors < 2^w := by
        have inc := im.incrementFits fit (by decide) hi
        change _ + 1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0) < _ at inc
        rw [ite_eq_left ⟨rfl,hs'⟩] at inc
        omega
      obtain ⟨safe,width,target,mem⟩ := sharedWidth_run pub mid midready fit hs ht mid21 mid22
        (hm ▸ he) hwidth
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      refine ⟨⟨beforeSafe.1,beforeSafe.2,?_⟩,?_,?_,?_⟩ <;>
        simp only [Code.fixedSafe,Code.fixedEval,mid21,mid22,ite_eq_right hs']
      · exact safe
      · exact target
      · change 1000000*(sharedWidth.fixedEval pub mid).reg 26 =
          1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0)
        rw [width,ite_eq_left ⟨rfl,hs'⟩]
      · exact mem.trans hm

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelProducerVolumes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

/-- Every nonempty candidate is sourced at an actual team. In the private region
this follows from intersection with the allocated concatenation of processor tails. -/
theorem Layout.populated_team (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {r : Row} (mem : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,positive⟩ := (d.mem_directory_iff pp lp r).mp mem
  by_cases priv : i < 2*d.entries
  · simp only [Layout.row,ite_eq_left priv] at positive ⊢
    let j := i/2
    let tail := d.literal/2
    let start := j*d.description
    let k := i%2
    let p := slice start d.description tail k
    change 0 < p.2 at positive
    have hit := (mem_slice_iff start d.description tail k p.1).mp
      ⟨le_rfl,Nat.lt_add_of_pos_right positive⟩
    change _ ∧ p.1 < start+d.description ∧ _ ≤ p.1 ∧ _ at hit
    have a : j < d.entries := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have h := (Nat.mul_le_mul_right d.description a).trans fits
    have upto : start+d.description ≤ d.teams*d.processors*tail := by
      simpa only [start,tail,Nat.succ_mul] using h
    have mul : (start/tail+k)*tail < (d.teams*d.processors)*tail := hit.2.2.1.trans_lt (hit.2.1.trans_le upto)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_mul_lt_mul_right mul)
  · simp only [Layout.row,ite_eq_right priv,Layout.liveRow]
    let pieces := d.literal/d.block+2
    have pos : 0 < pieces := Nat.zero_lt_succ _
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold candidates at hi
    dsimp [pieces]
    omega

theorem list_get_sum {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rfl

/-- All delivered widths, summed across both optional fields and every compact
row, are bounded by the manuscript's total source volume. -/
theorem Layout.populated_width (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ((d.directory pp lp).map Row.width).sum ≤ d.teams*((d.fields+1)*(d.processors*d.literal)) := by
  let rows := d.directory pp lp
  have splitRow (i : Fin rows.length) :
      (∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0) = (rows.get i).width := by
    let t : Fin d.teams := ⟨(rows.get i).team,d.populated_team pp lp hp hf fits (List.get_mem ..)⟩
    change (∑ u : Fin d.teams, if t.val = u.val then (rows.get i).width else 0) = _
    simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have team (t : Fin d.teams) :
      (∑ i : Fin rows.length, if (rows.get i).team = t.val then (rows.get i).width else 0) ≤
        (d.fields+1)*(d.processors*d.literal) := by
    simpa only [list_get_sum] using d.populated_outgoing pp lp t.val hp hf hb
  rw [list_get_sum]
  change (∑ i : Fin rows.length, (rows.get i).width) ≤ _
  calc
    _ = ∑ i : Fin rows.length, ∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0 :=
      Finset.sum_congr rfl (fun i _ => (splitRow i).symm)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _t : Fin d.teams, (d.fields+1)*(d.processors*d.literal) := Finset.sum_le_sum (fun t _ => team t)
    _ = _ := by simp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedScatterSingleRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- Private bits consumed by one family: all its singleton bits on the diagonal, none across
distinct groups. -/
def localBits (t : Fin (singlePairTrials n d)) :=
  ((D.positions t).map Position.digit).flatMap Digit.choices

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPacketStreams
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Little-endian selector digits physically copied from a label-pair prefix. -/
def selectorStream (u : Selector n K h) : List Bool :=
  List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamPrivateKeysRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))

/-- The local private part of a strict row follows the mixed-radix packet
counter and the native body order within each selected packet. -/
def strictPrivateKeys (b s : ℕ) (pair : Symbols d) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (packetVisits blocks i pair).flatMap fun p => packetPrivateKeys b s select i p high

/-- On the diagonal the private loop emits one guess for each selected
singleton slot. In a strict row only the packet body has private positions. -/
def rowPrivateKeys (b s : ℕ) (v : Fin d × Fin d) : List (Assignment.BitIndex b s select) :=
  if lo : v.1 < v.2 then strictPrivateKeys select i b s ⟨v,lo⟩ false
  else if hi : v.2 < v.1 then strictPrivateKeys select i b s ⟨v.swap,hi⟩ true
  else (singleVisits blocks (h*b) i v.1 v.2).map Sum.inl

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSinglePrepared
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM

variable {w n d blocks width : ℕ} (D : SingleRowData n d (blocks*width))

/-- Total label-indexed input for the singleton row machine obtained from an
assignment on the genuine singleton slots. Only pairs with an equal coordinate
reach a singleton visit. -/
def extendSlots (single : SingleSlot n d blocks width → Bool) (uv : Label (n+1) d × Label (n+1) d)
    (j : Fin (blocks*width)) : Bool :=
  if h : ¬∀ i, uv.1 i ≠ uv.2 i then single (⟨uv,h⟩,j) else false

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset RoutingISA

variable {n d : ℕ}

/-- The allowance of a native packet candidate loop with the indicated callback. -/
def packetScan (n d blocks callback : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then callback else 1))+1

/-- Actual local declaration tally. A strict tally has one packet and two ordered
singleton passes, with their initializations and intervening register swap. -/
def tallyTicks (blocks b h K : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then 4+SingleTally.rowCost i u v (blocks*(h*b)) else
    packetScan n d blocks (PacketTally.cost n K h) + ((4+SingleTally.rowCost i u v (blocks*(h*b)))+
      (3+(4+SingleTally.rowCost i v u (blocks*(h*b)))))

/-- The directory emitter runs only at strict rows and charges its true selector width. -/
def vertexTicks (n d blocks K h : ℕ) (u v : Fin d) :=
  if u = v then 0 else packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h))

/-- Read a physical role allowance at the corresponding linear counter position. -/
def roleAt {d : ℕ} (role : Fin d → Fin d → ℕ) (q : ℕ) :=
  if hq : q < d*d then
    let p := finProdFinEquiv.symm (⟨q,hq⟩ : Fin (d*d))
    role p.1 p.2
  else 0

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterRowCrossKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- A physical shared bit on this strict row, either a cut lane in its selected
packet or one singleton bit from the unordered row. -/
abbrev RowCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :=
  (Σ p : {p : Packet n d blocks // p.1.1 i = sym}, CrossLane (select p.val) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2}

def rowPackets (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (packetVisits blocks i sym).attachWith (fun p => p.1.1 i = sym) (fun p hp => (mem_packetVisits blocks i sym p).mp hp)

def rowSingles (blocks width : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (singleVisits blocks width i sym.val.1 sym.val.2 ++ singleVisits blocks width i sym.val.2 sym.val.1).attachWith
    (fun z => itemRow i (.inr z : Item n d blocks width) = Sym2.mk sym.val.1 sym.val.2)
    (fun z hz => (mem_singleVisits_append blocks width i sym.val.1 sym.val.2 z).mp hz)

/-- All row keys in their actual raw suffix order. -/
def rowCrossKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    List (RowCrossBit b s select i sym) :=
  ((rowPackets blocks i sym).sigma (fun p => crossKeys b (select p.val) i s)).map Sum.inl ++
    (rowSingles blocks (h*b) i sym).map Sum.inr

/-- The physical value of one shared row bit. -/
def rowCrossValue {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : RowCrossBit b s select i sym → Bool
  | .inl ⟨p,k⟩ => z p.val (k.1,i) k.2
  | .inr x => single x.val

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The chooser reads exactly the receiving cell and width of each nonempty delivery. -/
theorem deliveryAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (before : head+9 < l.deliveries) (i : Fin rows.length) (fits : ∀ a ∈ rows[i.val].words, a < 2^W) :
    deliveryAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i =
      (rows[i.val].cell,rows[i.val].width) :=
  congrArg (fun r : Directory.Row => (r.cell,r.width)) (Transmission.DataWriter.demandAt_published mz head l.deliveries rows before i fits)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- The loaded constructor state from the jointly placed 81-word extension. -/
theorem resident_inputs {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
  have h0 : l.header < 2^w := by have := room.bank; dsimp only [Inputs.packetBase] at this; exact (by dsimp [l]; omega)
  have hD : d < 2^w := by
    have hs : d*d < 2^w := room.square
    by_cases hd : d = 0
    · simp [hd]
    · exact (Nat.le_mul_of_pos_right d (Nat.zero_lt_of_ne_zero hd)).trans_lt hs
  have ha : n+1 < 2^w := by
    have ha := room.bank
    dsimp [Inputs.packetBase,geometryInputs] at ha
    omega
  have hb : blocks < 2^w := by
    have hh : 2*blocks*max 1 (d.choose 2^n) < 2^w := room.packets
    have := Nat.le_mul_of_pos_right (2*blocks) (show 0 < max 1 (d.choose 2^n) by omega)
    omega
  have hc : Cube.Physical.declarationCap n d blocks b h s < 2^w := Nat.lt_of_succ_lt room.cap
  have take (field value : ℕ) := resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s installed (field := field) (value := value)
  constructor
  · exact ⟨take 63 _ rfl h0, take 59 _ rfl hD,
      take 60 _ rfl ha,take 109 _ rfl hb,
      take 110 _ rfl profileFit,take 111 _ rfl hc⟩
  · exact take 61 _ rfl blockFit

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

/-- A physical local input that must survive the whole native team traversal. -/
inductive View (n d blocks width : ℕ)
  | single (q : SingleSlot n d blocks width) (side : Bool)
  | vertex (p : Packet n d blocks) (v : Vertex (n+1))

variable (A : Data n d blocks b h K s)

/-- Native words read by a correct local view. -/
def Data.Holds (m : Memory w) : View n d blocks (h*b) → Prop
  | .single q _ => m (A.singleAddr q) = wordBit w (A.value q.1.val q.2)
  | .vertex p v => VertexAt m (A.packetAddr p) (A.select p) v (A.demand p) (A.supply p)

/-- Ordered symbol row, starting with the owned endpoint's group. -/
def View.row (axis : Fin (n+1)) : View n d blocks (h*b) → Fin d × Fin d
  | .single q side =>
    if side then (q.1.val.2 axis,q.1.val.1 axis) else (q.1.val.1 axis,q.1.val.2 axis)
  | .vertex p v =>
    if cornerBits p v axis then ((p.1.1 axis).val.2,(p.1.1 axis).val.1)
    else ((p.1.1 axis).val.1,(p.1.1 axis).val.2)

/-- The actual per-row scatter data before a packet stage. -/
def Data.packet (pair : Symbols d) (high : Bool) (sel cross : ℕ) : PacketRowData n d blocks b h K s :=
  ⟨A.axis,pair,high,A.packetBase,bankWidth n b h K s,sel,cross,A.select,A.demand,A.supply⟩

/-- The actual singleton row data used on the diagonal or after the packet stage. -/
def Data.single (left right : Fin d) (sel cross : ℕ) : SingleRowData n d (blocks*(h*b)) :=
  ⟨A.axis,left,right,A.singleBase,sel,cross,A.value⟩

theorem singleAddr_range (q : SingleSlot n d blocks (h*b)) :
    A.singleBase ≤ A.singleAddr q ∧ A.singleAddr q < A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) := by
  let k := code q.1.val.1*d^(n+1)+code q.1.val.2
  have lt : k < d^(n+1)*d^(n+1) := by
    have he := (finProdFinEquiv (finFunctionFinEquiv q.1.val.1,finFunctionFinEquiv q.1.val.2)).isLt
    change code q.1.val.2 + d^(n+1)*code q.1.val.1 < _ at he
    simpa only [k,Nat.mul_comm,Nat.add_comm] using he
  have lim := Nat.mul_le_mul_right (blocks*(h*b)) lt
  rw [Nat.succ_mul] at lim
  have hj := q.2.isLt
  change A.singleBase ≤ A.singleBase+k*(blocks*(h*b))+q.2.val ∧ _
  change _ ∧ A.singleBase+k*(blocks*(h*b))+q.2.val < _
  omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterArenaDelivered
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube CubeHeaderInstall

/-- The decoded secondary declaration array precedes all three arrays written by
the weight and group-owner passes. This gives the concrete separation for
reading the declared widths from the shared writer's source RAM. -/
theorem Layout.declaration_before_schedule (a : Layout) (axes : a.header.a = a.n+1) :
    a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤
      min a.groupWeights (min a.teamTotals a.ownerBase) := by
  have stat : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes]; omega
  have bp : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,_,_⟩ := a.source_order
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  unfold Layout.groupWeights Layout.teamTotals Layout.ownerBase
  simp only [Layout.teamTotals,Layout.groupWeights]
  omega

/-- A length-only cube lookup arena installed at the first fresh address cannot
overwrite any of the actual directed symbol pair views. -/
theorem Layout.orderedViews_before_tables (a : Layout) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.stop := by
  rw [Nat.mul_comm a.pairStride]
  exact a.separated.2.2.2.2.1.le.trans a.separated.2.2.2.2.2

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedScannerWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM CubeHeaderInstall BorderVNP.Cube

/-- All metadata and the immutable declared row array are below the pair
directory. The shared writer may update the physical row count at frame 13. -/
theorem Layout.ScannerWords.transfer {a : Layout} {frame team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {p : Arg → ℕ} {orig out : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (words : a.ScannerWords frame team axis owner p orig rows) (axes : a.header.a = a.n+1)
    (frameLow : frame+112 ≤ a.header.header)
    (same : ∀ x < a.pairDirectory, x ≠ frame+13 → out x = orig x) :
    a.ScannerWords frame team axis owner p out rows := by
  have bank := LocalRow.arenaExtents a
  have powers := a.source_order.2.1
  have dir : a.pairDirectory = a.ownerBase+a.header.d := rfl
  have cap : a.packetEnd+8+a.h ≤ a.powerBase := bank.2.1
  have H : a.header.header+13+2*a.header.entries+a.header.a = a.header.packetBase := rfl
  have primary (j : ℕ) (hj : j < 112) (different : j ≠ 13) : out (frame+j) = orig (frame+j) := by
    exact same _ (by omega) (by omega)
  have primary' (j : ℕ) (hj : j < 112) (different : j ≠ 13) :
      frameField p out j = frameField p orig j := by
    simp only [frameField,words.frameBase]
    exact primary _ hj different
  have hWord (j : ℕ) (hj : j < 13) : out (a.header.header+j) = orig (a.header.header+j) :=
    same _ (by omega) (by omega)
  have entry (s t : Fin a.header.d) (j : Fin (a.n+1)) :
      out (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) =
      orig (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) := by
    have hk := (CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).isLt
    change _ < a.header.d*a.header.d*(a.n+1) at hk
    have shape : a.header.d*a.header.d*(a.n+1) = a.header.entries := by simp [Inputs.entries,axes]
    have hke := hk.trans_le shape.le
    exact same _ (by omega) (by omega)
  have inputs := words.setup
  have loaded : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n p out :=
    ⟨(primary' 59 (by decide) (by decide)).trans inputs.d,(primary' 60 (by decide) (by decide)).trans inputs.axes,
     (primary' 61 (by decide) (by decide)).trans inputs.bc,(primary' 62 (by decide) (by decide)).trans inputs.power,
     (primary' 63 (by decide) (by decide)).trans inputs.header,(hWord 7 (by decide)).trans inputs.blocks,
     (hWord 8 (by decide)).trans inputs.bank,fun j hj =>
       (same (a.powerBase+j) (by omega) (by omega)).trans (inputs.powers j hj)⟩
  exact ⟨words.frameBase,loaded,(hWord 0 (by decide)).trans words.actual,(hWord 1 (by decide)).trans words.claimed,
    fun u v j => (entry u v j).trans (words.table u v j),(primary 0 (by decide) (by decide)).trans words.teamID,
    (primary 56 (by decide) (by decide)).trans words.labelCount,(primary 77 (by decide) (by decide)).trans words.ownersBase,
    (primary 78 (by decide) (by decide)).trans words.triples,(primary 85 (by decide) (by decide)).trans words.views,
    (primary 86 (by decide) (by decide)).trans words.spacing,(primary 88 (by decide) (by decide)).trans words.singleBase,
    (hWord 5 (by decide)).trans words.chosen,(hWord 6 (by decide)).trans words.selectorCount,
    fun g => (same (a.ownerBase+g.val) (by have := g.isLt; omega) (by omega)).trans (words.owners g)⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenSignedExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.BurstRAM RoutingISA Branch Crossing TeamContraction TeamContraction.ProcessorSlots
open ResidueBox ResiduePins GeometryAdvice DiagonalResidueRAM PackedHistoryCircuit

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally w width : ℕ}
variable (reader : ChosenReader chart (teams+1) r multBits tally w width)
variable (l : SignedTaskArena.Layout) (A : StartupArena) (valuation entry totals raw team subtotal : ℕ)
    (old : Fin 81 → Word w) (fresh profile gates outputs bits off ell d n blocks b h t : ℕ)
local notation "signed" => l.extension raw team subtotal old
local notation "overlay" => fun v => CubeHeaderInstall.jointFields v fresh profile gates outputs bits off ell d n blocks b h t
local notation "initial" => CubeHeaderInstall.pinFields signed (Allocation.stop fresh profile gates outputs bits w)
  d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h t)
local notation "ext" => Allocation.fields initial fresh profile gates outputs bits off ell
local notation "packet" => reader.packetAt (ReaderPlacement.inArena A valuation entry totals ext)

/-- The actual stripe allocation and signed task directory define one reference
packet. On this packet the pinned cube fields have exactly the table used by
the cube checker and the residue reader has its required full extension. -/
theorem ChosenReader.signedStartup_packet :
    (packet).extension = overlay (l.cube.extension signed) ∧
    packet = reader.nativePacket valuation entry A.ibase A.hbase totals (l.extension raw team subtotal (overlay old)) := by
  constructor
  · rw [l.cube_extension_signed raw team subtotal old]
    rfl
  · exact congrArg (reader.nativePacket valuation entry A.ibase A.hbase totals)
      (l.extension_joint raw team subtotal old fresh profile gates outputs bits off ell d n blocks b h t)

/-- On every real post-boot memory the copied primary fields and common header
satisfy the cube checker and the same 81 words give all signed task controls. -/
theorem ChosenReader.signedStartup_boot {L : Pins.Layout}
    {F : Pins.ProcessorFields L} {f : BroadcastFrame} {loc : AdviceLayout}
    {pub : Arg → Word w} {header : List Bool} {reg : Bank w} {mem : Memory w}
    (boot : JointHeader.BootHeaderState F f loc packet pub header reg mem) :
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header mem ∧
    ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have installed := reader.signedStartup_packet l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t
  refine ⟨⟨boot.frame.broadcast.1,boot.frame.broadcast.2.1,boot.frame.broadcast.2.2.2.2.2.2,
    fun j => (boot.extension j).trans (congrFun installed.1 j),boot.header⟩,?_⟩
  intro j
  exact (boot.extension j).trans (congrArg (fun p => ReferencePacket.extension p j) installed.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSparseWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube.Tally
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines

/-- Replay exactly the true seven stages on the original physical pin spelling. -/
noncomputable abbrev visits {u} (localRun : (U u).Prefix id) :=
  let pin := (U u).pins localRun.1
  (SignedPrep.visitsEquiv id (U u).pub mac(u) pin.val.2.1 pin.val.2.2).symm localRun.2

local notation3 (prettyPrint := false) "logicalCells(" d ")" => fun i =>
  SparseExterior.logicalCell ((SparseSource.arguments d).placed i)
    ((SparseSource.arguments d).extra i) ((SparseSource.arguments d).field i)
local notation3 (prettyPrint := false) "packetBytes(" d ")" => fun i =>
  CellSparse.Packet.input ((logicalCells(d) i).directory) ((SparseSource.arguments d).placed i).privateWires
    ((SparseSource.arguments d).field i).bytes

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end


