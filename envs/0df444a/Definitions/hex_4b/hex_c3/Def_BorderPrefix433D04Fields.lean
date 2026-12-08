-- Prove2me | Definitions.hex_4b.hex_c3.Def_BorderPrefix433D04Fields
-- name    : BorderPrefix433D04Fields
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:34:10.311207+00:00
-- url     : https://prove2.me/theorems/4bc3e37d-398d-5219-b9ad-06db8d9df34a
-- title:
--   Native assignments, label counts and signed advice fields
-- statement:
--   The row sums, label scans and directory passes supply the signed advice and native row assignments. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/LabelIndexVolumes.lean

import Definitions.hex_33.hex_03.Def_BorderPrefix433D03
import Definitions.hex_07.hex_92.Def_BorderPrefix433D04Input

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
-- OAI.Computability.BorderVNP.CubeMeanRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C I : Type*} [DecidableEq C] {z : ℕ}

/-- Width times the common-denominator numerator of this row's conditioned bin hit. -/
def rowNat (s : Finset C) (x : C → Fin (z+1)) : Bins z → Traffic C → ℕ
  | .inl (u,v), .cable a b w => w*factor s x a u*factor s x b v
  | .inr u, .delivery a w => w*(z+1)*factor s x a u
  | _, _ => 0

/-- Each nonnegative bin contribution is at most the width times the common denominator. -/
theorem rowNat_le (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat s x j r ≤ r.width*(z+1)^2 := by
  rcases j with ⟨u,v⟩ | u
  · cases r with
    | cable a b w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul (Nat.mul_le_mul_left w (factor_le s x a u)) (factor_le s x b v)
    | delivery a w => exact Nat.zero_le _
  · cases r with
    | cable a b w => exact Nat.zero_le _
    | delivery a w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul_left (w*(z+1)) (factor_le s x a u)

/-- Only incident rows change, even if some other endpoint had been fixed earlier. -/
theorem rowNat_unaffected (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (j : Bins z) (r : Traffic C) (hn : ¬touches c r) :
    rowNat (insert c s) (Function.update x c v) j r = rowNat s x j r := by
  cases r with
  | cable a b w =>
    change ¬(a = c ∨ b = c) at hn
    rcases j with ⟨u,t⟩|u
    · simp only [rowNat,factor_unaffected s x c a v u (fun h => hn (.inl h)),
        factor_unaffected s x c b v t (fun h => hn (.inr h))]
    · rfl
  | delivery a w =>
    rcases j with j|u
    · rcases j with ⟨u,t⟩; rfl
    · simp only [rowNat,factor_unaffected s x c a v u hn]

variable [Fintype I]

/-- The common scaled mean of a bin, summed over all descriptors. -/
def cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i, rowNat s x j (rows i)

/-- The subtotal obtained from the publicly indexed incident rows. -/
def incidentSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => touches c (rows i)), rowNat s x j (rows i)

def restSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => ¬touches c (rows i)), rowNat s x j (rows i)

theorem splitSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    incidentSum rows c s x j + restSum rows c s x j = cache rows s x j :=
  Finset.sum_filter_add_sum_filter_not _ _ _

theorem restSum_unaffected (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1))
    (v : Fin (z+1)) (j : Bins z) :
    restSum rows c (insert c s) (Function.update x c v) j = restSum rows c s x j :=
  sum_congr rfl fun _ hi => rowNat_unaffected _ _ _ _ _ _ (mem_filter.mp hi).2

/-- A commit updates an existing cache by replacing only the incident subtotal. -/
def commit (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (old : Bins z → ℕ) (j : Bins z) : ℕ :=
  old j - incidentSum rows c s x j + incidentSum rows c (insert c s) (Function.update x c v) j

/-- Committing a pin returns its exact new cache. -/
theorem commit_cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    commit rows s x c v (cache rows s x) = cache rows (insert c s) (Function.update x c v) := by
  funext j
  have h := splitSum rows c s x j
  have k := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at k
  unfold commit
  omega

/-- The incident-row candidate score, computed with an already materialized mean array. -/
def candidate (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C)
    (old : Bins z → ℕ) (v : Fin (z+1)) : ℕ :=
  ∑ j, old j*incidentSum rows c (insert c s) (Function.update x c v) j

/-- The incident-row score on the exact old means. -/
def scoreNat (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :=
  candidate rows s x c (cache rows s x)

/-- The omitted part of the full dot product is a single constant for every trial label. -/
theorem exists_offset (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    ∃ off : ℕ, ∀ v, scoreNat rows s x c v + off =
      ∑ j, cache rows s x j * cache rows (insert c s) (Function.update x c v) j := by
  refine ⟨∑ j, cache rows s x j * restSum rows c s x j, fun v => ?_⟩
  unfold scoreNat candidate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at h
  rw [← Nat.mul_add,h]

/-- Sum of all delivered and cable widths. -/
def totalWidth (rows : I → Traffic C) := ∑ i, (rows i).width

/-- All maintained bin registers fit this uniform cap, including every trial cache. -/
theorem cache_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache rows s x j ≤ totalWidth rows*(z+1)^2 := by
  unfold cache totalWidth
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => rowNat_le _ _ _ _

/-- The nonnegative candidate fits the stated public word budget. -/
theorem scoreNat_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    scoreNat rows s x c v ≤ 2*(z+1)^6*(totalWidth rows)^2 := by
  let sj := insert c s
  let y := Function.update x c v
  have cap (j : Bins z) : incidentSum rows c sj y j ≤ cache rows sj y j := by
    have eq := splitSum rows c sj y j
    omega
  change (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ _
  calc (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ ∑ _j : Bins z, (totalWidth rows*(z+1)^2)^2 :=
         sum_le_sum fun j _ => (Nat.mul_le_mul (cache_le rows s x j) ((cap j).trans (cache_le rows sj y j))).trans_eq
           (pow_two _).symm
       _ = ((z+1)^2+(z+1))*(totalWidth rows*(z+1)^2)^2 := by simp [Bins,pow_two]
       _ ≤ (2*(z+1)^2)*(totalWidth rows*(z+1)^2)^2 := by
         gcongr; nlinarith
       _ = _ := by ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every physical read is the actual word in the selected processor input.
The destination is the only low register that changes. -/
theorem readPhysical_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (partner position dst : Reg) (hj : position.val < 30)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (realTeam : (s partner).val < f.teams) (other : (s partner).val ≠ f.team)
    (inBlock : (s position).val < f.capacity) :
    ∃ es t, Runs pub macros (readPhysical partner position dst) s m es t m ∧
      traceCost es ≤ (readPhysical partner position dst).slots ∧
      ∀ k : Reg, k.val < 30 → t k = if k = dst then m (f.addr (s partner).val (s position).val) else s k := by
  let a : Bank w := Function.update s 30 (s partner)
  let b : Bank w := Function.update a 31 (a position)
  have hpos : a position = s position := Function.update_of_ne (by
    intro he
    rw [he] at hj
    contradiction) ..
  have bx : (b 30).val = (s partner).val := by simp [b,a,Function.update]
  have bj : (b 31).val = (s position).val := by simp [b,hpos]
  obtain ⟨hteam,hcount,_,hlit,hlink,_,_⟩ := image
  have input := f.addr_lt_input fit realTeam other inBlock
  have hs : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    apply physicalAddress_safe
    · change (pub 0).val+4 < _
      have := fit.frame; have := fit.out; omega
    · rw [hcount]; exact zero_lt_two.trans fit.three
    · rw [hlink]; exact fit.width
    · change (b 30).val ≠ _
      rwa [bx,hteam]
    · rw [hcount,hlink,hlit]
      change f.stride < 2^w
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ fit.procs).trans fit.input) (pub 0).isLt
    · rw [hteam,hcount,hlit,hlink]
      change f.addr (b 30).val (b 31).val < 2^w
      rw [bx,bj]
      exact input.trans_le (fit.input.trans (pub 0).isLt.le)
  obtain ⟨es,t,run,cost,addr,bank,_⟩ := physicalAddress_run pub macros m b hs
  change (t 48).val = physicalBitAddress _ _ _ _ _ _ at addr
  rw [hteam,hcount,hlit,hlink,bx,bj] at addr
  change (t 48).val = f.addr (s partner).val (s position).val at addr
  have x : Runs pub macros (.copy 30 partner) s m [tick w] a m := Runs.localStep m rfl rfl
  have y : Runs pub macros (.copy 31 position) a m [tick w] b m := Runs.localStep m rfl rfl
  let z := Function.update t dst (m (t 48).val)
  refine ⟨_,z,x.seq (y.seq (run.seq (Runs.load pub macros dst 48 t m))),?_,?_⟩
  · change 1 + (1 + traceCost (es ++ [_])) ≤ 1 + (1 + (physicalAddress.slots+1))
    rw [show traceCost (es++[_]) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro k hk
    have h30 : k ≠ 30 := by intro he; rw [he] at hk; contradiction
    have h31 : k ≠ 31 := by intro he; rw [he] at hk; contradiction
    by_cases hd : k = dst
    · simp [z,hd,addr]
    · rw [ite_eq_right hd, show z k = t k from Function.update_of_ne hd .., bank k hk]
      simp [b,a,h30,h31]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Stable registers, row cursor, and exact RAM image at an outer-loop boundary. -/
structure RowState (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  cursor : z.reg 9 = q
  image : Image l orig q z.mem

def writeFields (l : Layout) (mem : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  let base := l.table+3*q
  Function.update (Function.update (Function.update mem base (l.entry q 0))
    (base+1) (l.entry q 1)) (base+2) (l.entry q 2)

theorem image_write (l : Layout) (orig mem : ℕ → ℕ) (q : ℕ) (h : Image l orig q mem) :
    Image l orig (q+1) (writeFields l mem q) := by
  constructor
  · intro i hi f hf
    by_cases hit : i=q
    · subst i
      interval_cases f <;> simp (disch := omega) only [writeFields,Nat.add_zero,Function.update_self,Function.update_of_ne]
    · have h0 : l.table+3*i+f ≠ l.table+3*q := by omega
      have h1 : l.table+3*i+f ≠ l.table+3*q+1 := by omega
      have h2 : l.table+3*i+f ≠ l.table+3*q+2 := by omega
      simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
        using h.fields i (by omega) f hf
  · intro a ha
    have h0 : a ≠ l.table+3*q := by omega
    have h1 : a ≠ l.table+3*q+1 := by omega
    have h2 : a ≠ l.table+3*q+2 := by omega
    simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
      using h.outside a (by omega)

set_option maxRecDepth 5000 in
theorem commit_spec (p : Arg → ℕ) (l : Layout) {w q : ℕ} (orig mem : ℕ → ℕ) (z : NatState)
    (st : Prefix l q l.axes mem z) (himg : Image l orig q mem) (fit : l.Fits w) (hq : q < l.count) :
    commit.fixedSafe w p z ∧ RowState l orig (q+1) (commit.fixedEval p z) := by
  let u := q/l.Z
  let v := q%l.Z
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r2 : z.reg 2 = 2 := st.ready 2 (by decide) (by decide)
  have r6 : z.reg 6 = l.blocks := st.ready 6 (by decide) (by decide)
  have r7 : z.reg 7 = l.table := st.ready 7 (by decide) (by decide)
  have rank : z.reg 25 = cubeRank l.d u v l.axes := st.rank
  have orient : z.reg 26 = orientation l.d u v l.axes := st.orient
  have hr := cubeRank_lt l.d u v l.axes fit.positive
  rw [l.radixPower] at hr
  have ho : orientation l.d u v l.axes ≤ 1 := by unfold orientation; split; omega; exact Bool.toNat_le _
  have hi : cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes ≤ 2*l.count := by omega
  have hsmall : 2*l.count < 2^w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt fit.packets
  have hscale : (cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes)*l.blocks < 2^w :=
    (Nat.mul_le_mul hi (Nat.le_succ _)).trans_lt fit.packets
  have ht := fit.directory
  have hw : 3 < 2^w := by omega
  have h0 : q*3 < 2^w := by omega
  have hbase : l.table+q*3 < 2^w := by omega
  have hnext : l.table+q*3+1 < 2^w := by omega
  have hend : l.table+q*3+1+1 < 2^w := by omega
  have hkey : q+1 < 2^w := by omega
  have ht0 : cubeRank l.d u v l.axes*2 < 2^w := by omega
  have ht1 := hi.trans_lt hsmall
  constructor
  · change (3 < 2^w ∧ z.reg 9*3 < 2^w ∧ z.reg 7+z.reg 9*3 < 2^w ∧ True ∧
      z.reg 7+z.reg 9*3+z.reg 1 < 2^w ∧ z.reg 25*z.reg 2 < 2^w ∧
      z.reg 25*z.reg 2+z.reg 26 < 2^w ∧ (z.reg 25*z.reg 2+z.reg 26)*z.reg 6 < 2^w ∧
      True ∧ z.reg 7+z.reg 9*3+z.reg 1+z.reg 1 < 2^w ∧ True) ∧ z.reg 9+z.reg 1 < 2^w
    rw [st.key,rank,orient,r1,r2,r6,r7]
    exact ⟨⟨hw,h0,hbase,trivial,hnext,ht0,ht1,hscale,trivial,hend,trivial⟩,hkey⟩
  · have keep (j : Reg) (hj : j.val ≤ 10) (hj9 : j.val ≠ 9) :
        (commit.fixedEval p z).reg j = z.reg j := by
      have ne9 : j ≠ 9 := fun h => hj9 (congrArg Fin.val h)
      exact (Function.update_of_ne ne9 ..).trans (storeFields.fixedEval_protected p z
        (lo := 35) (by decide) j (by omega))
    refine ⟨fun j hj h9 => (keep j hj h9).trans (st.ready j hj h9), ?_, ?_⟩
    · change z.reg 9+z.reg 1=q+1
      rw [st.key,r1]
    · have eqmem : (commit.fixedEval p z).mem = writeFields l mem q := by
        change Function.update (Function.update (Function.update z.mem (z.reg 7+z.reg 9*3) (z.reg 24))
          (z.reg 7+z.reg 9*3+z.reg 1) ((z.reg 25*z.reg 2+z.reg 26)*z.reg 6))
          (z.reg 7+z.reg 9*3+z.reg 1+z.reg 1) (z.reg 27) = writeFields l mem q
        rw [st.memory,st.key,st.flag,st.rank,st.orient,st.vertex,r1,r2,r6,r7,Nat.mul_comm q 3]
        rfl
      rw [eqmem]
      exact image_write l orig mem q himg

/-- A single row scan has a cost linear in the number of coordinates and gives
the next exact directory prefix. -/
theorem run_writeRow {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (orig : ℕ → ℕ) {q : ℕ} (s : Bank w) (m : Memory w) (fit : l.Fits w) (hq : q < l.count)
    (st : RowState l orig q (.ofWords s m)) :
    BoundedRun pub mac writeRow s m (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l orig (q+1)) := by
  apply (run_kernel pub mac l s m q fit st.ready st.cursor).seq
  intro t mt ht
  obtain ⟨safe, out⟩ := commit_spec (readings pub) l orig (readings m) (.ofWords t mt) ht st.image fit hq
  exact (commit.runFixed pub mac t mt safe).mono le_rfl (fun _ he => he ▸ out)

/-- The pass emits all `Z²` directory rows, with total work bounded by a fixed
linear function of the dimension times the number of pairs. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub mac pass s m (2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1))
      (RowState l (readings m) l.count) := by
  have init : BoundedRun pub mac (.copy 9 0) s m 1 (RowState l (readings m) 0) := by
    apply ((Code.copy 9 0).runFixed pub mac s m trivial).mono le_rfl
    rintro z rfl
    refine ⟨fun j hj hj9 => ?_, ready 0 (by decide) (by decide), ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩⟩
    exact (Function.update_of_ne (show j ≠ 9 from fun h => hj9 (congrArg Fin.val h)) ..).trans (ready j hj hj9)
  have loop (t : Bank w) (mt : Memory w) (ht : RowState l (readings m) 0 (.ofWords t mt)) :=
    run_counted_loop pub mac 9 8 writeRow l.count (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l (readings m)) (fun _ _ h => ⟨h.cursor,h.ready 8 (by decide) (by decide)⟩)
      (fun _ h t mt ht => run_writeRow pub mac l _ t mt fit h ht) 0 (Nat.zero_le _) t mt ht
  apply (init.seq loop).mono _ (fun _ => id)
  simp only [Nat.sub_zero]; omega

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (readFrame d 62 63 f).fixedEval pub z = ⟨Function.update (Function.update
      (Function.update z.reg 63 f.val) 62 (pub 0+f.val)) d (z.mem (pub 0+f.val)),z.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (h : pub 0+f.val < 2^w) : (readFrame d 62 63 f).fixedSafe w pub z := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

set_option maxHeartbeats 4000000 in
/-- Configuration is obtained from the public words without altering memory. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val+56 < 2^w)
    (hz : let l := layout (pub 0).val (readings m); l.labels*l.labels < 2^w) :
    BoundedRun pub macros setup s m setup.slots
      (Ready (layout (pub 0).val (readings m)) ⟨readings m,0,0⟩) := by
  let z := NatState.ofWords s m
  have safe (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' := frame_safe d f _ z' w (by
    change (pub 0).val+f.val < 2^w; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · rintro ⟨j,hj⟩ hj'
      change j < 18 at hj'
      interval_cases j <;>
        simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          addressOp,layout,Layout.param,NatState.ofWords,readings]
    · simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          NatState.ofWords]
  · change setup.fixedSafe w (readings pub) z
    change readings m ((pub 0).val+56)*readings m ((pub 0).val+56) < 2^w at hz
    simp (config := { decide := true }) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,frame_eval,safe,z,NatState.ofWords,readings]
    exact ⟨fun he => by subst w; simp at hf, by omega, by omega, by omega, by omega, hz⟩

/-- Bound register of the physical pass holds precisely its number of rows. -/
theorem Phase.bound_eq (p : Phase) {l : Layout} {a : Acc} {z : NatState}
    (h : Ready l a z) : z.reg p.boundReg = p.count l := by
  cases p <;> exact h.1 _ (by decide)

/-- One tick for each guard and advance, the row slots, and two ticks at the ends. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.row.slots+2)+2

/-- Under natural address and volume bounds, the physical counted pass has exactly
the specified memory and volumes at its last iteration. -/
theorem Phase.scan_runs {w : ℕ} (p : Phase) (l : Layout) (a : Acc) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : Ready l a (.ofWords s m)) (fit : ∀ i < p.count l, p.room l w i (p.prefix l a i)) :
    BoundedRun pub macros p.scan s m (p.ticks l) (Ready l (p.prefix l a (p.count l))) := by
  let P (i : ℕ) (z : NatState) := Ready l (p.prefix l a i) z ∧ z.reg 20 = i
  let body := Code.seq p.row (.binary .add 20 20 1)
  have hr (i : ℕ) (z : NatState) (hp : P i z) :
      z.reg 20 = i ∧ z.reg p.boundReg = p.count l := ⟨hp.2,p.bound_eq hp.1⟩
  have bound : p.count l < 2^w := (p.bound_eq h) ▸ (s p.boundReg).isLt
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (hu : P i (.ofWords u mu)) : BoundedRun pub macros body u mu (p.row.slots+1) (P (i+1)) := by
    have row := p.row_eval l _ _ (readings pub) i hu.1 hu.2
    let t := p.row.fixedEval (readings pub) (.ofWords u mu)
    change Ready l _ t ∧ t.reg 20 = i at row
    have one : t.reg 1 = 1 := row.1.1 1 (by decide)
    have safe : body.fixedSafe w (readings pub) (.ofWords u mu) :=
      ⟨p.row_safe l w i _ _ _ hu.1 hu.2 (fit i hi), show t.reg 20+t.reg 1 < 2^w by rw [row.2,one]; omega⟩
    apply (body.runFixed pub macros u mu safe).mono le_rfl
    rintro y rfl
    refine ⟨⟨?_,?_,?_,row.1.2.2.2⟩,?_⟩
    · intro j hj
      exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (row.1.1 j hj)
    · exact row.1.2.1
    · exact row.1.2.2.1
    · change (Function.update t.reg 20 (t.reg 20+t.reg 1)) 20 = _
      simp [row.2,one]
  have init := (Code.constant 20 0).runFixed pub macros s m (by
    change (0 : Word 8).val < 2^w; simp)
  have run := init.seq (b := .whileLt 20 p.boundReg body)
    (t := (p.count l-0)*((p.row.slots+1)+1)+1) (Q := P (p.count l)) (fun u mu hu =>
      run_counted_loop pub macros 20 p.boundReg body _ _ P hr step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨⟨?_,?_,?_,h.2.2.2⟩,?_⟩
        · intro j hj
          exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (h.1 j hj)
        · exact h.2.1
        · exact h.2.2.1
        · rfl))
  exact run.mono (by unfold Phase.ticks; change 1+_ ≤ _; simp only [Nat.sub_zero, Nat.add_assoc, show 1 + 1 = (2 : ℕ) by decide]; omega) fun _ hp => hp.1

/-- Concrete address and cumulative width conditions in all five passes. -/
def room (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop :=
  let a : Acc := ⟨m,0,0⟩
  let b := Phase.clear.prefix l a l.cells
  let c := Phase.cable.prefix l b l.cableCount
  let d := Phase.delivery.prefix l c l.deliveryCount
  let e := Phase.cableBins.prefix l d (l.labels*l.labels)
  (∀ i < l.cells, Phase.clear.room l w i (Phase.prefix .clear l a i)) ∧
    (∀ i < l.cableCount, Phase.cable.room l w i (Phase.prefix .cable l b i)) ∧
    (∀ i < l.deliveryCount, Phase.delivery.room l w i (Phase.prefix .delivery l c i)) ∧
    (∀ i < l.labels*l.labels, Phase.cableBins.room l w i (Phase.prefix .cableBins l d i)) ∧
    (∀ i < l.labels, Phase.dataBins.room l w i (Phase.prefix .dataBins l e i))

/-- The complete native initialization takes linear time in the descriptors, cells
and mean bins, regardless of the bit width represented by any one descriptor. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → room l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (Ready l (image l (readings m))) := by
  intro l hf hz fit
  obtain ⟨h0,h1,h2,h3,h4⟩ := fit
  exact (setup_runs pub macros s m hf hz).seq fun u mu hu =>
    (Phase.clear.scan_runs l _ pub macros u mu hu h0).seq fun v mv hv =>
    (Phase.cable.scan_runs l _ pub macros v mv hv h1).seq fun t mt ht =>
    (Phase.delivery.scan_runs l _ pub macros t mt ht h2).seq fun z mz hh =>
    (Phase.cableBins.scan_runs l _ pub macros z mz hh h3).seq fun k mk hk =>
    Phase.dataBins.scan_runs l _ pub macros k mk hk h4

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISABins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Dimensions and the six arrays used during the trial and commit passes. -/
structure Frame where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Output label array. -/
  labels : ℕ
  /-- One-based heads of the incident lists. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Total delivery width per cell. -/
  demands : ℕ
  /-- Scaled ordered cable-bin means. -/
  cables : ℕ
  /-- Scaled delivery-bin means. -/
  data : ℕ

/-- Load the sparse layout already constructed in the public frame. -/
def Frame.decode (b : ℕ) (m : ℕ → ℕ) : Frame :=
  ⟨m (b+56),m (b+11),m (b+48),m (b+49),m (b+50),m (b+51),m (b+52),m (b+53)⟩

/-- The common 13 parameters preserved by all trials. -/
def params : List Reg := [0,19,20,21,23,28,29,30,34,35,36,38,39]

/-- Value of a fixed parameter register. -/
def Frame.param (p : Frame) : ℕ → ℕ
  | 0 => p.Z | 19 => p.cells | 20 => 1 | 21 => p.labels | 23 => 0
  | 28 => p.heads | 29 => p.nodes | 30 => 4 | 34 => p.demands | 35 => p.cables
  | 36 => p.data | 38 => p.Z^2 | 39 => p.Z^2+p.Z | _ => 0

/-- The common layout is in the physical register bank. -/
def Frame.loaded (p : Frame) (z : NatState) := ∀ k ∈ params, z.reg k = p.param k.val

/-- Register 37 ranges over all bins for the particular cell and label in 1 and 2. -/
def Frame.ready (p : Frame) (c v i : ℕ) (z : NatState) := p.loaded z ∧
  z.reg 1 = c ∧ z.reg 2 = v ∧ z.reg 37 = i

/-- Physical cache address for one bin ordinal. -/
def Frame.cacheAddr (p : Frame) (i : ℕ) := if i < p.Z^2 then p.cables+i else p.data+(i-p.Z^2)

/-- Cable query associated to a row-major bin. -/
def Frame.query (p : Frame) (c v i : ℕ) : Query :=
  ⟨p.Z,c,v,i/p.Z,i%p.Z,p.labels,p.nodes⟩

/-- Total contribution of the incident rows before and after assigning this label. -/
def Frame.incident (p : Frame) (c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  if i < p.Z^2 then (p.query c v i).sums m es else
    let old := m (p.demands+c)*p.Z
    (old, if v = i-p.Z^2 then old*p.Z else 0)

/-- The linked list has this physical image, the probes are in address space,
and the scaled incident masses fit the selected word width. -/
def Frame.room (p : Frame) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : Prop :=
  0 < p.Z ∧ p.cacheAddr i < 2^w ∧
  (if i < p.Z^2 then
     let q := p.query c v i
     let ptr := m (p.heads+c)
     p.heads+c < 2^w ∧ Chain m p.nodes ptr es ∧ q.room w m ptr es ∧
       (q.sums m es).1 < 2^w ∧ (q.sums m es).2 < 2^w
   else p.demands+c < 2^w ∧ m (p.demands+c)*p.Z^2 < 2^w)

theorem cable_start (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : i < p.Z^2)
    (addr : p.cacheAddr i < 2^w) (head : p.heads+c < 2^w) :
    let t := cableStart.fixedEval pub z
    cableStart.fixedSafe w pub z ∧ (p.query c v i).loaded t ∧ t.reg 31 = p.cacheAddr i ∧
      t.reg 24 = z.mem (p.heads+c) ∧ t.reg 26 = 0 ∧ t.reg 27 = 0 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₀ := l 20 (by decide)
  have h₂₁ := l 21 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₂₈ := l 28 (by decide)
  have h₂₉ := l 29 (by decide)
  have h₃₀ := l 30 (by decide)
  have h₃₅ := l 35 (by decide)
  simp [Frame.param] at h₀ h₂₀ h₂₁ h₂₃ h₂₈ h₂₉ h₃₀ h₃₅
  simp [Frame.cacheAddr,hc] at addr
  simp [cableStart, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
    addressOp, addressOpFits, Function.update, Frame.query, Frame.cacheAddr, Query.loaded,
    h₀,h₁,h₂,h₂₀,h₂₁,h₂₃,h₂₈,h₂₉,h₃₀,h₃₅,h₃₇,hz,hc,head,addr]

theorem data_bin (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : ¬ i < p.Z^2) (es : List Incident)
    (addr : p.cacheAddr i < 2^w) (dat : p.demands+c < 2^w)
    (fit : z.mem (p.demands+c)*p.Z^2 < 2^w) :
    let t := dataBin.fixedEval pub z
    dataBin.fixedSafe w pub z ∧ t.reg 31 = p.cacheAddr i ∧ t.reg 26 = (p.incident c v i z.mem es).1 ∧
      t.reg 27 = (p.incident c v i z.mem es).2 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₃₄ := l 34 (by decide)
  have h₃₆ := l 36 (by decide)
  have h₃₈ := l 38 (by decide)
  simp [Frame.param] at h₀ h₂₃ h₃₄ h₃₆ h₃₈
  simp [Frame.cacheAddr,hc] at addr
  rw [pow_two, ← Nat.mul_assoc] at fit
  have partFit := (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  by_cases hv : v = i - p.Z^2 <;>
    simp [dataBin, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
      addressOp, addressOpFits, Function.update, Frame.incident,Frame.cacheAddr,
      h₀,h₁,h₂,h₂₃,h₃₄,h₃₆,h₃₇,h₃₈,hc,hv,le_of_not_gt hc,addr,dat,partFit,fit]

/-- One complete physical bin calculation returns both scaled sums and the correct
cache address. Its only nonconstant work is a walk along this cell's incidence list. -/
theorem binContrib_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v i : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (ready : p.ready c v i (.ofWords s m)) (room : p.room w c v i (readings m) es) :
    ∃ tr t, Runs pub macros binContrib s m tr t m ∧ traceCost tr ≤ 24*es.length+12 ∧
      (t 31).val = p.cacheAddr i ∧ (t 26).val = (p.incident c v i (readings m) es).1 ∧
      (t 27).val = (p.incident c v i (readings m) es).2 := by
  obtain ⟨hz,addr,space⟩ := room
  have h₃₇ : (s 37).val = i := ready.2.2.2
  have h₃₈ : (s 38).val = p.Z^2 := ready.1 38 (by decide)
  by_cases hc : i < p.Z^2
  · have guard : s 37 < s 38 := show (s 37).val < (s 38).val by omega
    simp only [hc,ite_true] at space
    obtain ⟨head,chain,fit,lo,hi⟩ := space
    obtain ⟨safe,qload,h31,ptr,h26,h27,hm⟩ := cable_start p w c v i _ (readings pub) ready hz hc addr head
    obtain ⟨gs,b,mb,start,cs,he⟩ := cableStart.runFixed pub macros s m safe
    rw [← he] at qload h31 ptr h26 h27 hm
    have hmem : mb = m := funext fun k => Fin.ext (congrFun hm k)
    subst mb
    change (b 26).val = 0 at h26
    change (b 27).val = 0 at h27
    obtain ⟨fs,t,run,cost,a,d⟩ := scan_run pub macros (p.query c v i) hz b m qload ptr chain fit
      (by simpa [h26] using lo) (by simpa [h27] using hi)
    refine ⟨_,t,.ifLt (by simpa [guard] using start.seq run),?_,?_,?_,?_⟩
    · change 1 + traceCost (gs++fs) ≤ _
      rw [show traceCost (gs++fs) = traceCost gs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost gs ≤ 7 at cs
      omega
    · rw [run.keepsReg (k := 31) (by decide)]; exact h31
    · simpa [Frame.incident,hc,h26] using a
    · simpa [Frame.incident,hc,h27] using d
  · have guard : ¬ s 37 < s 38 := show ¬ (s 37).val < (s 38).val by omega
    simp only [hc,ite_false] at space
    obtain ⟨safe,h31,h26,h27,hm⟩ := data_bin p w c v i _ (readings pub) ready hz hc es addr space.1 space.2
    obtain ⟨gs,t,mt,run,cost,he⟩ := dataBin.runFixed pub macros s m safe
    rw [← he] at h31 h26 h27 hm
    have hmem : mt = m := funext fun k => Fin.ext (congrFun hm k)
    subst mt
    refine ⟨_,t,.ifLt (by simpa [guard] using run),?_,h31,h26,h27⟩
    change 1 + traceCost gs ≤ _
    change traceCost gs ≤ 8 at cost
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

theorem copied_next_C138 (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next_C138]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Reflect a fitted read-only guard, using its real execution and exact register image. -/
theorem readTest (c : Code) (s : Bank w) (m : Memory w)
    (ok : Prop) (P : NatState → Prop) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s))
    (guard : c.safeReadOnly w (readings pub) (readings m) (readings s) ↔ ok)
    (out : P ⟨c.evalNat (readings pub) (readings m) (readings s), readings m⟩) :
    TestRun pub mac c s m c.slots ok P := by
  have run (good : ok) : BoundedRun pub mac c s m c.slots P := by
    obtain ⟨es,t,r,cap,eq⟩ := c.runReadOnly pub mac m s (guard.mpr good)
    exact ⟨es,t,m,r,cap,show P ⟨readings t,readings m⟩ by rw [eq]; exact out⟩
  refine ⟨run,fun r => ?_⟩
  have pass := guard.mp (r.checked det fit)
  exact ⟨pass,((run pass).asTest det).sound r |>.2⟩

/-- The cursor, exclusive bound, two loop operands, increment and pivot, together with
the caller-visible values retained after each visited position. -/
structure ScanState (regs : Reg → ℕ) (mem : ℕ → ℕ) (N A B V i : ℕ) (z : NatState) : Prop where
  /-- All words and low registers survive. -/
  kept : Kept regs mem z
  /-- Current flat ordinal or coordinate. -/
  cursor : z.reg 56 = i
  /-- The loop's exclusive bound. -/
  limit : z.reg 57 = N
  /-- Computed row or column-total base. -/
  left : z.reg 58 = A
  /-- Declared row base or candidate coordinate. -/
  right : z.reg 59 = B
  /-- Increment operand. -/
  one : z.reg 60 = 1
  /-- Width of the candidate, or zero during row verification. -/
  value : z.reg 61 = V

theorem frameSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w p m s ↔ p 0+f.val < 2^w := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Both address additions of a secondary field read fit the runtime word. -/
theorem fieldSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ)
    (hf : p 0+63 < 2^w) (hh : frameField p m 63+f.val < 2^w) :
    (field d f).safeReadOnly w p m s := by
  simp (config := {decide := true}) [field,Code.block,Code.safeReadOnly,frameSafe,readFrameFixed,
    Code.evalNat,addressOpFits,hf,hh]
  omega

/-- Natural register image of a secondary field read. -/
theorem fieldValue (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (field d f).evalNat p m s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (frameField p m 63 + f.val)) d
        (m (frameField p m 63 + f.val)) := by
  simp (config := {decide := true}) [field,Code.block,Code.evalNat,readFrameFixed,addressOp,
    Function.update_comm (by decide : (63 : Reg) ≠ 62)]

/-- Read-only execution preserves caller-visible state if all destinations are scratch. -/
theorem keptEval {regs : Reg → ℕ} {mem : ℕ → ℕ} {s : Bank w} {m : Memory w}
    (c : Code) (p : Arg → ℕ) (hc : c.protects 56 = true) (hk : Kept regs mem (.ofWords s m)) :
    Kept regs mem ⟨c.evalNat p (readings m) (readings s),readings m⟩ :=
  ⟨hk.1,fun j hj => (c.evalNat_protected _ _ _ hc j hj).trans (hk.2 j hj)⟩

theorem setup (forRows : Bool) (s : Bank w) (m : Memory w)
    (h : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    let c := if forRows then rowSetup else minSetup
    TestRun pub mac c s m c.slots True (ScanState (readings s) (readings m)
      (if forRows then l.entries else l.coordinates)
      (if forRows then l.actual else l.totals) (if forRows then l.claimed else l.chosen) 0 0) := by
  have ok (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f (readings pub) (readings m) z h.primary (by have := h.header; omega)
  have hw : 1 < 2^w := by have := h.primary; omega
  have zero : 0 < 2^w := Nat.two_pow_pos _
  have init : Kept (readings s) (readings m) (.ofWords s m) := ⟨rfl, fun _ _ => rfl⟩
  have fits0 := ok 58 0 (by decide)
  have fits1 := ok 59 1 (by decide)
  have fits2 := ok 57 2 (by decide)
  have fits3 := ok 58 3 (by decide)
  have fits4 := ok 57 4 (by decide)
  have fits5 := ok 59 5 (by decide)
  cases forRows <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply readTest _ s m True _ (by decide)
  all_goals first
    | change rowSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | change minSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | skip
  all_goals first
    | solve | simp (config := {decide := true}) [minSetup,rowSetup,Code.block,Code.safeReadOnly,
          fits0,fits1,fits2,fits3,fits4,fits5,hw,zero]
    | refine ⟨keptEval _ _ (by decide) init,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [layout,minSetup,rowSetup,Code.block,Code.evalNat,fieldValue]

theorem minGuard_eval (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.evalNat p m s = s := by simp [minGuard,requireLt,Code.evalNat]

theorem minGuard_safe (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.safeReadOnly w p m s ↔ if s 56 < s 59 then s 61 < s 62 else s 61 ≤ s 62 := by
  by_cases h : s 56 < s 59 <;> simp [minGuard,requireLt,Code.safeReadOnly,h]

theorem minGuard_fit (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.relaxReject.safeReadOnly w p m s := by
  simp [minGuard,requireLt,Code.relaxReject,Code.safeReadOnly]

theorem ifLtReject {x y : Reg} {body : Code} {s : Bank w} {m : Memory w}
    {good : Prop} {P : NatState → Prop} {cost : ℕ}
    (next : s x < s y → TestRun pub mac body s m cost good P) :
    TestRun pub mac (.ifLt x y body .reject) s m (cost+1) (s x < s y ∧ good) P := by
  constructor
  · rintro ⟨lt,g⟩
    obtain ⟨es,t,mt,r,cap,post⟩ := (next lt).complete g
    exact ⟨_,t,mt,Runs.ifLt (by simpa [lt] using r),
      show 1+traceCost es ≤ cost+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt run =>
      by_cases lt : s x < s y
      · rw [ite_eq_left lt] at run
        obtain ⟨ok,post⟩ := (next lt).sound run
        exact ⟨⟨lt,ok⟩,post⟩
      · rw [ite_eq_right lt] at run
        cases run with | atom ha _ _ => cases ha

/-- Range-check the raw coordinate and certify its least-minimizer property against
the actual loaded totals. A bad tie or a surplus coordinate has no returning path. -/
theorem minimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac minimum s m (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2)
      (Least l (readings m)) (Kept (readings s) (readings m)) := by
  let mem := readings m
  let p := readings pub
  let l := layout p mem
  let V := mem (l.totals+l.chosen)
  let I := ScanState (readings s) mem l.coordinates l.totals l.chosen V
  let good j := if j < l.chosen then V < mem (l.totals+j) else V ≤ mem (l.totals+j)
  have step (i : ℕ) (hi : i < l.coordinates) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac minBody t mt minBody.slots (good i) (I (i+1)) := by
    have a : l.totals+i < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
    have count : l.coordinates < 2^w := (m (frameField p mem 63+4)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.totals := hs.left
    have h59 : readings t 59 = l.chosen := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have h61 : readings t 61 = V := hs.value
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, minGuard.relaxReject,
        .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        minGuard_eval,minGuard_fit,Code.evalNat,addressOp,addressOpFits,h56,h58,h60,a,inc]
    · simp (config := {decide := true}) [minBody,Code.block,minGuard_safe,Code.safeReadOnly,minGuard_eval,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,h61,hm,a,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [minBody,Code.block,minGuard_eval,Code.evalNat,addressOp,
          h56,h58,h59,h60,h61]
      exact hs.limit
  have init := setup (mac := mac) false s m fit
  have tail (t : Bank w) (mt : Memory w)
      (hs : ScanState (readings s) mem l.coordinates l.totals l.chosen 0 0 (.ofWords t mt)) :
      TestRun pub mac (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject) t mt
        (pivot.slots+l.coordinates*(minBody.slots+1)+2)
        (Least l mem) (Kept (readings s) mem) := by
    have guard : t 59 < t 57 ↔ l.chosen < l.coordinates := by
      change readings t 59 < readings t 57 ↔ _
      rw [show readings t 59 = l.chosen from hs.right, show readings t 57 = l.coordinates from hs.limit]
    have next (valid : t 59 < t 57) :
        TestRun pub mac (.seq pivot (.whileLt 56 57 minBody)) t mt
          (pivot.slots + (l.coordinates*(minBody.slots+1)+1)) (∀ j < l.coordinates, good j)
          (Kept (readings s) mem) := by
      have range := guard.mp valid
      have a : l.totals+l.chosen < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
      have h58 : readings t 58 = l.totals := hs.left
      have h59 : readings t 59 = l.chosen := hs.right
      have hm : readings mt = mem := hs.kept.1
      have loadPivot : TestRun pub mac pivot t mt pivot.slots True (I 0) := by
        apply readTest _ t mt _ _ (by decide)
        · change pivot.safeReadOnly _ _ _ _
          simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
            simp (config := {decide := true}) [pivot,Code.block,Code.evalNat,addressOp,h58,h59,hm,V] <;>
              first | exact hs.cursor | exact hs.limit | exact hs.one
      apply (loadPivot.seq fun z mz hz => test_counted_loop 56 57 minBody l.coordinates
          (fun _ => minBody.slots) good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _)
          z mz hz).mono
      · simp
      · simp
      · exact fun _ hz => hz.kept
    exact (ifLtReject next).mono (by omega) (by rw [guard]; rfl) (fun _ hz => hz)
  apply (init.seq tail).mono (by simp [l,p,mem,Nat.add_assoc]) (by simp [l,p,mem]) (fun _ hz => hz)

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeAssignment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem run_commitGroup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (hk : k < l.groups)
    (al : l.Allocated w) (hr : l.Ready (.ofWords s m)) (t : Tables l ws orig k (readings m))
    (h8 : readings s 8 = k) (h10 : readings s 10 = (owner l.r ws k).val)
    (h11 : readings s 11 = loads l.r ws k (owner l.r ws k))
    (hw : orig (l.weights+k) = ws k) (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros commitGroup s m 8 (fun z =>
      l.Ready z ∧ z.reg 8 = k+1 ∧ Tables l ws orig (k+1) z.mem) := by
  let z := NatState.ofWords s m
  let j := owner l.r ws k
  have h1 : z.reg 1 = 1 := hr.oneReg
  have h5 : z.reg 5 = l.weights := hr.weightBase
  have h6 : z.reg 6 = l.totals := hr.totalBase
  have h7 : z.reg 7 = l.owners := hr.ownerBase
  change z.reg 8 = k at h8
  change z.reg 10 = j.val at h10
  change z.reg 11 = loads l.r ws k j at h11
  have hread : z.mem (l.weights+k) = ws k :=
    (t.other _ (al.weightsTotals k hk) (al.weightsOwners k hk)).trans hw
  have hweight := al.weightsFit k hk
  have howner := al.ownersFit k hk
  have htotal := al.totalsFit j
  have inc : k+1 < 2^w := Nat.lt_of_le_of_lt hk (hr.groupCount ▸ (s 4).isLt)
  have hsum' : loads l.r ws k j + ws k < 2^w := by
    apply lt_of_le_of_lt _ hsum
    apply (Nat.add_le_add_right (loads_le _ _ _ _) _).trans
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  have safe : commitGroup.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,h1,h5,h6,h7,h8,h10,h11,hread,
      inc,hweight,howner,htotal,hsum']
  apply (commitGroup.runFixed pub macros s m safe).mono (by decide)
  rintro y rfl
  refine ⟨hr.congr (fun a ha => commitGroup.fixedEval_protected _ _ (by decide) a ha), ?_, ?_⟩
  · change (commitGroup.fixedEval _ z).reg 8 = k+1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h1,h8]
  · change Tables l ws orig (k+1) (commitGroup.fixedEval _ z).mem
    convert t.commit al hk using 1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h5,h6,h7,h8,h10,h11,hread,commitWords,j]
    rfl

/-- The loop consumes a linearly bounded minimum scan per group and returns all
actual owners and loads while preserving every other word. -/
theorem run_assignmentLoop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) (initial : Tables l ws orig 0 (readings m))
    (hw : ∀ i < l.groups, orig (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignmentLoop s m (l.groups*(12*(l.r+1)+9)+2)
      (fun z => l.Ready z ∧ Tables l ws orig l.groups z.mem) := by
  let b := teamMinimum.seq commitGroup
  let cost := 12*(l.r+1)+8
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 8 = i ∧ Tables l ws orig i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 8 = i ∧ z.reg 4 = l.groups :=
    ⟨h.2.1,h.1.groupCount⟩
  have step (i : ℕ) (hi : i < l.groups) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu cost (P (i+1)) := by
    have run := run_teamMinimum pub macros u mu l.totals (loads l.r ws i)
      h.1.zeroReg h.1.oneReg h.1.teamCount h.1.totalBase h.2.2.totals al.totalsFit
    apply run.seq
    rintro v mv ⟨hp,hm,h10,h11⟩
    change readings mv = readings mu at hm
    exact run_commitGroup pub macros v mv l ws orig i hi al (h.1.congr fun a ha =>
      hp a (by omega)) (by rw [hm]; exact h.2.2) ((hp 8 (by decide)).trans h.2.1)
      h10 h11 (hw i hi) hsum
  have run := ((Code.copy 8 0).runFixed pub macros s m trivial).seq (b := .whileLt 8 4 b)
    (t := (l.groups-0)*(cost+1)+1) (Q := P l.groups) (fun u mu hu =>
    run_counted_loop pub macros 8 4 b l.groups cost P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj), ?_, initial⟩
      simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg))
  exact run.mono (by
    change 1+(l.groups-0)*(12*(l.r+1)+8+1)+1 ≤ _
    rw [Nat.sub_zero, show 12*(l.r+1)+8+1 = 12*(l.r+1)+9 by omega]
    omega)
    fun _ h => ⟨h.1,h.2.2⟩

/-- The full native program from a physical input frame. It implements the public
group assignment for every admissible word array, including an empty group list. -/
theorem run_assignGroupsNative {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (fit : readings pub 0+77 < 2^w) (frame : l.Frame (readings pub 0) (readings m))
    (hw : ∀ i < l.groups, readings m (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignGroupsNative s m (assignmentTicks l)
      (fun z => l.Ready z ∧ Tables l ws (readings m) l.groups z.mem) := by
  apply (run_loadTeamLayout pub macros s m l fit frame).seq
  rintro u mu ⟨hr,hm⟩
  apply (run_clearTotals pub macros u mu l ws al hr).seq
  rintro v mv ⟨hr',ht⟩
  change readings mu = readings m at hm
  rw [hm] at ht
  exact run_assignmentLoop pub macros v mv l ws (readings m) al hr' ht hw hsum

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexVolumes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Writing beyond all heads and allocated nodes preserves their lists. -/
theorem lists_above {l m a i d j k} (v : View l m a l.cells i d j k)
    (al : Allocated l) (hi : i ≤ l.cableCount) {addr : ℕ} (ha : l.data ≤ addr) (value c : ℕ)
    (hc : c < l.cells) :
    let mem := Function.update a.mem addr value
    Linked mem l.nodes (2*i) (mem (l.heads+c)) (incidents (cableAt l m) c i) := by
  have nn := al.nodes
  have hh := al.heads
  dsimp only
  rw [Function.update_of_ne (by omega)]
  apply (v.lists c hc).copy le_rfl
  intro x _ hx
  apply Function.update_of_ne
  omega

/-- Each delivery's width is added exactly once to its cell and the total. -/
theorem View.delivery {l m a i} (v : View l m a l.cells l.cableCount i 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.deliveryCount) :
    View l m (Phase.delivery.step l i a) l.cells l.cableCount (i+1) 0 0 := by
  let d := deliveryAt l m i
  have he := v.input.delivery al hi
  have dest : a.mem (l.deliveries+i*7+4) = d.1 := congrArg Prod.fst he
  have width : a.mem (l.deliveries+i*7+6) = d.2 := congrArg Prod.snd he
  have hc : d.1 < l.cells := ep.deliveries i hi
  have hh := al.heads
  have hn := al.nodes
  simp only [Phase.step,dest,width]
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.data+d.1 by omega) ..).trans (v.input x hx)
  · exact fun c hc' => lists_above v al le_rfl (Nat.le_add_right ..) _ c hc'
  · intro c hc'
    simp only [sumWidth,show deliveryAt l m i = d from rfl]
    by_cases eq : d.1 = c
    · simp [eq,v.data c hc']
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega)]
      exact v.data c hc'
  · exact v.cableTotal
  · simp only [sumWidth,Function.comp_apply,v.dataTotal]
    rfl
  · simp
  · simp

/-- Filling the next cable mean bin writes the original total as its numerator.
All cell demands and previously filled bins survive. -/
theorem View.cableBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount i 0)
    (al : Allocated l) : View l m (Phase.cableBins.step l i a)
      l.cells l.cableCount l.deliveryCount (i+1) 0 := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.cableMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.cableMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.cableMean+k ≠ l.cableMean+i by omega) ..).trans (v.pairs k (by omega))
  · simp

/-- Every data mean initially has numerator `Z * total` when scaled by `Z²`. -/
theorem View.dataBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    (al : Allocated l) : View l m (Phase.dataBins.step l i a)
      l.cells l.cableCount l.deliveryCount (l.labels*l.labels) (i+1) := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.dataMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.dataMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    exact (Function.update_of_ne (show l.cableMean+k ≠ l.dataMean+i by omega) ..).trans (v.pairs k hk)
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.dataMean+k ≠ l.dataMean+i by omega) ..).trans (v.bins k (by omega))

/-- Propagate an indexed invariant through an arbitrary prefix of a directory pass. -/
theorem Phase.prefix_view (p : Phase) (l : Layout) (a : Acc) (V : ℕ → Acc → Prop)
    (init : V 0 a) (step : ∀ i < p.count l, ∀ b, V i b → V (i+1) (p.step l i b))
    {j : ℕ} (hj : j ≤ p.count l) : V j (p.prefix l a j) := by
  induction j with
  | zero => exact init
  | succ j ih => exact step j hj _ (ih (Nat.le_of_succ_le hj))

/-- All list, width and scaled mean words in the final natural image match the
original cable and data rows, including tables with no cells or rows. -/
theorem image_view (l : Layout) (m : ℕ → ℕ) (al : Allocated l) (ep : Endpoints l m) :
    View l m (image l m) l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels := by
  let a : Acc := ⟨m,0,0⟩
  have v0 := Phase.clear.prefix_view l a (fun i b => View l m b i 0 0 0 0) (View.empty l m)
    (fun _ hi _ v => v.clear al hi) le_rfl
  have v1 := Phase.cable.prefix_view l _ (fun i b => View l m b l.cells i 0 0 0) v0
    (fun _ hi _ v => v.cable al ep hi) le_rfl
  have v2 := Phase.delivery.prefix_view l _ (fun i b => View l m b l.cells l.cableCount i 0 0) v1
    (fun _ hi _ v => v.delivery al ep hi) le_rfl
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    v2 (fun _ _ _ v => v.cableBin al) le_rfl
  exact Phase.dataBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    v3 (fun _ _ _ v => v.dataBin al) le_rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end


