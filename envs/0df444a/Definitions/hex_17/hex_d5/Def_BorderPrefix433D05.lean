-- Prove2me | Definitions.hex_17.hex_d5.Def_BorderPrefix433D05
-- name    : BorderPrefix433D05
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:37:24.379128+00:00
-- url     : https://prove2.me/theorems/17d57273-187b-51c0-9b61-4764e60e75bf
-- title:
--   Broadcast, dispatch and the shared last write
-- statement:
--   These procedures compare and copy broadcast data, read the wired operands, and track the last write made by the pin loop and the inverse dispatch. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionSharedLastWrite.lean

import Mathlib
import Definitions.hex_ab.hex_f1.Def_BorderPrefix433D04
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
-- OAI.Computability.BorderVNP.CubeLabelBinOrdinals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- Ordered pairs precede the single-label delivery bins. Within the first square
the source is the quotient and the destination the remainder. -/
def binOrdinal (z : ℕ) : Bins z ≃ Fin ((z+1)^2+(z+1)) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (pow_two (z+1)).symm))
    (Equiv.refl _)).trans finSumFinEquiv

/-- A directed pair occupies its row-major position in the first square. -/
theorem binOrdinal_cable {z : ℕ} (u v : Fin (z+1)) :
    (binOrdinal z (.inl (u,v))).val = u.val*(z+1)+v.val := by
  change v.val+(z+1)*u.val = _
  ac_rfl

/-- A delivery bin follows all ordered pairs. -/
theorem binOrdinal_data {z : ℕ} (u : Fin (z+1)) :
    (binOrdinal z (.inr u)).val = (z+1)^2+u.val := rfl

/-- A cable position passes the square guard and division/remainder recover both labels. -/
theorem binOrdinal_cable_decode {z : ℕ} (u v : Fin (z+1)) :
    let i := (binOrdinal z (.inl (u,v))).val
    i < (z+1)^2 ∧ i/(z+1) = u.val ∧ i%(z+1) = v.val := by
  dsimp only
  rw [binOrdinal_cable]
  have bound := (finProdFinEquiv (u,v)).isLt
  change v.val+(z+1)*u.val < (z+1)*(z+1) at bound
  rw [pow_two,Nat.mul_comm u.val (z+1)]
  refine ⟨by omega,?_,?_⟩
  · simp only [Nat.mul_add_div (Nat.zero_lt_succ z),Nat.div_eq_of_lt v.isLt,Nat.add_zero]
  · simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt v.isLt]

/-- The second region fails the cable guard, and subtraction recovers the label. -/
theorem binOrdinal_data_decode {z : ℕ} (u : Fin (z+1)) :
    let i := (binOrdinal z (.inr u)).val
    (z+1)^2 ≤ i ∧ i-(z+1)^2 = u.val := by
  dsimp only; rw [binOrdinal_data]; omega

/-- The complete native trial pass computes the finite incident-row objective
from its componentwise cache and incident contributions. -/
theorem pass_score_eq {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ)
    (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (incident : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j) :
    b.score m ((z+1)^2+(z+1)) = scoreNat rows s x c v := by
  unfold PassBins.score scoreNat _root_.OAI.Computability.BorderVNP.Cube.MeanChoice.candidate
  rw [← Fin.sum_univ_eq_sum_range (fun i => m (b.addr i)*b.after i)]
  rw [← (binOrdinal z).sum_comp (fun i => m (b.addr i.val)*b.after i.val)]
  exact sum_congr rfl (fun j _ => congrArg₂ Nat.mul (means j) (incident j))

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanExact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Actual loads of all unit wires and data bits in the supplied descriptors. -/
abbrev bitLoads (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :=
  loads (z := z) (fun b : Bits w => src b.1) (fun b : Bits w => dst b.1) (fun b : Bits v => recv b.1)

theorem bits_mean {I : Type*} [Fintype I] (w : I → ℕ) (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned (load (fun b : Bits w => p b.1)) s x = ∑ i, (w i : ℝ)*pinnedChance (p i) s x := by
  unfold conditioned load
  rw [expect_sum_comm]
  simp_rw [expect_pinned_hit]
  exact sum_bits w (fun i => pinnedChance (p i) s x)

/-- The physical bin cache equals the conditioned mean of the expanded bits with common
denominator `(z+1)^2`, including bins whose two label symbols agree. -/
theorem cache_scaled (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    (cache (trafficRows src dst recv w v) s x j : ℝ) =
      (z+1 : ℝ)^2 * mean (bitLoads src dst recv w v) s x j := by
  rcases j with ⟨u,t⟩|u
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits w => cable src dst u t b.1)) s x
    rw [bits_mean, mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,add_zero,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    have scaled := factor_cable s x (src e) (dst e) u t (hne e)
    change (factor s x (src e) u * factor s x (dst e) t : ℕ) = (z+1 : ℝ)^2 * pinnedChance (cable src dst u t e) s x at scaled
    rw [Nat.mul_assoc,Nat.cast_mul,scaled]
    ring
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits v => datum recv u b.1)) s x
    rw [bits_mean,mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,zero_add,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    have scaled := factor_datum s x (recv a) u
    change (factor s x (recv a) u : ℝ) = (z+1 : ℝ)*pinnedChance (datum recv u a) s x at scaled
    rw [Nat.cast_mul,Nat.cast_mul,scaled]
    push_cast
    ring

/-- Each row-score comparison is the corresponding comparison of the full real trial
scores; equality is therefore preserved too. -/
theorem scoreNat_le_iff (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (u t : Fin (z+1)) :
    scoreNat (trafficRows src dst recv w v) s x c u ≤ scoreNat (trafficRows src dst recv w v) s x c t ↔
      trial (bitLoads src dst recv w v) s x c u ≤ trial (bitLoads src dst recv w v) s x c t := by
  let rows := trafficRows src dst recv w v
  obtain ⟨off, hoff⟩ := exists_offset rows s x c
  have scaled (q : Fin (z+1)) : (scoreNat rows s x c q : ℝ)+off =
      (z+1 : ℝ)^4*trial (bitLoads src dst recv w v) s x c q := by
    calc (scoreNat rows s x c q : ℝ)+off =
           ∑ j, (cache rows s x j : ℝ)*(cache rows (insert c s) (Function.update x c q) j : ℝ) := by
             exact_mod_cast hoff q
         _ = _ := by
           dsimp only [rows,trial,dot]
           rw [mul_sum]
           apply sum_congr rfl
           intro j _
           rw [cache_scaled src dst recv w v hne,cache_scaled src dst recv w v hne]
           ring
  change scoreNat rows s x c u ≤ scoreNat rows s x c t ↔ _
  rw [← Nat.cast_le (α := ℝ), ← add_le_add_iff_right (off : ℝ), scaled u, scaled t]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- A finite increasing-order scan preserves its exact first result whenever all score
comparisons agree, even in the presence of repeated minimal values. -/
theorem firstMinimum_of_compare {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (f : Fin (z+1) → X) (g : Fin (z+1) → Y) (h : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    firstMinimum f = firstMinimum g := by
  have same (l : List (Fin (z+1))) : l.argmin f = l.argmin g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin g with
      | none => rfl
      | some b =>
        have cmp : f b < f a ↔ g b < g a := lt_iff_not_ge.trans ((not_congr (h a b)).trans lt_iff_not_ge.symm)
        change (if f b < f a then some b else some a) = if g b < g a then some b else some a
        by_cases hlt : f b < f a
        · rw [ite_eq_left hlt,ite_eq_left (cmp.mp hlt)]
        · rw [ite_eq_right hlt,ite_eq_right (fun h => hlt (cmp.mpr h))]
  exact congrArg (fun m : Option (Fin (z+1)) => m.getD 0) (same _)

/-- An integer-only scan in public cell order, updating its existing cache after each pin. -/
def scanNat {I : Type*} [Fintype I] (rows : I → Traffic C) : List C → Finset C →
    (C → Fin (z+1)) → (Bins z → ℕ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then scanNat rows cs s x old else
      let u := firstMinimum (candidate rows s x c old)
      scanNat rows cs (insert c s) (Function.update x c u) (commit rows s x c u old)

/-- The returned labeling is exactly the one from the true conditioned-mean scan. -/
theorem scanNat_eq_follow (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat (trafficRows src dst recv w v) cs s x (cache (trafficRows src dst recv w v) s x) =
      follow (bitLoads src dst recv w v) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [scanNat,follow,ite_eq_left hc] using ih s x
    · have choose : firstMinimum (candidate (trafficRows src dst recv w v) s x c (cache (trafficRows src dst recv w v) s x)) =
          firstMinimum (trial (bitLoads src dst recv w v) s x c) :=
        firstMinimum_of_compare _ _ (scoreNat_le_iff src dst recv w v hne s x c)
      simp only [scanNat,follow,ite_eq_right hc,choose,commit_cache]
      exact ih _ _

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelStages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Finset

/-- The cells already visited by the native ascending loop. -/
def cellsBefore (n k : ℕ) : Finset (Fin n) := univ.filter fun c => c.val < k

/-- The numeric labels after the first `k` cells have been pinned. -/
def stage {n : ℕ} {I : Type*} [Fintype I] (rows : I → Traffic (Fin n)) (z : ℕ) : ℕ → Fin n → Fin (z+1)
  | 0 => fun _ => 0
  | k+1 => let x := stage rows z k
           if h : k < n then Function.update x ⟨k,h⟩ (firstMinimum (scoreNat rows (cellsBefore n k) x ⟨k,h⟩))
           else x

/-- Extending the assigned prefix inserts exactly its next cell. -/
theorem cellsBefore_succ {n k : ℕ} (h : k < n) : cellsBefore n (k+1) = insert ⟨k,h⟩ (cellsBefore n k) := by
  ext c
  simp [cellsBefore,Fin.ext_iff]; omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanReindex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset
open scoped BigOperators

variable {C D I K : Type*} [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype K] {z : ℕ}

theorem update_map (cells : C ≃ D) (x : C → Fin (z+1)) (c : C) (u : Fin (z+1)) :
    (Function.update x c u) ∘ cells.symm = Function.update (x ∘ cells.symm) (cells c) u := by
  funext k
  obtain ⟨a,rfl⟩ := cells.surjective k
  by_cases h : a = c
  · subst a; simp
  · simp [Function.update_of_ne h,show cells a ≠ cells c from cells.injective.ne h]

theorem factor_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v = factor s x c v := by
  simp [factor]

theorem rowNat_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat (s.map cells.toEmbedding) (x ∘ cells.symm) j (r.mapCells cells) = rowNat s x j r := by
  rcases j with ⟨u,v⟩|u <;> cases r <;> simp [rowNat,Traffic.mapCells,factor_map]

theorem rowNat_zero (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) {r : Traffic C} (h : r.width = 0) :
    rowNat s x j r = 0 := Nat.eq_zero_of_le_zero (by simpa [h] using rowNat_le s x j r)

theorem sum_slots (slots : I ↪ K) (f : K → ℕ) (g : I → ℕ) (live : ∀ i, f (slots i) = g i)
    (unused : ∀ k ∉ Set.range slots, f k = 0) : ∑ k, f k = ∑ i, g i := by
  classical
  rw [← sum_subset (subset_univ (univ.map slots)) (fun k _ h => unused k (by
    rintro ⟨i,rfl⟩; exact h (mem_map.mpr ⟨i,mem_univ _,rfl⟩))),sum_map]
  exact sum_congr rfl fun i _ => live i

/-- Sparse row packing and public cell renaming preserve every scaled conditional mean. -/
theorem RowPlacement.cache_eq {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache raw (s.map cells.toEmbedding) (x ∘ cells.symm) j = cache rows s x j := by
  apply sum_slots slots
  · intro i
    rcases p.live i with same|⟨hraw,htyped⟩
    · rw [same,rowNat_map]
    · rw [rowNat_zero _ _ _ hraw,← rowNat_map cells s x j (rows i),rowNat_zero _ _ _ htyped]
  · intro k hk
    exact rowNat_zero _ _ _ (p.unused k hk)

theorem RowPlacement.choose {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    firstMinimum (scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)) =
      firstMinimum (scoreNat rows s x c) := by
  obtain ⟨off,h⟩ := exists_offset rows s x c
  obtain ⟨off',h'⟩ := exists_offset raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)
  have eq (v : Fin (z+1)) : scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v + off' =
      scoreNat rows s x c v + off := by
    have next (j : Bins z) := p.cache_eq (insert c s) (Function.update x c v) j
    simp only [map_insert,Equiv.coe_toEmbedding,update_map] at next
    rw [h' v,h v]
    simp only [p.cache_eq,next]
  apply firstMinimum_of_compare
  intro u v
  have := eq u
  have := eq v
  omega

/-- Visiting the corresponding public cells in the same order produces identical
labels under the given renaming. -/
theorem RowPlacement.scan {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat raw (cs.map cells) (s.map cells.toEmbedding) (x ∘ cells.symm) (cache raw (s.map cells.toEmbedding) (x ∘ cells.symm)) =
      (scanNat rows cs s x (cache rows s x)) ∘ cells.symm := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_left hc] using ih s x
    · have sel := p.choose s x c
      unfold scoreNat at sel
      simp only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_right hc,sel,commit_cache]
      simpa only [map_insert,Equiv.coe_toEmbedding,update_map] using
        ih (insert c s) (Function.update x c (firstMinimum (candidate rows s x c (cache rows s x))))

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCopy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

theorem copied_zero (f : BroadcastFrame) (m : ℕ → ℕ) : f.copied m 0 = m := by
  funext a
  simp [BroadcastFrame.copied]

theorem copied_next_C130 (f : BroadcastFrame) (m : ℕ → ℕ) (i : ℕ) :
    Function.update (f.copied m i) (f.dst+i) (m (f.addr f.partner i)) = f.copied m (i+1) := by
  funext a
  by_cases h : a = f.dst+i
  · subst a; simp [BroadcastFrame.copied]
  · rw [Function.update_of_ne h]
    unfold BroadcastFrame.copied
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Original physical words and frame fields precede the output copy. -/
theorem BroadcastFrame.copied_before (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ)
    (h : addr < f.dst) : f.copied m count addr = m addr := by
  simp [copied,not_le.mpr h]

/-- Every copied bit equals the reference physical bit at the same offset. -/
theorem BroadcastFrame.copied_at (f : BroadcastFrame) (m : ℕ → ℕ) {i count : ℕ}
    (hi : i < count) : f.copied m count (f.dst+i) = m (f.addr f.partner i) := by
  simp [copied, hi]

/-- Writing the header copy never changes any of the seven header-control fields. -/
theorem BroadcastFrame.copied_image (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (image : f.At pub m) (count : ℕ) : f.At pub (f.copied m count) := by
  have before (j : ℕ) (hj : j ≤ 25) :
      frameField pub (f.copied m count) j = frameField pub m j :=
    f.copied_before m count (pub 0+j) (by have := fit.frame; omega)
  simp only [At, before 0 (by decide), before 1 (by decide), before 2 (by decide), before 3 (by decide), before 4 (by decide), before 5 (by decide), before 25 (by decide)]
  exact image

theorem copyHeaderBit_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bits : f.ReferenceBits original)
    (image : f.At (readings pub) original) (fit : f.Fits w (pub 0).val)
    (i : ℕ) (hi : i < f.header) (s : Bank w) (m : Memory w)
    (inv : CopyAt f original i (.ofWords s m)) :
    BoundedRun pub macros copyHeaderBit s m copyHeaderBit.slots (CopyAt f original (i+1)) := by
  obtain ⟨stable, cursor, memEq⟩ := inv
  change f.Stable (readings s) at stable
  change (s 10).val = i at cursor
  change readings m = f.copied original i at memEq
  have fm : f.At (readings pub) (readings m) := memEq ▸ f.copied_image fit image i
  have partner : (s 8).val = f.partner := stable.2.2.2.2.2.2.2.2.1
  obtain ⟨other,good⟩ := f.partner_spec fit.three
  obtain ⟨es,t,read,cost,hr⟩ := readPhysical_run f pub macros s m 8 10 12 (by decide) fm fit
    (partner ▸ good) (partner ▸ other) (cursor ▸ hi.trans_le fit.cap)
  have before : f.addr f.partner i < f.dst :=
    (f.addr_lt_input fit good other (hi.trans_le fit.cap)).trans_le
      (fit.input.trans (by have := fit.frame; omega))
  have h12 : (t 12).val = original (f.addr f.partner i) := by
    have e := congrArg Fin.val (hr 12 (by decide))
    simpa [readings,partner,cursor,← show readings m (f.addr f.partner i) =
      original (f.addr f.partner i) by rw [memEq, f.copied_before original i _ before]] using e
  have low (k : Reg) (hk : k.val < 30) (hne : k ≠ 12) : readings t k = readings s k :=
    congrArg Fin.val (by simpa [hne] using hr k hk)
  have st : f.Stable (readings t) := by
    simp only [BroadcastFrame.Stable, low 0 (by decide) (by decide), low 1 (by decide) (by decide), low 2 (by decide) (by decide), low 3 (by decide) (by decide), low 4 (by decide) (by decide), low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide), low 8 (by decide) (by decide), low 9 (by decide) (by decide), low 14 (by decide) (by decide)]
    exact stable
  have t10 : readings t 10 = i := (low 10 (by decide) (by decide)).trans cursor
  have t12 : readings t 12 = original (f.addr f.partner i) := h12
  have ⟨_,one,_,_,_,_,_,_,_,dest,two⟩ := st
  have inRange := bits i hi
  have hsafe : saveHeaderBit.fixedSafe w (readings pub) (.ofWords t m) := by
    simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,NatState.ofWords,
      one,dest,two,t10,t12,inRange]
    have := fit.out; omega
  obtain ⟨fs,u,mu,save,ct,post⟩ := saveHeaderBit.runFixed pub macros t m hsafe
  refine ⟨_,u,mu,read.seq save,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost ct),?_⟩
  rw [post]
  constructor
  · simpa (config := {decide:=true}) [saveHeaderBit, requireLt, Code.block, Code.fixedEval, Code.evalNat,
      addressOp,NatState.ofWords,BroadcastFrame.Stable,two,t12,inRange] using st
  · constructor
    · simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,one]
    · simpa (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,dest,memEq] using copied_next_C130 f original i

/-- The complete prefix copy has the exact memory image and preserves the
stable control registers at a cost linear in its declared width. -/
theorem copyHeader_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (stable : f.Stable (readings s)) :
    BoundedRun pub macros copyHeader s m (2+f.header*(copyHeaderBit.slots+1))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  let t := Function.update s 10 (s 0)
  have reset : Runs pub macros (.copy 10 0) s m [tick w] t m := Runs.localStep m rfl rfl
  have start : CopyAt f (readings m) 0 (.ofWords t m) := by
    refine ⟨?_,?_,(copied_zero ..).symm⟩
    · simpa (config := {decide:=true}) [t,NatState.ofWords,readings,BroadcastFrame.Stable,Function.update]
        using stable
    · simpa [t,NatState.ofWords,readings] using stable.1
  obtain ⟨es,u,mu,run,cost,hpost⟩ := run_counted_loop pub macros 10 6 copyHeaderBit
    f.header copyHeaderBit.slots (CopyAt f (readings m))
    (fun _ _ h ↦ ⟨h.2.1,h.1.2.2.2.2.2.2.1⟩)
    (fun i hi s' m' inv ↦ copyHeaderBit_run f pub macros (readings m) bits image fit i hi s' m' inv)
    0 (Nat.zero_le _) t m start
  refine ⟨_,u,mu,reset.seq run,?_,hpost.1,hpost.2.2⟩
  change 1+traceCost es ≤ _
  simp only [Nat.sub_zero] at cost
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCompareBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

theorem headerStable_of_low {f : BroadcastFrame} {s t : Bank w}
    (hs : f.Stable (readings s)) (low : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 → t i = s i) :
    f.Stable (readings t) := by
  have h (i : Reg) (hi : i.val ≤ 9 ∨ i = 14) : readings t i = readings s i :=
    congrArg Fin.val (low i hi)
  simp only [BroadcastFrame.Stable, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 14 (by decide)]
  exact hs

theorem eq_from_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  obtain ⟨_,_,h⟩ := r.splitEq
  by_contra hn
  rw [ite_eq_right hn] at h
  cases h with | atom ha _ _ => cases ha

/-- One returning comparison checks the actual physical word against the word at the
copied-header address. Conversely, equal words cause a return within the slot bound. -/
theorem compareHeaderBit_paths {m : Memory w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    {s : Bank w} (stable : f.Stable (readings s)) (partner : (s 11).val < f.teams)
    (other : (s 11).val ≠ f.team) (more : (s 10).val < f.header) :
    ∃ t, f.Stable (readings t) ∧ t 11 = s 11 ∧ (t 10).val = (s 10).val+1 ∧
      ((m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) →
        ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots) ∧
      ∀ {es u mu}, Runs pub macros compareHeaderBit s m es u mu → u = t ∧ mu = m ∧
        m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
  obtain ⟨gs,a,read,cost,low⟩ := readPhysical_run f pub macros s m 11 10 12 (by decide)
    image fit partner other (more.trans_le fit.cap)
  have a12 : a 12 = m (f.addr (s 11).val (s 10).val) := by simpa using low 12 (by decide)
  have keep (i : Reg) (hi : i.val < 30) (hd : i ≠ 12) : a i = s i := by simpa [hd] using low i hi
  let b := Function.update a (13 : Reg) (BinaryOp.add.eval (a 9) (a 10))
  have add : Runs pub macros (.binary .add 13 9 10) a m [tick w] b m := .localStep m rfl rfl
  have dest : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have ptr : (b 13).val = f.dst + (s 10).val := by
    simp only [b, Function.update_self, BinaryOp.eval, Fin.val_add, keep 9 (by decide) (by decide),
      keep 10 (by decide) (by decide), dest]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  let c := Function.update b (15 : Reg) (m (b 13).val)
  have load : Runs pub macros (.load 15 13) b m
      [⟨.ordinary (some ((b 13).val, none)),[m (b 13).val],[],.plus⟩] c m :=
    Runs.load pub macros 15 13 b m
  have eqv : c 12 = c 15 ↔ m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
    rw [show c 12 = a 12 from by simp (config := {decide := true}) [c,b],
      show c 15 = m (b 13).val from Function.update_self .., a12, ptr]
  let t := Function.update c (10 : Reg) (BinaryOp.add.eval (c 10) (c 1))
  have inc : Runs pub macros (.binary .add 10 10 1) c m [tick w] t m := .localStep m rfl rfl
  have lowT (i : Reg) (hi : i.val < 30) (h10 : i ≠ 10) (h12 : i ≠ 12) (h13 : i ≠ 13) (h15 : i ≠ 15) :
      t i = s i := by simp [t,c,b,h10,h13,h15,keep i hi h12]
  have st : f.Stable (readings t) := by
    apply headerStable_of_low stable
    intro i hi
    have bound (x : Reg) (hx : 9 < x.val) (hx' : x ≠ 14) : i ≠ x := by
      rintro rfl
      rcases hi with h | h
      · omega
      · exact hx' h
    have small : i.val < 30 := by rcases hi with h | rfl <;> omega
    exact lowT i small (bound 10 (by decide) (by decide)) (bound 12 (by decide) (by decide))
      (bound 13 (by decide) (by decide)) (bound 15 (by decide) (by decide))
  have one : (s 1).val = 1 := stable.2.1
  have next : (t 10).val = (s 10).val + 1 := by
    simp (config := {decide := true}) only [t,c,b, Function.update_self,
      Function.update_of_ne (by decide : (10:Reg) ≠ 15), Function.update_of_ne (by decide : (10:Reg) ≠ 13),
      Function.update_of_ne (by decide : (1:Reg) ≠ 15), Function.update_of_ne (by decide : (1:Reg) ≠ 13),
      BinaryOp.eval, Fin.val_add, keep 10 (by decide) (by decide), keep 1 (by decide) (by decide), one]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  have forward (ok : m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) :
      ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots := by
    have nop : Runs pub macros .nop c m [tick w] c m := .localStep m rfl rfl
    have ck : Runs pub macros (requireEq 12 15) c m [tick w,tick w] c m :=
      .ifEq (by simpa only [eqv.mpr ok, ite_true] using nop)
    refine ⟨_,read.seq (add.seq (load.seq (ck.seq inc))),?_⟩
    change traceCost (gs ++ _) ≤ (readPhysical 11 10 12).slots + _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append]
    change traceCost gs + 5 ≤ (readPhysical 11 10 12).slots + 6
    omega
  refine ⟨t,st,lowT 11 (by decide) (by decide) (by decide) (by decide) (by decide),next,forward,?_⟩
  intro es u mu run
  obtain ⟨_,_,_,_,_,r₀,remaining⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := read.unique_of_deterministic (by decide) r₀
  obtain ⟨_,_,_,_,_,r₁,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := add.unique_of_deterministic rfl r₁
  obtain ⟨_,_,_,_,_,r₂,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := load.unique_of_deterministic rfl r₂
  obtain ⟨_,_,_,_,_,guard,_⟩ := Runs.seq_iff.mp remaining
  have ok := eqv.mp (eq_from_return guard)
  obtain ⟨_,normal,_⟩ := forward ok
  obtain ⟨_,hu,hm⟩ := run.unique_of_deterministic (by decide) normal
  exact ⟨hu,hm,ok⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice

/-- The width descriptor viewed from its source (direction zero) or its destination. -/
def orientedCable {C : Type*} (dir : ℕ) (c other : C) (width : ℕ) : Traffic C :=
  if dir = 0 then .cable c other width else .cable other c width

/-- The two integers computed by the native edge fragment are the scaled
conditional bin means before and after the trial. The old prefix fixes the
opposite endpoint exactly when its ordinal precedes the current cell. -/
theorem edgeContrib_rows {n z : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin (z+1))
    (c other : Fin n) (v u j : Fin (z+1)) (dir width : ℕ) (hc : c ∉ s)
    (hne : other ≠ c) (hprefix : other ∈ s ↔ other < c) :
    let own := if dir = 0 then u.val else j.val
    let opp := if dir = 0 then j.val else u.val
    let b := edgeBefore (z+1) c.val other.val (x other).val opp width
    let row := orientedCable dir c other width
    b = rowNat s x (.inl (u,j)) row ∧
      edgeAfter (z+1) v.val own b =
        rowNat (insert c s) (Function.update x c v) (.inl (u,j)) row := by
  dsimp only
  by_cases hd : dir = 0 <;> by_cases ho : other < c
  all_goals
    have hm : other ∈ s ↔ other.val < c.val := hprefix
    simp only [hd,ite_true,ite_false,orientedCable,rowNat,edgeBefore,edgeAfter,factor,
      hc,Finset.mem_insert,Function.update_self,Function.update_of_ne hne,hne,
      hm,Fin.ext_iff,← Fin.lt_def,ho,false_or,or_false]
  all_goals split_ifs <;> simp_all

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Choices are exactly the genuine prefix on team zero. -/
theorem preparedBits_eq (L : Layout) (guess : ℕ → Bool) (k : ℕ) :
    preparedBits L guess k =
      List.ofFn (fun j : Fin (if L.team = 0 then min k L.width else 0) => guess j.val) := by
  induction k with
  | zero => simp [preparedBits]
  | succ k ih =>
    rw [preparedBits, ih]
    by_cases h : L.team = 0
    · by_cases hk : k < L.width
      · simp only [h, stepBits, Layout.active, hk, true_and, ite_true, Nat.min_eq_left hk.le,
          Nat.min_eq_left (Nat.succ_le_of_lt hk), Fin.val_cast, List.ofFn_succ',
          List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      · simp [h, stepBits, Layout.active, hk, Nat.min_eq_right (Nat.le_of_not_gt hk),
          Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt hk))]
    · simp [h, stepBits, Layout.active]

theorem prepare_loop (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (guess : ℕ → Bool) (m : Memory w) (fits : LoopFits w L) (k x : ℕ)
    (he : x+k = L.count) (s : Bank w) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.whileLt 6 7 preparePinStep) s (preparedMemory L guess m x) es t
        (preparedMemory L guess m L.count) ∧ traceCost es ≤ 17*k+1 ∧
      preparedBits L guess x ++ es.flatMap TeamRAM.Event.choices = preparedBits L guess L.count ∧
      Ready L L.count t := by
  induction k generalizing x s with
  | zero =>
    have hx : x = L.count := by omega
    subst x
    have hg : ¬ s 6 < s 7 := by
      change ¬ readings s 6 < readings s 7
      rw [h.cursor, h.count]
      omega
    refine ⟨_, s, Runs.whileDone hg, ?_, ?_, h⟩
    · exact le_rfl
    · simp [tick]
  | succ k ih =>
    have hx : x < L.count := by omega
    have hg : s 6 < s 7 := by
      change readings s 6 < readings s 7
      rwa [h.cursor, h.count]
    obtain ⟨es, u, r, cost, bits, hu⟩ := preparePinStep_run L x pub macros
      (preparedMemory L guess m x) s (guess x) h hx fits.literal (fits.live x hx)
      (fits.substitute x hx) (fits.copy x hx)
    obtain ⟨fs, t, r', cost', bits', ht⟩ := ih (x+1) (by omega) u hu
    refine ⟨_, t, Runs.whileStep hg r r', ?_, ?_, ht⟩
    · change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · simp only [tick, List.flatMap_cons, List.nil_append, List.flatMap_append, bits]
      simpa only [preparedBits, List.append_assoc] using bits'

/-- Running the actual preparation program produces the full scratch state, records precisely
the active guessed word, and costs at most seventeen ticks per physical slot plus setup. -/
theorem preparePins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (guess : ℕ → Bool) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ es t, Runs pub macros preparePins s m es t (preparedMemory L guess m L.count) ∧
      traceCost es ≤ pinSetup.slots + 17*L.count + 1 ∧
      es.flatMap TeamRAM.Event.choices =
        List.ofFn (fun j : Fin (if L.team = 0 then L.width else 0) => guess j.val) ∧
      Ready L L.count t := by
  obtain ⟨es,u,r,ct,hr⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  obtain ⟨fs,t,r',ct',hb,hr'⟩ := prepare_loop L pub macros guess m fits L.count 0 (by omega) u hr
  refine ⟨_, t, r.seq r', ?_, ?_, hr'⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · simp only [List.flatMap_append, noChoices r (by decide), List.nil_append]
    simpa only [preparedBits, List.nil_append, preparedBits_eq, Nat.min_eq_right hwidth, Fin.val_cast] using hb

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Widening a prefix and its nonnegative weights can only increase its volume. -/
theorem sumWidth_le {f g : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (h : ∀ k < j, f k ≤ g k) :
    sumWidth f i ≤ sumWidth g j := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    simp [eq,sumWidth]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.add_le_add (ih le_rfl (fun k hk => h k (by omega))) (h j (by omega))
    · exact (ih (by omega) (fun k hk => h k (by omega))).trans (Nat.le_add_right ..)

/-- Physical word bounds on the allocated directory and the two aggregate input volumes. -/
structure Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Address of the end of the final allocated array. -/
  addresses : l.dataMean+l.labels ≤ 2^w
  /-- Sum of cable widths including any absorbed row. -/
  cableWidth : sumWidth (Cable.width ∘ cableAt l m) l.cableCount < 2^w
  /-- Sum of all delivery widths. -/
  dataWidth : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount < 2^w
  /-- Largest scaled initial demand. -/
  dataScaled : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels < 2^w

/-- The declared array allocations and input volumes bound every intermediate
address, subtotal and scaled mean, without any execution-dependent assumption. -/
theorem room_of_fits (l : Layout) (m : ℕ → ℕ) (w : ℕ) (al : Allocated l)
    (ep : Endpoints l m) (fit : Fits l w m) : room l w m := by
  let a : Acc := ⟨m,0,0⟩
  have v0 (i : ℕ) (hi : i ≤ l.cells) := Phase.clear.prefix_view l a (fun j b => View l m b j 0 0 0 0)
    (View.empty l m) (fun _ hj _ v => v.clear al hj) hi
  have v1 (i : ℕ) (hi : i ≤ l.cableCount) := Phase.cable.prefix_view l _
    (fun j b => View l m b l.cells j 0 0 0) (v0 _ le_rfl) (fun _ hj _ v => v.cable al ep hj) hi
  have v2 (i : ℕ) (hi : i ≤ l.deliveryCount) := Phase.delivery.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount j 0 0) (v1 _ le_rfl)
    (fun _ hj _ v => v.delivery al ep hj) hi
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    (v2 _ le_rfl) (fun _ _ _ v => v.cableBin al) le_rfl
  have v4 (i : ℕ) (hi : i ≤ l.labels) := Phase.dataBins.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) j)
    v3 (fun _ _ _ v => v.dataBin al) hi
  obtain ⟨ac,ad,ah,an,aData,ab⟩ := al
  have endBound := fit.addresses
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨by omega,by omega⟩
  · intro i hi
    let e := cableAt l m i
    have v := v1 i hi.le
    have same := v.input.cable ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hs := congrArg Cable.src same
    have hd := congrArg Cable.dst same
    have hw := congrArg Cable.width same
    have ends := ep.cables i hi
    change e.src < l.cells ∧ e.dst < l.cells at ends
    let b := Phase.cable.prefix l (Phase.clear.prefix l a l.cells) i
    change b.mem (l.cables+i*3) = e.src at hs
    change b.mem (l.cables+i*3+1) = e.dst at hd
    change b.mem (l.cables+i*3+2) = e.width at hw
    have low := sumWidth_le (f := liveWidth ∘ cableAt l m) (g := Cable.width ∘ cableAt l m)
      (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply,liveWidth]; split <;> omega)
    have high := (sumWidth_le (f := Cable.width ∘ cableAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.cableWidth
    change sumWidth (Cable.width ∘ cableAt l m) i+e.width < 2^w at high
    refine ⟨by omega,?_,?_,by omega,by omega,?_⟩
    · rw [hs]; omega
    · rw [hd]; omega
    · rw [v.cableTotal,hw]; omega
  · intro i hi
    let d := deliveryAt l m i
    have v := v2 i hi.le
    have same := v.input.delivery ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hd := congrArg Prod.fst same
    have hw := congrArg Prod.snd same
    let b := Phase.delivery.prefix l (Phase.cable.prefix l (Phase.clear.prefix l a l.cells) l.cableCount) i
    change b.mem (l.deliveries+i*7+4) = d.1 at hd
    change b.mem (l.deliveries+i*7+6) = d.2 at hw
    have hc : d.1 < l.cells := ep.deliveries i hi
    have low := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = d.1 then (deliveryAt l m j).2 else 0)
      (g := Prod.snd ∘ deliveryAt l m) (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
    have high := (sumWidth_le (f := Prod.snd ∘ deliveryAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.dataWidth
    change sumWidth (Prod.snd ∘ deliveryAt l m) i+d.2 < 2^w at high
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hd]; omega
    · rw [hd,hw,v.data _ hc]; omega
    · rw [hw,v.dataTotal]; exact high
  · intro i hi
    change l.cableMean+i < 2^w
    omega
  · intro i hi
    have v := v4 i hi.le
    exact ⟨by omega,v.dataTotal ▸ fit.dataScaled⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelTraffic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open MeanChoice RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Prefix totals sum exactly the consecutive public ordinals. -/
theorem sumWidth_eq_fin (f : ℕ → ℕ) (n : ℕ) : sumWidth f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumWidth]
  | succ n ih => rw [sumWidth,ih,Fin.sum_univ_castSucc]; rfl

/-- Initialization writes the cache for the empty set of assigned cells at every cable bin. -/
theorem empty_cable_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u v : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inl (u,v)) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin]

/-- Initialization uses the common denominator `Z²` also for each single-ended delivery bin. -/
theorem empty_data_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inr u) = sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*(z+1) := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin,Finset.sum_mul]

/-- The full volume used in the word bound counts exactly the live cable widths and incoming data. -/
theorem totalWidth_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount +
      sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount := by
  simp only [totalWidth,Fintype.sum_sum_type,fromTables,Cable.traffic,Traffic.width,sumWidth_eq_fin,Function.comp_apply]

/-- The contribution of one live triple at its source or destination. -/
def Cable.atCell (e : Cable) (c : ℕ) (f : Incident → ℕ) : ℕ :=
  if e.src = e.dst then 0 else
    (if c = e.src then f ⟨0,e.dst,e.width⟩ else 0) +
    (if c = e.dst then f ⟨1,e.src,e.width⟩ else 0)

theorem Cable.prepend_sum (e : Cable) (c : ℕ) (xs : List Incident) (f : Incident → ℕ) :
    ((e.prepend c xs).map f).sum = (xs.map f).sum+e.atCell c f := by
  unfold prepend atCell
  split_ifs <;> simp_all [Nat.add_comm,Nat.add_assoc]

/-- Summing the actual linked rows is identical to summing the relevant incident contribution
from the original public triples, including missing and same-cell rows. -/
theorem incidents_sum (rows : ℕ → Cable) (c n : ℕ) (f : Incident → ℕ) :
    ((incidents rows c n).map f).sum = ∑ i : Fin n, (rows i).atCell c f := by
  induction n with
  | zero => simp [incidents]
  | succ n ih => rw [incidents,Cable.prepend_sum,ih,Fin.sum_univ_castSucc]; rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAFramePass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Cache coordinates and per-bin changes for the candidate at the current cell. -/
def Frame.bins (p : Frame) (c v : ℕ) (m : ℕ → ℕ) (es : List Incident) : PassBins where
  addr := p.cacheAddr
  before i := (p.incident c v i m es).1
  after i := (p.incident c v i m es).2

/-- Neither pass changes the fixed parameters, cell, candidate or incumbent. -/
theorem framePass_keeps (commit : Bool) :
    ∀ k ∈ params ++ [1,2,17,18], (pass commit binContrib).keeps k = true := by
  cases commit <;> decide

/-- The native scanner and cache updater process the ordered cable and delivery bins
using a bounded number of passes over the incidence list of this cell. -/
theorem framePass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (loaded : p.loaded (.ofWords s m)) (cell : (s 1).val = c) (cand : (s 2).val = v)
    (room : ∀ i < p.Z^2+p.Z, p.room w c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es)
    (agrees : ∀ i < p.Z^2+p.Z, p.incident c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es = p.incident c v i (readings m) es)
    (fit : ∀ i < p.Z^2+p.Z, (p.bins c v (readings m) es).fits commit w (readings m) (s 16).val i) :
    let b := p.bins c v (readings m) es
    let G := p.Z^2+p.Z
    ∃ tr t mt, Runs pub macros (pass commit binContrib) s m tr t mt ∧
      traceCost tr ≤ G*(24*es.length+18)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let b := p.bins c v (readings m) es
  apply pass_run pub macros commit binContrib b s m (p.Z^2+p.Z) (24*es.length+12)
    (loaded 39 (by decide)) (loaded 20 (by decide)) (by decide) _ fit
  intro i hi t mt kept idx memory
  have ready : p.ready c v i (.ofWords t mt) := by
    refine ⟨fun k hk => (congrArg Fin.val (kept k (framePass_keeps commit k
      (List.mem_append_left _ hk)))).trans (loaded k hk),?_,?_,idx⟩
    · exact (congrArg Fin.val (kept 1 (framePass_keeps commit 1 (by decide)))).trans cell
    · exact (congrArg Fin.val (kept 2 (framePass_keeps commit 2 (by decide)))).trans cand
  obtain ⟨tr,u,ru,cost,addr,old,new⟩ := binContrib_run pub macros p c v i t mt es ready
    (memory ▸ room i hi)
  rw [memory, agrees i hi] at old new
  exact ⟨tr,u,ru,cost,old,new,addr⟩

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAChooser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

set_option maxHeartbeats 600000 in
/-- Loading the allocated frame preserves shared memory and produces every static
parameter of the chooser. Only the last frame address and the bin count need room. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val + 56 < 2^w)
    (hz : let p := Frame.decode (pub 0).val (readings m); p.Z^2+p.Z < 2^w) :
    let p := Frame.decode (pub 0).val (readings m)
    ∃ tr t, Runs pub macros setup s m tr t m ∧ traceCost tr ≤ setup.slots ∧
      p.loaded (.ofWords t m) ∧ (t 1).val = 0 := by
  intro p
  let z := NatState.ofWords s m
  have fs (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' :=
    readFrame_fixedSafe d f _ _ w (by change (pub 0).val+f.val < _; omega)
  have safe : setup.fixedSafe w (readings pub) z := by
    change (readings m ((pub 0).val+56))^2 + readings m ((pub 0).val+56) < 2^w at hz
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,fs,z,
      NatState.ofWords,readings,pow_two] at hz ⊢
    have hw : w ≠ 0 := by rintro rfl; simp at hf
    simp_all
    omega
  obtain ⟨tr,t,mt,r,hcost,he⟩ := setup.runFixed pub macros s m safe
  have eqmem : mt = m := funext fun a => Fin.ext (congrFun (congrArg NatState.mem he) a)
  subst mt
  refine ⟨_,t,r,hcost,?_,?_⟩
  · intro k hk
    rw [he]
    simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Frame.param,Frame.decode,p,addressOp,NatState.ofWords,readings,pow_two]
  · change (NatState.ofWords t m).reg 1 = 0
    rw [he]
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval]

/-- Score computed from the true old means and the new incident contributions. -/
def Frame.score (p : Frame) (c : ℕ) (m : ℕ → ℕ) (rows : List Incident) (v : ℕ) :=
  (p.bins c v m rows).score m (p.Z^2+p.Z)

/-- The first minimizing label in public numeric order. -/
def Frame.winner (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : Fin (z+1) :=
  Cube.firstMinimum (fun v => p.score c m rows v.val)

/-- Full committed mean table before writing the cell label. -/
def Frame.updated (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : ℕ → ℕ :=
  (p.bins c (p.winner z c m rows).val m rows).image m (p.Z^2+p.Z)

/-- The mathematical memory image after the first `c` decisions. The recurrence
takes its minimizer over unbounded natural scores. -/
def Frame.prefix (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | c+1 => let t := p.prefix z rows m c
           Function.update (p.updated z c t (rows c)) (p.labels+c) (p.winner z c t (rows c)).val

/-- Conditions on physical addresses and natural arithmetic at the bin probes of a pass. -/
structure PassRoom (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (rows : List Incident) (change : Bool) : Prop where
  /-- The incidence links are valid and all of their address computations fit. -/
  room : ∀ i < p.Z^2+p.Z, p.room w c v i ((p.bins c v m rows).memory change m i) rows
  /-- Earlier cache writes preserve the row data and labels used by this bin. -/
  same : ∀ i < p.Z^2+p.Z, p.incident c v i ((p.bins c v m rows).memory change m i) rows =
    p.incident c v i m rows
  /-- Each visited bin and the accumulated integer score fit the selected word width. -/
  fit : ∀ i < p.Z^2+p.Z, (p.bins c v m rows).fits change w m 0 i

/-- Native cost of one whole pass excluding the optional score-accumulator reset. -/
def Frame.passTicks (p : Frame) (rows : List Incident) :=
  (p.Z^2+p.Z)*(24*rows.length+18)+2

/-- Static register invariant independent of memory. -/
def Frame.registers {w : ℕ} (p : Frame) (s : Bank w) := ∀ k ∈ params, (s k).val = p.param k.val

/-- Assigning a scratch register preserves the fixed layout parameters. -/
theorem Frame.registers_update {w : ℕ} {p : Frame} {s : Bank w} (h : p.registers s)
    {r : Reg} (off : r ∉ params) (u : Word w) : p.registers (Function.update s r u) := by
  intro k hk
  have ne : k ≠ r := by rintro rfl; exact off hk
  rw [Function.update_of_ne ne]
  exact h k hk

/-- A run that does not overwrite any layout parameter preserves the static frame. -/
theorem Frame.registers_run {w : ℕ} {p : Frame} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m c tr t mt} (h : p.registers s) (r : Runs pub macros c s m tr t mt)
    (kept : ∀ k ∈ params, c.keeps k = true) : p.registers t := by
  intro k hk
  rw [r.keepsReg (kept k hk)]
  exact h k hk

/-- The fitted native trial fragment computes its score from the physical old means
and all incident-after sums, leaving shared memory unchanged. -/
theorem candidate_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows false) :
    ∃ tr t, Runs pub macros candidate s m tr t m ∧ traceCost tr ≤ p.passTicks rows+1 ∧
      p.registers t ∧ (t 1).val = c ∧ (t 16).val = p.score c (readings m) rows v := by
  let u := Function.update s 16 (0 : Word w)
  have init : Runs pub macros (.constant 16 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := p.registers_update h (r := 16) (by decide) (0 : Word w)
  have u16 : (u 16).val = 0 := by simp [u]
  obtain ⟨fs,t,mt,run,cost,_,score,mem⟩ := framePass_run pub macros false p c v u m rows hu
    (by simpa (config := {decide := true}) [u] using hc)
    (by simpa (config := {decide := true}) [u] using hv) room.room room.same
    (by simpa only [u16] using room.fit)
  have mt' : mt = m := funext fun j => Fin.ext (congrFun mem j)
  subst mt
  have rr : Runs pub macros candidate s m _ t m := init.seq run
  refine ⟨_,_,rr,?_,p.registers_run h rr (by decide),?_,?_⟩
  · change 1+traceCost fs ≤ _; unfold Frame.passTicks; omega
  · rw [rr.keepsReg (k := 1) (by decide)]; exact hc
  · simpa only [PassBins.total,u16,Frame.score,Bool.false_eq_true,ite_false,Nat.zero_add] using score

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

theorem mem_eq_of_readings {m' : Memory w} (h : readings m' = readings m) : m' = m :=
  funext fun j => Fin.ext (congrFun h j)

theorem comparePartner (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (2 + f.header*(compareHeaderBit.slots+1))
      (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) (fun s => f.Stable (readings s))
      (fun i => ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) := by
  suffices all : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w, f.Stable (readings s) →
      (s 11).val = i →
      TestRun pub macros (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) s m
        (2 + f.header*(compareHeaderBit.slots+1))
        (∀ j < f.header, m (f.addr i j) = m (f.dst+j))
        (fun z => f.Stable z.reg ∧ z.reg 11 = i ∧ z.mem = readings m) by
    constructor
    · intro i hi other s hs pos good
      obtain ⟨es,t,mt,r,c,st,ti,tm⟩ := (all i hi other s hs pos).complete good
      obtain rfl := mem_eq_of_readings tm
      exact ⟨es,t,r,c,st,Fin.ext (ti.trans pos.symm)⟩
    · intro i hi other s hs pos es t mt run
      obtain ⟨good,st,ti,tm⟩ := (all i hi other s hs pos).sound run
      exact ⟨mem_eq_of_readings tm,st,Fin.ext (ti.trans pos.symm),good⟩
  intro i hi other s hs pos
  let ok (j : ℕ) := m (f.addr i j) = m (f.dst+j)
  let Inv (j : ℕ) (z : NatState) := f.Stable z.reg ∧ z.reg 11 = i ∧ z.reg 10 = j ∧ z.mem = readings m
  have step : ∀ j < f.header, ∀ t mt, Inv j (.ofWords t mt) →
      TestRun pub macros compareHeaderBit t mt compareHeaderBit.slots (ok j) (Inv (j+1)) := by
    rintro j hj t mt ⟨st,hp,hj',hm⟩
    have eqm : mt = m := mem_eq_of_readings hm
    subst mt
    change (t 11).val = i at hp
    change (t 10).val = j at hj'
    obtain ⟨u,stable,part,next,forward,sound⟩ := compareHeaderBit_paths (macros := macros)
      f image fit st (hp ▸ hi) (hp ▸ other) (hj' ▸ hj)
    have post : Inv (j+1) (.ofWords u m) :=
      ⟨stable,(congrArg Fin.val part).trans hp,next.trans (congrArg (· + 1) hj'),rfl⟩
    constructor
    · intro check
      obtain ⟨es,r,c⟩ := forward (by simpa only [hp,hj'] using check)
      exact ⟨es,u,m,r,c,post⟩
    · intro es v mv run
      obtain ⟨rfl,rfl,eq⟩ := sound run
      exact ⟨by simpa only [hp,hj'] using eq,post⟩
  let u := Function.update s 10 (s 0)
  have start : Runs pub macros (.copy 10 0) s m [tick w] u m := .localStep m rfl rfl
  have inv : Inv 0 (.ofWords u m) := by
    refine ⟨?_,?_,?_,rfl⟩
    · simpa (config := {decide := true}) [BroadcastFrame.Stable,NatState.ofWords,readings,u] using hs
    · simpa (config := {decide := true}) [NatState.ofWords,readings,u] using pos
    · simpa [NatState.ofWords,readings,u] using hs.1
  have chk := test_counted_loop 10 6 compareHeaderBit f.header (fun _ => compareHeaderBit.slots)
    ok Inv (fun _ _ h => ⟨h.2.2.1,h.1.2.2.2.2.2.2.1⟩) step 0 (Nat.zero_le _) u m inv
  constructor
  · intro good
    obtain ⟨es,t,mt,r,c,st,hp,_,hm⟩ := chk.complete (fun j _ hj => good j hj)
    refine ⟨_,t,mt,start.seq r,?_,st,hp,hm⟩
    change 1 + traceCost es ≤ _
    have bound : traceCost es ≤ f.header*(compareHeaderBit.slots+1)+1 := by
      simpa [Finset.sum_const] using c
    omega
  · intro es t mt run
    obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl start
    obtain ⟨pass,st,hp,_,hm⟩ := chk.sound loop
    exact ⟨fun j hj => pass j (Nat.zero_le _) hj,st,hp,hm⟩

theorem stablePartner (f : BroadcastFrame) :
    PartnerRegs f.teams f.team (fun s : Bank w => f.Stable (readings s)) where
  values _ h := ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  counter s hs v := by
    simpa (config := {decide := true}) [BroadcastFrame.Stable, readings] using hs

theorem partnerStart {s : Bank w} (f : BroadcastFrame) (hs : f.Stable (readings s)) :
    ∃ u, Runs pub macros (.copy 11 0) s m [tick w] u m ∧ f.Stable (readings u) ∧ (u 11).val = 0 :=
  ⟨_,Runs.localStep m rfl rfl,(stablePartner f).counter s hs _,by rw [Function.update_self]; exact hs.1⟩

/-- Equal incident prefixes give an actual returning scan bounded linearly in the teams and bits. -/
theorem compareHeaders_run {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s))
    (good : ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) :
    ∃ es t, Runs pub macros compareHeaders s m es t m ∧
      traceCost es ≤ 2+f.teams*(6+f.header*(compareHeaderBit.slots+1)) ∧
      f.Stable (readings t) ∧ (t 11).val = f.teams := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨es,t,r,c,st,fin⟩ := partnerLoop_complete (stablePartner f) (comparePartner f image fit)
    good u stable' (zero ▸ Nat.zero_le _)
  refine ⟨_,t,init.seq r,?_,st,fin⟩
  change 1 + traceCost es ≤ _
  rw [zero,Nat.sub_zero,show 2+f.header*(compareHeaderBit.slots+1)+4 =
    6+f.header*(compareHeaderBit.slots+1) by omega] at c
  omega

/-- A returning scan validates every word in every incident prefix against the saved copy. -/
theorem compareHeaders_sound {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s)) {es t mt} (run : Runs pub macros compareHeaders s m es t mt) :
    mt = m ∧ f.Stable (readings t) ∧ (t 11).val = f.teams ∧
      ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j) := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl init
  exact partnerLoop_sound (stablePartner f) (comparePartner f image fit) stable' zero loop

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Every ordered pair has its three prescribed words in the table at frame
field 91. All memory outside the table agrees with the input memory. -/
theorem run_directory {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) :
    BoundedRun pub mac directory s m
      (setup.slots+(2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1)))
      (RowState l (readings m) l.count) := by
  apply (run_setup pub mac l s m fit hf fields).seq
  intro t mt h
  have same : readings mt = readings m := h.2
  simpa only [same] using run_pass pub mac l t mt fit h.1

/-- Every terminating execution from the loaded frame produces the same complete
directory. The fixed instruction counts give the explicit native work bound. -/
theorem directory_image_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)} (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) (run : Runs pub mac directory s m es t mt) :
    traceCost es ≤ 30 + l.count*(24+27*l.axes) ∧ RowState l (readings m) l.count (.ofWords t mt) := by
  obtain ⟨fs,u,mu,good,cap,rows⟩ := run_directory pub mac l s m fit hf fields
  obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) run
  refine ⟨cap.trans_eq ?_,rows⟩
  change 28+(2+l.count*(10+l.axes*(26+1)+1+12+1)) = 30 + l.count*(24+27*l.axes)
  ring

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelPassFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- The contiguous cable and delivery caches assign distinct physical addresses to
all visited ordinal positions. -/
theorem Frame.cacheAddr_injective (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    {i j : ℕ} (eq : p.cacheAddr i = p.cacheAddr j) : i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- Every bin address follows the immutable incidence and demand directories. -/
theorem Frame.cacheAddr_lower (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    (i : ℕ) : p.cables ≤ p.cacheAddr i := by unfold cacheAddr; split <;> omega

/-- The unvisited position still contains its old mean on a partially written pass. -/
theorem PassBins.before_image (b : PassBins) (m : ℕ → ℕ) (i : ℕ)
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.image m i (b.addr i) = m (b.addr i) :=
  b.image_off m i _ distinct

/-- Componentwise correspondence with the source traffic tables yields both the
underflow check and the word-size bound for an updated mean. -/
theorem commit_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (cap : totalWidth rows*(z+1)^2 < 2^w) (i score : ℕ) (hi : i < (z+1)^2+(z+1))
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.fits true w m score i := by
  let j := (binOrdinal z).symm ⟨i,hi⟩
  have ord : (binOrdinal z j).val = i := congrArg Fin.val ((binOrdinal z).apply_symm_apply _)
  have cacheEq := means j
  have old := before j
  have new := after j
  rw [ord] at cacheEq old new
  change b.before i ≤ _ ∧ _ < _
  rw [b.before_image m i distinct,cacheEq,old,new]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  · change _root_.OAI.Computability.BorderVNP.Cube.MeanChoice.commit rows s x c v (cache rows s x) j < _
    rw [commit_cache]
    exact (cache_le ..).trans_lt cap

/-- Every trial prefix is a partial sum of the final nonnegative semantic score.
The final score bound therefore protects every multiply and add of the scan. -/
theorem trial_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (score : ℕ) (cap : score+2*(z+1)^6*(totalWidth rows)^2 < 2^w)
    (i : ℕ) (hi : i < (z+1)^2+(z+1)) : b.fits false w m score i := by
  change score+b.score m i + m (b.addr i)*b.after i < _
  rw [Nat.add_assoc,← b.score_succ]
  have leq : b.score m (i+1) ≤ b.score m ((z+1)^2+(z+1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _
  rw [pass_score_eq rows s x c v b m means after] at leq
  exact (Nat.add_le_add_left (leq.trans (scoreNat_le ..)) score).trans_lt cap

/-- At the end of a commit, each native bin contains exactly the conditional
mean after fixing the chosen label. -/
theorem commit_image_cache {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (distinct : Function.Injective b.addr) (j : Bins z) :
    b.image m ((z+1)^2+(z+1)) (b.addr (binOrdinal z j).val) =
      cache rows (insert c s) (Function.update x c v) j := by
  rw [b.image_at _ _ _ (binOrdinal z j).isLt (fun _ _ _ _ he => distinct he),means,before,after]
  exact congrFun (commit_cache rows s x c v) j

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- A skipped payload emits no guesses. An active payload emits its role's choice word. -/
def optionBits (role : Option Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  role.elim [] fun mode => mode.prefixBits k bits

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingWireReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (L : WireLayout (R+1) r link) (u v : Fin (R+1)) (hne : u ≠ v) (pin : Fin d → Bool)
  (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
  (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)

theorem exterior_region (b : Block (R+1)) (z : L.Slot b) :
    ext (b,L.coordinates b z) = L.regionValues (L.exteriorEquiv ext) b z := by
  have h := congrFun (L.exteriorEquiv.symm_apply_apply ext) (b,L.coordinates b z)
  change L.regionValues _ b ((L.coordinates b).symm (L.coordinates b z)) = _ at h
  simpa only [Equiv.symm_apply_apply] using h.symm

include physical

/-- Physical RAM read for any of the four regions of the actual unordered block. -/
theorem Wiring.read_message_region (hw : 0 < w) (z : L.Slot (blockOf u v hne)) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.position (blockOf u v hne) z).val) =
      (L.regionValues (L.exteriorEquiv ext) (blockOf u v hne) z).toNat := by
  exact (G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical _).trans
    (congrArg Bool.toNat (exterior_region L ext (blockOf u v hne) z))

/-- The actual processor RAM prefix returns the broadcast component of its shared block. -/
theorem Wiring.read_message_header (hw : 0 < w) (i : Fin L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val i.val) =
      ((L.exteriorEquiv ext).broadcast (blockOf u v hne) i).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inl i)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsStore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Configuration of the nested symbol loops and the contiguous output prefix. -/
structure LoopState (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Stable public layout. -/
  ready : l.Ready z
  /-- Outer symbol. -/
  outer : z.reg 13 = t
  /-- Inner symbol. -/
  inner : z.reg 14 = s
  /-- First free output record. -/
  cursor : z.reg 15 = l.rowIndex s t
  /-- The actual seven fields of all completed records. -/
  image : l.Image before (l.rowIndex s t) z.mem

set_option maxHeartbeats 2000000 in
theorem run_store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (buffer : Buffered l before s t (.ofWords bank m))
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros storeFields bank m storeFields.slots (LoopState l before (s+1) t) := by
  let z := NatState.ofWords bank m
  have r0 : z.reg 0 = 0 := buffer.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := buffer.ready 1 (by decide)
  obtain ⟨r13,r14,r15⟩ := buffer.counters
  change z.reg 13 = t at r13
  change z.reg 14 = s at r14
  change z.reg 15 = l.rowIndex s t at r15
  have r16 : z.reg 16 = l.address (l.rowIndex s t) := buffer.record
  obtain ⟨r17,r18,r19,r20,r21⟩ := buffer.fields
  change z.reg 17 = _ at r17
  change z.reg 18 = _ at r18
  change z.reg 19 = _ at r19
  change z.reg 20 = _ at r20
  change z.reg 21 = _ at r21
  have hrow := l.index_lt hs ht
  have ha : l.address (l.rowIndex s t)+6 < 2^w := by
    have ha := fit.recordsFit
    dsimp [Layout.address] at *
    omega
  have hi : s+1 < 2^w := by have := fit.groupFit; omega
  have hc : l.rowIndex s t+1 < 2^w := by have := fit.countFit; omega
  have hsafe : storeFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r14,r15,r16,hi,hc]
    omega
  apply (storeFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro out rfl
  change LoopState l before (s+1) t (storeFields.fixedEval (readings pub) z)
  have wrote : (storeFields.fixedEval (readings pub) z).mem =
      writeRow z.mem (l.address (l.rowIndex s t)) (l.row before s t) := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r0,r1,r16,r17,r18,r19,r20,r21,writeRow,Layout.row]
  refine ⟨buffer.ready.fixed (c := storeFields) (by decide) _,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp] using r13
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r14,r1]
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r15,r1,Layout.rowIndex,Nat.add_assoc]
  · rw [wrote]
    exact image.step ht hs

/-- Each genuinely executed symbol-pair step emits its declared interval, keeps the outer symbol
fixed, and advances both the inner symbol and contiguous record cursor by one. -/
theorem run_emitPair {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (state : LoopState l before s t (.ofWords bank m)) :
    BoundedRun pub macros emitPair bank m (loadFields.slots+storeFields.slots) (LoopState l before (s+1) t) := by
  apply (run_loadFields pub macros l before fit hs ht bank m state.ready state.outer state.inner state.cursor state.image).seq
  intro u mu hu
  apply run_store pub macros l before fit hs ht u mu hu.1
  rw [show readings mu = _ from hu.2]
  exact state.image

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The prefix before beginning outer symbol `t`. -/
structure OuterState (l : Layout) (before : ℕ → ℕ) (t : ℕ) (z : NatState) : Prop where
  /-- Public configuration registers. -/
  ready : l.Ready z
  /-- Outer symbol counter. -/
  outer : z.reg 13 = t
  /-- Free descriptor cursor at the beginning of the new triangular row. -/
  cursor : z.reg 15 = l.rowIndex 0 t
  /-- Actual fields of the emitted symbol pairs. -/
  image : l.Image before (l.rowIndex 0 t) z.mem

theorem outer_next (l : Layout) (t : ℕ) : l.rowIndex t t = l.rowIndex 0 (t+1) := by
  simp [Layout.rowIndex,choose_succ_two,Nat.add_assoc]

theorem run_outer {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {t : ℕ} (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (st : OuterState l before t (.ofWords bank m)) :
    BoundedRun pub macros outerStep bank m (3 + l.groups*(loadFields.slots+storeFields.slots+1))
      (OuterState l before (t+1)) := by
  have regs (i : ℕ) (z : NatState) (hi : LoopState l before i t z) :
      z.reg 14 = i ∧ z.reg 13 = t := ⟨hi.inner,hi.outer⟩
  have step (i : ℕ) (hi : i < t) (s : Bank w) (mu : Memory w) (hz : LoopState l before i t (.ofWords s mu)) :=
    run_emitPair pub macros l before fit hi ht s mu hz
  have start := (Code.copy 14 0).runFixed pub macros bank m trivial
  have after (u : Bank w) (mu : Memory w) (hu : LoopState l before t t (.ofWords u mu)) :
      BoundedRun pub macros (.binary .add 13 13 1) u mu 1 (OuterState l before (t+1)) := by
    have one : (u 1).val = 1 := hu.ready 1 (by decide)
    have pos : t+1 < 2^w := by have := fit.groupFit; omega
    have ct : (u 13).val = t := hu.outer
    have code := (Code.binary .add 13 13 1).runFixed pub macros u mu
      (by simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,NatState.ofWords,readings,ct,one] using pos)
    apply code.mono le_rfl
    rintro z rfl
    refine ⟨hu.ready.fixed (c := .binary .add 13 13 1) (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,ct,one]
    · simpa (config := {decide := true}) [← outer_next,Code.fixedEval,Code.evalNat] using hu.cursor
    · simpa only [← outer_next,Code.fixedEval] using hu.image
  have result := start.seq (b := .seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))
    (t := (t-0)*(loadFields.slots+storeFields.slots+1)+1+1) (Q := OuterState l before (t+1))
    (fun u mu hu => (run_counted_loop pub macros 14 13 emitPair t _ (fun i z => LoopState l before i t z)
      regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨st.ready.fixed (c := .copy 14 0) (by decide) _, st.outer,st.ready 0 (by decide),st.cursor,st.image⟩)).seq after)
  apply result.mono _ fun _ => id
  change 1+((t-0)*(loadFields.slots+storeFields.slots+1)+1+1) ≤ _
  rw [Nat.sub_zero]
  have := Nat.mul_le_mul_right (loadFields.slots+storeFields.slots+1) ht.le
  omega

/-- Native execution appends one seven-word record per unordered distinct symbol pair.
The cost depends quadratically on the alphabet size, independently of the shared width. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (ready : l.Ready (.ofWords bank m)) :
    BoundedRun pub macros pass bank m (3 + l.groups*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1))
      (OuterState l (readings m) l.groups) := by
  let setup := Code.block [.copy 13 0,.copy 15 12]
  have init := setup.runFixed pub macros bank m (by trivial)
  have regs (i : ℕ) (z : NatState) (hz : OuterState l (readings m) i z) : z.reg 13 = i ∧ z.reg 3 = l.groups :=
    ⟨hz.outer,hz.ready 3 (by decide)⟩
  have hi : l.Image (readings m) (l.rowIndex 0 0) (readings m) := by
    constructor
    · intro t ht s hs hlt
      simp [Layout.rowIndex] at hlt
      omega
    · exact fun _ _ => rfl
  have run := init.seq (b := .whileLt 13 3 outerStep)
    (t := (l.groups-0)*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1)+1)
    (Q := OuterState l (readings m) l.groups) (fun u mu hu =>
      run_counted_loop pub macros 13 3 outerStep l.groups _ (OuterState l (readings m)) regs
        (fun _ ht s m hz => run_outer pub macros l _ fit ht s m hz) 0 (Nat.zero_le _) u mu (by
          rw [hu]
          refine ⟨ready.fixed (c := setup) (by decide) _,?_,?_,hi⟩
          · exact ready 0 (by decide)
          · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,Layout.rowIndex,Layout.regValue] using ready 12 (by decide)))
  apply run.mono _ fun _ => id
  change 2+((l.groups-0)*_+1) ≤ _
  rw [Nat.sub_zero]
  omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexTrialRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Scoring and committing consume exactly the arrays constructed by initialization. -/
def Layout.trialFrame (l : Layout) (labels : ℕ) : Frame :=
  ⟨l.labels,l.cells,labels,l.heads,l.nodes,l.data,l.cableMean,l.dataMean⟩

/-- Every opposite endpoint in the scan is a cell and the sum of the widths at
a cell is bounded by the sum of the original cable widths. -/
theorem incidents_bounded (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : ℕ)
    {j : ℕ} (hj : j ≤ l.cableCount) :
    let es := incidents (cableAt l m) c j
    (∀ e ∈ es, e.other < l.cells) ∧ (es.map Incident.width).sum ≤ sumWidth (Cable.width ∘ cableAt l m) j := by
  induction j with
  | zero => simp [incidents,sumWidth]
  | succ j ih =>
    have old := ih (Nat.le_of_succ_le hj)
    have ⟨hs,hd⟩ := ep.cables j hj
    dsimp only at old ⊢
    by_cases eq : (cableAt l m j).src = (cableAt l m j).dst
    · simp only [incidents,Cable.prepend,ite_eq_left eq,sumWidth,Function.comp_apply]
      exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩
    · by_cases src : c = (cableAt l m j).src <;> by_cases dst : c = (cableAt l m j).dst
      · exact (eq (src.symm.trans dst)).elim
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_left src,ite_eq_right dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hd,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_left dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hs,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_right dst,sumWidth]
        exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩

theorem weight_bounds (q : Query) (m : ℕ → ℕ) (e : Incident) (hz : 0 < q.Z) :
    (q.weights m e).1 ≤ e.width*q.Z^2 ∧ (q.weights m e).2 ≤ e.width*q.Z^2 := by
  let f := if e.dir = 0 then q.dst else q.src
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) f e.width
  have lo : old ≤ e.width*q.Z := by
    dsimp [old,edgeBefore]
    split
    · split <;> first | exact Nat.zero_le _ | exact le_rfl
    · exact Nat.le_mul_of_pos_right _ hz
  have bigger := Nat.le_mul_of_pos_right (e.width*q.Z) hz
  rw [pow_two, ← Nat.mul_assoc]
  refine ⟨lo.trans bigger,?_⟩
  change edgeAfter q.Z q.cand _ old ≤ _
  unfold edgeAfter
  split_ifs <;> first | exact Nat.mul_le_mul_right _ lo | exact Nat.zero_le _

/-- Every prefix and full incidence sum fits once the width sum scaled by `Z²` fits. -/
theorem sums_le (q : Query) (m : ℕ → ℕ) (es : List Incident) (hz : 0 < q.Z) :
    (q.sums m es).1 ≤ (es.map Incident.width).sum*q.Z^2 ∧
    (q.sums m es).2 ≤ (es.map Incident.width).sum*q.Z^2 := by
  induction es with
  | nil => simp [Query.sums]
  | cons e es ih =>
    simp only [Query.sums,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    have both := weight_bounds q m e hz
    exact ⟨Nat.add_le_add both.1 ih.1,Nat.add_le_add both.2 ih.2⟩

/-- All native probes and row products along a linked list fit the allocated word. -/
theorem Linked.queryRoom {m : ℕ → ℕ} (q : Query) {bound ptr : ℕ} {es : List Incident}
    (h : Linked m q.nodes bound ptr es) (w cells : ℕ) (nodes : q.nodes+4*bound ≤ 2^w)
    (labels : q.labels+cells ≤ 2^w) (other : ∀ e ∈ es, e.other < cells)
    (width : (es.map Incident.width).sum*q.Z^2 < 2^w) : q.room w m ptr es := by
  induction es generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    have own := other e (by simp)
    have cap := h.2.1
    have live := h.1
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at width
    refine ⟨?_,by omega,by omega,ih h.2.2.2.2.2 (fun b hb => other b (by simp [hb])) (by omega)⟩
    unfold nodeAddr; omega

/-- Across arbitrary trials and commits the label and mean words can change.
Agreement on the heads, linked nodes and per-cell delivery widths is sufficient
for all remaining address and overflow guards. -/
theorem frame_room {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) (t : ℕ → ℕ) (labelBase w c v i : ℕ)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels)
    (heads : t (l.heads+c) = a.mem (l.heads+c))
    (nodes : ∀ x, l.nodes ≤ x → x < l.nodes+8*l.cableCount → t x = a.mem x)
    (data : t (l.data+c) = a.mem (l.data+c)) (addr : l.dataMean+l.labels ≤ 2^w)
    (labs : labelBase+l.cells ≤ 2^w)
    (cw : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w)
    (dw : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w) :
    (l.trialFrame labelBase).room w c v i t (incidents (cableAt l m) c l.cableCount) := by
  let es := incidents (cableAt l m) c l.cableCount
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  have link : Linked t l.nodes (2*l.cableCount) (t (l.heads+c)) es := by
    rw [heads]; exact (view.lists c hc).copy le_rfl (fun x hx hy => nodes x hx (by omega))
  obtain ⟨other,widths⟩ := incidents_bounded l m ep c le_rfl
  have mass := (Nat.mul_le_mul_right (l.labels^2) widths).trans_lt cw
  have de := view.data c hc
  have demand := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = c then (deliveryAt l m j).2 else 0)
    (g := Prod.snd ∘ deliveryAt l m) (i := l.deliveryCount) le_rfl
    (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
  let p := l.trialFrame labelBase
  let q := p.query c v i
  change p.room w c v i t es
  have square : l.labels*l.labels = l.labels^2 := (pow_two _).symm
  refine ⟨hz,?_,?_⟩
  · change (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) < 2^w
    split <;> omega
  · change if i < l.labels^2 then l.heads+c < 2^w ∧ Chain t l.nodes (t (l.heads+c)) es ∧
      q.room w t (t (l.heads+c)) es ∧ (q.sums t es).1 < 2^w ∧ (q.sums t es).2 < 2^w
      else l.data+c < 2^w ∧ t (l.data+c)*l.labels^2 < 2^w
    split
    · have sum := sums_le q t es hz
      exact ⟨by omega,link.chain,link.queryRoom q w l.cells (show l.nodes+4*(2*l.cableCount) ≤ 2^w by omega)
        labs other mass,sum.1.trans_lt mass,sum.2.trans_lt mass⟩
    · rw [data,de]
      exact ⟨by omega,(Nat.mul_le_mul_right _ demand).trans_lt dw⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelTrafficRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

variable {n z : ℕ}

def side (after : Bool) (ab : ℕ × ℕ) := if after then ab.2 else ab.1

def oneQuery (c : Fin n) (v u t : Fin (z+1)) (lab nodes : ℕ) : Query :=
  ⟨z+1,c.val,v.val,u.val,t.val,lab,nodes⟩

theorem one_weight (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (c o : Fin n)
    (v u t : Fin (z+1)) (lab nodes dir w : ℕ) (m : ℕ → ℕ) (hc : c ∉ s) (ho : o ≠ c)
    (prior : o ∈ s ↔ o < c) (read : o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    side after ((oneQuery c v u t lab nodes).weights m ⟨dir,o.val,w⟩) =
      rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
        (.inl (u,t)) (orientedCable dir c o w) := by
  have h := edgeContrib_rows s x c o v u t dir w hc ho prior
  have old : edgeBefore (z+1) c.val o.val (m (lab+o.val)) (if dir = 0 then t.val else u.val) w =
      edgeBefore (z+1) c.val o.val (x o).val (if dir = 0 then t.val else u.val) w := by
    by_cases hp : o < c
    · rw [read hp]
    · simp only [edgeBefore,(show ¬o.val < c.val from hp),ite_false]
  cases after
  · simpa only [side,Bool.false_eq_true,ite_false,Query.weights,oneQuery,old] using h.1
  · simpa only [side,ite_true,Query.weights,oneQuery,old] using h.2

theorem one_atCell (e : Cable) (hs : e.src < n) (hd : e.dst < n) (c : Fin n)
    (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (v u t : Fin (z+1)) (lab nodes : ℕ) (m : ℕ → ℕ)
    (prior : ∀ o, o ∈ s ↔ o < c) (read : ∀ o : Fin n, o < c → m (lab+o.val) = (x o).val)
    (after : Bool) :
    e.atCell c.val (fun i => side after ((oneQuery c v u t lab nodes).weights m i)) =
      if touches c (e.traffic hs hd) then
        rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
          (.inl (u,t)) (e.traffic hs hd) else 0 := by
  let a : Fin n := ⟨e.src,hs⟩
  let b : Fin n := ⟨e.dst,hd⟩
  have hc : c ∉ s := (prior c).not.mpr (lt_irrefl c)
  by_cases hsame : e.src = e.dst
  · simp [Cable.atCell,Cable.traffic,liveWidth,hsame,rowNat]
  by_cases ha : a = c
  · subst c
    have hb : b ≠ a := fun h => hsame (congrArg Fin.val h).symm
    have h := one_weight s x a b v u t lab nodes 0 e.width m hc hb (prior b) (read b) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame] using h
  by_cases hb : b = c
  · subst c
    have h := one_weight s x b a v u t lab nodes 1 e.width m hc ha (prior a) (read a) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame,Ne.symm hsame] using h
  · have ha' : c.val ≠ e.src := fun h => ha (Fin.ext h.symm)
    have hb' : c.val ≠ e.dst := fun h => hb (Fin.ext h.symm)
    simp [Cable.atCell,hsame,ha',hb',Cable.traffic,touches,Fin.ext_iff,Ne.symm ha',Ne.symm hb']

theorem cable_side (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    ((incidents (cableAt l before) c.val l.cableCount).map
      (fun i => side after ((oneQuery c v u t lab nodes).weights m i))).sum =
      incidentSum (fromTables l before ep) c (if after then insert c s else s)
        (if after then Function.update x c v else x) (.inl (u,t)) := by
  rw [incidents_sum,incidentSum,sum_filter,Fintype.sum_sum_type]
  conv_rhs => rhs; equals 0 =>
    apply sum_eq_zero
    intro j _
    split_ifs <;> rfl
  rw [add_zero]
  apply sum_congr rfl
  intro i _
  exact one_atCell (cableAt l before i) (ep.cables i i.isLt).1
    (ep.cables i i.isLt).2 c s x v u t lab nodes m prior read after

/-- Old and new cable subtotals from the actual indexed incident list. -/
theorem cable_subtotals (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) :
    (Query.mk (z+1) c.val v.val u.val t.val lab nodes).sums m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x (.inl (u,t)),
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) (.inl (u,t))) := by
  apply Prod.ext
  · exact cable_side l before ep m c s x v u t lab nodes prior read false
  · exact cable_side l before ep m c s x v u t lab nodes prior read true

/-- The summed delivery rows in one bin use exactly the per-cell data word written during indexing. -/
theorem data_subtotal (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : Fin l.cells)
    (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    incidentSum (fromTables l m ep) c s x (.inr u) =
      sumWidth (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount *
        (z+1)*factor s x c u := by
  rw [incidentSum,Finset.sum_filter,Fintype.sum_sum_type]
  conv_lhs => lhs; equals 0 =>
    apply sum_eq_zero
    intro i _
    split_ifs <;> rfl
  rw [zero_add,sumWidth_eq_fin,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  let a : Fin l.cells := ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩
  change (if a = c then (deliveryAt l m i).2*(z+1)*factor s x a u else 0) = _
  by_cases h : a = c
  · have e := congrArg Fin.val h
    change (deliveryAt l m i).1 = c.val at e
    rw [h,ite_eq_left rfl,ite_eq_left e]
  · have e : (deliveryAt l m i).1 ≠ c.val := fun eq => h (Fin.ext eq)
    rw [ite_eq_right h,ite_eq_right e]; simp

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Cube.MeanChoice TeamScales Filter

/-- Aggregate compressed widths before self-cables are absorbed. -/
def inputWidth (l : Layout) (m : ℕ → ℕ) := sumWidth (Cable.width ∘ cableAt l m) l.cableCount +
  sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount

/-- Dropping absorbed self-cables only decreases the volume used by the chooser. -/
theorem totalWidth_le_inputWidth (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) ≤ inputWidth l m := by
  rw [totalWidth_tables]
  exact Nat.add_le_add_right (sumWidth_le le_rfl fun _ _ => by
    simp only [Function.comp_apply, liveWidth]; split <;> omega) _

/-- Numerical capacities required by the row and cache proof. -/
theorem wordCaps (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    l.labels^2+l.labels < 2^w ∧
    sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w ∧
    sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w ∧
    totalWidth (fromTables l m ep)*l.labels^2 < 2^w ∧
    2*l.labels^6*(totalWidth (fromTables l m ep))^2 < 2^w := by
  let D := inputWidth l m
  let Z := l.labels
  have hz : Z^2 ≤ (Z+1)^6 := (Nat.pow_le_pow_left (Nat.le_succ Z) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D ≤ (D+1)^2 := (Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)
  have hC : sumWidth (Cable.width ∘ cableAt l m) l.cableCount ≤ D := Nat.le_add_right ..
  have hD : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount ≤ D := Nat.le_add_left ..
  have hL : totalWidth (fromTables l m ep) ≤ D := totalWidth_le_inputWidth l m ep
  have hscaled : D*Z^2 < 2^w := calc
    _ ≤ (D+1)^2*(Z+1)^6 := Nat.mul_le_mul hd hz
    _ ≤ 4*(D+1)^2*(Z+1)^6 := by gcongr; exact Nat.le_mul_of_pos_left _ (by decide)
    _ < _ := cap
  refine ⟨?_,(Nat.mul_le_mul_right _ hC).trans_lt hscaled,
    (Nat.mul_le_mul_right _ hD).trans_lt hscaled,(Nat.mul_le_mul_right _ hL).trans_lt hscaled,?_⟩
  · have base : Z^2+Z ≤ (Z+1)^2 := by nlinarith
    have hs : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ((base.trans hs).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(D+1)^2))).trans_lt cap
  · have bound : 2*Z^6*(totalWidth (fromTables l m ep))^2 ≤ 4*(D+1)^2*(Z+1)^6 := calc
      _ ≤ 4*(Z+1)^6*(D+1)^2 := by gcongr <;> omega
      _ = _ := by ring
    exact bound.trans_lt cap

/-- The common envelope also covers the constructor's raw, unscaled and
single-label-scaled input volumes. -/
theorem Fits.of_envelope (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (hz : 0 < l.labels) (addresses : l.dataMean+l.labels ≤ 2^w)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) : Fits l w m := by
  obtain ⟨_,cab,dat,_,_⟩ := wordCaps l m ep w cap
  have pos : 0 < l.labels^2 := pow_pos hz 2
  refine ⟨addresses,(Nat.le_mul_of_pos_right _ pos).trans_lt cab,
    (Nat.le_mul_of_pos_right _ pos).trans_lt dat,?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans_lt dat

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Exact postcondition and a linear cost in the square label array and number of
cable descriptors. The cost is independent of the sum of the cable widths. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros prepare s m (setup.slots + (4*l.alphabet^2+2) + (2+l.count*(cableStep.slots+1)))
      (fun z => l.Ready z ∧ l.Image (readings m) l.count z.mem) := by
  apply (run_init pub macros l s m fit hf fields).seq
  intro u mu hu
  exact run_cablePass pub macros l (readings m) fit u mu hu.1 (by rw [show readings mu = _ from hu.2]; exact cleared_image l _)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamBudgetGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Both capacity checks of Section 8.2 in scaled integer units. -/
def Layout.Passes (l : Layout) (m : ℕ → ℕ) : Prop :=
  (∀ i < l.teams, m (l.totals+i) ≤ l.teamLimit) ∧ l.prefix m l.teams ≤ l.totalLimit

theorem prefix_good {l : Layout} {m : ℕ → ℕ} :
    (∀ i, 0 ≤ i → i < l.teams →
      m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) ↔ l.Passes m := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega) hi).1, ?_⟩
    cases he : l.teams with
    | zero => simp [Layout.prefix]
    | succ r => exact (h r (by omega) (by omega)).2
  · rintro ⟨h,hs⟩ i _ hi
    exact ⟨h i hi,(Finset.sum_le_sum_of_subset (Finset.range_mono hi)).trans hs⟩

theorem row_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (m : ℕ → ℕ) (frame : ℕ) (fit : l.Fits frame w) (i : ℕ) (hi : i < l.teams)
    (s : Bank w) (mu : Memory w) (h : Prefix l m i (.ofWords s mu)) :
    TestRun pub macros row s mu row.slots
      (m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) (Prefix l m (i+1)) := by
  let ok := m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit
  have r0 : readings s 0 = i := h.cursor
  have r1 : readings s 1 = 1 := h.one
  have r2 : readings s 2 = l.teams := h.teams
  have r3 : readings s 3 = l.totals := h.totals
  have r4 : readings s 4 = l.teamLimit := h.limit
  have r5 : readings s 5 = l.totalLimit-l.prefix m i := h.remaining
  have hm : readings mu = m := h.mem
  have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.teams ▸ (s 2).isLt)
  have addr := fit.address i hi
  have old := h.within
  have next : l.prefix m (i+1) = l.prefix m i + m (l.totals+i) := Finset.sum_range_succ ..
  have res : TestRun pub macros row s mu row.slots ok (fun z => ok → Prefix l m (i+1) z) := by
    apply CubeLengths.readTest _ _ _ _ _ (by decide)
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.relaxReject,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha]
      omega
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha,ok,next] <;> omega
    · rintro ⟨hp,ha⟩
      have hper := not_lt.mpr hp
      have hrem : ¬ l.totalLimit-l.prefix m i < m (l.totals+i) := by omega
      constructor <;>
        simp (config := {decide := true}) [row,Code.block,Code.evalNat,addressOp,r0,r1,r2,r3,r4,r5,hm,
          hper,hrem,next] <;> omega
  exact ⟨fun good => (res.complete good).mono le_rfl (fun _ h' => h' good),fun r =>
    ⟨(res.sound r).1, (res.sound r).2 (res.sound r).1⟩⟩

/-- The check returns exactly for arrays satisfying the individual and aggregate
limits. A malformed word can be rejected before any budget subtraction. -/
theorem check_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (fields : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    TestRun pub macros check s m (setup.slots+l.teams*(row.slots+1)+1) (l.Passes (readings m))
      (fun z => z.mem = readings m) := by
  let I := Prefix l (readings m)
  let good i := readings m (l.totals+i) ≤ l.teamLimit ∧ l.prefix (readings m) (i+1) ≤ l.totalLimit
  have regs (i : ℕ) (z : NatState) (h : I i z) : z.reg 0 = i ∧ z.reg 2 = l.teams :=
    ⟨h.cursor,h.teams⟩
  have step (i : ℕ) (hi : i < l.teams) (u : Bank w) (mu : Memory w)
      (h : I i (.ofWords u mu)) : TestRun pub macros row u mu row.slots (good i) (I (i+1)) :=
    row_test pub macros l (readings m) _ fit i hi u mu h
  have start := (run_setup pub macros l s m fields fit).asTest (by decide)
  apply (start.seq fun u mu hz => test_counted_loop 0 2 row l.teams (fun _ => row.slots)
    good I regs step 0 (Nat.zero_le _) u mu hz).mono
  · simp [Finset.sum_const,Nat.add_assoc]
  · simpa only [true_and] using (show True ∧ (∀ i, 0 ≤ i → i < l.teams → good i) ↔ _ by
      rw [true_and]; exact prefix_good)
  · exact fun _ hz => hz.mem

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

theorem outsideWidth (r : Reg) (h : r.val ≤ 33) : r.val < 45 ∨ 50 < r.val := Or.inl (by omega)

/-- The unique native initializer installs exactly the specified memory image on every
fitting input, regardless of the initial register bank or initial header contents. -/
theorem install_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac (install n bits) s m (l.cost n bits) (fun z => z.mem = l.image n bits (readings m)) := by
  have hw : 2 < 2^w := by have h := fit.primary; omega
  let cw := Nat.clog 2 l.a
  let rw := Nat.clog 2 (l.cap+1)
  have cost : l.cost n bits = setup.slots + (((n+1)+(bits+1)) + ((12+4*cw) +
      (2 + ((12+4*rw) + (1+27))))) := by
    change 95+n+bits+4*cw+4*rw = 39+_
    omega
  rw [cost]
  apply (setup_run pub mac s m l loaded fit).seq
  rintro t mt ⟨st,h40,h36,h27,h45,m0⟩
  apply (volumeCode_run pub mac t mt l fit h40 h36 h27).seq
  rintro u mu ⟨vol,keep,m1⟩
  have su := st.congr (fun j hj j27 _ _ => keep j j27 (by intro h; subst j; contradiction))
  have a : readings u 45 = l.a := (keep 45 (by decide) (by decide)).trans h45
  have run := HeaderInstall.width_run pub mac u mu hw
  rw [a] at run
  apply run.seq
  rintro v mv ⟨width1,keepMem,keepRegs⟩
  have sv := su.congr (fun j hj _ _ _ => keepRegs j (outsideWidth _ hj))
  have v27 := (keepRegs 27 (by decide)).trans vol
  have v46 : readings v 46 = cw := width1
  have vc : readings v 33 = l.cap := sv.cap
  have vone : readings v 1 = 1 := sv.one
  have room : nextWidth.fixedSafe w (readings pub) (.ofWords v mv) := by
    simpa (config := {decide := true}) [nextWidth,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,vc,vone] using fit.cap
  apply (Code.runFixed nextWidth pub mac v mv room).seq
  rintro aBank aMem he
  let vv := (nextWidth.fixedEval (readings pub) (.ofWords v mv)).reg
  have ha : readings aBank = vv := congrArg NatState.reg he
  have am : readings aMem = readings mv := congrArg NatState.mem he
  have k (j : Reg) (h31 : j ≠ 31) (h45 : j ≠ 45) : readings aBank j = readings v j := by
    simp [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h31,h45]
  have sa := sv.congr (fun j hj _ h31 _ => k j h31 (by intro h; subst j; contradiction))
  have a27 := (k 27 (by decide) (by decide)).trans v27
  have a31 : readings aBank 31 = cw := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,v46]
  have a45 : readings aBank 45 = l.cap+1 := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,vc,vone]
  have w2 := HeaderInstall.width_run pub mac aBank aMem hw
  rw [a45] at w2
  apply w2.seq
  rintro b mb ⟨width2,km,kr⟩
  have sb := sa.congr (fun j hj _ _ _ => kr j (outsideWidth _ hj))
  have b27 := (kr 27 (by decide)).trans a27
  have b31 := (kr 31 (by decide)).trans a31
  apply (Code.runFixed (.copy 32 46) pub mac b mb trivial).seq
  rintro c mc hc
  have cr : readings c = Function.update (readings b) 32 (readings b 46) := congrArg NatState.reg hc
  have cm : readings mc = readings mb := congrArg NatState.mem hc
  have kc (j : Reg) (j32 : j ≠ 32) : readings c j = readings b j := by simp [cr,j32]
  have sc := sb.congr (fun j _ _ _ j32 => kc j j32)
  have c32 : readings c 32 = rw := by rw [cr,Function.update_self]; exact width2
  have final := write_run pub mac c mc l fit sc ((kc 27 (by decide)).trans b27)
    ((kc 31 (by decide)).trans b31) c32
  have eq : readings mc = readings m := cm.trans (km.trans (am.trans (keepMem.trans (m1.trans m0))))
  simpa only [eq] using final

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Complete output in the physical frame-75 interval. -/
structure Result (l : Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Each public group has its exact rational charge in millionths of a word. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every other physical word survives the histogram program. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- From actual declared lengths, cell labels and receiving data words, the finite
program computes each weight exactly, preserving every other memory address. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m)) :
    BoundedRun pub macros program s m (ticks l) (fun z => Result l (readings m) z.mem) := by
  apply (run_setup pub macros l s m fields room hf).seq
  rintro u mu ⟨hr,hm⟩
  change readings mu = readings m at hm
  have initial : Image .init l (readings m) (readings mu) 0 := by
    rw [hm]
    exact ⟨fun _ _ => by simp [Phase.value], fun _ _ => rfl⟩
  apply (Phase.init.run_scan pub macros l _ u mu fit hr initial).seq
  rintro v mv ⟨hr',ht⟩
  have shared : Image .shared l (readings m) (readings mv) 0 := by
    refine ⟨fun k hk => ?_, ht.outside⟩
    have hv := ht.weights k hk
    simpa [Phase.value,Phase.count,hk,NatState.ofWords,Layout.sharedTotal,TeamNative.scaledWeight] using hv
  apply (Phase.shared.run_scan pub macros l _ v mv fit hr' shared).seq
  rintro u' mu' ⟨hr'',hs⟩
  have data : Image .data l (readings m) (readings mu') 0 := by
    refine ⟨fun k hk => ?_, hs.outside⟩
    simpa [Phase.value,Phase.count,NatState.ofWords,Layout.dataTotal] using hs.weights k hk
  apply (Phase.data.run_scan pub macros l _ u' mu' fit hr'' data).mono le_rfl
  exact fun _ h => ⟨h.2.weights,h.2.outside⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

theorem prefix_length (d : Layout) (m : Memory w) (i : ℕ) : (emittedPrefix d m i).length = i*7 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [emittedPrefix,List.length_append,ih]; change i*7+7 = (i+1)*7; omega

/-- The complete output directory is separate from the raw demands and the two owner
words used by each demand. Either ordering of the allocated intervals is supported. -/
structure Separate (d : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Disjoint raw input and emitted record spans. -/
  raw : d.input+d.count*7 ≤ d.output ∨ d.output+d.count*7 ≤ d.input
  /-- Disjoint two-word owner entry for each active input record. -/
  owner : ∀ i < d.count, let atOwner := d.owners+(demandAt mem (d.input+i*7)).cell*2
    atOwner+2 ≤ d.output ∨ d.output+d.count*7 ≤ atOwner

theorem prefix_input {d : Layout} {m : Memory w} {i : ℕ} (hi : i < d.count)
    (sep : Separate d (readings m)) :
    let m' := putWords m d.output (emittedPrefix d m i)
    demandAt (readings m') (d.input+i*7) = demandAt (readings m) (d.input+i*7) ∧
    let addr := d.owners+(demandAt (readings m) (d.input+i*7)).cell*2
    readings m' addr = readings m addr ∧ readings m' (addr+1) = readings m (addr+1) := by
  let m' := putWords m d.output (emittedPrefix d m i)
  have same (x : ℕ) (hx : x < d.output ∨ d.output+i*7 ≤ x) : readings m' x = readings m x :=
    congrArg Fin.val (putWords_outside m d.output x (emittedPrefix d m i) (by rwa [prefix_length]))
  have field (j : ℕ) (hj : j < 7) := same (d.input+i*7+j) (by rcases sep.raw with h | h <;> omega)
  have own := sep.owner i hi
  refine ⟨?_,same _ (by dsimp only at own; omega),same _ (by dsimp only at own; omega)⟩
  unfold demandAt
  congr 1
  all_goals first | exact field 0 (by decide) | exact field 1 (by decide) | exact field 2 (by decide) | exact field 3 (by decide) | exact field 4 (by decide) | exact field 5 (by decide) | exact field 6 (by decide)

theorem finish_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (count : ℕ) (hc : (s 5).val = count) (frame : (pub 0).val+13 < 2^w) :
    ∃ es t, Runs pub macros (writeFrame 5 62 63 13) s m es t
      (Function.update m ((pub 0).val+13) (word w count)) ∧ traceCost es ≤ 4 := by
  let a := Function.update s 62 (pub 0)
  let b := Function.update a 63 (13 : Word w)
  let c := Function.update b 62 (pub 0 + 13)
  have ra : Runs pub macros (.publicWord 62 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  have rb : Runs pub macros (.constant 63 13) a m [tick w] b m := Runs.localStep _ rfl rfl
  have rc : Runs pub macros (.binary .add 62 62 63) b m [tick w] c m :=
    Runs.localStep _ rfl (by simp [Code.atom,BinaryOp.eval,c,b,a])
  have st := Runs.store pub macros 62 5 c m
  have addr : (c 62).val = (pub 0).val+13 := by
    change (pub 0 + Fin.ofNat _ 13).val = _
    rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : 13 < 2^w),Nat.mod_eq_of_lt frame]
  have val : c 5 = word w count := by
    have bound := (s 5).isLt
    apply Fin.ext
    rw [word_val _ _ (by omega)]
    simpa [c,b,a] using hc
  rw [addr, val] at st
  have run : Runs pub macros (writeFrame 5 62 63 13) s m _ _ _ := ra.seq (rb.seq (rc.seq st))
  exact ⟨_,_,run,run.cost_le_slots (by decide)⟩

/-- The fixed native compiler lowers every actual data demand, places its seven
addressed words at the start of the output directory, and publishes the number to
frame field 13. Its charge is linear in the number of demands. -/
theorem program_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := layout (readings pub) (readings m)
    (pub 0).val+72 < 2^w → 0 < d.pins.teams → d.pins.stride < 2^w →
    d.output+d.count*7 < 2^w → Separate d (readings m) →
    (∀ i < d.count, RowFits w d (readings m) i) →
    ∃ es t, Runs pub macros program s m es t (publish d pub m) ∧
      traceCost es ≤ setup.slots + d.count*(step.slots+1) + 5 := by
  intro d frame teams stride room sep fits
  obtain ⟨es,a,ra,ca,ha⟩ := setup.runReadOnly pub macros m s (setup_safe _ _ _ frame teams stride)
  let M (i : ℕ) := putWords m d.output (emittedPrefix d m i)
  let Inv (i : ℕ) (s : Bank w) (mt : Memory w) := Prepared d i (readings s) ∧ mt = M i
  have init : Inv 0 a m := ⟨ha ▸ setup_eval _ _ _, rfl⟩
  have next (i : ℕ) (hi : i < d.count) (v : Bank w) (mt : Memory w) (iv : Inv i v mt) :
      ∃ fs z mz, Runs pub macros step v mt fs z mz ∧ Inv (i+1) z mz ∧ traceCost fs ≤ step.slots := by
    obtain ⟨hv,rfl⟩ := iv
    obtain ⟨row,howner,hbank⟩ := prefix_input hi sep
    let r := demandAt (readings m) (d.input+i*7)
    have ok := fits i hi
    have fit' : RowFits w d (readings (M i)) i :=
      ⟨ok.input,by simpa only [M,row] using ok.owner,by simpa only [M,row,hbank] using ok.destination,
        by simpa only [M,row] using ok.source⟩
    have words : (record d (readings (M i)) (demandAt (readings (M i)) (d.input+i*7))).map (word w) = encoded d m i := by
      simp only [M, row, record, howner, hbank, encoded]
    obtain ⟨fs,z,rz,hz,cost⟩ := step_runs pub macros v (M i) hv fit' (by omega)
    rw [words] at rz
    refine ⟨fs,z,_,rz,⟨hz,?_⟩,cost⟩
    simp only [M,emittedPrefix,putWords_append,prefix_length]
  obtain ⟨fs,z,mz,loop,ih,cl⟩ := loop_runs 10 5 step d.count (fun _ => step.slots) Inv
    (fun _ _ _ iv => ⟨iv.1.index,iv.1.input.2.1⟩) next 0 (Nat.zero_le _) a m init
  obtain ⟨gs,t,finish,cf⟩ := finish_runs pub macros z mz d.count ih.1.input.2.1 (by omega)
  rw [ih.2] at loop finish
  refine ⟨_,t,ra.seq (loop.seq finish),?_⟩
  rw [cost_append,cost_append]
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at cl
  omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The final physical arrays of the combined schedule. -/
structure ScheduleResult (l : Layout) (teams : TeamNative.Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Computed joint weights remain available after team assignment. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every team holds the exact result of the greedy traversal of these actual weights. -/
  totals : ∀ j : Fin (teams.r+1), mem (teams.totals+j.val) = TeamNative.loads teams.r (l.weight orig) l.groups j
  /-- Every group has the first minimizing team in public order. -/
  owners : ∀ s < l.groups, mem (teams.owners+s) = (TeamNative.owner teams.r (l.weight orig) s).val
  /-- All addresses outside the three output arrays retain their original word. -/
  other : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → (∀ j : Fin (teams.r+1), a ≠ teams.totals+j.val) →
    (∀ s < l.groups, a ≠ teams.owners+s) → mem a = orig a

/-- The finite schedule reads the actual symbol rows and deliveries, builds each
joint group weight and writes the first-minimum owners and resulting team totals. -/
theorem run_schedule {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m))
    (al : teams.Allocated w) (frameFit : l.frame+77 < 2^w)
    (frame : teams.Frame l.frame (readings m)) (hg : teams.groups = l.groups)
    (hw : teams.weights = l.weights)
    (sep : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i)
    (hsum : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^w) :
    BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  apply (run_program pub macros l s m hf fields room fit).seq
  intro u mu hu
  change Result l (readings m) (readings mu) at hu
  have tf : teams.Frame (readings pub 0) (readings mu) := by
    rw [hf]
    exact ⟨(hu.outside _ (sep 1 (by decide))).trans frame.teamCount,
      (hu.outside _ (sep 74 (by decide))).trans frame.groupCount,
      (hu.outside _ (sep 75 (by decide))).trans frame.weightBase,
      (hu.outside _ (sep 76 (by decide))).trans frame.totalBase,
      (hu.outside _ (sep 77 (by decide))).trans frame.ownerBase⟩
  have run := TeamNative.run_assignGroupsNative pub macros u mu teams (l.weight (readings m))
    al (hf ▸ frameFit) tf (by rw [hg,hw]; exact hu.weights) (hg ▸ hsum)
  apply run.mono le_rfl
  intro z hz
  obtain ⟨_,ht⟩ := hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < teams.groups := hg ▸ hi
    exact (ht.other _ (hw ▸ al.weightsTotals i hi') (hw ▸ al.weightsOwners i hi')).trans (hu.weights i hi)
  · rw [← hg]
    exact ht.totals
  · rw [← hg]
    exact ht.owners
  · intro a ha ht' ho
    exact (ht.other a ht' (hg ▸ ho)).trans (hu.outside a ha)

/-- The histogram and least-load scans are entirely deterministic. -/
theorem schedule_deterministic : schedule.deterministic = true := by decide

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSharedLastWrite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA RoutingISA.Transmission VPVNP.BurstRAM

variable {w : ℕ}

/-- The physical ranges carry the shared writer's ordered endpoint banks, with each
declared shared width bounded by their common stride. -/
structure Layout.LastWriteFields (l : Layout) (rows : ℕ → Range w) : Prop where
  /-- First endpoint of the original pair. -/
  first : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstA.val = l.view s t
  /-- Second endpoint in the reverse bank. -/
  second : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstB.val = l.view t s
  /-- The stride covers the complete shared payload, including selectors. -/
  width : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).width.val ≤ l.stride

theorem index_covered (l : Layout) {i : ℕ} (hi : l.dataCount ≤ i)
    (endAt : i < l.dataCount+l.groups.choose 2) : ∃ t < l.groups, ∃ s < t, i = l.rowIndex s t := by
  have find (n : ℕ) (lt : i < l.dataCount+n.choose 2) : ∃ t < n, ∃ s < t, i = l.rowIndex s t := by
    induction n with
    | zero => simp at lt; omega
    | succ n ih =>
      by_cases prior : i < l.dataCount+n.choose 2
      · obtain ⟨t,ht,s,hs,eq⟩ := ih prior
        exact ⟨t,ht.trans n.lt_succ_self,s,hs,eq⟩
      · rw [choose_succ_two] at lt
        exact ⟨n,n.lt_succ_self,i-(l.dataCount+n.choose 2),by omega,by dsimp [Layout.rowIndex]; omega⟩
  exact find l.groups endAt

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISASelectorRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SelectorRead

open RoutingISA VPVNP.BurstRAM VPVNP.RAMSerialization Finset

/-- Interpret a possibly malformed word array by testing each addressed word for one.
The native test checks binarity separately, so this defines a value on every input. -/
def decoded (mem : ℕ → ℕ) (base width : ℕ) : Word width :=
  (wordBits width).symm (fun j => decide (mem (base+j.val) = 1))

/-- All input words are bits and the ordinal they encode lies in the selector range. -/
def Valid (mem : ℕ → ℕ) (base width count : ℕ) : Prop :=
  (∀ j < width, mem (base+j) < 2) ∧ (decoded mem base width).val < count

theorem digit (mem : ℕ → ℕ) (base width k : ℕ) (hk : k < width) :
    (if mem (base+k) = 1 then 1 else 0) = (decoded mem base width).val / 2^k % 2 := by
  let a := decoded mem base width
  have h : a.val.testBit k = decide (mem (base+k)=1) :=
    (VPVNP.LiveHeader.testBit_wordBits a ⟨k,hk⟩).trans (congrFun ((wordBits width).apply_symm_apply _) ⟨k,hk⟩)
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have e : a.val/2^k%2 = 1 ↔ mem (base+k)=1 := by simpa only [decide_eq_decide] using h
  change _ = a.val/2^k%2
  split <;> omega

theorem append_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) :
    appendBit.evalNat p mem reg =
      if reg 54 = 1 then Function.update reg 43 (reg 43+1) else reg := by
  by_cases h : reg 54 = 1 <;> simp [appendBit,Code.evalNat,addressOp,one,two,h]

theorem append_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.safeReadOnly w p mem reg ↔ reg 54 < 2 := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.safeReadOnly,one,two,h]

theorem append_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,one,two,h]

structure At (mem : ℕ → ℕ) (base width count i : ℕ) (z : NatState) : Prop where
  memory : z.mem = mem
  packet : z.reg 24 = base
  bits : z.reg 41 = width
  choices : z.reg 42 = count
  ordinal : z.reg 43 = (decoded mem base width).val / 2^(width-i)
  cursor : z.reg 50 = i
  one : z.reg 51 = 1
  two : z.reg 52 = 2

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem step_test (mem : ℕ → ℕ) (base width count i : ℕ) (s : Bank w) (m : Memory w)
    (room : base+width ≤ 2^w) (word : width ≤ w) (hi : i < width)
    (hs : At mem base width count i (.ofWords s m)) :
    TestRun pub mac step s m step.slots (mem (base+(width-1-i)) < 2) (At mem base width count (i+1)) := by
  let k := width-1-i
  let q := (decoded mem base width).val
  let a := q/2^(k+1)
  let x := mem (base+k)
  have h24 : readings s 24 = base := hs.packet
  have h41 : readings s 41 = width := hs.bits
  have h42 : readings s 42 = count := hs.choices
  have prev : k+1 = width-i := by dsimp [k]; omega
  have h43 : readings s 43 = a := by change readings s 43 = q/2^(k+1); rw [prev]; exact hs.ordinal
  have h50 : readings s 50 = i := hs.cursor
  have h51 : readings s 51 = 1 := hs.one
  have h52 : readings s 52 = 2 := hs.two
  have hm : readings m = mem := hs.memory
  have hk : k < width := by dsimp [k]; omega
  have pfit : base+k < 2^w := by omega
  have ifit : i+1 < 2^w := lt_of_le_of_lt hi (h41 ▸ (s 41).isLt)
  have qfit : q < 2^w := (decoded mem base width).isLt.trans_le (Nat.pow_le_pow_right (by decide) word)
  have readBit := digit mem base width k hk
  have next : a+a+(if x = 1 then 1 else 0) = q/2^k := by
    rw [show (if x = 1 then 1 else 0) = q/2^k%2 from readBit]
    dsimp [a]
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have nfit : q/2^k < 2^w := (Nat.div_le_self ..).trans_lt qfit
  have dbl : a+a < 2^w := by omega
  have plus : x = 1 → a+a+1 < 2^w := by intro hx; rw [ite_eq_left hx] at next; omega
  let t := fetchBit.evalNat (readings pub) (readings m) (readings s)
  have ht : t = Function.update (Function.update (Function.update (readings s) 53 (base+k)) 54 x) 43 (a+a) := by
    simp (config := {decide := true}) [t,fetchBit,Code.block,Code.evalNat,addressOp,h24,h41,h50,h51,h43,hm,k,x]
  have t54 : t 54 = x := by simp (config := {decide := true}) [ht]
  have t43 : t 43 = a+a := by simp [ht]
  have t51 : t 51 = 1 := by simp (config := {decide := true}) [ht,h51]
  have t52 : t 52 = 2 := by simp (config := {decide := true}) [ht,h52]
  have ok := append_safe (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have fit := append_fit (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have vals := append_eval (readings pub) (readings m) t t51 t52
  rw [t54,t43] at vals
  rw [t54] at ok
  have small : 1 ≤ width := by omega
  have sub : i ≤ width-1 := by omega
  change base+(width-1-i) < 2^w at pfit
  have same : width-(i+1) = k := by dsimp [k]; omega
  have fetch : fetchBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetchBit,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      h24,h41,h50,h51,h43,pfit,small,sub,dbl]
  let z := appendBit.evalNat (readings pub) (readings m) t
  have zz : z = Function.update t 43 (q/2^k) := by
    dsimp only [z]
    rw [vals,← next]
    by_cases hx : x = 1
    · simp [hx]
    · simp [hx,← t43]
  have inc : addressOpFits w .add (z 50) (z 51) := by
    simpa (config := {decide := true}) [zz,ht,addressOpFits,h50,h51] using ifit
  apply CubeLengths.readTest _ s m _ _ (by decide)
  · change fetchBit.safeReadOnly w _ _ _ ∧ appendBit.relaxReject.safeReadOnly w _ _ t ∧
      addressOpFits w .add ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 50)
        ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 51)
    exact ⟨fetch,fit,by simpa only [Code.evalNat_relaxReject] using inc⟩
  · change (fetchBit.safeReadOnly w _ _ _ ∧ appendBit.safeReadOnly w _ _ t ∧
      addressOpFits w .add (z 50) (z 51)) ↔ x < 2
    simp only [fetch,ok,inc,true_and,and_true]
  · let out := Function.update z (50 : Reg) (z 50+z 51)
    change At mem base width count (i+1) ⟨out,readings m⟩
    refine ⟨hm,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [out,zz,ht,h24,h41,h42,h50,h51,h52,same,q]

/-- Registers changed by the selector reader. All other words survive. -/
def Scratch (j : Reg) : Prop := j = 43 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54

theorem keeps (j : Reg) (h : ¬ Scratch j) : reader.keeps j = true := by
  simp only [Scratch,not_or] at h
  obtain ⟨h43,h50,h51,h52,h53,h54⟩ := h
  simp [reader,step,fetchBit,appendBit,init,requireLt,Code.block,Code.keeps,h43,h50,h51,h52,h53,h54]

/-- The actual fixed selector reader returns exactly on valid binary, in-range
inputs and outputs the precise rank. The two static words are the selector bit
width and count. Registers outside the declared scratch bank and all memory survive. -/
theorem reader_run (s : Bank w) (m : Memory w) (base width count : ℕ)
    (hb : readings s 24 = base) (hw : readings s 41 = width) (hc : readings s 42 = count)
    (two : 2 < 2^w) (word : width ≤ w) (room : base+width ≤ 2^w) :
    TestRun pub mac reader s m (init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
      (Valid (readings m) base width count) (fun z => z.mem = readings m ∧
        z.reg 43 = (decoded (readings m) base width).val ∧ ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  let mem := readings m
  let I := At mem base width count
  let good i := mem (base+(width-1-i)) < 2
  have one : 1 < 2^w := by omega
  have zero : (decoded mem base width).val/2^width = 0 := Nat.div_eq_of_lt (decoded mem base width).isLt
  have start : TestRun pub mac init s m init.slots True (I 0) := by
    apply CubeLengths.readTest _ s m _ _ (by decide)
    · change init.safeReadOnly _ _ _ _
      simp [init,Code.block,Code.safeReadOnly,one,two]
    · simp [init,Code.block,Code.safeReadOnly,one,two]
    · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,Code.block,Code.evalNat,hb,hw,hc,zero]
  have loop (u : Bank w) (mu : Memory w) (hs : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 50 41 step) u mu (width*(step.slots+1)+1)
        (∀ j < width, mem (base+j) < 2) (I width) := by
    apply (test_counted_loop 50 41 step width (fun _ => step.slots) good I
      (fun _ _ hz => ⟨hz.cursor,hz.bits⟩) (fun i hi t mt hz => step_test mem base width count i t mt
        room word hi hz) 0 (Nat.zero_le _) u mu hs).mono (by simp) ?_ (fun _ hz => hz)
    constructor
    · intro h j hj
      have rev : width-1-(width-1-j) = j := by omega
      simpa only [good,rev] using h (width-1-j) (Nat.zero_le _) (by omega)
    · intro h j _ hj
      exact h (width-1-j) (by omega)
  have finish (u : Bank w) (mu : Memory w) (hs : I width (.ofWords u mu)) :
      TestRun pub mac (requireLt 43 42) u mu (requireLt 43 42).slots
        ((decoded mem base width).val < count) (I width) := by
    have h43 : readings u 43 = (decoded mem base width).val := by simpa [NatState.ofWords] using hs.ordinal
    have h42 : readings u 42 = count := hs.choices
    apply CubeLengths.readTest _ u mu _ _ (by decide)
    · simp [requireLt,Code.relaxReject,Code.safeReadOnly]
    · simp [requireLt,Code.safeReadOnly,h42,h43]
    · simpa [NatState.ofWords,requireLt,Code.evalNat] using hs
  have all := (start.seq fun u mu hz => (loop u mu hz).seq finish).mono
    (cost' := init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
    (ok' := Valid mem base width count) (Q := I width) (by omega) (by simp [Valid]) (fun _ hp => hp)
  have post {es t mt} (r : Runs pub mac reader s m es t mt) (h : I width (.ofWords t mt)) :
      readings mt = mem ∧ readings t 43 = (decoded mem base width).val ∧
        ∀ j, ¬ Scratch j → readings t j = readings s j :=
    ⟨h.memory,by simpa [NatState.ofWords] using h.ordinal,fun j hj => congrArg Fin.val (r.keepsReg (keeps j hj))⟩
  constructor
  · intro valid
    obtain ⟨es,t,mt,r,cap,h⟩ := all.complete valid
    exact ⟨es,t,mt,r,cap,post r h⟩
  · intro es t mt r
    obtain ⟨valid,h⟩ := all.sound r
    exact ⟨valid,post r h⟩

open Tally

variable {n K h : ℕ}

end Cube.SelectorRead

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Address of the next upper-triangular input field at a dense cursor. -/
def Layout.start (l : Layout) := fieldStart l.source l.d l.a l.cw l.rw

/-- The declared coordinate followed by every transmitted row word passes its
individual binary and range tests. -/
def Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  Cube.SelectorRead.Valid m l.source l.cw l.a ∧
    ∀ k < l.entries, upper l.d l.a k → Cube.SelectorRead.Valid m (l.start k) l.rw (l.cap+1)

/-- Value to store for one dense row entry. -/
def Layout.value (l : Layout) (m : ℕ → ℕ) (k : ℕ) :=
  if upper l.d l.a k then (decoded m (l.start k) l.rw).val else 0

/-- Complete memory image after the coordinate and a prefix of the dense array. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) (k addr : ℕ) :=
  if l.dense ≤ addr ∧ addr < l.dense+k then l.value m (addr-l.dense)
  else if addr = l.header+5 then (decoded m l.source l.cw).val else m addr

/-- The input and all outputs have representable addresses and are disjoint. -/
structure Fits (l : Layout) (w : ℕ) : Prop where
  /-- Literals zero, one and two are available. -/
  small : 2 < 2^w
  /-- The exclusive range bound for row values is representable. -/
  bound : l.cap+1 < 2^w
  /-- Coordinate field fits the decoder's word. -/
  coordWidth : l.cw ≤ w
  /-- Row field fits the decoder's word. -/
  rowWidth : l.rw ≤ w
  /-- Positive cut dimension. -/
  dimension : 0 < l.a
  /-- Exclusive array count fits a counter. -/
  count : l.entries < 2^w
  /-- Last output address for the dense table fits. -/
  denseEnd : l.dense+l.entries ≤ 2^w
  /-- Coordinate cell is addressable. -/
  coordinate : l.header+5 < 2^w
  /-- All cursor positions up to the end are representable. -/
  stream : l.start l.entries < 2^w
  /-- No dense write aliases the coordinate cell. -/
  different : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5
  /-- The compact input is disjoint from the dense output. -/
  sourceRows : l.start l.entries ≤ l.dense ∨ l.dense+l.entries ≤ l.source
  /-- The compact input is disjoint from the coordinate output. -/
  sourceCoordinate : l.header+5 < l.source ∨ l.start l.entries ≤ l.header+5

/-- Natural input address after the next candidate position. -/
theorem Layout.start_succ (l : Layout) (k : ℕ) :
    l.start (k+1) = l.start k + if upper l.d l.a k then l.rw else 0 := by
  by_cases h : upper l.d l.a k <;> simp [Layout.start,fieldStart,fieldsBefore,h,Nat.add_mul,Nat.add_assoc]

/-- The compact cursor never retreats. -/
theorem Layout.start_mono (l : Layout) : Monotone l.start :=
  monotone_nat_of_le_succ fun k => by rw [l.start_succ]; omega

/-- One dense store extends the exact memory image by a single word. -/
theorem Layout.image_step (l : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.update (l.image m k) (l.dense+k) (l.value m k) = l.image m (k+1) := by
  funext addr
  by_cases h : addr = l.dense+k
  · subst addr
    simp [Layout.image]
  · rw [Function.update_of_ne h]
    have eq : l.dense ≤ addr ∧ addr < l.dense+k+1 ↔ l.dense ≤ addr ∧ addr < l.dense+k := by omega
    simp only [Layout.image,← Nat.add_assoc,eq]

/-- Every read in the compact input sees the original word throughout the traversal. -/
theorem Fits.input {l : Layout} {w k addr : ℕ} (room : Fits l w) (m : ℕ → ℕ) (hk : k ≤ l.entries)
    (lo : l.source ≤ addr) (hi : addr < l.start l.entries) : l.image m k addr = m addr := by
  have r := room.sourceRows
  have c := room.sourceCoordinate
  simp [Layout.image,show ¬(l.dense ≤ addr ∧ addr < l.dense+k) by omega,show addr ≠ l.header+5 by omega]

/-- Reader validity and decoded ordinal depend only on the visited compact bits. -/
theorem decoded_congr (m m' : ℕ → ℕ) (base bits count : ℕ) (h : ∀ j < bits, m (base+j) = m' (base+j)) :
    decoded m base bits = decoded m' base bits ∧
    (Cube.SelectorRead.Valid m base bits count ↔ Cube.SelectorRead.Valid m' base bits count) := by
  have he : decoded m base bits = decoded m' base bits := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [h j.val j.isLt]
  exact ⟨he,by unfold Cube.SelectorRead.Valid; rw [he]; exact and_congr_left' (forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj])⟩

/-- The public registers retained for column aggregation after the header scan. -/
structure Static (l : Layout) (reg : Reg → ℕ) : Prop where
  /-- Coordinate bit width. -/
  cw : reg 20 = l.cw
  /-- Entry bit width. -/
  rw : reg 21 = l.rw
  /-- Chosen coordinate cell in the secondary header. -/
  chosen : reg 22 = l.header+5
  /-- Unit increment. -/
  one : reg 25 = 1
  /-- Symbol alphabet size. -/
  d : reg 28 = l.d
  /-- Dense loop bound. -/
  count : reg 29 = l.entries
  /-- Row array base. -/
  dense : reg 30 = l.dense
  /-- Total array base. -/
  totals : reg 31 = l.totals
  /-- Direction count. -/
  a : reg 32 = l.a
  /-- Square symbol-row count. -/
  rows : reg 33 = l.d*l.d
  /-- Largest legal entry. -/
  cap : reg 34 = l.cap

/-- The exact registers and prefix memory reached by the traversal. -/
structure State (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  /-- Fixed loop data. -/
  fixed : Static l z.reg
  /-- Current dense entry. -/
  cursor : z.reg 23 = k
  /-- Actual compact-stream pointer. -/
  compact : z.reg 24 = l.start k
  /-- Width of the active row word. -/
  bits : z.reg 41 = l.rw
  /-- Exclusive bound on the active word. -/
  bound : z.reg 42 = l.cap+1
  /-- Image after the first dense entries. -/
  memory : z.mem = l.image old k

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderSpelling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA RoutingISA.CubeLengths TeamContraction.JointHeader VPVNP.BurstRAM

variable {n d cap w : ℕ}

/-- The native unsigned decoder recovers exactly the corresponding raw code. -/
theorem read_bits {mem : ℕ → ℕ} {source limit : ℕ} {code : Physical.Code limit}
    (h : ∀ j, mem (source+j.val) = (code j).toNat) :
    (SelectorRead.decoded mem source (Nat.clog 2 limit)).val = readCode limit code := by
  have e : (fun j : Fin (Nat.clog 2 limit) => decide (mem (source+j.val) = 1)) = code := by
    funext j
    rw [h]
    cases code j <;> rfl
  simp only [SelectorRead.decoded,readCode,e]

/-- The dynamic bit decoder is reading the copied evaluation-mode header after
the geometry prefix and before the terminal subtotal fields. -/
theorem from_common_header {f : Broadcast n d cap} {m : Memory w} {base : ℕ} (geometry : List Bool)
    (claims : List (List Bool)) (extra : ℕ)
    (h : FlatAt m base (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    FlatAt m (base+1+geometry.length) (spelling f) := by
  have h₁ := FlatAt.left (xs := TeamContraction.JointHeader.spelling (geometry++spelling f) claims) h
  have h₂ : FlatAt m (base+1) ((geometry++spelling f)++claims.flatten) :=
    FlatAt.right (xs := [true]) h₁
  exact h₂.left.right

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterCommonDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ}

/-- Payload of a valid declaration before any group-private bits are read. -/
abbrev DeclaredShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) :=
  (u : {u : Packet n d blocks → Selector n K h // passesLengths b s u D}) ×
    ((sym : Symbols d) → RowCrossBit b s u.val D.1 sym → Bool)

/-- Actual shared words in native execution order, one selector prefix and one cut suffix per strict row. -/
def sharedWords (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) : List Bool :=
  commonSelectors a.1.val D.1 sym ++ (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally
open Padding.Banks
open OAI.Computability.BorderVNP.Cube.Padding.Banks (packet_end_le)

variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout)

/-- The primary/secondary headers, alphabet powers, and actual ordered endpoint views. -/
def source (power n : ℕ) : Set ℕ :=
  (Set.Ico (l.header+13+l.d*l.d*(n+1)) (l.header+13+2*(l.d*l.d*(n+1))+(n+1)) ∪
    Set.Ico l.ownerBase (l.ownerBase+l.d)) ∪ (
  Set.Ico l.frame (l.frame+112) ∪ Set.Ico l.header (l.header+13) ∪
    Set.Ico power (power+n+1) ∪ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)))

variable {A l} {power vertexBase stop : ℕ}

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedRoleCosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Scatter Padding.Banks TeamRowSources TeamRowClock

variable {n d blocks b h K s : ℕ}

/-- Physical role allowance for the native outer row cursor, with zero outside
the allocated table of ordered pairs. -/
def physicalCostAt (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1)) (q : ℕ) :=
  roleAt (physicalRoleTicks blocks b h K s axis : Fin l.d → Fin l.d → ℕ) q

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Native completion carries the real vertex count, every local packet and singleton read,
and the preserved source words. The pre-publication memory is the genuine return of the row scan. -/
structure PhysicalCompletion (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base : ℕ) (original : Memory w) (J : ℕ → Memory w → Prop) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x
  count : readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = original a
  publication : ∃ pre : Memory w, J (l.d*l.d) pre ∧ mt = publishVertexCount pre l.frame
    (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterTransmissionRouted
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The three physically observable components of a routed execution. -/
@[ext] structure Words (n d : ℕ) (Team : Type*) where
  /-- Public grouping coordinate and all claimed directional widths. -/
  declaration : LengthDeclaration n d
  /-- Each entire shared raw list, including its selector prefix. -/
  shared : Symbols d → List Bool
  /-- The private chronological bits of each executing team. -/
  tapes : Team → List Bool

/-- The true public lengths and least minimizing grouping coordinate of this selector tuple. -/
def trueDeclaration (b s : ℕ) (u : Packet n d blocks → Selector n K h) : LengthDeclaration n d :=
  (chosen b s u,subtotals itemRow (crossCount b s u) (chosen b s u))

/-- The mathematical payload read from the native declaration and full shared words. -/
def physicalShared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    DeclaredShared blocks b h K s (trueDeclaration b s q.1) :=
  ⟨⟨q.1,(passesLengths_iff ..).mpr rfl⟩,fun _ => rowCrossValue (supplies q.2) (fun z => lookup q.2 (.inl z))⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSharedArenaFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission DiagonalResidueRAM

/-- The scheduled team and declaration metadata survive all preceding directory
writes. The data writer publishes its real row count at frame 13 and retains the
physical record pointer at frame 12. These are precisely the shared emitter's fields. -/
theorem Layout.shared_fields (a : Layout) {w : ℕ} (pub : Arg → Word w)
    (team axis : ℕ) (owner : Fin a.header.d → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    data.output = a.records → data.count < 2^w →
      (a.sharedRows (pub 0).val axis data.count).Fields (readings (DataWriter.publish data pub m₂)) := by
  intro data output count
  let frame := (pub 0).val
  let m := DataWriter.publish data pub m₂
  have header : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,owners,_⟩ := a.source_order
  have ownerDir : a.ownerBase+a.header.d = a.pairDirectory := rfl
  have high : a.header.header+13 ≤ a.pairDirectory := by omega
  have recs : a.pairDirectory ≤ a.records := by unfold Layout.records Layout.hostDirectory; omega
  have lower (j : ℕ) (hj : j < a.pairDirectory) (other : j ≠ frame+13) : readings m j = readings m₀ j :=
    OAI.Computability.BorderVNP.TeamContraction.public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output j hj other
  have primary (i : ℕ) (hi : i < 112) (ne : i ≠ 13) : readings m (frame+i) = readings m₀ (frame+i) := by
    apply lower _ _ (by omega)
    change frame+112 ≤ _ at frameLow; omega
  have secondary (i : ℕ) (hi : i < 13) : readings m (a.header.header+i) = readings m₀ (a.header.header+i) := by
    change frame+112 ≤ _ at frameLow
    exact lower _ (by omega) (by omega)
  have base : readings m (frame+12) = a.records := by
    have eq : m (frame+12) = m₂ (frame+12) := by
      unfold m DataWriter.publish
      rw [Function.update_of_ne (show frame+12 ≠ frame+13 by omega)]
      apply Packing.Directory.ISA.putWords_outside
      apply Or.inl
      rw [output]; change frame+112 ≤ _ at frameLow; omega
    exact (congrArg Fin.val eq).trans output
  have num : readings m (frame+13) = data.count := by
    change (m (frame+13)).val = _
    dsimp only [m,DataWriter.publish,frame]
    rw [Function.update_self]; exact word_val _ _ count
  refine ⟨⟨base,num⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (primary 59 (by decide) (by decide)).trans seed.setup.d
  · exact (primary 60 (by decide) (by decide)).trans seed.setup.axes
  · exact (primary 63 (by decide) (by decide)).trans seed.setup.header
  · exact (primary 77 (by decide) (by decide)).trans seed.ownersBase
  · exact (primary 85 (by decide) (by decide)).trans seed.views
  · exact (primary 86 (by decide) (by decide)).trans seed.spacing
  · exact (secondary 1 (by decide)).trans seed.claimed
  · exact (secondary 5 (by decide)).trans seed.chosen
  · exact (secondary 6 (by decide)).trans seed.selectorCount

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveHeaderRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots Routing
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- Original RAM word at a given position in the team's physical reference block. -/
noncomputable def headerReading (u : Fin (R+1)) (i : ℕ) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner i)

/-- Two accepted broadcasts agree at each physically reserved coordinate, through
the actual words shared by the two team input images. -/
theorem headerReading_eq {u v : Fin (R+1)} {base : ℕ} (i : ℕ)
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (iu : i < (args u).header) (iv : i < (args v).header)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w:=w) G args pin ext v))) :
    headerReading (w:=w) G args pin ext u i = headerReading (w:=w) G args pin ext v i := by
  by_cases same : u=v
  · rw [same]
  let p : Fin (r*link) := ⟨i,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using iu.trans_le fu.cap⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have shared := G.read_exterior_swap u v same pin ext _ _ _ _ _ _ (processorMemory A w) (processorMemory B w)
    (A.containsInput_initial w) (B.containsInput_initial w) p
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) i iu).symm.trans
    ((congrArg Fin.val shared).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) i iv))

/-- Every reference word is the bit of any chosen physical block, on the genuine
initial RAM image of the team. Hence there is one common entire bit list. -/
theorem headerReading_observed (L : WireLayout (R+1) r link) (hw : 0 < w)
    (width : ∀ u, (args u).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (guard : ∀ u, (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (fixed : Block (R+1)) (u : Fin (R+1)) (i : Fin L.header) :
    headerReading (w:=w) G args pin ext u i = ((L.exteriorEquiv ext).broadcast fixed i).toNat := by
  let lo := fixed.val.1
  let hi := fixed.val.2
  have lohi : lo < hi := fixed.property
  have near := headerReading_eq G args pin ext i.val (fit u) (i.isLt.trans_eq (width u).symm)
    (i.isLt.trans_eq (width lo).symm) (guard u) (guard lo)
  let A := G.processorFields lo pin ext (args lo).ibase (args lo).hbase (args lo).starbase
  have read := G.read_message_header L lo hi lohi.ne pin ext _ _ _ (processorMemory A w) (A.containsInput_initial w) hw i
  have edge : blockOf lo hi lohi.ne = fixed := by apply Subtype.ext; simp [blockOf,lohi,lo,hi]
  rw [edge] at read
  have same := guard lo hi hi.isLt (fun eq => lohi.ne (Fin.ext eq.symm)) i.val (i.isLt.trans_eq (width lo).symm)
  exact near.trans (same.symm.trans read)

/-- All positive agreeing teams read the same observed list, beginning with the
positive tag. Every equality refers to the original physical processor RAM. -/
theorem observed_positive (L : WireLayout (R+1) r link) (hw : 0<w)
    (sizes : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (guards : ∀ i, (G.transferFrame i (args i).header (args i).dst).Agrees (readings (modeMemory (w:=w) G args pin ext i)))
    (tag : modeTag (w:=w) G args pin ext 0 ≠ 0) (fixed : Block (R+1)) :
    (∀ b, (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast fixed) ∧
      (JointHeader.observed L ext fixed).head? = some true ∧
      ∀ u (j : Fin L.header), headerReading (w:=w) G args pin ext u j = ((L.exteriorEquiv ext).broadcast fixed j).toNat := by
  have read := headerReading_observed G args pin ext L hw sizes base fit guards
  have room := (fit 0).branch.trans_eq (sizes 0)
  have first := read fixed 0 ⟨0,room⟩
  change modeTag (w:=w) G args pin ext 0 = _ at first
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (tag (first.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  refine ⟨?_,?_,read fixed⟩
  · intro b
    funext j
    exact (show Function.Injective Bool.toNat by decide) ((read b 0 j).symm.trans (read fixed 0 j))
  · change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on

namespace ProcessorSlots

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The true allocated public word bank satisfies all eight readout conditions on
the actual wiring. This includes the advised reference offset and disjoint copies. -/
theorem fitted_programArena {pc routines R r w a d link n e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n e)
    (header copied : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d) (extra : Arg → Word w)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length ≤ copied) (copies : copied ≤ r) :
    let A := programArena physical R r w n a link header copied
    let off := adviceOffsetWith physical r 32 64 w n
    let B := A.operands u off p
    let G := wiringWith physical P S d link n e fit
    A.next < 2^w → (A.unitAddresses off p).Fitted G u p (B.bank extra) off := by
  intro A off B G ceiling
  have pos := hdr.trans_le cap
  have slot : off < A.literal := by
    dsimp [A,off,programArena,adviceOffsetWith,entryLiteral]
    omega
  have all := A.fits u off p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (Nat.mul_comm r link ▸ cap) slot length copies ceiling
  have frame : ((B.bank extra) 0).val = A.frame := B.frameBase_word extra all.1
  constructor
  · exact B.packetFrame extra all.1
  · rw [frame]; exact all.2.1
  · rw [frame]; exact all.2.2.1
  · rw [frame]; exact all.2.2.2.1
  · rfl
  · exact length
  · rfl
  · left
    change A.dense+p.offset+d ≤ A.dense+copied
    rw [p.bits_length] at length
    omega

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteGuardColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- All seven source columns fit before any group or data writer executes. -/
theorem SlottedWriter.source_words (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) (i : Fin (D.directory pp lp).length) :
    ∀ x ∈ (D.directory pp lp)[i.val].words, x < 2^w := by
  obtain ⟨_,_,_,_,_,_,_,stop⟩ := a.writer_order
  obtain ⟨_,_,_,_,bank,_⟩ := a.separated
  apply D.populated_words_fit_of_slabs pp lp P.destinations P.fields P.tailRoom
  · rw [P.teams,← P.pinFrame.teams]
    exact (slotted _).isLt.le
  · rw [P.processors,← P.pinFrame.processors]
    exact (slotted _).isLt.le
  · have fields := P.destinations.fields
    omega
  · rw [P.literal,← P.pinFrame.literal]
    exact (slotted _).isLt
  · intro k
    rw [P.placement.entry]
    have := (cell (P.placement.key k)).isLt
    obtain ⟨_,labels,grp,own,pair,host,rec,_⟩ := a.writer_order
    omega
  · intro k
    rw [P.placement.entry,← P.placement.width_eq k]
    have h := (DataSlabs.base_end_le cell id width (P.placement.key k)).trans (P.slabs _)
    have scale := Nat.le_mul_of_pos_left a.cellStride (Nat.zero_lt_of_lt (cell (P.placement.key k)).isLt)
    change a.cellBank+a.cells*a.cellStride < 2^w at arenaFit
    exact h.trans (by omega)

/-- Match each row in the actual pre-label publication with the true receiver and width used
by the group histogram. The source slab allocation supplies the original word bounds. -/
theorem SlottedWriter.guard_columns (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) :
    let rows := D.directory pp lp
    let frame := (pub 0).val
    let mem := ISA.publish slotted frame base rows
    let dir := LabelIndex.layout frame (readings mem)
    dir.deliveryCount=rows.length ∧ ∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings mem) i.val =
      (rows[i.val].cell,rows[i.val].width) := by
  intro rows frame mem dir
  have low := P.rawStart
  have high := P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have start : frame+9 < base := by dsimp only [frame]; omega
  have num : rows.length < 2^w := by change base+rows.length*7 ≤ _ at high; omega
  have f8 : dir.deliveries=base := by
    change readings mem (frame+8)=base
    have keep : mem (frame+8)=slotted (frame+8) := by
      rw [show mem=ISA.publish slotted frame base rows from rfl,ISA.publish,Function.update_of_ne (by omega : frame+8 ≠ frame+9),
        ISA.putWords_outside _ _ _ _ (.inl (by omega))]
    exact (congrArg Fin.val keep).trans P.pointers.1
  refine ⟨(congrArg Fin.val (ISA.publish_read slotted frame base rows start).1).trans (DiagonalResidueRAM.word_val _ _ num),?_⟩
  intro i
  have atRow := Packing.CableTriples.deliveryAt_publish slotted frame dir rows (by rw [f8]; exact start) i
    (P.source_words arenaFit i)
  rw [f8] at atRow
  exact atRow

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end


