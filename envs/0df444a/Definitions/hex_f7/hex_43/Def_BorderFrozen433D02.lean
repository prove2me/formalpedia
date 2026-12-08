-- Prove2me | Definitions.hex_f7.hex_43.Def_BorderFrozen433D02
-- name    : BorderFrozen433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:15:57.07049+00:00
-- url     : https://prove2.me/theorems/f743deb7-fe60-516c-916f-ae0b5bc2992c
-- title:
--   The packet directories of a frozen history
-- statement:
--   The source and gate bounds control which fields fit the packet. The directory construction records the locations of the cells and bundles on that very history. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenPacketDirectories.lean

import Mathlib
import Definitions.hex_0d.hex_96.Def_BorderFrozen433D01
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
-- OAI.Computability.BorderVNP.PackedRoutingCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

theorem lookup_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+1+y)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+16*y+33)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+1+L)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+16*L+33)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

set_option maxHeartbeats 500000 in
/-- Explicit joint bound for the real output frame, including extra original-box
and cell marker rows. R bounds the sum of static site, edge, cell, port and original
row capacities; L bounds the largest word width and the binary sorting logarithm. -/
theorem full_size_le (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    (full F hk old ports (withPrivateViews F old rest)).size ≤ rest.size + 15000*R*(L+1)^3 := by
  obtain ⟨hd,hk',hw,log⟩ := widths
  let unit := R*(L+1)^3
  have baseRows : 1+(((m+C)+(s+C))+(((m+m)+n)+C))+J+A ≤ R := rows
  have p : 0 < R := by omega
  have lrows : s+(m+m+n) ≤ R := by omega
  have arows : CellAddressCircuit.count s m n C ≤ R := by omega
  have qrows : C+(m+m+n) ≤ R := by omega
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans log
  have label : labelBound s m n d k ≤ 1000*unit := by
    unfold labelBound
    exact (Nat.mul_le_mul (padded lrows p) (lookup_poly hd hk' (logBound _ lrows))).trans (by dsimp [unit]; ring_nf; rfl)
  have address : gateBound s m n C d k w ≤ 2001*unit := by
    have part := Nat.mul_le_mul (padded arows p) (sort_poly hk' hw (logBound _ arows))
    have part' : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
    have up : 1 ≤ unit := Nat.mul_pos p (by positivity : 0 < (L+1)^3)
    dsimp only [gateBound]
    rw [part'] at part
    omega
  have source := CellAddressViews.frame_size F
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at source
  have viewRows : m+m+n+(s+3*C) ≤ R := by omega
  have poly₁ : w*(60*k+16) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 60*k+16 ≤ 60*L+16)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have viewCost := Nat.mul_le_mul viewRows poly₁
  have scale (c : ℕ) : R*(c*(L+1)^3) = c*unit := by unfold unit; ring
  rw [scale] at viewCost
  have src : (CellAddressViews.frame F).size ≤ 3101*unit := by
    rw [Nat.mul_assoc (m+m+n+(s+3*C))] at source
    omega
  have lab := (labels_size F).trans label
  have off := SuppliedOffsets.frame_size F
  have qt := Nat.mul_le_mul (padded qrows p) (lookup_poly hk' hw (logBound _ qrows))
  have qr : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
  rw [qr] at qt
  have sub : w*(100*(w+1)) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 100*(w+1) ≤ 100*(L+1))).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have qc := Nat.mul_le_mul (show m+m+n+C ≤ R by omega) sub
  rw [scale] at qc
  have offsets : (SuppliedOffsets.frame F).size ≤ 5201*unit := by
    dsimp only at off
    rw [Nat.mul_assoc (m+m+n+C)] at off
    omega
  have ft := tail_size F hk old ports
  have tw : count m C J A ≤ 2*R := by unfold count; omega
  have oneWord : w ≤ (L+1)^3 := by nlinarith only [hw,Nat.zero_le (L^2),Nat.zero_le (L^3)]
  have bits := Nat.mul_le_mul tw oneWord
  have two : 2*R*(L+1)^3 = 2*unit := by unfold unit; ring
  rw [two] at bits
  have cb := CableTriples.frame_size F hk (le_refl w)
  have cm : m*3 ≤ R := by omega
  have per : w*(30*k+30*w+11) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 30*k+30*w+11 ≤ 60*L+11)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have cc := Nat.mul_le_mul cm per
  rw [scale] at cc
  rw [Nat.mul_assoc (m*3)] at cb
  simp only [full,withPrivateViews,GeometryOutput.prepend_size,privateViews_size]
  rw [show 15000*R*(L+1)^3 = 15000*unit by unfold unit; ring]
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentMaximal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- The raw gate count is linear in the number of physical fragment slots and cubic
in the public word width plus the logarithm of the sparse rectangle. -/
theorem maximal_size (n w : ℕ) : (maximal n w).size ≤
    3000*(n+1)*(w + Nat.clog 2 n + 1)^3 := by
  let W := w + Nat.clog 2 n + 1
  have pos : 1 ≤ W := by dsimp [W]; omega
  have hw : w+1 ≤ W := by dsimp [W]; omega
  have hlog : Nat.clog 2 n ≤ W := by dsimp [W]; omega
  have q : W^2 ≤ W^3 := Nat.pow_le_pow_right pos (by decide)
  have l : W ≤ W^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have a : n*(2+4*w)*(30*w+6) ≤ 120*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    have flag : 30*w+6 ≤ 30*W := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) row) flag).trans
      ((by ring : (n+1)*(4*W)*(30*W) = 120*(n+1)*W^2).trans_le (Nat.mul_le_mul_left _ q))
  have b : 2*(n+1)*(6*w+4)*2 ≤ 24*(n+1)*W^3 := by
    have row : 6*w+4 ≤ 6*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*(n+1)) row)).trans
      ((by ring : 2*(n+1)*(6*W)*2 = 24*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  have c : (Nat.clog 2 n)^2 * (2*(n+1)*(24*(6*w+4)+1)) ≤ 290*(n+1)*W^3 := by
    have row : 24*(6*w+4)+1 ≤ 145*W := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hlog 2) (Nat.mul_le_mul_left _ row)).trans_eq (by ring)
  have d : n*(pair w).size ≤ 2000*(n+1)*W^3 := by
    exact (Nat.mul_le_mul (Nat.le_succ _) ((pair_size_quadratic w).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hw 2).trans q)))).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have f : n*(2+4*w)*3 ≤ 12*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) row)).trans
      ((by ring : (n+1)*(4*W)*3 = 12*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  unfold maximal
  rw [Frame.subst_size,Frame.subst_size]
  apply (Nat.add_le_add (sortedFrame_size n w) (Nat.add_le_add (scan_size _ n) canonical_size)).trans
  change _ ≤ 3000*(n+1)*W^3
  calc _ ≤ 120*(n+1)*W^3 + 24*(n+1)*W^3 + 290*(n+1)*W^3 + (2000*(n+1)*W^3 + 12*(n+1)*W^3) :=
             Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) (Nat.add_le_add d f)
       _ ≤ _ := by rw [show 3000*(n+1)*W^3 = 3000*((n+1)*W^3) by ring]; simp only [Nat.mul_assoc]; omega

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

/-- The sorter costs a cubic factor in a common index and operand width, per
actual padded row. A combined payload may contain two width-sized fields. -/
theorem sort_cubic {a k w W : ℕ} (ha : a≤W) (hk : k≤W) (hw : w≤2*W) :
    (sortedFrame a k w).size ≤ 1+2^a*(500*(W+1)^3) := by
  apply (sortedFrame_size a k w).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (((2*W+W)+1+W)+W^2*(24*((2*W+W)+1+W)+1)+(2*W+W)+W^2*(24*(2*W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

omit [Fintype I] in
/-- The exact geometry output arity is linear in the genuine public volume. -/
theorem Template.output_linear (T : Template E I Orig s C) :
    Total T.publicDepth T.chunkDepth ≤ 20*T.publicVolume := by
  have a := pow_clog_le (C+T.atoms.length+C)
  have b := pow_clog_le (C+3*T.chunkLabels.length+C)
  simp only [Total,Template.publicDepth,Template.chunkDepth,Template.publicVolume]
  omega

/-- Shared cubic bound for the actual frame, including the site, descriptor
and cell sorts and both histograms. -/
theorem Template.orderedFrame_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤
      up.size+anchors.size+250000*T.publicVolume*(W+1)^3 := by
  let V := T.publicVolume
  let B := 500*(W+1)^3
  have hv : 1 ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hN : T.atoms.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hM : T.chunkLabels.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hE : Fintype.card T.Fields ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hnodes : (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes) ≤ V := by dsimp [V,Template.publicVolume]; omega
  have capP : 2^T.publicDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capD : 2^T.chunkDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capB : 2^T.recordDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capH : 2^(Nat.clog 2 (s+C)) ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have sP := (sort_cubic wp wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capP) 1)
  have sD := (sort_cubic wd wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capD) 1)
  have sB := (sort_cubic wb wq (by omega : w+k≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capB) 1)
  have sH := (histogram_cubic wh wk ww).trans (Nat.mul_le_mul_right B capH)
  have cubic : 100*(w+1)^2 ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul ww ww,Nat.zero_le (W^3)]
  have width : q+(w+k) ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have kw : k+w≤B := by omega
  have kc : k≤B := by omega
  have wc : w≤B := by omega
  have hb : 1 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  have mass : 1 ≤ V*B := Nat.mul_le_mul hv hb
  have live := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at live
  have hn := Nat.mul_le_mul hnodes cubic
  have nh := Nat.mul_le_mul hN kw
  have md := Nat.mul_le_mul hM kc
  have eh := Nat.mul_le_mul hE wc
  have pb := Nat.mul_le_mul capB width
  have pn := Nat.mul_le_mul capP kw
  have dm := Nat.mul_le_mul capD kc
  have dcost := Nat.mul_le_mul (Nat.mul_le_mul_left 5 capD) cubic
  have dc : 5*2^T.chunkDepth*(100*(w+1)^2) ≤ 50*(V*B) := dcost.trans_eq (by ring)
  have first := T.orderedPins_size up anchors baseOwner T.sort_rooms.2.2 pad
  have second := Schema.joint_budget (d := T.chunkDepth) (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad)
    T.sort_rooms.1 dest H (T.reference baseOwner pin)
  have all : (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤ up.size+anchors.size+500*(V*B) := by
    change (joint _ _).size ≤ _
    simp only [Nat.mul_assoc] at sP sD sB sH pb pn dm
    omega
  exact all.trans_eq (by dsimp [V,B]; ring)

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTileViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit CellAddressViews Inherited Crossing ParseBatchSort VPVNP.VerifierNetwork

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ]
variable {s old p m n C C' d d' k k' w : ℕ}

variable (F : Fields s old p C d k w σ) (B : Fields s m n C' d' k' w τ)
variable (oldPin : σ → γ) (newPin : τ → γ)

/-- Both public singleton scans are shared across all tile slots. -/
theorem physicalFrame_size {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤
      (Views.frame F).size+(Views.frame B).size+slots*(2+4*w)*(16*w+22) := by
  simp only [physicalFrame,Frame.subst_size,physicalBase,Frame.withInput_size,parallelFrame_size,Frame.initial_size,zero_add]
  have bound := frame_size (physicalFields F oldPin hd zero) rows
  omega

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

theorem format_nodes (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (v : Slot a R U) :
    ∀ e ∈ tape (format S L sh lh v), e.nodes ≤ 3 := by
  rcases v with j | _ | r | u
  · simp [format,tape,WidthExpr.nodes]
  · simp [format,tape,WidthExpr.nodes]
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact Stored.placed_fromTags_nodes _ _ _ _ _ he
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact (Stored.fromTags_nodes _ _ _ he).le.trans (by decide)

theorem sum_bound {A : Type} (rows : List A) (f g : A → ℕ) (bound : ∀ r, f r ≤ 9*(g r+1)) :
    (rows.map f).sum ≤ 9*((rows.map g).sum+rows.length) := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := bound r; omega

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 (prettyPrint := false) "T" => template S L boxes sh lh priv rep

/-- Number of body scalar columns in the complete history/final roster. A
malformed reserved slot uses at most nine words per input tag plus one tag. -/
theorem recordSlots_bound :
    (T).recordSlots.length ≤ 9*(tagWords S + S.rows.length + tagWords L + L.rows.length) := by
  let cost := fun v : Slot a R U => (tape (format S L sh lh v)).length-1
  have costS (r : R) : cost (.inr (some (.inl r))) ≤ 9*((S.tags r).length+1) := by
    simpa [cost,format,tape,Stored.placed_words_length] using Stored.fromTags_length_le (S.tags r) (pin _ (sh r))
  have costL (u : U) : cost (.inr (some (.inr u))) ≤ 9*((L.tags u).length+1) := by
    simpa [cost,format,tape] using Stored.fromTags_length_le (L.tags u) (pin _ (lh u))
  have hist := sum_bound S.rows (fun r => cost (.inr (some (.inl r)))) _ costS
  have final := sum_bound L.rows (fun u => cost (.inr (some (.inr u)))) _ costL
  have zero (j : Fin a) : cost (.inl j)=0 := rfl
  rw [Template.recordSlots_sum]
  change (∑ i, cost ((roster a S L).get i)) ≤ _
  rw [roster_sum S L cost]
  simp only [zero,Finset.sum_const_zero,show cost (.inr none)=0 from rfl,Nat.zero_add]
  unfold tagWords
  omega

/-- The actual sparse public volume of the template is linear in the source
records, independently of multiplicity values and original opaque factor tables. -/
theorem publicVolume_le_source [Fintype E] :
    (T).publicVolume ≤ 64 * sourceVolume S L boxes rep := by
  let base := fun _ : Fin (roster a S L).length => Fin.last C
  have nodes (z : (T).RowPin) : (tape ((T).format z.1))[z.2].nodes ≤ 3 :=
    format_nodes S L sh lh ((roster a S L).get z.1) _ (List.getElem_mem _)
  have bound := (T).publicVolume_le base 3 nodes
  have boxn := box_sum S L boxes sh lh priv rep List.length rfl
  have boxw := box_sum S L boxes sh lh priv rep (fun xs => (boxWords xs).length) rfl
  rw [boxn,boxw] at bound
  have r := recordSlots_bound S L boxes sh lh priv rep
  have slots : (roster a S L).length = a+1+S.rows.length+L.rows.length := by simp [roster]; omega
  have report (c : Fin (C+1)) : (T).reportWordCount c = 1+((rep c).map fun row => 1+row.length).sum := rfl
  simp only [report] at bound
  unfold sourceVolume
  omega

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

/-- Gate count of the actual ordered assembler with its canonical least padded
sort widths, charged against the physical chronological history volume. -/
theorem frame_size_le_source (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedFrame up anchors base pointer pad dest H).size ≤
      up.size+anchors.size+16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedFrame_cubic up anchors base pointer pad dest H W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 250000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordCompile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

theorem amount_size (b : Bool) : (amount (n:=n) code b).size ≤ lookupCost s n w w := by
  have h := queries_size (layout (Fin s) (Fin n)) (fun v => fixed (σ:=Columns s n w) (code v))
    (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [amount,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Only the two physical sparse key searches contribute new gates in the address frame. -/
theorem addressFrame_size : (addressFrame (n:=n) code).size ≤ 2*lookupCost s n w w := by
  simp only [addressFrame,Frame.select_size,Frame.withInput_size,parallelFrame_size,two_mul]
  exact Nat.add_le_add (amount_size ..) (amount_size ..)

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

/-- Gate count in terms of the physical fragment rectangle and real old site slots. -/
theorem tape_size : (tape code raw col).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
    2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [tape,sourceFrame,together,Frame.subst_size,parallelFrame_size,Frame.initial_size,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Fragment.maximal_size n w) _) (addressFrame_size code)) frame_size

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalEmitterCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding

variable {I X Y Move : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
    {q d V E C b w L R n J o v reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b)

omit [Fintype I] in
/-- Linear-in-rows cubic-in-word-length cost of the finite cover lookup. -/
theorem owner_cost (rows : C+V ≤ R) (hr : 0<R) (word : keyWidth q (d+1) ≤ L)
    (bits : b ≤ L) (logs : Nat.clog 2 R ≤ L) :
    (frame (V:=V) (E:=E) (w:=w) enum number cf Move).size ≤ 1000*R*(L+1)^3 := by
  have h := frame_size (V:=V) (E:=E) (w:=w) enum number cf Move
  have ord := (Nat.clog_mono_right 2 rows).trans logs
  exact h.trans ((Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded rows hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.lookup_poly word bits ord)).trans (by ring_nf; rfl))

/-- The actual interpreter output-word count includes the cable triples,
placement pairs, private-size views, immutable controls, and remaining
packet words. Its routing contribution is bounded by the same rectangle. -/
theorem output_count {s m n C J A v o R : ℕ}
    (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R) :
    3*m+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))) ≤ 3*R+v+o := by
  unfold CellAddressCircuit.count at rows
  unfold RoutingOutputs.count
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
open DiagonalTallyCellReports Inherited
open scoped Classical

variable {s m n C g digits w : ℕ} {E I Orig : Type}

variable {σ : Type*} [Fintype σ] [Fintype E]

theorem joinFields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (joinFields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size := by
  rw [joinFields,Frame.select_size,Crossing.parallelFrame_size]
  exact Nat.add_le_add_right (frame_size base) _

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d k w σ) {x : σ → Bool}
  (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
  (T : Template E I Orig s C) (rest : Frame σ (E × Fin w)) (owner : Fin s → Fin C)
  (localWords : Fin s → I → ℕ) (anchor : Fin s → Fin s)

include h fit

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

/-- The predecessor is computed once and its immutable fields are wired directly to the append. -/
theorem complete_size : (complete code raw col hist).size = hist.size + (tape code raw col).size :=
  appendFrame_size _ _

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistorySource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup ParseBatchCounts PackedHistogram
open VPVNP.VerifierNetwork LiveWords

variable {σ : Type}

variable {a C cap k w d t q : ℕ} {R B U V E : Type} [Fintype σ] [Fintype E]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

theorem source_size : (source (cap := cap) S L A₀ hd ht room croom hs hl).size ≤ siteCost a (roster a S L).length q k w := by
  simpa only [source,Frame.select_size,Frame.withInput_size] using sites_size S L A₀ hd ht room croom

omit [Fintype E] in
theorem anchors_size : (anchors S L A₀ hd ht room).size ≤ (roster a S L).length*q*8 := by
  simpa only [anchors,Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using
    Frame.step_size_le (Frame.initial (id : σ → σ)) (fun z : Fin (roster a S L).length × Fin q =>
      request A₀ hd ht room ((roster a S L).get z.1) z.2) 8 (fun z => request_size A₀ hd ht room _ _)

variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
variable (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork Crossing LiveWords CellSparse Packet
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

variable (F : Feeds σ R B U V E a d t k w)

theorem Feeds.frame_size : F.frame.size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (flag F.valid) 1
    (fun b => by cases b <;> simp [flag,StatementCircuit.Expr.size])
  simp only [Frame.initial_size,Fintype.card_bool,mul_one,zero_add] at h
  simp only [Feeds.frame,parallelFrame_size]
  omega

local notation3 (prettyPrint := false) "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
variable (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

/-- Numerical cost from actual generating frames and true native lookup/roster
dimensions. The common earlier terminal frame may be substituted once after
joining this output to the cable and routing output columns. -/
theorem Feeds.ordered_size (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+2+
        siteCost a (roster a S L).length q k w + (roster a S L).length*q*8 +
        16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have baseCost := frame_size_le_source S L boxes sh lh priv rep
    (source S L A₀ hd ht room croom hs hl) (anchors S L A₀ hd ht room) base pointer pad dest H W wk ww wq wp wd wb wh
  have us := source_size (cap := cap) S L A₀ hd ht room croom hs hl
  have ak := anchors_size S L A₀ hd ht room
  have pre := F.frame_size
  simp only [Feeds.ordered,Frame.subst_size]
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportSpare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
  VPVNP.VerifierNetwork CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
  Inherited Inherited.FrozenTape CellSparse.Packet DiagonalTallyCellReports
open Diagonal.ExternalSew.FieldExport (constants constants_eval constants_size)

open scoped Classical

variable {a s m n C g digits w : ℕ} {E I Orig : Type}

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- The optional field costs at most two shared constant gates in addition
to the real physical address frame and the independent public operand frame. -/
theorem fields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (fields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size+2 := by
  rw [fields,Frame.select_size,Frame.subst_size]
  have h := joinFields_size (g := g) (digits := digits) base rest
  have hc := constants_size ((Pin C g digits ⊕ E) × Fin w)
  omega

variable {cap d t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

omit [Fintype E] in
/-- Total report words, with each actual row prefix, every real cell prefix,
and the one empty skipped-cell prefix. -/
theorem reportWords_sum :
    (∑ c : Fin (C+1), (1+((reports (g := g) (digits := digits) (E := E) c).map (fun r => 1+r.length)).sum)) =
      C*(1+g*(1+digits))+1 := by
  rw [Fin.sum_univ_castSucc]
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

/-- Exact static source volume for the full native template, including the
extra operand and the skipped owner's one report word. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (reports (C := C) (g := g) (digits := digits) (E := E)) =
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+Fintype.card E)+(∑ i, (boxes i).length)+
      (∑ i, (CellPacketGeometry.SiteWords.boxWords (boxes i)).length)+(C*(1+g*(1+digits))+1) := by
  rw [History.sourceVolume,reportWords_sum]
  simp only [Field,Pin,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

variable {D d₀ k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d₀ k w σ) (z : σ → Bool) (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
  (rest : Frame σ (E × Fin w))

end Packing.FinalReports.Spare

namespace CellPacketGeometry.History.Native

open Packing.FinalReports

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrepCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing CellAddressCircuit CellAddressViews PackedHistogram

open scoped Classical

/-- The two width fields add a linear number of word operations in the sparse site, cable
and port rectangle. The sorter and row additions cost at most a cubic in the word budget. -/
theorem charge_cubic {V E n w R W : ℕ} (rows : 1+CellAddressCircuit.count V E n V ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    charge V E n w ≤ 4000*R*(W+1)^3 := by
  let unit := R*(W+1)^3
  have ar : 1+((E+V)+(V+V))+(((E+E)+n)+V) ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0<R := by omega
  have hu : 0<unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans depth
  have label : labelBound V E n w w ≤ 1000*unit := by
    have lrows : V+(E+E+n) ≤ R := by omega
    unfold labelBound
    exact (Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded lrows hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.lookup_poly width width (logBound _ lrows))).trans
      (by dsimp [unit]; ring_nf; rfl)
  have cap : CellAddressCircuit.count V E n V ≤ R := by omega
  have sort := Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded cap hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.sort_poly width width (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at sort
  have gate : gateBound V E n V w w w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*w+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show E+E+n+(V+3*V) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  have square : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have addition := Nat.mul_le_mul (by omega : V ≤ R) (Nat.mul_le_mul_left 300 square)
  rw [show R*(300*(W+1)^3) = 300*unit by dsimp [unit]; ring] at addition
  simp only [charge,View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (E+E+n+(V+3*V)) w,show V*3*(100*(w+1)^2) = V*(300*(w+1)^2) by ring,
    Nat.mul_assoc 4000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSewnStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 900000

variable {s m n C d k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C d k w σ) (source : Frame τ σ)

/-- One pass through the source plus the actual sparse scan and the word additions. -/
theorem sewnExtent_size : (sewnExtent F source).size ≤
    source.size+(Views.frame F).size+1+s*3*(100*(w+1)^2) := by
  let ext := (exists_extent F (oldExtent F)).choose
  have bound : ext.size ≤ (oldExtent F).size+(Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    (exists_extent F (oldExtent F)).choose_spec.1
  have small : ext.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    bound.trans_eq (by rw [show (oldExtent F).size=0 from rfl,Nat.zero_add])
  exact (Frame.subst_size ext source).le.trans ((Nat.add_le_add_left small source.size).trans_eq (by ac_rfl))

/-- At the processor's common word width this extra pass is sparse-linear
with a cubic word-arithmetic overhead. -/
theorem sewnExtent_cubic (F : Fields s m n C w k w σ) {R W : ℕ} (rows : 1+count s m n s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (sewnExtent F source).size ≤ source.size+4000*R*(W+1)^3 := by
  have size := sewnExtent_size F source
  have view := Views.frame_size F
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  omega

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (cell : N.Site → Fin C) (state : N.Site → Site)
variable (runs : N.Site → List SewnField.Interval) (x : τ → Bool)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleHeaderBankCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA CellAddressCircuit CellPacketGeometry CellPacketGeometry.LiveWords
open Inherited Inherited.FrozenTape ParseBatchSort PackedHistogram VPVNP.VerifierNetwork

variable {s m n C d k w J W R : ℕ} {σ : Type*} [Fintype σ]

/-- The public description scan includes the actual power-of-two padding,
both Batcher passes and the per-key prefix additions. -/
theorem descriptionPrefix_cubic (desc : ℕ) (rows : J+1≤R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (descriptionPrefix J k w desc).size ≤ 1001*R*(W+1)^3 := by
  obtain ⟨hk,hw,hl⟩ := widths
  let b := Nat.clog 2 J
  have hb : b ≤ W := (Nat.clog_mono_right 2 (show J≤R by omega)).trans hl
  have padded : 2^b ≤ 2*R := (pow_clog_le J).trans (Nat.mul_le_mul_left 2 rows)
  let per := (k+w)+(((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+40*w+63) + b^2*(24*(w+b)+1))
  have bound : per ≤ 500*(W+1)^3 := by
    calc
      _ ≤ (W+W)+(((W+W)+1+W) + W^2*(24*((W+W)+1+W)+1) +
        W*(60*W+40*W+63) + W^2*(24*(W+W)+1)) := by dsimp only [per]; gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have src := descriptionPrefix_size J k w desc
  have h : (descriptionPrefix J k w desc).size ≤ 2^b*per+1 := src.trans_eq (by dsimp only [b,per]; ring)
  have charge := Nat.mul_le_mul padded bound
  have pos : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  calc
    _ ≤ 2^b*per+1 := h
    _ ≤ 2*R*(500*(W+1)^3)+1 := Nat.add_le_add_right charge 1
    _ ≤ _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm R 500]; omega

theorem viewOffsets_cubic (F : Fields s m n C d k w σ)
    (rows : 1+CellAddressCircuit.count s m n C≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (CellAddressViews.frame F).size + (SuppliedOffsets.frame F).size ≤ 8500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have views := LayerRows.cellView_cubic F rows ⟨hd,hk,hw,hl⟩
  have labelRows : s+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have ptrRows : C+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have logAt (v : ℕ) (fit : v ≤ R) := (Nat.clog_mono_right 2 fit).trans hl
  have label : (labels F).size ≤ 1000*R*(W+1)^3 := by
    apply (labels_size F).trans
    apply (lookupCost_cubic s (m+m+n) d k W (logAt _ (by omega)) hd hk).trans
    gcongr
  have ptr : histogramBudget C (m+m+n) k w ≤ 1000*R*(W+1)^3 := by
    apply (lookupCost_cubic C (m+m+n) k w W (logAt _ (by omega)) hk hw).trans
    gcongr
  have bit : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have word := Nat.mul_le_mul (show (m+m+n)+C ≤ R by omega) bit
  have off := SuppliedOffsets.frame_size F
  change (SuppliedOffsets.frame F).size ≤ (CellAddressViews.frame F).size + (labels F).size +
    histogramBudget C (m+m+n) k w + ((m+m+n)+C)*w*(100*(w+1)) at off
  rw [Nat.mul_assoc ((m+m+n)+C)] at off
  rw [show R*(100*(W+1)^3)=100*R*(W+1)^3 by ring] at word
  simp only [Nat.mul_assoc] at views label ptr word ⊢
  omega

variable (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)

/-- The installed header banks include the cell views, marker source,
original relative and absolute pointers, actual per-row fields, and both
stable-sort output banks. The supplied validity frame is shared once. -/
theorem headerBanks_cubic (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size ≤ valid.size+1000000*R*(W+1)^3 := by
  intro b
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let C := banks.cells
  let U := R*(W+1)^3
  have raw : 1+CellAddressCircuit.count s m n C ≤ R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; omega
  have rc : C+J+1≤R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; unfold CellAddressCircuit.count at rows; omega
  have hr : 0<R := by omega
  have hu : 0<U := Nat.mul_pos hr (by positivity)
  have sc (a : ℕ) : a*R*(W+1)^3 = a*U := Nat.mul_assoc ..
  have cfg := bankConfig_size (w:=w) banks gap valid
  have pre := descriptionPrefix_cubic desc (show J+1≤R by omega) ⟨hk,hw,hl⟩
  have views := viewOffsets_cubic F raw ⟨hd,hk,hw,hl⟩
  have inputWords : C*w ≤ U := by
    have word : w ≤ (W+1)^3 := by nlinarith only [hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact Nat.mul_le_mul (by omega) word
  have terms (j c : ℕ) (jr : j≤R) (cr : c≤R) :
      (j*(k+6*w)+(c*w+1))*(100*(w+1)) ≤ 1000*U := by
    calc
      _ ≤ (R*(W+6*W)+(R*W+R))*(100*(W+1)) := by gcongr; omega
      _ = R*((W+6*W+W+1)*(100*(W+1))) := by ring
      _ ≤ R*(1000*(W+1)^3) := by apply Nat.mul_le_mul_left; nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
      _ = _ := by unfold U; ring
  have ops := geometryOperands_size F old desc (bankConfig banks gap valid)
  have inner := terms J C (by omega) (by omega)
  have short : (J*(k+2*w)+(C*w+1))*(100*(w+1)) ≤ 1000*U := by apply le_trans _ inner; gcongr; omega
  have headers := headerFrame_size F.cells shape (geometryOperands F old desc (bankConfig banks gap valid))
  have hist : histogramBudget C J k w ≤ 1000*U := by
    apply (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hl) hk hw).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 rc)).trans_eq (sc _)
  have tail := terms J 0 (by omega) (by omega)
  have heads : (geometryHeaders F old desc (bankConfig banks gap valid) shape).size ≤ valid.size+14000*U := by
    change (headerFrame F.cells shape _).size ≤ _
    rw [sc] at pre views
    change _ ≤ valid.size+C*w+1 at cfg
    dsimp only [C] at hist short
    simp only [Nat.zero_mul,Nat.zero_add] at tail
    omega
  have marker : C+6*J+C+1 ≤ 8*R := by omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have hb : b ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have rp := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) hl)
    exact (by simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using
      (show C+6*J+C ≤ 8*2^W from (by omega : C+6*J+C≤8*R).trans (Nat.mul_le_mul_left 8 rp)))
  let h := geometryHeaders F old desc (bankConfig banks gap valid) shape
  have rawSource := source_size C b h
  have stage := sort_cubic (k:=k) (w:=w) hb (by omega) (by omega)
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have net := (Nat.mul_le_mul pad (Nat.mul_le_mul_left 500 cube)).trans_eq
    (by unfold U; ring : 16*R*(500*(64*(W+1)^3)) = 512000*U)
  have small : k+w≤2*(W+1)^3 := by nlinarith only [hk,hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have wiring := (Nat.mul_le_mul pad small).trans_eq (by unfold U; ring : 16*R*(2*(W+1)^3)=32*U)
  rw [sc]
  change (geometry (source C b h)).size ≤ valid.size+1000000*U
  rw [geometry_size]
  change h.size ≤ valid.size+14000*U at heads
  omega

/-- Emitting the two complete banks charges all their physical word bits,
including the rows beyond the final real header marker. -/
theorem headerBanks_bits (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size + (2^b+2^b)*w ≤
      valid.size + 1000032*R*(W+1)^3 := by
  intro b
  have gates := headerBanks_cubic banks F old desc gap shape valid rows widths
  have marker : banks.cells+6*J+banks.cells+1 ≤ 8*R := by unfold CellAddressCircuit.count at rows; omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have word : w ≤ (W+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (W^2),Nat.zero_le (W^3),Nat.zero_le W]
  have bits := Nat.mul_le_mul (show 2^b+2^b≤32*R by omega) word
  change (headerBanks banks F b old desc gap shape valid).size ≤ _ at gates
  simp only [Nat.mul_assoc] at gates bits ⊢
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTileCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit Inherited.FrozenTape

variable {σ τ γ : Type} [Fintype σ] [Fintype τ] [Fintype γ]
variable {s m p m' p' C C' d d' k k' w slots R W : ℕ}
variable (F : Fields s m p C d k w σ) (B : Fields s m' p' C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d≤w) (zero : γ)
    (rows : Fin slots → Option (Item p m' p'))

/-- Both true endpoint scans and every reserved probe fit a single linear
row factor times a cubic in the public binary word bound. -/
theorem physicalFrame_cubic (oldCount : 1+count s m p s ≤ R) (newCount : 1+count s m' p' s ≤ R)
    (slotCount : slots≤R) (width : w≤W) (newWidth : d'≤W) (depth : Nat.clog 2 R ≤ W) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤ 6500*R*(W+1)^3 := by
  have before := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic F oldCount ⟨hd.trans width,width,depth⟩
  have after := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic B newCount ⟨newWidth,width,depth⟩
  have per : (2+4*w)*(16*w+22) ≤ 100*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(16*W+22) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have tail : slots*(2+4*w)*(16*w+22) ≤ 100*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul slotCount per)).trans_eq (by ring)
  calc _ ≤ _ := physicalFrame_size F B oldPin newPin hd zero rows
       _ ≤ 3200*R*(W+1)^3 + 3200*R*(W+1)^3 + 100*R*(W+1)^3 :=
         Nat.add_le_add (Nat.add_le_add before after) tail
       _ = _ := by ring

/-- The six genuine probes per team and tile already fit in the true final
endpoint-directory capacity. -/
theorem physical_slot_capacity {teams tiles old n : ℕ}
    (newCount : 1+count s (old+4*teams*tiles) n s ≤ R) : 6*teams*tiles ≤ R := by
  unfold count at newCount
  rw [Nat.mul_assoc 4] at newCount
  rw [Nat.mul_assoc 6]
  omega

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnWireCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open CellAddressCircuit Inherited Inherited.FrozenTape Diagonal.ExternalSew.FieldExport

open scoped Classical

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

/-- The two site-local scans and one fixed gate row per candidate endpoint
consume a linear number of rectangles times a cubic in the public word width. -/
theorem frame_cubic {R W : ℕ} (before : 1+count s m n s ≤ R) (after : 1+count s M N s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (frame F B old present retained).size ≤ 6800*R*(W+1)^3 := by
  have a := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic F before ⟨width,width,depth⟩
  have b := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic B after ⟨width,width,depth⟩
  have rows : 2*m ≤ R := by unfold count at before; omega
  have per : (2+4*w)*(60*w+20) ≤ 400*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(60*W+20) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have total := frame_size F B old present retained
  have tail : (2*m)*(2+4*w)*(60*w+20) ≤ 400*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul rows per)).trans_eq (by ring)
  calc _ ≤ _ := total
       _ ≤ (3200*R*(W+1)^3)+(3200*R*(W+1)^3)+(400*R*(W+1)^3) :=
         Nat.add_le_add (Nat.add_le_add a b) tail
       _ = _ := by ring

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open FrozenTape

variable {s m np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

theorem sitePrefixes_size :
    (sitePrefixes F).size ≤ lookupCost s (m+m+np) d w := by
  let payload := fun (v : Fin s) (j : Fin w) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inr (.inr (.inl (.inr (.inl v),j)))) : Expr (Front σ s m np C w))
  let request := fun (u : End m np) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inl (F.ptr u j)) : Expr (Front σ s m np C w))
  have h := queries_size (layout (Fin s) (End m np)) (fun i => fixed (σ := Front σ s m np C w) (F.sites i))
    payload request 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [sitePrefixes,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,
    payload,request] using h

theorem keyBudget (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (index : Nat.clog 2 R ≤ W) {u v : ℕ} (hu : u ≤ W) (hv : v ≤ W) :
    lookupCost s (m+m+np) u v ≤ 1000*R*(W+1)^3 := by
  have h : s+(m+m+np)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+(m+m+np) ≤ R)).trans index) hu hv).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 h)

/-- Both allocation scans, the two batched site reads and all physical endpoint selectors
fit a cubic word bound per sparse row. No individual cable lanes are enumerated. -/
theorem inputs_cubic (work : Fin s → Fin w → σ) (occupied : Fin m → σ) (ports : Fin np → Bool)
    (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (inputs F work occupied ports).size ≤ 9000*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have ha := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic F (by omega : 1+CellAddressCircuit.count s m np s ≤ R) ⟨hd,hw,hl⟩
  have hb := LayerRows.cellView_cubic F (by omega : 1+CellAddressCircuit.count s m np C ≤ R) ⟨hd,hk,hw,hl⟩
  have hc := (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.prefix_size F work).trans (keyBudget rows hl hd hw)
  have he := (sitePrefixes_size F).trans (keyBudget rows hl hd hw)
  have n : 2*m+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have per : (1+d+6*w)*(30*d+8) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+8) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have cost := Nat.mul_le_mul n per
  rw [show R*(500*(W+1)^3) = 500*(R*(W+1)^3) by ring] at cost
  have h := inputs_size F work occupied ports
  rw [Nat.mul_assoc (2*m+np)] at h
  simp only [Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 9000 R] at *
  omega

variable {shape : Shape} (F' : Fields shape.sites shape.edges np C d k w σ)
variable (occupied : Fin shape.edges → σ) (ports : Fin np → Bool)
local notation3 (prettyPrint := false) "S" => shape.sites
local notation3 (prettyPrint := false) "M" => shape.edges

/-- The full terminal encoder and optional translation to ordinal site keys fit the same
sparse rectangle times a cubic polynomial in word width and sorting depth. -/
theorem terminal_budget_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F').size + 1 + S*3*(100*(w+1)^2) +
      ((inputs (retained F') recoveredPins (Sum.inl ∘ occupied) ports).size + 1 + (2*M+np)*(4500*(w+1)^2)) +
      lookupCost S (Fintype.card (Row M np)) d d ≤ 18500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have source := inputs_cubic (retained F') recoveredPins (Sum.inl ∘ occupied) ports rows ⟨hd,hk,hw,hl⟩
  have view := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic F' (by omega : 1+CellAddressCircuit.count S M np S ≤ R) ⟨hd,hw,hl⟩
  have lookup := keyBudget rows hl hd hd
  have card : Fintype.card (Row M np) = M+M+np := by
    simp only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  rw [card]
  have site : S ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have edge : 2*M+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have scale : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
  have recovery := Nat.mul_le_mul site scale
  have ties := Nat.mul_le_mul edge scale
  have one : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  simp only [Nat.mul_assoc 9000 R,Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 18500 R] at *
  rw [show S*3*(100*(w+1)^2) = 300*(S*(w+1)^2) by ring,
    show (2*M+np)*(4500*(w+1)^2) = 4500*((2*M+np)*(w+1)^2) by ring]
  omega

/-- Gate count of the actual source-key terminal tape. -/
theorem terminalTape_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (terminalTape F' occupied ports).size ≤ 18500*R*(W+1)^3 :=
  (terminalTape_size F' occupied ports).trans ((Nat.le_add_right _ _).trans (terminal_budget_cubic F' occupied ports rows widths))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

/-- The real scanned source costs one use of the terminal source plus one
near-linear pass on the current sparse sewn rows. -/
theorem staged_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n s ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+4000*R*(W+1)^3 := by
  have charge := sewnExtent_cubic (source := Frame.initial (id : σ ⊕ Bool → _)) F rows width depth
  simpa only [Frame.initial_size,zero_add,stagedSource,Frame.subst_size,Frame.select_size,Frame.withInput_size] using
    (Nat.add_le_add_left charge src.size)

/-- The complete signed/field packet estimator can charge this scan to
the same fixed routing-row count, even if there are more sites than cells. -/
theorem staged_routing_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n C ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+432000*R*(W+1)^3 := by
  have range : 1+count s m n s ≤ 4*R := by unfold count at *; omega
  have bound : R ≤ 2^W := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) depth)
  have enlarged : 4*R ≤ 2^(W+2) := by rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm (2^W) 4]; exact Nat.mul_le_mul_left 4 bound
  have log := (Nat.clog_mono_right 2 enlarged).trans (by rw [Nat.clog_pow _ _ (by decide : 1<2)])
  have work := staged_cost (src:=src) F range (width.trans (Nat.le_add_right W 2)) log
  have p : ((W+2)+1)^3 ≤ (3*(W+1))^3 := Nat.pow_le_pow_left (by omega) 3
  apply work.trans (Nat.add_le_add_left _ _)
  calc
    4000*(4*R)*((W+2)+1)^3 ≤ 4000*(4*R)*(3*(W+1))^3 := Nat.mul_le_mul_left _ p
    _ = 432000*R*(W+1)^3 := by ring

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSewnSelectedAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Packing Packing.CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open Packing.Inherited.FrozenTape
open scoped Classical

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (read : RouteRows.Pins Move q (d+1) V E w → Geo)
    (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation3 (prettyPrint := false) "route₀" =>
  (Retained.Terminal.route (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt).select read
local notation3 (prettyPrint := false) "width₀" =>
  Retained.Terminal.width (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt true

local notation3 (prettyPrint := false) "primary₀" =>
  frozenPrimary (X := X) (reserve := reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "B₀" =>
  FieldExport.fields (TerminalCells.fields (Move := Move) (q := q) (d := d) (E := E) vf cf host width) p name
local notation3 (prettyPrint := false) "source₀" => stagedSource B₀ (withSewnFields primary₀)
local notation3 (prettyPrint := false) "save₀" =>
  Retained.Terminal.saved (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt

omit [Fintype I] in
/-- Reading the saved output needs no gates. The bound includes both the
finite-cover lookup and the incidence scan defining the private extent
after exterior sewing, charged to the actual sewn cable and port rectangle. -/
theorem frozen_staged_cost {R L : ℕ}
    (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (source₀).size + (save₀).size ≤ 433004*R*(L+1)^3 := by
  have room : C+V ≤ R := by unfold count at rows; omega
  have hr : 0<R := by omega
  have owner := owner_cost (E := E) (w := w) (Move := Move) enum number cf room hr key bits depth
  have primary := boundFrame_size enum number cf route₀ width₀
  simp only [Frame.select_size, Retained.Terminal.route_size, Retained.Terminal.width_size, zero_add] at primary
  have pc : (primary₀).size ≤ 1000*R*(L+1)^3+2 := primary.trans (Nat.add_le_add_right owner 2)
  have raw := withSewnFields_size primary₀
  have staged := staged_routing_cost (src := withSewnFields primary₀) B₀ rows word depth
  have positive : 1 ≤ R*(L+1)^3 := Nat.mul_pos hr (pow_pos (Nat.succ_pos L) 3)
  rw [Retained.Terminal.saved_size,Nat.add_zero]
  simp only [Nat.mul_assoc] at staged pc ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalDirectStagedCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Diagonal.ExternalSew FieldExport
open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork

theorem select_id {X Y : Type} [Fintype X] [Fintype Y] (f : Frame X Y) : f.select id = f := by
  rcases f with ⟨⟨frag,wire⟩⟩
  unfold Frame.select
  congr 2
  funext i
  simp [Function.comp_apply]

variable {I X Move : Type} [Fintype I] [Fintype X] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "RoutePins" => RouteRows.Pins Move q (d+1) V E w
local notation3 (prettyPrint := false) "route" => Retained.Terminal.route (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt
local notation3 (prettyPrint := false) "extent" => Retained.Terminal.width (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt true
local notation3 (prettyPrint := false) "fields" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Use the raw route and extent outputs directly. Selection by identity
has no effect on wire references, including the two enumerations of the
finite route-pin rectangle. -/
theorem direct_staged_cost {R L : ℕ} (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (stagedSource fields (withSewnFields (boundFrame enum number cf route extent))).size ≤ 433004*R*(L+1)^3 := by
  have total := frozen_staged_cost (Move:=Move) (X:=X) (Geo:=RoutePins) (reserve:=reserve) enum number cf fmt id
    p vf host width name rows key bits word depth
  rw [Retained.Terminal.saved_size,Nat.add_zero] at total
  unfold frozenPrimary at total
  rw [select_id] at total
  exact total

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOpaqueTerminal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited CellAddressCircuit CellAddresses CellSparse.Packet
open ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {J a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m)
variable (portID : P ↪ Fin n) {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

/-- Attaching the terminal pin selection costs no gates beyond the pointer frame. -/
theorem fromBank_cubic (entry : Fin J → Fin a) (arena stride gap desc R W : ℕ) (rows : C+J+1 ≤ R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (fromBank F entry arena stride gap desc).size ≤ 2500*R*(W+1)^3 := by
  simpa only [fromBank,Frame.subst_size,Frame.initial_size,zero_add] using
    frame_cubic (J:=J) (w:=w) F.cells (fun c => arena+stride*c.val+gap) desc R W rows widths

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySignedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

/-- Sparse public gate cost, charging the terminal address bank once. -/
theorem frame_size :
    (frame F boxes entry arena stride gap desc g digits).size ≤ (TerminalTable.bank F boxes).size +
      (C+C*g*digits)*w*(100*(w+1)) + (OpaqueSlots.fromBank F entry arena stride gap desc).size+2 := by
  have h := Spare.fields_size (g := g) (digits := digits) (view (σ := σ) (k := k)) (OpaqueSlots.fromBank F entry arena stride gap desc)
  simp only [view,Frame.initial_size,zero_add] at h
  simp only [frame,Frame.subst_size,Frame.withInput_size,view]
  omega

theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C≤R)
    (originals : C+entries+1≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2 := by
  have core := frame_size F boxes entry arena stride gap desc g digits
  have one := TerminalTable.bank_cubic F boxes R W rows widths
  have two := OpaqueSlots.fromBank_cubic F entry arena stride gap desc R W originals widths.2
  simp only [Nat.mul_assoc] at one two core ⊢
  omega

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTerminalRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open LiveWords Packing.Inherited FrozenTape CellSparse Packet VPVNP.VerifierNetwork

/-- One sparse lookup with three packed payload fields costs a cubic factor
in the largest address, field, and sort depth, per true reserved row. -/
theorem siteCost_cubic (a slots q k w W : ℕ) (hb : Nat.clog 2 ((a+1)+slots) ≤ W)
    (hq : q≤W) (hk : k≤W) (hw : w≤W) :
    siteCost a slots q k w ≤ 2000*((a+1)+slots+1)*(W+1)^3 := by
  let b := Nat.clog 2 ((a+1)+slots)
  have h : b≤W := hb
  have u : k+2*w ≤ 3*W := by omega
  have work : (q+1+(k+2*w))*8 + (((k+2*w)+b)+1+q) + b^2*(24*(((k+2*w)+b)+1+q)+1) +
      (k+2*w)*(60*q+16*(k+2*w)+33) + b^2*(24*((k+2*w)+b)+1) ≤ 1000*(W+1)^3 := by
    calc
      _ ≤ (W+1+(3*W))*8 + (((3*W)+W)+1+W) + W^2*(24*(((3*W)+W)+1+W)+1) +
          (3*W)*(60*W+16*(3*W)+33) + W^2*(24*((3*W)+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  exact (Nat.mul_le_mul (pow_clog_le ((a+1)+slots)) work).trans (by ring_nf; rfl)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (base : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "vol₀" => sourceVolume S L boxes rep

/-- The true chronological packet circuit, including its actual cell/bit/box
lookup, has only a cubic logarithmic overhead on the fixed public source
volume in addition to the producing frames themselves. -/
theorem Feeds.ordered_cubic (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W)
    (ws : Nat.clog 2 ((a+1)+(roster a S L).length)≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+16006010*vol₀*(W+1)^3 := by
  have coarse := F.ordered_size S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H W wk ww wq wp wd wb wh
  have mass : (a+1)+(roster a S L).length+1≤3*vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have slots : (roster a S L).length ≤ vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have lookup := (siteCost_cubic a (roster a S L).length q k w W ws wq wk ww).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 2000 mass))
  have width : q ≤ (W+1)^3 := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have anchors := Nat.mul_le_mul_right 8 (Nat.mul_le_mul slots width)
  have pos : 0<vol₀ := by unfold sourceVolume; omega
  have one : 0 < vol₀*(W+1)^3 := Nat.mul_pos pos (pow_pos (Nat.succ_pos _) _)
  simp only [Nat.mul_assoc] at lookup ⊢
  rw [show 16000000*vol₀*(W+1)^3 = 16000000*(vol₀*(W+1)^3) from Nat.mul_assoc ..] at coarse
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnPhysicalOperandCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t

local notation "room" => tile_room_C322 G hV
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room

/-- The entire raw source of the exterior emitter has linear row cost and a cubic word
factor, including all four true endpoint scans and all positive or padded row tests. -/
theorem physicalOperands_cubic {A W : ℕ}
    (before : 1+CellAddressCircuit.count s old (groups*V) s ≤ A)
    (after : 1+CellAddressCircuit.count s (old+4*(R+1)*V) ((R+1)*V) s ≤ A)
    (width : w ≤ W) (depth : Nat.clog 2 A ≤ W) :
    (physicalOperands G hV count hg small F name present).size ≤ 13300*A*(W+1)^3 := by
  have oldCost := WireFragments.frame_cubic F B Sum.inl present (WireFragments.retainedRow old (params).slots)
    before after width depth
  have newCost := Fragment.Tile.physicalFrame_cubic F B Sum.inl id le_rfl (.inr false) tileRows before after
    (Fragment.Tile.physical_slot_capacity after) width width depth
  rw [physicalOperands,Fragment.joinFrame_size]
  exact (Nat.add_le_add oldCost newCost).trans_eq (by ring)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedProducerCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit VPVNP.VerifierNetwork PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t entries : ℕ} {Z H R₀ B : Type}
  [Fintype Z] [Fintype H] [Fintype R₀] [Fintype B]
  (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
  (boxes : Fin s.sites → List (Source.Box (Fin entries))) (entry : Fin entries → Fin s.sites)
  (old : Frame (Z ⊕ H) (Pins R₀ B t)) (valid : Z) (S : Schema R₀ B)
  (arena stride gap desc g digits : ℕ)

/-- Uniform size estimate for the cell addresses, scalar report words and
pointers in a terminal report frame. Both physical scalar field orders use
the same bound. -/
def ReportFieldBound (shape : Shape) (n C entries d k w g digits size : ℕ) : Prop :=
  ∀ R W, 1+CellAddressCircuit.count shape.sites shape.edges n C ≤ R → C+entries+1 ≤ R →
    d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W →
      size ≤ 8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2

variable (fieldSource : Frame (Z ⊕ H) (FinalReports.Spare.Field C g digits (Fin entries) × Fin w))

local notation3 (prettyPrint := false) "feedAny" => feeds (s:=s) F occupied portUsed boxes old fieldSource valid

local notation3 (prettyPrint := false) "R₀₀" => 1+CellAddressCircuit.count s.sites s.edges n C+entries+n
local notation3 (prettyPrint := false) "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin entries)
local notation3 (prettyPrint := false) "volume₀" => sourceVolume S (FinalTies.tieSchema s.edges n w) boxes report₀

/-- Aggregate gate count for a physical terminal tape with either scalar field order. -/
theorem reportFeeds_size (bound : ReportFieldBound s n C entries d k w g digits fieldSource.size) (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  let R := R₀₀
  have base : 1+CellAddressCircuit.count s.sites s.edges n C ≤ R := by dsimp only [R]; omega
  have orig : C+entries+1 ≤ R := by dsimp only [R,CellAddressCircuit.count]; omega
  have second : 1+CellAddressCircuit.count s.sites s.edges n C+CellAddressCircuit.count s.sites s.edges n s.sites ≤ 8*R := by
    dsimp only [R,CellAddressCircuit.count]; omega
  have log : Nat.clog 2 (8*R) ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have h := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) widths.2.2.2)
    simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using Nat.mul_le_mul_left 8 h
  have b := FinalTies.terminalTape_cubic (shape:=s) F occupied portUsed second
    (W:=W+3) ⟨by omega,by omega,by omega,log⟩
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have b' : (FinalTies.terminalTape (s:=s) F occupied portUsed).size ≤ 9472000*R*(W+1)^3 :=
    b.trans ((Nat.mul_le_mul_left (18500*(8*R)) cube).trans_eq (by ring))
  have tb := TerminalTable.bank_cubic F boxes R W base widths
  have fs := bound R W base orig widths
  have words : C+C*g*digits ≤ volume₀ := by rw [FinalReports.Spare.sourceVolume_eq]; omega
  have per : w*(100*(w+1))≤100*(W+1)^3 := by
    calc
      _ ≤ (W+1)*(100*(W+1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have fields : (C+C*g*digits)*w*(100*(w+1))≤100*volume₀*(W+1)^3 := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm 100] using Nat.mul_le_mul words per
  have rowPositive : 0 < R := by dsimp only [R]; omega
  have pos : 1 ≤ R*(W+1)^3 := Nat.mul_pos rowPositive (pow_pos (Nat.succ_pos W) 3)
  simp only [feeds,lift_size,Frame.select_size]
  change _ ≤ old.size+(10000000*R+100*volume₀)*(W+1)^3
  simp only [Nat.add_mul,Nat.mul_assoc] at b' tb fs fields ⊢
  omega

/-- Signed subtotal frame on the actual live inputs satisfies the packet field bound. -/
theorem signedReportFieldBound : ReportFieldBound s n C entries d k w g digits
    (SignedFields.liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size := by
  intro R L base orig sizes
  simpa only [SignedFields.liveFrame_size] using
    SignedFields.frame_cubic F boxes entry arena stride gap desc g digits R L base orig sizes

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedEmitterCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open VPVNP.VerifierNetwork GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords
open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited.FrozenTape CellSparse.Packet
open Shortening.PublicCapacity Packing.Inherited

variable {Γ Z H Row Payload : Type} [Fintype Γ] [Fintype Z] [Fintype H] [Fintype Row] [Fintype Payload]
  {s m n C d k w L J v cap dh qa : ℕ}
  (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
  (source : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H) (controls : Fin v → Fin (2^w))
  (S : Schema Row Payload) (boxes : Fin s → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
  (occupied : Fin m → Z ⊕ Bool) (portUsed : Fin n → Bool)
  (historyTape : Frame ((Z ⊕ Bool) ⊕ H) (Pins Row Payload dh)) (valid : Z ⊕ Bool)
local notation "rows" => 1+CellAddressCircuit.count s m n C+J+n

local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema m n w
local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
variable (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, ((FinalTies.tieSchema m n w).tags r).length ≤ cap)
  (hd : dh ≤ qa) (ht : d ≤ qa) (room : s<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r ≤ w)
  (hl : ∀ r, (FinalTies.tieSchema m n w).width r ≤ w)
local notation3 (prettyPrint := false) "tpl" => template S lastTape boxes sh th priv₀ rep₀
variable (base : Fin (roster s S (FinalTies.tieSchema m n w)).length → Fin (C+1))
  (pointer : Fin J → (template S (FinalTies.tieSchema m n w) boxes sh th
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster s S (FinalTies.tieSchema m n w)).length < 2^qa) (dest header : ℕ)

variable (fieldSource : Frame ((Z ⊕ Bool) ⊕ H) (FinalReports.Spare.Field C g digits (Fin J) × Fin w))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

/-- Retaining the tape charges its gates once for any physical report field
frame satisfying the shared scalar bound. -/
theorem retainedReport_bits (bound : Terminal.ReportFieldBound ⟨s,m⟩ n C J d k w g digits fieldSource.size)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packetAny) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  let vol := sourceVolume S lastTape boxes rep₀
  intro o out emit
  let view := (packetAny).subst (Frame.initial (Sum.elim id (fun _ : H => Sum.inr false)))
  have routing := full_size_le F hk old (id : Fin n → Fin n) view (R:=rows) le_rfl widths
  have shares : emit.size = source.size+keep.size+(full F hk old id (withPrivateViews F old view)).size := by
    dsimp only [emit]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [RoutingOutputs.full,withPrivateViews,view]
    omega
  have viewSize : view.size=(packetAny).size := by simp [view]
  have ordered := (feedAny).ordered_cubic S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header
    L widths.2.1 widths.2.2.1 wa wp wd wb wh wl
  have produce := Terminal.reportFeeds_size (s:=⟨s,m⟩) F occupied portUsed boxes historyTape valid S g digits fieldSource bound L widths
  have volume : o ≤ 1280*vol := (tpl).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S lastTape boxes sh th priv₀ rep₀)).trans_eq (by ring))
  have arity : out ≤ 3*rows+v+o := by
    dsimp only [out]
    rw [Nat.mul_comm m 3]
    exact output_count (v:=v) (o:=o) (R:=rows) le_rfl
  have hcube : w ≤ (L+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (L^3),Nat.zero_le (L^2)]
  have bits : out*w ≤ (3*rows+v+1280*vol)*(L+1)^3 :=
    Nat.mul_le_mul (arity.trans (Nat.add_le_add_left volume _)) hcube
  have gateSum : 15000*rows*(L+1)^3+16006010*vol*(L+1)^3+(10000000*rows+100*vol)*(L+1)^3+
      (3*rows+v+1280*vol)*(L+1)^3 ≤ (10020000*rows+16008100*vol+v)*(L+1)^3 := by
    calc
      _ = (10015003*rows+16007390*vol+v)*(L+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
    historyTape.size+(10000000*rows+100*vol)*(L+1)^3 at produce
  change (packetAny).size ≤ (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size+
    16006010*vol*(L+1)^3 at ordered
  change emit.size+out*w ≤ source.size+keep.size+historyTape.size+(10020000*rows+16008100*vol+v)*(L+1)^3
  omega

end PackedHistoryCircuit.TerminalCells

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {s n w R W : ℕ} {σ : Type*} [Fintype σ] (code : Fin s ↪ Fin (2^w))
    (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

/-- Cost of the actual frame, uniformly bounded in the public word width and the
logarithm of the physical site-plus-fragment rectangle. -/
theorem tape_cubic (room : s+n+1 ≤ R) (logs : Nat.clog 2 R ≤ W) (bits : w ≤ W) :
    (tape code raw col).size ≤ raw.size + 27000*R*(W+1)^3 := by
  have hl := (Nat.clog_mono_right 2 (show s+n ≤ R by omega)).trans logs
  have small := (Nat.clog_mono_right 2 (show n ≤ R by omega)).trans logs
  have lookup := lookupCost_cubic s n w w W hl bits bits
  let unit := R*(W+1)^3
  have sort : 3000*(n+1)*(w+Nat.clog 2 n+1)^3 ≤ 24000*unit := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3000 (show n+1 ≤ R by omega))
      (Nat.pow_le_pow_left (show w+Nat.clog 2 n+1 ≤ 2*(W+1) by omega) 3)).trans_eq (by dsimp [unit]; ring)
  have locations : 2*lookupCost s n w w ≤ 2000*unit :=
    (Nat.mul_le_mul_left 2 (lookup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)))).trans_eq
      (by dsimp [unit]; ring)
  have fields : 2*n*(1+w)+9*n*w ≤ 11*R*(W+1) := by
    have h := (show n ≤ R by omega)
    apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (show 1+w ≤ W+1 by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h) (show w ≤ W+1 by omega))).trans_eq
    ring
  have emit : (2*n*(1+w)+9*n*w)*(16*w+22) ≤ 242*unit := by
    have two : (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    exact (Nat.mul_le_mul fields (show 16*w+22 ≤ 22*(W+1) by omega)).trans
      ((by ring : 11*R*(W+1)*(22*(W+1))=242*(R*(W+1)^2)).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R two)))
  apply (tape_size code raw col).trans
  rw [Nat.mul_assoc 27000]
  change _ ≤ raw.size+27000*unit
  omega

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnPhysicalHistoryCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField VPVNP.VerifierNetwork

/-- The saved chronological rows and the previous per-site widths are projections
of the installed terminal state. Only the raw fragments and the new sewing rows
add gates when these two banks are joined. -/
theorem terminalHistory_cubic {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w rows W : ℕ}
    (previous : Format) (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))
    (fit : s+n+1 ≤ rows) (indexWidth : Nat.clog 2 rows ≤ W) (wordWidth : w ≤ W) :
    (terminalHistory (Geo:=Geo) previous code raw).size ≤ raw.size+27000*rows*(W+1)^3 := by
  simpa only [terminalHistory,complete_size,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.earlier,Frame.initial_size,Nat.zero_add,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.rawFrame,
    Frame.subst_size] using tape_cubic code (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.rawFrame (Geo:=Geo) previous raw) (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.oldAmount previous) fit indexWidth wordWidth

end Packing.Inherited.FrozenTape.Sewn

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- Cost in the actual routing rectangle of the old-cable pass, the six
team/tile fragment slots, their stable merge and the appended chronological
records consumed by the signed terminal packet. -/
theorem terminal_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    (Sewn.terminalHistory (Geo:=Geo) previous F.sites raw).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  intro raw
  let rows := routingRows shape C original ((R+1)*V)
  have mult : 0 < copies := by
    by_contra! no
    rw [show copies = 0 by omega,Nat.mul_zero] at count
    omega
  have ports : groups*V ≤ (R+1)*V := Nat.mul_le_mul_right V
    ((Nat.le_mul_of_pos_right groups mult).trans_eq count)
  have before : 1+CellAddressCircuit.count shape.sites shape.edges (groups*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    omega
  have after : 1+CellAddressCircuit.count shape.sites (shape.edges+4*(R+1)*V) ((R+1)*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    rw [Nat.mul_assoc 4]
    omega
  have addr : Nat.clog 2 (4*rows) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    have bound := (Nat.le_pow_clog (by decide : 1<2) rows).trans (Nat.pow_le_pow_right (by decide) logs)
    simpa only [pow_add,pow_two,Nat.reduceMul,Nat.mul_comm 4] using Nat.mul_le_mul_left 4 bound
  have fragment := physicalOperands_cubic G hV count hg small F name present before after (by omega : w ≤ W+2) addr
  have compare : (W+2+1)^3 ≤ 27*(W+1)^3 :=
    (Nat.pow_le_pow_left (by omega : W+2+1≤3*(W+1)) 3).trans_eq (by ring)
  have frag : raw.size ≤ 1436400*rows*(W+1)^3 :=
    fragment.trans ((Nat.mul_le_mul_left (13300*(4*rows)) compare).trans_eq (by ring))
  have tape := Sewn.terminalHistory_cubic (Geo:=Geo) previous F.sites raw
    (Sewn.fragment_slots_le shape C original R V) logs hw
  exact tape.trans ((Nat.add_le_add_right frag _).trans_eq (by change _ = 1463400*rows*(W+1)^3; ring))

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedHistorySource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork

variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- The actual history input for the signed packet on the staged bus. Both
the old-cable and team/tile operands have already been included in this bound. -/
theorem staged_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    let old := Sewn.terminalHistory (Geo:=Geo) previous F.sites raw
    (stagedHistory (s:=shape.sites) (w:=w) old).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  simpa only [stagedHistory_size] using
    terminal_physical_history_cubic (Geo:=Geo) G hV count hg small shape F name present previous original hw logs

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSignedBundleGateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP.VerifierNetwork CellAddressCircuit

variable {Γ σ : Type} [Fintype Γ] [Fintype σ] {s m n d k w J o H E A ctl R : ℕ}
    (Fst : Frame Γ (Fin o × Fin w)) (src : Frame Γ σ)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)
    (old : Fin J → Fin s) (desc gap : ℕ) (shapes : Fin J → BundleSort.Shape)
    (ready : σ)

local notation "b" => BundleSort.markedDepth banks.cells J
local notation3 (prettyPrint := false) "head₀" => BundleSort.headerBanks banks F b old desc gap shapes (Frame.initial (fun _ : Unit => ready))

/-- Joint emitted gates and bits, including the second physical evaluation
of the staged field bus used by the header banks. No previous-output lookup
is charged to the clock a second time. -/
theorem appendBundle_charge (hpos : 1 ≤ H) (sizeW : w = H^(E+2))
    (rows : 1+count s m n banks.cells+J+n ≤ R)
    (widths : d ≤ w ∧ k ≤ w ∧ Nat.clog 2 R ≤ w)
    (prefixCost : Fst.size+o*w ≤ (8*(11920000+16008100*A+ctl))*R*H^(4*(E+2)))
    (sourceCost : src.size ≤ 433004*R*(w+1)^3) :
    (appendWords Fst ((head₀).subst src)).size+(o+(2^b+2^b))*w ≤
      (8*(11920000+1500000+16008100*A+ctl))*R*H^(4*(E+2)) := by
  let u := E+2
  have bank := BundleSort.headerBanks_bits banks F old desc gap shapes (Frame.initial (fun _ : Unit => ready)) rows
    ⟨widths.1,widths.2.1,le_rfl,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at bank
  change (head₀).size+(2^b+2^b)*w ≤ 1000032*R*(w+1)^3 at bank
  have wcub : (w+1)^3 ≤ 8*H^(4*u) := by
    have room : w+1 ≤ 2*H^u := by
      change w+1 ≤ 2*H^(E+2)
      rw [sizeW]
      have positive : 1 ≤ H^(E+2) := Nat.pow_pos hpos
      omega
    apply (Nat.pow_le_pow_left room 3).trans
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hpos (by omega))
  have tail : src.size+(head₀).size+(2^b+2^b)*w ≤ 1500000*R*(w+1)^3 := by
    have slack : 433004*R*(w+1)^3+1000032*R*(w+1)^3 ≤ 1500000*R*(w+1)^3 := by
      rw [←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have tailCost := tail.trans (Nat.mul_le_mul_left (1500000*R) wcub)
  have sum := Nat.add_le_add prefixCost tailCost
  rw [appendWords_size,Frame.subst_size,Nat.add_mul]
  calc
    _ = (Fst.size+o*w)+(src.size+(head₀).size+(2^b+2^b)*w) := by omega
    _ ≤ _ := sum.trans_eq (by dsimp only [u]; ring)

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedGridSourceCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

omit [Fintype I] in
/-- The signed packet counts the real scanned site extents, retained bus,
and both exterior-fragment passes at the same physical grid dimensions.
Together they are linear in the actual routing rectangle at fixed word width. -/
theorem signedGridSource_size {L : ℕ} (key : keyWidth q (d+1) ≤ L) (cells : b ≤ L) (bits : w ≤ L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L) :
    (source).size+(saved).size+(past).size ≤ 1900000*routingRows shape C J live*(L+1)^3 := by
  let rows := routingRows shape C J live
  have base : 1+count shape.sites (shape.edges+(p).slots) live C ≤ rows := by
    change 1+count shape.sites (shape.edges+4*(R+1)*tiles) live C ≤ 1+count shape.sites (shape.edges+4*live) live C+J+live
    rw [Nat.mul_assoc 4]
    omega
  have first := frozen_staged_cost (X:=X) (reserve:=reserve) enum number cf fmt read p vf
    host width mark base key cells bits logs
  have last := Grid.staged_physical_history_cubic (Geo:=Geo) G htiles mult hg small shape F mark present fmt J bits logs
  apply (Nat.add_le_add first last).trans
  change 433004*rows*(L+1)^3+1463400*rows*(L+1)^3 ≤ 1900000*rows*(L+1)^3
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPacketDirectories
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords RoutingISA.SignedTaskArena Packing.RoutingOutputs GeometryAdvice
open Retained

variable {E I Orig : Type} {slots cells : ℕ} (tpl : Template E I Orig slots (cells+1))
    (origin cables originals live bundleBits : ℕ)

/-- The fixed native directory of the two signed geometry sorts and both
appended bundle banks. The descriptor stream includes its spare receiver.
The 37 controls and the six-word bundle reader count the real receivers. -/
def frozenPacketDirectories : GeometryDirectories :=
  GeometryDirectories.published (packetBase origin cables cells originals live 37)
    tpl.publicDepth tpl.chunkDepth (cells+1) tpl.chunkLabels.length
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end


