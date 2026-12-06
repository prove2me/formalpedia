-- Prove2me | Definitions.hex_3a.hex_31.Def_SscPacketNumbering
-- name    : SscPacketNumbering
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:59.586906+00:00
-- url     : https://prove2.me/theorems/3a315e5e-d605-51f4-a296-f33c7aa1a019
-- title:
--   Enumerate the packet modes in a fixed finite order
-- statement:
--   For a given group and packet, filter pairs of group and local mode indices, then use their list positions as the table indices.

import Definitions.hex_a7.hex_95.Def_SscPacketStorage
import Mathlib.Data.List.NodupEquivFin

namespace Ssc.D1

/-- Enumerate a group index followed by its local mode index in increasing order. -/
def modePairs {r : ℕ} (width : Fin r→ℕ) : List (Σ j, Fin (width j)) :=
  (List.finRange r).flatMap (fun j => (List.finRange (width j)).map (fun k => Sigma.mk j k))

private theorem pairsAll {r : ℕ} (width : Fin r→ℕ) (x : Σ j, Fin (width j)) : x∈modePairs width := by
  obtain ⟨j,k⟩ := x
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩

private theorem pairsUnique {r : ℕ} (width : Fin r→ℕ) : (modePairs width).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply (List.nodup_finRange _).map
    exact fun x y h => by simpa using h
  · apply (List.nodup_finRange r).imp
    intro i j diff x hx y hy eq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
    exact diff (congrArg Sigma.fst eq)

/-- Number the selected modes using lookup in the filtered group-major list. -/
def numberModes {r : ℕ} (width : Fin r→ℕ) (P : (Σ j, Fin (width j))→Prop) [DecidablePred P] :
    Fin (((modePairs width).filter (fun x=>decide (P x))).length) ≃ {x // P x} :=
  let xs := (modePairs width).filter (fun x=>decide (P x))
  (List.Nodup.getEquiv xs ((pairsUnique width).filter _)).trans
    (Equiv.subtypeEquivRight (fun x => by simp [xs,pairsAll width x]))

namespace TileLayout
variable {K X : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : TileLayout K n a r)

noncomputable def packetInputs (p : ℕ) (g : Fin r) (k : K) :=
  numberModes (L.counts p g) (fun x => L.targetPacket g x=k)

noncomputable def packetOutputs (p : ℕ) (g : Fin r) (k : K) :=
  numberModes (fun j=>L.counts p j g) (fun x => L.sourcePacket g x=k)

/-- Store the actual packet with its incoming and outgoing modes numbered by group and index. -/
noncomputable def numberedPacket {p : ℕ} (ops : RingCode X) (scalar : ℕ→X)
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K) (β : ModeCode (L.counts p) p) :=
  L.storePacket ops scalar W Q g k β (L.packetInputs p g k) (L.packetOutputs p g k)

end TileLayout
end Ssc.D1


