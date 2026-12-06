-- Prove2me | solution 1 for Tile.Construction.Family.OwnedFamGroupB.stitch_source_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:28:13.657476+00:00
-- url     : https://prove2.me/submissions/5cea7679-ee44-41f0-af8f-eb80cdf8b06a

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_75.hex_7c.Def_Tile_Construction_Labels_LabelOwnershipR1PrefixEvenStitch

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {P : List String} {ℓ : String}
    (h : (P.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn P ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem namespaceReset_stem (x : String) : ST (namespaceReset x) :=
  stemIn_tail (stemIn_head (x ++ "]") (by unfold namespaceReset; exact String.append_assoc ..))

theorem firstLabel_stem (p : ResetPhase) : ST (firstLabel p) := by
  cases p with
  | tail => exact stemIn_of_any (by decide)
  | lowerFirst => exact namespaceReset_stem _
  | lowerMiddle => exact namespaceReset_stem _
  | west => exact namespaceReset_stem _
  | head => exact namespaceReset_stem _

theorem finalLabel_stem (p : ResetPhase) : ST (finalLabel p) := by
  cases p with
  | tail => exact namespaceReset_stem _
  | lowerFirst => exact namespaceReset_stem _
  | lowerMiddle => exact namespaceReset_stem _
  | west => exact namespaceReset_stem _
  | head => exact stemIn_of_any (by decide)

theorem edge_stem (p : ResetPhase) (k : Nat) : ST (Tile.Construction.Prefix.Stitch.edge p k) :=
  namespaceReset_stem _

theorem spellEven_stem (m : Tile.Construction.Prefix.Return.Port) :
    ST (Tile.Construction.Prefix.Return.spellEven m) := by
  have hq : ∀ x : String, ST ("c43-r1-Q6RET-even[" ++ x ++ "]") := fun x =>
    stemIn_tail (stemIn_tail (stemIn_tail (stemIn_head (x ++ "]") (String.append_assoc ..))))
  cases m with
  | fromHead => exact stemIn_of_any (by decide)
  | toQ0 => exact stemIn_of_any (by decide)
  | entrance i => exact hq _
  | middle i => exact hq _
  | terminal i => exact hq _
  | forkIn => exact hq _
  | continuePort => exact hq _
  | stopPort => exact hq _

/-- **The stitch source grammar in fine stem form.** -/
theorem stitch_source_stem_proof (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) : ST l := by
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else Tile.Construction.Prefix.Stitch.edge p
                                                          (i.val - 1)) ∨
        l = Tile.Construction.Prefix.Stitch.edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · rw [hmem]
      split_ifs
      · exact firstLabel_stem p
      · exact edge_stem p _
    · rw [hmem]; exact edge_stem p _
    · rw [hmem]; exact finalLabel_stem p
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · rw [hmem]; exact namespaceReset_stem _
    · rw [hmem]; exact firstLabel_stem _
    · rw [hmem]; exact firstLabel_stem _
  · unfold Tile.Construction.Prefix.Return.evenFaces Tile.Construction.Prefix.Return.facesWith at hr
    obtain ⟨m, _, hm⟩ := Option.map_eq_some_iff.mp hr
    rw [← hm]
    exact spellEven_stem m
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · rw [← hr]; exact stemIn_of_any (by decide)
    · rw [← hr]; exact stemIn_of_any (by decide)

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.Seed in
open Tile.Construction.Prefix.Stitch in
theorem solution :
    ∀ (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l),
    ST l :=
  @Tile.Construction.Family.OwnedFamGroupB.stitch_source_stem_proof
end
