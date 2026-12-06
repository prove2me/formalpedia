-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.G4Faces.handover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:30:16.012146+00:00
-- url     : https://prove2.me/submissions/18422c35-c753-45e2-9014-16a391b4d304

import Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

end Tile.Construction.Passes.Fup.IdentityTiles



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem dec0_lu (q : Parity) : dec0 (enc0 (luLab q)) = luLab q := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG bucketG getD_of_lt tlab_occ enc0_lu_lt dec0_lu)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

theorem checkIdx_append (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (A B : List (PhysicalTile 3 FLab)),
      checkIdx P k (A ++ B) = (checkIdx P k A && checkIdx P (k + A.length) B)
  | k, [], B => by simp [checkIdx]
  | k, a :: A, B => by
      have e : k + (A.length + 1) = k + 1 + A.length := by omega
      simp only [List.cons_append, checkIdx, List.length_cons, e, checkIdx_append P (k + 1) A B,
        Bool.and_assoc]

theorem checkIdx_get (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (L : List (PhysicalTile 3 FLab)), checkIdx P k L = true →
      ∀ (m : ℕ) (h : m < L.length), P (k + m) L[m] = true
  | _, [], _, m, h => absurd h (by simp)
  | k, t :: ts, hc, 0, _ => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      simpa using hc.1
  | k, t :: ts, hc, m + 1, h => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      have := checkIdx_get P (k + 1) ts hc.2 m (by simpa using h)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa using this

theorem isLU_lu (q : Parity) : isLU (luLab q) = true := by
  cases q <;> decide +kernel

theorem okL_spec {k i : ℕ} {x : FLab} (h : okL k i x = true) (hl : isLaunch x = true) :
    i = 5 ∧ (k = 432 ∨ k = 875) := by
  unfold okL at h
  rw [hl] at h
  simpa using h

theorem okU_spec {k : ℕ} {x : FLab} (h : okU k 4 x = true) (hx : isLU x = true) : k = 0 ∨ k =
    433 := by
  unfold okU at h
  rw [hx] at h
  simpa using h

theorem idCk_e0 :
    checkIdx Q 0 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even false) =
        true := by
  decide +kernel

theorem idCk_e1 :
    checkIdx Q 142
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_eR :
    checkIdx Q 208 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .even) = true := by
  decide +kernel

theorem idCk_o0 :
    checkIdx Q 433 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd false) =
        true := by
  decide +kernel

theorem idCk_o1 :
    checkIdx Q 579
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_oR :
    checkIdx Q 651 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .odd) = true := by
  decide +kernel

theorem ck_e0 : checkIdx Q 0 (stationTiles .even false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e0

theorem ck_e1 : checkIdx Q 142 ((stationTiles .even true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e1

theorem ck_eR : checkIdx Q 208 (routeTiles .even) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_eR

theorem ck_o0 : checkIdx Q 433 (stationTiles .odd false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o0

theorem ck_o1 : checkIdx Q 579 ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o1

theorem ck_oR : checkIdx Q 651 (routeTiles .odd) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_oR

theorem ck_even : checkIdx Q 0 (tilesP .even) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_e0, ?_⟩, ?_⟩
  · rw [len_s0e]
    exact ck_e1
  · rw [List.length_append, len_s0e, stationBitDep_length_even]
    exact ck_eR

theorem ck_odd : checkIdx Q 433 (tilesP .odd) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_o0, ?_⟩, ?_⟩
  · rw [len_s0o]
    exact ck_o1
  · rw [List.length_append, len_s0o, stationBitDep_length_odd]
    exact ck_oR

theorem checkAll : checkIdx Q 0 allT = true := by
  unfold allT
  rw [checkIdx_append, Bool.and_eq_true]
  refine ⟨ck_even, ?_⟩
  rw [tilesP_length_even]
  exact ck_odd

theorem okFace_at (r i : ℕ) (hr : r < 876) (hi : i < 6) : okFace r i (tlab r i) = true := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hq := checkIdx_get Q 0 allT checkAll r hlen
  rw [Nat.zero_add] at hq
  rw [tlab_eq r i hlen]
  unfold Q at hq
  exact List.all_eq_true.mp hq i (List.mem_range.mpr hi)

/-- **A launch sits only on face `5` of the head's last tile** (templates `432`, `875`). -/
theorem launch_face (r i : ℕ) (hr : r < 876) (x : FLab) (ht : tlab r i = some x)
    (hl : isLaunch x = true) :
    i = 5 ∧ (r = 432 ∨ r = 875) := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hi : i < 6 := by
    by_cases hi6 : i < 6
    · exact hi6
    · rw [tlab_eq r i hlen, List.getD_eq_default _ _ (by show 6 ≤ i; omega)] at ht
      cases ht
  have h := okFace_at r i hr hi
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okL_spec h.1 hl

/-- **An LU input sits on a `zm` face only at the LU tile** (templates `0`, `433`). -/
theorem lu_face (r : ℕ) (hr : r < 876) (q : Parity) (ht : tlab r 4 = some (luLab q)) : r = 0 ∨ r =
    433 := by
  have h := okFace_at r 4 hr (by decide)
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okU_spec h.2 (isLU_lu q)

/-- A pass-`0` launch face hands code `c + 876` over only for the LU tile's `zm` face. -/
theorem handover_proof (r r' i : ℕ) (hr : r < 876) (hr' : r' < 876) (hu : c0 r i ≠ 0)
    (heq : c0 r' (oppI i) = c0 r i + 876) : i = 4 ∧ (r = 0 ∨ r = 433) := by
  rcases c0_cases r' (oppI i) hr' with ⟨-, h0⟩ | ⟨x', -, -, h0, hlt⟩ | ⟨p, k, ht', h0⟩
  · omega
  · omega
  · have hf := launch_face r' (oppI i) hr' _ ht' rfl
    have hi4 : i = 4 := by
      have h5 := hf.1
      unfold oppI at h5
      split_ifs at h5 with hpar <;> omega
    refine ⟨hi4, ?_⟩
    subst hi4
    rcases c0_cases r 4 hr with ⟨-, h1⟩ | ⟨x, ht, hl, h1, hlt⟩ | ⟨q, k', -, h1⟩
    · omega
    · have he : enc0 x = enc0 (luLab p.flip) := by omega
      have hs := (enc0_spec x (tlab_occ r 4 hr x ht) hl).2
      have hx : x = luLab p.flip := by
        calc x = dec0 (enc0 x) := hs.symm
          _ = dec0 (enc0 (luLab p.flip)) := by rw [he]
          _ = luLab p.flip := dec0_lu p.flip
      rw [hx] at ht
      exact lu_face r hr p.flip ht
    · have := enc0_lu_lt q.flip
      have := enc0_lu_lt p.flip
      omega

end Tile.Construction.Passes.Fup.G4Faces



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.G4Faces in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Parity) in
open Tile.Construction.Passes.Fup.TemplateTables (FLab) in
open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces) in
open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch) in
open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length) in
open Tile.Construction.Passes.Fup.G4Rows (tlab c0 luLab codeG bucketG) in
theorem solution :
    ∀ (r r' i : ℕ) (hr : r < 876) (hr' : r' < 876) (hu : c0 r i ≠ 0)
    (heq : c0 r' (oppI i) = c0 r i + 876),
    i = 4 ∧ (r = 0 ∨ r = 433) :=
  @Tile.Construction.Passes.Fup.G4Faces.handover_proof
end
