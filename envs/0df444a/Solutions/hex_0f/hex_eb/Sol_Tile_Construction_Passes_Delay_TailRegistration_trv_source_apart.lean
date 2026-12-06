-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TailRegistration.trv_source_apart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:13:08.605082+00:00
-- url     : https://prove2.me/submissions/512b5e9d-ec62-4e90-8143-88aeb26f8849

import Definitions.hex_21.hex_5b.Def_Tile_Construction_Passes_Delay_TrvStationExclusion
import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.TrvStationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvStationExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩

theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]

@[simp] theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]

@[simp] theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]

@[simp] theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]

@[simp] theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

end Tile.Construction.Passes.Delay.TrvStationExclusion



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.DepositTravelQueries
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelQueries

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

theorem key_prefix (key : Tile.Construction.Travel.TrvKey.Key) :
    ∃ tail, Tile.Construction.Travel.TrvKey.keyName key = "TRV" ++ tail := by
  cases key with
  | contD => exact ⟨"cD",rfl⟩
  | contT => exact ⟨"cT",rfl⟩
  | nextD => exact ⟨"nD",rfl⟩
  | nextT => exact ⟨"nT",rfl⟩
  | delayD => exact ⟨"dlyD",rfl⟩
  | delayT => exact ⟨"dlyT",rfl⟩
  | tdmD => exact ⟨"tdmD",rfl⟩
  | tdmT => exact ⟨"tdmT",rfl⟩
  | tdn0 => exact ⟨"tdn0",rfl⟩
  | tdn1 => exact ⟨"tdn1",rfl⟩
  | tdn3 => exact ⟨"tdn3",rfl⟩

end Tile.Construction.Passes.Delay.DepositTravelQueries



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

/-- Two lists that avoid a delimiter class and are followed by delimiters split uniquely. -/
theorem split_avoid (P : Char → Prop) : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, ¬ P a) → (∀ a ∈ y, ¬ P a) → P c → P c' →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) (hy b (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') (hx a (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_avoid P (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Delay.FieldSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell)

open Tile.Construction.Passes.Delay.FrameExclusion

theorem key_head (k : DKey) :
    ∃ tail : String, keySpell k = String.singleton 'D' ++ tail := by
  cases k with
  | idle phase =>
    refine ⟨"LYi" ++ toString phase, ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase)
        (show "DLYi" = String.singleton 'D' ++ "LYi" from rfl)
  | deposit phase bit first final =>
    refine ⟨"LYd" ++ toString phase ++ "b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else ""), ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else ""))
        (show "DLYd" = String.singleton 'D' ++ "LYd" from rfl)
  | dormant => exact ⟨"LYdormant", rfl⟩

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



end

-- source: Tile.Construction.Passes.Delay.TailRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem noHash_append {s t : String} (hs : NoHash s) (ht : NoHash t) : NoHash (s++t) := by
  simpa only [NoHash,String.toList_append,List.mem_append,not_or] using And.intro hs ht

theorem noHash_digits (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
  intro h
  have hd:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '#' h
  contradiction

theorem noHash_nat (n : Nat) : NoHash (toString n) := by
  simpa [NoHash] using noHash_digits n

/-- Both real port-prefix grammars contain only original literal chunks,
parity/first flags and decimal indices, never the key delimiter. -/
theorem noHash_parity (p : Parity) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by cases p <;> decide

theorem noHash_route (p : Parity) (port : RoutePort) :
    NoHash (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | tailEdge n | headEdge n | excursionEdge n =>
    have hn:=noHash_nat n
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | tailFork | upperStart =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerStart first =>
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerEdge first n =>
    have hn:=noHash_nat n
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

theorem noHash_west (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | entrance | arrive =>
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | edge n =>
    have hn:=noHash_nat n.val
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

theorem query_parts (g : Label) (hg : RouteQuery g) :
    ∃ a k tail, NoHash a ∧ Tile.Construction.Passes.Delay.Spelling.spell g=
      a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell k++tail := by
  cases g with
  | route mu p k port =>
    exact ⟨_,k,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,noHash_route p port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,String.append_assoc]⟩
  | west w =>
    exact ⟨_,w.key,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell w.mode,
        noHash_west w.parity w.port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,String.append_assoc]⟩
  | _ => cases hg

theorem query_frame (g : Label) (hg : RouteQuery g) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell g)
          j := by
  cases g with
  | route mu p key port =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | west w =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | _ => cases hg

theorem noHash_intercalate (xs : List String) (hx : ∀ s ∈ xs, NoHash s) :
    NoHash (String.intercalate "," xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => simpa using hx a (by simp)
    | cons b xs =>
      rw [String.intercalate_cons_cons]
      exact noHash_append (noHash_append (hx a (by simp)) (by decide))
        (ih (fun s hs=>hx s (List.mem_cons_of_mem _ hs)))

theorem apart_of_char (s : String) (n : Nat) (c : Char)
    (hquery : ∀ g, RouteQuery g → AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c)
    (hs : s.toList[n]?=some c) : Apart s := by
  intro g hg j k he
  obtain ⟨d,hd,hgchar⟩:=hquery g hg
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j n d hgchar
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ k n c hs
  rw [query_frame g hg] at he
  rw [he,h2] at h1
  exact hd (Option.some.inj h1.symm)

theorem serialTile_apart (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Apart incoming) (hedge : ∀ n, Apart (edge n)) (hg : Apart g) :
    TileApart (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
        (some (d,g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨-,rfl⟩:=h; exact hedge _)

/-- The same first-delimiter argument applies to any actual foreign key
whose leading character differs from the DELAY key's `D`. -/
theorem other_key_apart (base : String) (hb : NoHash base)
    (c : Char) (hc : c ≠ 'D') (suffix : String) :
    Apart (base++"#"++String.singleton c++suffix) := by
  intro g hg j k he
  obtain ⟨a,key,tail,ha,hgspell⟩:=query_parts g hg
  obtain ⟨rest,hkey⟩:=Tile.Construction.Passes.Delay.FieldGrammar.key_head key
  rw [query_frame g hg,Tile.Construction.Labels.SourceSpell.frame,
      Tile.Construction.Labels.SourceSpell.suffix,hgspell,hkey] at he
  have hh:=congrArg String.toList he
  simp only [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
      String.toList_append,
    String.toList_singleton,List.append_assoc,List.singleton_append] at hh
  change a.toList ++ '#' :: 'D' :: (rest.toList ++ (tail.toList ++ _)) =
    base.toList ++ '#' :: c :: (suffix.toList ++ _) at hh
  have hsplit:=(Tile.Construction.Passes.Delay.SpellFaithful2.split_avoid (fun x : Char=>x='#')
    (x:=a.toList) (y:=base.toList)
    (fun x hx he=>ha (he ▸ hx)) (fun x hx he=>hb (he ▸ hx)) rfl rfl).mp hh
  have hd:=congrArg List.head? hsplit.2.2
  exact hc (by simpa only [List.head?_cons,Option.some.injEq] using hd.symm)

theorem route_namespace (p : Parity) (port : RoutePort) :
    (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port).toList[7]?=some 'r' ∨
    (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port).toList[7]?=some 'e' := by
  cases port with
  | tailEdge n | lowerEdge first n | headEdge n | excursionEdge n =>
    right
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | tailFork | lowerStart first | upperStart =>
    left
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide

theorem west_namespace (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port).toList[7]?=some 'r' ∨
    (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port).toList[7]?=some 'e' := by
  cases port with
  | edge n =>
    right
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | entrance | arrive =>
    left
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide

theorem namespace_append (s t : String)
    (hs : s.toList[7]?=some 'r' ∨ s.toList[7]?=some 'e') :
    (s++t).toList[7]?=some 'r' ∨ (s++t).toList[7]?=some 'e' := by
  rcases hs with hr | he
  · exact Or.inl (Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ _ _ hr)
  · exact Or.inr (Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ _ _ he)

theorem query_namespace (g : Label) (hg : RouteQuery g) :
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[7]?=some 'r' ∨
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[7]?=some 'e' := by
  cases g with
  | route mu p key port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply namespace_append
    exact route_namespace p port
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply namespace_append
    exact west_namespace w.parity w.port
  | _ => cases hg

theorem apart_namespace (s : String) (c : Char) (hc : c ≠ 'r') (he : c ≠ 'e')
    (hs : s.toList[7]?=some c) : Apart s := by
  apply apart_of_char s 7 c _ hs
  intro g hg
  rcases query_namespace g hg with hr | he'
  · exact ⟨'r',Ne.symm hc,hr⟩
  · exact ⟨'e',Ne.symm he,he'⟩

theorem route_mode (g : Label) (hg : RouteQuery g) :
    ∃ stem mu, Tile.Construction.Passes.Delay.Spelling.spell g=
      stem++"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu := by
  cases g with
  | route mu p key port => exact ⟨_,mu,rfl⟩
  | west w => exact ⟨_,w.mode,rfl⟩
  | _ => cases hg

theorem closed_apart (s : String) (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed
    s) : Apart s := by
  intro g hg j k he
  obtain ⟨stem,mu,hmode⟩:=route_mode g hg
  rw [query_frame g hg,
      hmode,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at he
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mu s hs j k he

theorem trv_keyed_apart (key : Tile.Construction.Travel.TrvKey.Key) (base : String)
    (hb : NoHash base) : Apart (Tile.Construction.Travel.TrvRoute.keyed key base) := by
  obtain ⟨tail,hkey⟩:=Tile.Construction.Passes.Delay.DepositTravelQueries.key_prefix key
  unfold Tile.Construction.Travel.TrvRoute.keyed
  rw [hkey]
  simpa only [show "TRV"="T"++"RV" from rfl,
    show String.singleton 'T'="T" from by decide,String.append_assoc] using
    other_key_apart base hb 'T' (by decide) ("RV"++tail)

theorem trv_routeLabel_apart (key : Tile.Construction.Travel.TrvKey.Key)
    (family : String) (fields : List String) (hf : NoHash family)
    (hfields : ∀ s ∈ fields, NoHash s) :
    Apart (Tile.Construction.Travel.TrvRoute.routeLabel key family fields) := by
  apply trv_keyed_apart
  exact noHash_append (noHash_append (noHash_append
    (noHash_append (by decide) hf) (by decide))
    (noHash_intercalate fields hfields)) (by decide)

theorem trv_private_labels (p : Parity) (key : Tile.Construction.Travel.TrvKey.Key) :
    (∀ n, Apart (Tile.Construction.Travel.TrvRoute.tailEdge p key n)) ∧
    Apart (Tile.Construction.Travel.TrvRoute.tailFork p key) ∧
    (∀ first, Apart (Tile.Construction.Travel.TrvRoute.lowerStart p key first)) ∧
    (∀ first n, Apart (Tile.Construction.Travel.TrvRoute.lowerEdge p key first n)) ∧
    Apart (Tile.Construction.Travel.TrvRoute.westIn p key) ∧
    (∀ n, Apart (Tile.Construction.Travel.TrvRoute.westEdge p key n)) ∧
    Apart (Tile.Construction.Travel.TrvRoute.westArrive p key) ∧
    Apart (Tile.Construction.Travel.TrvRoute.upperStart p key) ∧
    (∀ n, Apart (Tile.Construction.Travel.TrvRoute.headEdge p key n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply trv_routeLabel_apart
  all_goals first | decide | skip
  all_goals
    have hp : '#' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
        cases p <;> decide
    simp [NoHash,hp,noHash_digits]
    all_goals split_ifs <;> simp [NoHash,noHash_digits]

theorem trv_launch_apart (p : Parity) (key : Tile.Construction.Travel.TrvKey.Key) :
    Apart (Tile.Construction.Travel.TrvRoute.nextLaunch p key) := by
  apply apart_namespace _ 'n' (by decide) (by decide)
  cases key <;> dsimp only [Tile.Construction.Travel.TrvRoute.nextLaunch,
      Tile.Construction.Travel.TrvRoute.trvLaunch,
    Tile.Construction.Travel.TrvRoute.delayLaunch,Tile.Construction.Travel.TrvRoute.tdmLaunch,
        Tile.Construction.Travel.TrvRoute.tdnLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,Tile.Construction.Passes.Tdm.North.lo,
        Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
  all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  all_goals decide

theorem movesApart_append (xs ys : List (Position 3 × PhysicalTile 3 String)) :
    MovesApart (xs++ys) ↔ MovesApart xs ∧ MovesApart ys := by
  simp only [MovesApart,List.mem_append,or_imp,forall_and]

theorem trv_serialPiece_apart (xs : List Tile.Construction.Travel.TrvRoute.Pt)
    (producer : Tile.Construction.Travel.TrvRoute.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String)
    (hin : Apart incoming) (hedge : ∀ n, Apart (edge n)) (hg : Apart g) :
    MovesApart (Tile.Construction.Travel.TrvRoute.serialPiece xs producer incoming edge
        (some (d,g))) := by
  intro m hm
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm
  exact serialTile_apart xs producer incoming edge d g i hin hedge hg

theorem trv_route_piece_apart (p : Parity) (key : Tile.Construction.Travel.TrvKey.Key)
    (n : Fin 5) :
    MovesApart (Tile.Construction.Travel.TrvRoute.routePiece p key n) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=trv_private_labels p key
  have hTail (x : Int) : MovesApart (Tile.Construction.Travel.TrvRoute.tailPiece p key x) := by
    apply trv_serialPiece_apart
    · exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _)
    · exact hTE
    · exact hTF
  have hLower (first : Bool) (x : Int) :
      MovesApart (Tile.Construction.Travel.TrvRoute.lowerPiece p key first x) :=
    trv_serialPiece_apart _ _ _ _ _ _ (hLS first) (hLE first) hWI
  have hHead : MovesApart (Tile.Construction.Travel.TrvRoute.headPiece p key) :=
    trv_serialPiece_apart _ _ _ _ _ _ hUS hHE (trv_launch_apart p key)
  have hForks : TileApart (Tile.Construction.Travel.TrvRoute.tailForkTile p key) ∧
      TileApart (Tile.Construction.Travel.TrvRoute.middleForkTile p key) := by
    constructor
    all_goals intro e l h
    · simp only [Tile.Construction.Travel.TrvRoute.tailForkTile] at h
      split_ifs at h <;> cases h <;> first | assumption | exact hLS true
    · simp only [Tile.Construction.Travel.TrvRoute.middleForkTile] at h
      split_ifs at h <;> cases h <;> first | assumption | exact hLS false
  have hWest (x : Int) : MovesApart (Tile.Construction.Travel.TrvRoute.westPiece p key x) := by
    intro m hm e l h
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm
    dsimp only [Tile.Construction.Travel.TrvRoute.westTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hWE _
  unfold Tile.Construction.Travel.TrvRoute.routePiece
  simp only [movesApart_append]
  refine ⟨⟨⟨hTail _,?_⟩,?_⟩,hHead⟩
  · intro m hm
    obtain rfl:=List.mem_singleton.mp hm
    exact hForks.1
  · intro m hm
    obtain ⟨i,_,hm⟩:=List.mem_flatMap.mp hm
    have hs : MovesApart (Tile.Construction.Travel.TrvRoute.segmentPiece p key
        (decide (i+1=n.val+1)) (i+1)) := by
      unfold Tile.Construction.Travel.TrvRoute.segmentPiece
      simp only [movesApart_append]
      refine ⟨⟨hLower _ _,hWest _⟩,?_⟩
      intro m hm
      obtain rfl:=List.mem_singleton.mp hm
      exact hForks.2
    exact hs m hm

/-- Complete actual TRAVEL source, including closed station labels and
all original keyed route repetitions. -/
theorem trv_source_apart_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) : TileApart t := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hs
  · obtain ⟨p,s,b,q,hm⟩:=(Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    intro e l hf
    obtain ⟨a,rfl⟩:=Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q t
        hm e l hf
    exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _)
  · obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp hs
    exact trv_route_piece_apart i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

open Tile.Construction.Prefix.EvenSourceLabels

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Delay.TailRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TailRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock),
    TileApart t :=
  @Tile.Construction.Passes.Delay.TailRegistration.trv_source_apart_proof
end
