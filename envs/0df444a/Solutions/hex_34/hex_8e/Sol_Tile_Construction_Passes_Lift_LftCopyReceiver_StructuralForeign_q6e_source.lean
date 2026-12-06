-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.q6e_source
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:01:11.01486+00:00
-- url     : https://prove2.me/submissions/17cb5b7d-4098-4519-92e8-8cc355c45342

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Theorems.hex_a0.hex_24.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_label_headIn

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen
        i e = some l) :
    ∃ t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = Tile.Construction.Frames.Frozen.label j ℓ := by
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase i, _, ℓ, hℓ, rfl⟩

end Tile.Construction.Prefix.EvenSourceLabels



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

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

theorem annotateR_mem : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- A common prefix does not change a clash. -/
theorem clash_append_left : ∀ (x a b : List Char), Clash (x ++ a) (x ++ b) = Clash a b
  | [], _, _ => rfl
  | c :: x, a, b => by
    simp only [List.cons_append, Clash, bne_self_eq_false, Bool.false_or]
    exact clash_append_left x a b

/-- A clash survives extending both sides, as a `Clash` fact. -/
theorem clash_mono : ∀ {a b : List Char} (c d : List Char), Clash a b = true →
    Clash (a ++ c) (b ++ d) = true
  | [], _, _, _, h => by simp [Clash] at h
  | _ :: _, [], _, _, h => by simp [Clash] at h
  | x :: xs, y :: ys, c, d, h => by
    simp only [List.cons_append, Clash, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (clash_mono c d h)

/-- Separation from a clash with every head. -/
theorem sep_of_clash {p : String} {H : List String}
    (h : ∀ q ∈ H, Clash p.toList q.toList = true) : Sep p H := by
  intro q hq
  have hc := h q hq
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-- The port words are prefix-free once closed by `[` (a fact about 14 short words). -/
theorem northPorts_clash :
    ∀ w ∈ northPorts.map String.toList, ∀ w' ∈ northPorts.map String.toList, w ≠ w' →
    Clash (w ++ ['[']) (w' ++ ['[']) = true := by decide +kernel

/-- Two base continuations: different ports clash in the port word, the same port in what
follows `[`. -/
theorem port_clash {w w' t q : List Char} (u : List Char)
    (hw : w ∈ northPorts.map String.toList) (hw' : w' ∈ northPorts.map String.toList)
    (htq : Clash t q = true) : Clash (w ++ '[' :: t) (w' ++ '[' :: (q ++ u)) = true := by
  by_cases e : w = w'
  · subst e
    rw [clash_append_left]
    simp only [Clash, bne_self_eq_false, Bool.false_or]
    have h := clash_mono [] u htq
    rwa [List.append_nil] at h
  · have h := clash_mono t (q ++ u) (northPorts_clash w hw w' hw' e)
    simpa only [List.append_assoc, List.singleton_append] using h

/-- A base stem `northBase ++ port ++ "[" ++ t` separates from a covered `H` when `t` clashes
with every continuation of `Q`. -/
theorem sep_cover_north {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {w : List Char} (hw : w ∈ northPorts.map String.toList) (p : String) {t : List Char}
    (hp : p.toList = northBase.toList ++ (w ++ '[' :: t)) (hq : ∀ q ∈ Q, Clash t q = true) :
    Sep p H := by
  apply sep_of_clash
  intro h hh
  rw [hp]
  rcases c h hh with ⟨w', hw', q, hq', u, hu⟩ | ⟨_, hc⟩
  · rw [hu, clash_append_left]
    exact port_clash u hw hw' (hq q hq')
  · have h' := clash_mono (w ++ '[' :: t) [] hc
    rwa [List.append_nil] at h'

/-- Any other stem separates from a covered `H` by one clash with `northBase` and its clashes
with the literal heads `HO`. -/
theorem sep_cover_other {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    (p : String) (hb : Clash p.toList northBase.toList = true)
    (ho : ∀ h ∈ HO, Clash p.toList h.toList = true) : Sep p H := by
  apply sep_of_clash
  intro h hh
  rcases c h hh with ⟨w', _, q, _, u, hu⟩ | ⟨hmem, _⟩
  · rw [hu]
    have h' := clash_mono [] (w' ++ '[' :: (q ++ u)) hb
    rwa [List.append_nil] at h'
  · exact ho h hmem

/-- **Cover check for a stem list.** The stems `P`, decoded once, are classified by `E`; one
Boolean check over `E` separates every stem from a covered `H`. -/
theorem sep_cover_entries {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String} {E : List (Option (List Char × List Char) × List Char)}
    {NB : List Char} {PL HOL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hP : P.map String.toList = E.map Prod.snd)
    (hE : E.all (entryOK Q NB PL HOL) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp
  have hm : p.toList ∈ E.map Prod.snd := hP ▸ List.mem_map_of_mem hp
  obtain ⟨⟨o, s⟩, he, hs⟩ := List.mem_map.mp hm
  have hx : entryOK Q NB PL HOL (o, s) = true := List.all_eq_true.mp hE (o, s) he
  dsimp only at hs
  subst hs
  rcases o with _ | ⟨w, t⟩
  · simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨hb, ho⟩ := hx
    exact sep_cover_other c p (by rw [hNB]; exact hb)
      (fun h hh => ho _ (hHO ▸ List.mem_map_of_mem hh))
  · simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    obtain ⟨⟨hst, hw⟩, hq⟩ := hx
    exact sep_cover_north c (hPL ▸ hw) p (by rw [hNB]; exact hst) hq

/-- `sep_cover_entries` with the entries computed by `classify`. -/
theorem sep_cover_auto {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String}
    (hE : ((P.map String.toList).map (fun pc =>
        (classify northBase.toList (northPorts.map String.toList) pc, pc))).all
        (entryOK Q northBase.toList (northPorts.map String.toList) (HO.map String.toList)) = true) :
    ∀ p ∈ P, Sep p H :=
  sep_cover_entries c rfl rfl rfl (by simp [List.map_map]) hE

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

theorem route_witness (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ actualE) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2 =
      Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
      ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0)) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.HR := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.range_succ, List.range_zero,
        List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

/-- The installed heads are the rendering of the source descriptors. -/
theorem headsOther_eq_source :
    headsOther = otherHeadSources.map renderOtherHead := by
  rfl

theorem render_other_head_shape (k : OtherTag) (suffix : String) :
    HeadShape (renderOtherHead (k, suffix)) := by
  cases k with
  | edge port =>
    cases port <;>
      simp [HeadShape, renderOtherHead, OtherTag.word, EdgeHead.word, String.toList_append]
  | _ => simp [HeadShape, renderOtherHead, OtherTag.word, String.toList_append]

theorem other_head_shape (h : String) (hh : h ∈ headsOther) :
    HeadShape h := by
  rw [headsOther_eq_source] at hh
  obtain ⟨⟨tag, suffix⟩, _, rfl⟩ := List.mem_map.mp hh
  exact render_other_head_shape tag suffix

/-- Every source head is a base label `northBase ++ port ++ "[" ++ par ++ "," ++ par ++ ":kL"
++ …` or a head of `headsOther` (which clashes with `northBase`): one certificate per head. A
stem then separates from `heads` by `Tile.Construction.Passes.Delay.StemClash.stem_sep_cover
heads_cover`: a base stem by its port and its root letter, any other by its clashes with `northBase`
and `headsOther`. -/
theorem heads_cover : Tile.Construction.Passes.Delay.StemClash.NorthCover [eL, oL] headsOther
    heads := by
  intro h hh
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨"lo".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"lo".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"ln".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"ln".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"bi".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"bi".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"cp".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"cp".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"branch".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"branch".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"q".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"q".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"d".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"d".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"sa".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"sa".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"store".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"store".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"np".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"np".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-jog".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-jog".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-drop".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-drop".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"odd-repair".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"odd-repair".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"return".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"return".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩

/-- Every input head inherits its early characters from its constructor. -/
theorem source_head_shape (h : String) (hh : h ∈ heads) :
    HeadShape h := by
  rcases heads_cover h hh with
    ⟨w, hw, q, hq, rest, heq⟩ | ⟨ho, _⟩
  · unfold HeadShape
    rw [heq]
    refine ⟨?_, ?_, Or.inl ?_, ?_⟩
    all_goals simp [Tile.Construction.Passes.Delay.StemClash.northBase]
  · exact other_head_shape h ho

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

theorem noL_append (s t : String) : NoL (s ++ t) ↔ NoL s ∧ NoL t := by
  simp only [NoL, String.toList_append, List.mem_append, not_or]

theorem noL_nat (n : Nat) : NoL (toString n) :=
  Tile.Construction.Family.FReceivingCompat.trv_nat_noL n

theorem noL_bit (b : Bool) : NoL (if b then "1" else "0") := by
  cases b <;> decide

theorem noL_out (b : Bool) : NoL (if b then "out" else "in") := by
  cases b <;> decide

theorem noL_par (p : Bool) : NoL (if p then "o" else "e") := by
  cases p <;> decide

/-- The retained reset entry is rendered from its constructor and parity. -/
theorem reset_entry_noL (p : Bool) :
    NoL ("c43-r1-reset-start[" ++ (if p then "o" else "e") ++ ",Q6SER-complete]") := by
  simp only [noL_append, noL_par, and_true]
  decide

theorem noL_bits (bits : List Bool) : NoL (Tile.Construction.Prefix.State.bitsCode
    bits) := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b <;> simpa only [Tile.Construction.Prefix.State.bitsCode, noL_append] using
      And.intro (by decide) ih

theorem q6_name_noL (s : Tile.Construction.Prefix.State.State) :
    NoL (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;>
    simp only [Tile.Construction.Prefix.State.sourceName, noL_append, noL_nat, noL_bits,
      noL_bit, and_true, true_and] <;> decide

theorem q6_north_noL (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoL (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.transitionSpell,
          Tile.Construction.Prefix.Spelling.stateSpell,
      Tile.Construction.Prefix.Spelling.paritySpell, Tile.Construction.Prefix.Spelling.bitSpell] <;>
    simp only [noL_append, q6_name_noL, noL_nat, noL_par, noL_bit, noL_out,
      true_and, and_true]
  all_goals try cases ‹Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge›
  all_goals try cases ‹Bool›
  all_goals decide

theorem Away.literal {s : String} (h : Sep s SourceNamespace.heads) : Away s :=
  ⟨s,"",h,(String.append_empty).symm⟩

theorem Away.append {s : String} (h : Away s) (tail : String) : Away (s ++ tail) := by
  obtain ⟨head,rest,sep,rfl⟩ := h
  exact ⟨head,rest ++ tail,sep,String.append_assoc⟩

theorem Away.outside {s : String} (h : Away s) : ¬ SourceNamespace.Ns s := by
  obtain ⟨head,rest,sep,rfl⟩ := h
  exact not_headIn_of_sep sep

theorem Foreign.append {s : String} (h : Foreign s) (tail : String)
    (ht : NoL tail) : Foreign (s ++ tail) := by
  rcases h with noL | away
  · exact Or.inl ((noL_append _ _).mpr ⟨noL,ht⟩)
  · exact Or.inr (away.append tail)

/-- Unequal characters at a common index witness a prefix clash. -/
theorem clash_at :
    ∀ (xs ys : List Char) (i : Nat) (a b : Char),
      xs[i]? = some a → ys[i]? = some b → a ≠ b →
        Tile.Construction.Passes.Delay.StemClash.Clash xs ys = true
  | [], _, _, _, _, hx, _, _ => by cases hx
  | _, [], _, _, _, _, hy, _ => by cases hy
  | x :: xs, y :: ys, 0, a, b, hx, hy, hne => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst x
      subst y
      simp [Tile.Construction.Passes.Delay.StemClash.Clash, hne]
  | x :: xs, y :: ys, i + 1, a, b, hx, hy, hne => by
      have ht : Tile.Construction.Passes.Delay.StemClash.Clash xs ys = true :=
        clash_at xs ys i a b
          (by simpa using hx) (by simpa using hy) hne
      simpa only [Tile.Construction.Passes.Delay.StemClash.Clash, Bool.or_eq_true] using Or.inr ht

theorem clash_at_of_neq (xs ys : List Char) (i : Nat)
    (c : Char) (hp : xs[i]? ≠ none)
    (hq : ys[i]? = some c) (hne : xs[i]? ≠ some c) :
    Tile.Construction.Passes.Delay.StemClash.Clash xs ys = true := by
  cases hx : xs[i]? with
  | none =>
      exact (hp hx).elim
  | some d =>
      have hd : d ≠ c := by
        intro he
        subst d
        exact hne hx
      exact clash_at xs ys i d c hx hq hd

/-- One constructor mismatch separates a tag from the full input grammar. -/
theorem head_mismatch_sep (tag : String)
    (ht : HeadMismatch tag) : Sep tag SourceNamespace.heads := by
  apply Tile.Construction.Passes.Delay.StemClash.sep_of_clash
  intro h hh
  obtain ⟨hc, hr, hs, hedge⟩ := SourceNamespace.source_head_shape h hh
  rcases ht with hfirst | hmiddle | hlast | hq
  · exact clash_at_of_neq tag.toList h.toList 0 'c'
      hfirst.1 hc hfirst.2
  · exact clash_at_of_neq tag.toList h.toList 4 'r'
      hmiddle.1 hr hmiddle.2
  · rcases hlast with ⟨hthere, hn, hg, he, hh', hs'⟩
    rcases hs with hnchar | hgchar | hechar | hrchar | hschar
    · exact clash_at_of_neq tag.toList h.toList 7 'n'
        hthere hnchar hn
    · exact clash_at_of_neq tag.toList h.toList 7 'g'
        hthere hgchar hg
    · exact clash_at_of_neq tag.toList h.toList 7 'e'
        hthere hechar he
    · exact clash_at_of_neq tag.toList h.toList 7 'r'
        hthere hrchar hh'
    · exact clash_at_of_neq tag.toList h.toList 7 's'
        hthere hschar hs'
  · rcases hs with hn | hg | he | hr | hs
    · exact clash_at tag.toList h.toList 7 'e' 'n' hq.1 hn (by decide)
    · exact clash_at tag.toList h.toList 7 'e' 'g' hq.1 hg (by decide)
    · obtain ⟨c, hc, hne⟩ := hedge he
      exact clash_at tag.toList h.toList 12 'Q' c hq.2 hc (Ne.symm hne)
    · exact clash_at tag.toList h.toList 7 'e' 'r' hq.1 hr (by decide)
    · exact clash_at tag.toList h.toList 7 'e' 's' hq.1 hs (by decide)

theorem Away.short (tag : String)
    (h : HeadMismatch tag) : Away tag :=
  Away.literal (head_mismatch_sep tag h)

/-- Each source constructor has a bounded differing-character witness. -/
theorem foreign_tag_mismatch (tag : ForeignTag) :
    HeadMismatch tag.spell := by
  cases tag <;> decide

theorem away_tag (tag : ForeignTag) : Away tag.spell :=
  Away.short _ (foreign_tag_mismatch tag)

theorem probe_label (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Foreign (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  apply Or.inr
  obtain ⟨head,member,pre⟩ := Tile.Construction.FrameZero.ProbeTailOwnClass.probe_label_headIn l
  obtain ⟨rest,eq⟩ := pre
  refine ⟨head,String.ofList rest,?_,?_⟩
  · have sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe,
      Sep p SourceNamespace.heads := by
      (open Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (exact Tile.Construction.Passes.Delay.StemClash.sep_cover_auto SourceNamespace.heads_cover (by decide +kernel)))
    exact sep head member
  · apply String.toList_injective
    simpa only [String.toList_append, String.toList_ofList] using eq.symm

theorem q6_label (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Foreign (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact Or.inl (q6_north_noL port)
  | downDown l =>
    exact Or.inr ((((away_tag .down).append "9-down[z9-down[").append
      (Tile.Construction.Prefix.Spelling.labelSpell l)).append "]]")
  | markIn p s =>
    exact Or.inr ((((away_tag .q6).append "6SEAL-mark[").append
      (Tile.Construction.Prefix.Spelling.guidePortSpell p s .entrance)).append "]")
  | markEdge p s i =>
    exact Or.inr ((((((away_tag .q6Edge).append "6SEAL,mark,").append
      (Tile.Construction.Prefix.Spelling.guidePortSpell p s .entrance)).append ",").append
      (toString i)).append "]")
  | guide p s port =>
    apply Or.inl
    cases port <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.guidePortSpell,
        Tile.Construction.Prefix.Spelling.paritySpell] <;>
      simp only [noL_append, noL_par, q6_name_noL, noL_nat, true_and, and_true] <;> decide
  | resetStart p key =>
    apply Or.inl
    cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.resetKeySpell,
        Tile.Construction.Prefix.Spelling.paritySpell] <;>
      simp only [noL_append, noL_par, q6_name_noL, true_and, and_true] <;> decide
  | _ =>
    apply Or.inl
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.paritySpell,
      Tile.Construction.Prefix.Spelling.bitSpell]
    try simp only [noL_append, noL_par, q6_name_noL, noL_bit, noL_nat, true_and, and_true]
    decide

theorem even_spell (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Foreign (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn => exact Or.inl (by decide)
  case backwriteResume => exact Or.inl (by decide)
  all_goals exact q6_label _

theorem backwrite_edge (i : Nat) :
    Foreign (Tile.Construction.Prefix.EvenStation.backwriteEdge i) := by
  apply Or.inl
  change NoL ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  simp only [noL_append, noL_nat, true_and, and_true]
  decide

theorem spellTile_away (t : PhysicalTile 3
    Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (d : Direction 3) (l : String)
    (face : Tile.Construction.Prefix.EvenStation.spellTile t d = some l) : Foreign l := by
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact even_spell port

/-- Every element of the actual original station list is retained. -/
theorem stationPiece_away (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (member : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at member
  rcases member with (member | member) | member
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face
  · obtain ⟨i, _, he⟩ :=
      List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil member)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases Foreign
      (even_spell .backwriteIn) (even_spell .backwriteResume)
      backwrite_edge i d l face
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face

theorem station_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at member
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at member
  obtain ⟨i, rfl⟩ := member
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_away i.1.1 i.1.2 cell.1 cell.2 hm d l face

theorem probe_station_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i))
      d = some l at face
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ face with
    original | ⟨base, original, rfl⟩
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact probe_label port
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact Foreign.append (probe_label port) "#side0" (by decide)

theorem probe_reset_port (port : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Foreign (Tile.Construction.Prefix.ProbeResetLN.spell port) := by
  cases port with
  | launch p => exact probe_label (.north (.lo (!p) .head 3))
  | edge p phase i =>
    apply Or.inl
    cases phase <;>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeResetLN.phaseStem,
        Tile.Construction.Prefix.ProbeReader.paritySpell] <;>
      simp only [noL_append, noL_par, noL_nat, true_and, and_true] <;> decide
  | lower p first =>
    apply Or.inl
    cases first <;>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeReader.paritySpell] <;>
      simp only [noL_append, noL_par, true_and, and_true] <;> decide
  | _ =>
    apply Or.inl
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        Tile.Construction.Prefix.ProbeReader.paritySpell]
    try simp only [noL_append, noL_par, true_and, and_true]
    decide

theorem reset_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨role, _, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp member
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces role d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact probe_reset_port port

/-- Q6E's retained even seal has its own actual spell, including odd PROBE Lo3. -/
theorem seal_port_away (port : Tile.Construction.Prefix.SealLN.Port) :
    Foreign (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell port) := by
  cases port with
  | edge ph i =>
    show Foreign ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    exact Or.inr ((((((away_tag .q6).append "6SEAL-even[c43-r1-edge[Q6SEAL,").append
      (Tile.Construction.Prefix.SealLN.phaseName ph)).append ",").append (toString i)).append "]]")
  | forkIn =>
    exact Or.inr ((away_tag .q6).append "6SEAL-even[c43-r1-Q6SEAL[fork-in]]")
  | continuePort =>
    exact Or.inr ((away_tag .q6).append "6SEAL-even[c43-r1-Q6SEAL[continue]]")
  | stopPort =>
    exact Or.inr ((away_tag .q6).append "6SEAL-even[c43-r1-Q6SEAL[stop]]")
  | originalReset => exact Or.inl (reset_entry_noL false)
  | directReturn =>
    exact Or.inr ((away_tag .q6).append "6SER-direct-return-even[to-q0]")
  | launch =>
    exact probe_label (.north (.lo true .head 3))

theorem seal_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨role, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces role d).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact seal_port_away port

theorem base_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp member with
    station | hseal | probe | reset
  · exact station_away t station d l face
  · exact seal_away t hseal d l face
  · exact probe_station_away t probe d l face
  · exact reset_away t reset d l face

theorem family_away (j : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (d : Direction 3) (l : String)
    (face : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i d = some l) :
    Foreign l := by
  obtain ⟨t, member, e, base, original, rfl⟩ :=
    Tile.Construction.Prefix.EvenSourceLabels.family_face j i d l face
  exact Foreign.append (base_away t member e base original)
      (Tile.Construction.Frames.Frozen.suffix j)
    (by fin_cases j <;> decide)

/-- All original Q6E source faces, including reset and seal supplements,
either omit the required L field or have a disjoint original constructor tag. -/
theorem q6e_source_proof (j : Fin 4) (t : PhysicalTile 3 String)
    (member : t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).stock)
    (d : Direction 3) (label : String) (face : t d = some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  rcases family_away j i d label face with noL | away
  · exact Or.inl noL
  · exact Or.inr away.outside

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyReceiver in
open Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord in
open Tile.Construction.Passes.Lift.LftCopyGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.OwnedCore in
theorem solution :
    ∀ (j : Fin 4) (t : PhysicalTile 3 String)
    (member : t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).stock)
    (d : Direction 3) (label : String) (face : t d = some label),
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label :=
  @Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.q6e_source_proof
end
