-- Prove2me | solution 1 for Tile.Construction.Transport.ReceiverGeometry.first_decode_legality
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:56:03.970479+00:00
-- url     : https://prove2.me/submissions/53dcce2e-7641-42dd-941d-8b60cdeaf02f

import Definitions.hex_b7.hex_d0.Def_Tile_ATAM_PredecessorClosed
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_56.hex_84.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_nsTile_keyed
import Theorems.hex_b6.hex_75.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_keyed_not_takePrime
import Definitions.hex_af.hex_93.Def_Tile_Construction_Select_SeedFree
import Definitions.hex_3b.hex_fb.Def_Tile_Construction_Take_LastNative
import Definitions.hex_49.hex_3b.Def_Tile_Construction_Transport_ReceiverGeometry
import Theorems.hex_89.hex_9b.Thm_Tile_Construction_Take_Auth_first_decode_of_residuals
import Theorems.hex_aa.hex_6d.Thm_Tile_Construction_Take_Classification_takeClassification
import Theorems.hex_89.hex_40.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_head_not_takePrime
import Theorems.hex_8f.hex_eb.Thm_Tile_Construction_Take_Classification_outgoing_excl
import Theorems.hex_53.hex_29.Thm_Tile_Construction_Take_Classification_receiver_excl
import Theorems.hex_0b.hex_63.Thm_Tile_Construction_Take_Classification_dispatch_excl
import Theorems.hex_21.hex_3b.Thm_Tile_Construction_Seed_KeyClassification_side_source_roles_all
import Definitions.hex_b0.hex_9b.Def_Tile_ATAM_PredecessorHeld
import Theorems.hex_6f.hex_6a.Thm_Tile_Construction_Labels_BFNamespaceCensus_f_faceB
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

omit [DecidableEq Label] in
/-- A coordinate absent from a manifest's position list remains vacant in its
materialized raw assembly. -/
theorem raw_apply_none_of_not_mem_position
    (manifest : Manifest d Label) (position : Geometry.Position d)
    (hposition : position ∉ manifest.map SeedCell.position) :
    manifest.raw position = none := by
  induction manifest with
  | nil => simp [raw, Configuration.empty]
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hposition
      rw [raw, Configuration.place_of_ne _ _ hposition.1]
      exact ih hposition.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Seed.Columns
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

end Reach

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

theorem tile_mem_tileSet {T : Templates} {b f l : Bool} {e : Entry} (he : e ∈ T b f l) :
    e.tile ∈ tileSet T := by
  unfold tileSet
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨(b, f, l), ?_, he⟩, rfl⟩
  cases b <;> cases f <;> cases l <;> simp [allVars]

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.MacroSeedGlue
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedGlue

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

section Sub

variable {α : Type} [DecidableEq α]

/-- Every occupied cell of a manifest's raw assembly comes from a listed cell. -/
theorem raw_eq_some_mem {M : Manifest 3 α} {p : Position 3} {t : PhysicalTile 3 α}
    (h : M.raw p = some t) : ∃ c ∈ M, c.position = p ∧ c.tile = t := by
  induction M with
  | nil => simp [Manifest.raw, Configuration.empty] at h
  | cons c rest ih =>
      rw [Manifest.raw] at h
      by_cases hp : p = c.position
      · subst hp
        rw [Configuration.place_same] at h
        exact ⟨c, List.mem_cons_self .., rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne _ _ hp] at h
        obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

end Sub

section Move

variable {α β : Type} [DecidableEq α] [DecidableEq β]

end Move

end Tile.Construction.Seed.MacroSeedGlue



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Seed.ColumnsFast
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

/-- All finite obligations of the eight templates, decided by the kernel (linear-pass form, `Tile.Construction.Seed.ColumnsFast`). -/
theorem templates_checks : checksB templates = true :=
  checksB_of_fast (W := bridgeWit) (by decide +kernel)

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

section MapChecks

variable (F : Entry → Entry)

variable {F}

theorem nodupB_map (hK : KeepsShape F) : ∀ l : List Entry, nodupB (l.map F) = nodupB l
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, nodupB, List.all_map, Function.comp_def, sameCoord, hK.x, hK.y,
      hK.z, nodupB_map hK rest]

theorem adjB_map (hK : KeepsShape F) (l l' : List Entry) :
    adjB (l.map F) (l'.map F) = adjB l l' := by
  simp only [adjB, List.filter_map, List.all_map, Function.comp_def, hK.x, hK.y, hK.z]

theorem rootZ_map (hK : KeepsShape F) (T : Templates) :
    rootZ (fun b f l => (T b f l).map F) = rootZ T := by
  unfold rootZ
  dsimp only
  rw [List.find?_map]
  have hp : ((fun e : Entry => !e.route && e.pd == 6) ∘ F) = fun e => !e.route && e.pd == 6 := by
    funext e
    simp only [Function.comp_apply, hK.route, hK.pd]
  rw [hp]
  cases List.find? (fun e : Entry => !e.route && e.pd == 6) (T false true false) with
  | none => rfl
  | some e => exact hK.z e

theorem anchorB_map (hK : KeepsShape F) (T : Templates) (e : Entry) :
    anchorB (fun b f l => (T b f l).map F) (F e) = anchorB T e := by
  unfold anchorB
  rw [rootZ_map hK T, hK.route, hK.x, hK.y, hK.z]

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

theorem parentB_map (hK : KeepsShape F) (first : Bool) (pre : List Entry) (e : Entry)
    (hpre : ∀ e' ∈ pre, P e') (he : P e) (h : parentB T first pre e = true) :
    parentB (fun b f l => (T b f l).map F) first (pre.map F) (F e) = true := by
  unfold parentB at h ⊢
  rw [hK.pd, hK.prev]
  split_ifs at h ⊢
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [prevOK, allBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2 ⊢
    intro b hb f hf
    obtain ⟨e', he', hr, hl⟩ := h2 b hb f hf
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · rw [hK.pd]
      exact hL e e' he (hP b f false e' he') _ _ (Or.inr rfl) (Or.inr rfl) hl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨e', he', hr, hl⟩ := h
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · exact hL e e' he (hpre e' he') _ _ (Or.inl rfl) (Or.inr rfl) hl
  · rw [anchorB_map hK T e]
    exact h

theorem walkB_map (hK : KeepsShape F) (first : Bool) :
    ∀ pre l : List Entry, (∀ e ∈ pre, P e) → (∀ e ∈ l, P e) → walkB T first pre l = true →
      walkB (fun b f l => (T b f l).map F) first (pre.map F) (l.map F) = true
  | _, [], _, _, _ => rfl
  | pre, e :: rest, hpre, hl, h => by
    simp only [walkB, Bool.and_eq_true] at h
    simp only [List.map_cons, walkB, Bool.and_eq_true]
    refine ⟨parentB_map hP hL hK first pre e hpre (hl e List.mem_cons_self) h.1, ?_⟩
    have ih := walkB_map hK first (e :: pre) rest
      (fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hl _ List.mem_cons_self
        · exact hpre e' he')
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) h.2
    simpa only [List.map_cons] using ih

theorem bridgeB_map (hK : KeepsShape F) (l : List Entry) (hl : ∀ e ∈ l, P e)
    (h : bridgeB l = true) : bridgeB (l.map F) = true := by
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨eB, hB, hr, eA, hA, hr', k, hk, hlk⟩ := h
  refine ⟨F eB, List.mem_map_of_mem hB, by rw [hK.route]; exact hr, F eA,
    List.mem_map_of_mem hA, by rw [hK.route]; exact hr', k, hk, ?_⟩
  exact hL eB eA (hl _ hB) (hl _ hA) k 0 (Or.inl rfl) (Or.inl hr) hlk

/-- **The template checks carry over along a map that keeps the shape and the used links.** -/
theorem checksB_map (hK : KeepsShape F) (hT : checksB T = true) :
    checksB (fun b f l => (T b f l).map F) = true := by
  unfold checksB
  rw [Bool.and_eq_true]
  constructor
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun l => ?_
    have h := checks_template hT b f l
    unfold templateB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [nodupB_map hK]
      exact h.1.1.1.1.1
    · exact walkB_map hP hL hK f [] (T b f l) (by simp) (hP b f l) h.1.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.2
    · cases l
      · rfl
      · have hb : bridgeB (T b f true) = true := by simpa using h.1.2
        simpa using bridgeB_map hP hL hK (T b f true) (hP b f true) hb
    · simpa only [List.isEmpty_map] using h.2
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun b' => (allBool_iff _).mpr fun l' => ?_
    dsimp only
    rw [adjB_map hK]
    exact checks_adj hT b f b' l'

end MapChecks

theorem headFix_keeps : KeepsShape headFix where
  x e := by unfold headFix; split_ifs <;> rfl
  y e := by unfold headFix; split_ifs <;> rfl
  z e := by unfold headFix; split_ifs <;> rfl
  route e := by unfold headFix; split_ifs <;> rfl
  pd e := by unfold headFix; split_ifs <;> rfl
  prev e := by unfold headFix; split_ifs <;> rfl

/-- `headFix` changes no face code but `zm` (index `4`). -/
theorem headFix_code (e : Entry) (j : ℕ) (hj : j ≠ 4) : (headFix e).code j = e.code j := by
  unfold headFix
  split_ifs
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, h => exact absurd rfl h
    | n + 5, _ => rfl
  · rfl

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- The links the checks use are kept by `headFix`. -/
theorem headFix_link (e e' : Entry) (he : ∃ b f l, e ∈ tdnTemplates b f l)
    (he' : ∃ b f l, e' ∈ tdnTemplates b f l) (k : ℕ) (s : ℤ) (hs : s = 0 ∨ s = 32)
    (hk : e.route = true ∨ k = e.pd) (h : linkB e e' k s = true) :
    linkB (headFix e) (headFix e') k s = true := by
  have hB : ∀ e, (∃ b f l, e ∈ tdnTemplates b f l) →
      -41 ≤ e.x ∧ (e.x = -41 → e.y = -39 → headFix e = headEntry) := by
    rintro e ⟨b, f, l, hm⟩
    have := branchTemplates_bounds b f l (headFix e) (List.mem_map_of_mem hm)
    rw [headFix_keeps.x, headFix_keeps.y] at this
    exact ⟨this.1, this.2.2.2.2.2.2.2⟩
  rw [linkB_iff] at h ⊢
  obtain ⟨hk6, hx, hy, hz, hc0, hc⟩ := h
  rw [headFix_keeps.x, headFix_keeps.x, headFix_keeps.y, headFix_keeps.y, headFix_keeps.z,
    headFix_keeps.z]
  -- the code of `e` across `k`
  have hck : (headFix e).code k = e.code k := by
    by_cases h4 : k = 4
    · subst h4
      by_cases hH : e.x = -41 ∧ e.y = -39
      · have hE := (hB e he).2 hH.1 hH.2
        have hpd : e.pd = 3 := by rw [← headFix_keeps.pd, hE] <;> rfl
        have hr : e.route = false := by rw [← headFix_keeps.route, hE] <;> rfl
        rcases hk with hk | hk
        · rw [hr] at hk; exact absurd hk (by decide)
        · omega
      · unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · exact headFix_code e k h4
  -- the code of `e'` across `opp k`
  have hck' : (headFix e').code (opp k) = e'.code (opp k) := by
    by_cases h5 : k = 5
    · subst h5
      by_cases hH : e'.x = -41 ∧ e'.y = -39
      · exfalso
        have hE' := (hB e' he').2 hH.1 hH.2
        have hz' : e'.z = 7 := by rw [← headFix_keeps.z, hE'] <;> rfl
        have d1 : dx 5 = 0 := rfl
        have d2 : dy 5 = 0 := rfl
        have d3 : dz 5 = 1 := rfl
        have hlo := (hB e he).1
        have hex : e.x = -41 := by rcases hs with rfl | rfl <;> omega
        have hE := (hB e he).2 hex (by omega)
        have hz7 : e.z = 7 := by rw [← headFix_keeps.z, hE] <;> rfl
        omega
      · show (headFix e').code 4 = e'.code 4
        unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · apply headFix_code
      intro h4
      apply h5
      interval_cases k <;> simp_all [opp]
  exact ⟨hk6, hx, hy, hz, by rw [hck]; exact hc0, by rw [hck, hck']; exact hc⟩

/-- The eight template checks hold for the branch-head templates: carried over from the
committed `Tile.Construction.Seed.ColumnsTdn.templates_checks` along `headFix`. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_map (F := headFix) (T := tdnTemplates) (P := fun e => ∃ b f l, e ∈ tdnTemplates b f l)
    (fun b f l e he => ⟨b, f, l, he⟩) headFix_link headFix_keeps
        Tile.Construction.Seed.ColumnsTdn.templates_checks

end Tile.Construction.Seed.MacroSeedBranch



end

-- source: Tile.ATAM.PredecessorClosed
section

set_option autoImplicit false

namespace Tile.ATAM.System

open Tile.ATAM

open Tile.Geometry

variable {d : ℕ} {Label Role : Type*} [DecidableEq Label]

theorem translate_step_opposite
    (direction : Direction d) (position : Position d) :
    Position.translate direction.opposite.step
        (Position.translate direction.step position) = position := by
  funext axis
  rw [Position.translate_apply, Position.translate_apply,
    Direction.step_opposite]
  simp

/-- One attaching protocol node already has its predecessor occupied.  The
backwards-child case contradicts vacancy of the proposed node cell. -/
theorem predecessor_occupied_of_canAttach
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before : S.State} {position : Position d} {role : Role}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hattach : S.CanAttach before position (tileOf role)) :
    before.1
        (Position.translate (predecessorDirection role).step position) ≠ none := by
  rcases S.exists_supporting_neighbour hattach with
    ⟨direction, neighbour, hneighbour, hpositive⟩
  have hneighbourMem : neighbour ∈ S.tileSet :=
    before.2.1 _ neighbour hneighbour
  rcases horiented role neighbour direction hneighbourMem hpositive with
    hpredecessor | ⟨child, htile, hchildDirection⟩
  · rw [← hpredecessor]
    exact fun hnone => by rw [hneighbour] at hnone; cases hnone
  · have hchildValue : before.1
        (Position.translate direction.step position) = some (tileOf child) := by
      rw [hneighbour, htile]
    have hchildBack := hclosed _ child hchildValue
    have hback :
        Position.translate (predecessorDirection child).step
            (Position.translate direction.step position) = position := by
      rw [← hchildDirection]
      exact translate_step_opposite direction position
    rw [hback] at hchildBack
    exact absurd hattach.2.1 hchildBack

/-- One standard aTAM step preserves predecessor closure. -/
theorem PredecessorClosed.oneStep
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before after : S.State}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hone : S.OneStep before after) :
    PredecessorClosed tileOf predecessorDirection after.1 := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨eventPosition, eventTile, hattach, rfl⟩
  intro position role hvalue
  rw [S.attachState_val before eventPosition eventTile hattach] at hvalue ⊢
  by_cases hposition : position = eventPosition
  · subst position
    rw [Configuration.place_same] at hvalue
    have htile : eventTile = tileOf role := Option.some.inj hvalue
    subst eventTile
    have hbefore := predecessor_occupied_of_canAttach S tileOf
      predecessorDirection horiented hclosed hattach
    have hne :
        Position.translate (predecessorDirection role).step eventPosition ≠
          eventPosition := by
      intro heq
      rw [heq] at hbefore
      exact hbefore hattach.2.1
    rw [Configuration.place_of_ne _ _ hne]
    exact hbefore
  · rw [Configuration.place_of_ne _ _ hposition] at hvalue
    have hbefore := hclosed position role hvalue
    by_cases hpredecessor :
        Position.translate (predecessorDirection role).step position =
          eventPosition
    · rw [hpredecessor, Configuration.place_same]
      simp
    · rw [Configuration.place_of_ne _ _ hpredecessor]
      exact hbefore

/-- Predecessor closure survives a finite production. -/
theorem PredecessorClosed.finiteProduces
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before after : S.State}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hproduces : S.FiniteProduces before after) :
    PredecessorClosed tileOf predecessorDirection after.1 := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hclosed
  | tail _ hone ih =>
      exact PredecessorClosed.oneStep S tileOf predecessorDirection
        horiented ih hone

/-- A pointwise-union omega limit inherits predecessor closure from all finite
stages: both the node and its occupied predecessor have finite birth stages. -/
theorem PredecessorClosed.omegaLimit
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    {initial : S.State} (run : S.OmegaSequence initial)
    (hstages : ∀ stage,
      PredecessorClosed tileOf predecessorDirection (run.state stage).1) :
    PredecessorClosed tileOf predecessorDirection (run.limitRaw S) := by
  intro position role hvalue
  rcases (run.limitRaw_eq_some_iff S position (tileOf role)).mp hvalue with
    ⟨stage, hstage⟩
  have hpredecessor := hstages stage position role hstage
  cases hsource : (run.state stage).1
      (Position.translate (predecessorDirection role).step position) with
  | none => exact absurd hsource hpredecessor
  | some tile =>
      have hlimit := run.stage_le_limitRaw S stage _ tile hsource
      rw [hlimit]
      simp

/-- Seed predecessor closure plus the finite orientation classifier holds in
every finite- or omega-produced assembly. -/
theorem predecessorClosed_of_producible
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    (hseed : PredecessorClosed tileOf predecessorDirection S.seedState.1)
    {assembly : S.State}
    (hproducible : S.Produces S.seedState assembly) :
    PredecessorClosed tileOf predecessorDirection assembly.1 := by
  rcases hproducible with hfinite | homega
  · exact hseed.finiteProduces S tileOf predecessorDirection
      horiented hfinite
  · rcases homega with ⟨run, hresult⟩
    subst assembly
    apply PredecessorClosed.omegaLimit S tileOf predecessorDirection run
    intro stage
    exact hseed.finiteProduces S tileOf predecessorDirection horiented
      (omega_stage_finiteProduces S run stage)

end Tile.ATAM.System



end

-- source: Tile.Blocks.BlockLocality
section

set_option autoImplicit false

namespace Tile.Blocks

open ATAM

/-- The raw `after` assembly of a real `OneStepEvent` is literally the raw
`before` assembly with the event's advertised cell placed.

This is only an adapter to the existing `OneStepEvent.after_eq` and
`System.attachState_val`; no second event notion is introduced. -/
theorem event_after_raw_eq_place
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (event : System.OneStepEvent S before after) :
    after.1 = before.1.place event.position event.tile := by
  have hraw :
      after.1 =
        (S.attachState before event.position event.tile event.canAttach).1 :=
    congrArg (fun state : S.State => state.1) event.after_eq
  calc
    after.1 =
        (S.attachState before event.position event.tile event.canAttach).1 :=
      hraw
    _ = before.1.place event.position event.tile :=
      S.attachState_val before event.position event.tile event.canAttach

end Tile.Blocks



end

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

end PlatformTileIndex

end Simulation

end Tile



end

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- In a list whose images under `f` are pairwise distinct, searching for the
first element with a given image finds exactly the element that has it. -/
theorem find?_eq_of_mem_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (l : List α) (a : α), a ∈ l → (l.map f).Nodup →
      l.find? (fun e => decide (f e = f a)) = some a := by
  intro l
  induction l with
  | nil => intro a hmem _; exact absurd hmem (by simp)
  | cons head tail ih =>
      intro a hmem hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      by_cases hhead : f head = f a
      · rw [List.find?_cons_of_pos (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · exact absurd (List.mem_map.mpr ⟨a, htail, hhead.symm⟩) hnodup.1
      · rw [List.find?_cons_of_neg (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hhead
        · exact ih a htail hnodup.2

/-- Occupancy for a listed placement.  `decodeSeed` takes the *first* placement
whose position matches, so a listed placement is honoured exactly when no
earlier placement claims its cell.  Position `Nodup` is the usual way to supply
that, and it is what a seed manifest has to prove anyway. -/
theorem decodeSeed_eq_of_mem_of_nodup {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    (hmem : entry ∈ program.seed)
    (hnodup : (program.seed.map fun e => e.position (d := d)).Nodup) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed]
  rw [find?_eq_of_mem_of_nodup (fun e => e.position (d := d)) program.seed entry
    hmem hnodup]

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

end Tile.Construction.Family.SeedTdn12Runtime



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r :
    Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
        (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Seed
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Seed

open Tile.ATAM Tile.Geometry

/-- The normalized diagnostic generator has exactly the three source roles
admitted by `allows`. -/
theorem base_sound : Tile.Construction.Family.Seed.seedFamily.FaceLabelsIn allows := by
  intro i e l h
  unfold Tile.Construction.Family.Seed.seedFamily at i h
  change GlueLift.liftTile Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.rawFamily.gen i) e = some l at h
  rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
  · exact Or.inl ⟨parent, mask, h⟩
  · exact Or.inr (Or.inl ⟨parent, mask, tag, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mask, h⟩))

/-- Each appended TDN root is generated by `rootAtLaunch`, and its face
labels satisfy the fourth source clause. -/
theorem tdn_sound : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.FaceLabelsIn allows := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2) := by
    have hm := i.property
    change i.val ∈ [Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2),
          Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2)].toFinset at hm
    simpa only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] using hm
  change i.val e = some l at h
  rcases hi with hi | hi | hi | hi
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by simpa [hi] using h⟩)))

  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by simpa [hi] using h⟩)))

/-- The installed inventory's SEED entry is the union of the structural
diagnostic family and the four structural TDN roots. -/
theorem installed_sound :
    (Tile.Construction.Labels.Inventory.r5Inventory.family .seed).FaceLabelsIn allows := by
  change Tile.Construction.Family.SeedFrozenRoots.seedFamily.FaceLabelsIn allows
  intro i e l h
  change (Tile.Construction.Family.Seed.seedFamily.union
      Tile.Construction.Family.SeedFrozenRoots.tdnRoots).gen i e = some l at h
  cases i with
  | inl i => exact base_sound i e l h
  | inr i => exact tdn_sound i e l h

end Tile.Construction.Labels.LabelOwnershipR1Seed



end

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
          tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

end Tile.Construction.Platform.TileNumbering



end

end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Seed.MacroSeedLane
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedLane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.Columns (Entry Templates seedManifest mem_seedManifest cellPos)

open Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk seedRel)

open Tile.Construction.Seed.LaneVacant (resCol resEnd ResCell NeighbourResidue)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem laneY_eq (n : ℕ) : laneY n = Tile.Construction.Model.Repr.halfScale n + 58 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 *
      Tile.Construction.Chain.RetentionHome.hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold Tile.Construction.Chain.RetentionHome.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n :=
  Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

variable {SL : Type} [DecidableEq SL]

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Witness (R5CodeData)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedLane



end

-- source: Tile.Construction.Seed.MacroSeedProgram
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Seed.MacroSeedDecode (placeR5 SeedCentreCensus)

open Tile.Construction.Seed.MacroSeedCensus (seedRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_bounds)

open Tile.Construction.Seed.MacroSeedLane

open Tile.Construction.Model.ServiceInstallLayout (slice)

theorem position_posCode (p : Position 3) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position 3 = p := by
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedProgram



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest mem_seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode position_posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = Tile.Construction.Model.Repr.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [Tile.Construction.Seed.MacroSeedCensus.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    Tile.Construction.Seed.Columns.seedManifest_position_nodup branchTemplates_checks (resOrigin n)
        w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := Tile.Construction.Seed.Columns.colTemplate_lo branchTemplates_checks w
        (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [Tile.Construction.Seed.MacroSeedCensus.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

end Platform

theorem rotateDirection_zero (d : Direction 3) : QuarterTurn.zero.rotateDirection d = d := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> rfl

theorem rotateTile_zero {α : Type} (t : TileType 3 α) : rotateTile .zero t = t := by
  funext d
  simp only [rotateTile]
  rw [show QuarterTurn.zero.inverse = .zero from rfl, rotateDirection_zero]

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := by
  simp only [r5ValidProgram, r5Program, r5SeedList, List.map_cons]

/-- Every emitted tile is a platform tile, from the key-level stock hypotheses. -/
theorem fullM_tiles
    (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet) :
    ∀ c ∈ fullM ι n y₀ mask words, c.tile ∈ platform.tileSet := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    change mapTile _ (rotateTile .zero c0.tile) ∈ _
    rw [rotateTile_zero]
    apply hstockC
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · simp [centreTiles]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
      unfold trunkT
      split <;> simp [centreTiles]
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      apply hstockS k hm
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · left
        rcases List.mem_append.mp hc0 with hc0 | hc0
        · rcases List.mem_append.mp hc0 with hc0 | hc0
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [northCell, northT]; split <;> simp [laneTiles]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [westCell, westT]; split <;> simp [laneTiles]
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
          simp [riserCell, laneTiles]
      · right
        obtain ⟨i, -, e, he, rfl⟩ := mem_seedManifest.mp hc0
        exact Tile.Construction.Seed.Columns.tile_mem_tileSet he
    · rw [if_neg hm] at hk; simp at hk

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

theorem raw_fullM_placed {r : Position 3} (hr : r ∈ centreRel :: seedRelM n words mask) :
    ∃ t, (fullM ι n y₀ mask words).raw (placeR5 n y₀ r) = some t ∧ t ∈ platform.tileSet := by
  have hp : placeR5 n y₀ r ∈ (fullM ι n y₀ mask words).map SeedCell.position := by
    rw [fullM_pos]; exact List.mem_map_of_mem hr
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp
  refine ⟨c.tile, ?_, fullM_tiles hstockC hstockS c hc⟩
  rw [← hcp]
  exact Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

/-- **The decoded program seed is the emitted manifest.** -/
theorem decodeSeed_eq_raw (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).decodeSeed index =
      (fullM ι n y₀ mask words).raw := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hpos : prog.seed.map (fun e => e.position 3) =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
    rw [hseed, List.map_map]
    exact List.map_congr_left (fun r _ => position_posCode _ _)
  have hnd : (prog.seed.map fun e => e.position 3).Nodup := by
    rw [hpos]; exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  funext p
  by_cases hp : p ∈ (fullM ι n y₀ mask words).map SeedCell.position
  · rw [fullM_pos] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    have hmem : (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
        SeedPlacementCode) ∈ prog.seed := by
      rw [hseed]; exact List.mem_map_of_mem hr
    have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (index := index) hmem hnd
    rw [position_posCode] at h
    rw [h, ht]
    congr 1
    have hid : r5Tid index ι n y₀ mask words r = (index.idOf t htm : ℕ) := by
      unfold r5Tid; rw [ht, tidOf_some index htm]
    rw [hid, index.decodeTileId_of_lt (index.idOf t htm).isLt]
    simp
  · rw [Manifest.raw_apply_none_of_not_mem_position _ _ hp]
    cases hdec : prog.decodeSeed index p with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hep, -⟩ := ProgramData.decodeSeed_eq_some hdec
        apply hp
        rw [fullM_pos, ← hpos, ← hep]
        exact List.mem_map_of_mem hmem

end Program

end Tile.Construction.Seed.MacroSeedValid



end

-- source: Tile.Construction.Seed.ApexSeamSeedPreservation
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ApexSeamSeedPreservation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Every normalized raw SEED constructor avoids the terminal input. The kernel checks the
closed statement once over the 655 raw indices, the four frames and both parities. -/
theorem rawSeed_guide_ne (i : Tile.Construction.Family.Seed.rawFamily.Index)
    (j : Fin 4) (p : Bool) :
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.rawFamily.gen i) (guideFace j) ≠
      oldFork j p (guideFace j) := by
  revert i j p
  decide +kernel

/-- The four additional native TDN roots also have no terminal PROBE guide
input. This checks the actual root constructors, including both odd roots. -/
theorem nativeRoot_guide_ne (i : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.Index)
    (j : Fin 4) (p : Bool) :
    Tile.Construction.Family.SeedFrozenRoots.tdnRoots.gen i (guideFace j) ≠
        oldFork j p (guideFace j) := by
  fin_cases j <;> cases p <;> revert i <;> decide +kernel

/-- Every tile of the actual native SEED family differs from every terminal
fork on that fork's guide input face. The membership proof is decomposed into
source constructors; the full physical inventory is not evaluated. -/
theorem seed_guide_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) (j : Fin 4) (p : Bool) :
    t (guideFace j) ≠ oldFork j p (guideFace j) := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union] at ht
  rcases Finset.mem_union.mp ht with hbase | hroot
  · rw [Tile.Construction.Family.Seed.seedFamily_eq, Tile.Construction.Family.Family.stock_map]
      at hbase
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hbase
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact rawSeed_guide_ne i j p
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hroot
    exact nativeRoot_guide_ne i j p

/-- No native SEED tile is one of the six deleted physical keys. This is a
uniform stock fact; it has no target-code, mask, origin or reachability premise. -/
theorem seed_not_delete6 (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) : ¬ Delete6 t := by
  rintro ⟨s, p, _, he⟩
  exact seed_guide_ne t ht (s + 2) p (congrFun he (guideFace (s + 2)))

/-- Each native TDN.12/e role avoids the terminal PROBE guide input after
any macroseed frame. The finite check uses the source role datatype, not the
installed family or a generated inventory table. -/
theorem sourceImage_guide_ne (k : Fin 4) (r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole)
    (j : Fin 4) (p : Bool) :
    Tile.Construction.Seed.OddRuntimeTransport.sourceImage k
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r)
        (guideFace j) ≠ oldFork j p (guideFace j) := by
  revert k r j p
  decide +kernel

/-- Every native runtime role in every macroseed frame survives Delete6.
The quantifier includes station, bridge, guide, fork and sheared-route roles. -/
theorem sourceImage_not_delete6 (k : Fin 4)
    (r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    ¬ Delete6 (Tile.Construction.Seed.OddRuntimeTransport.sourceImage k
      (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r)) := by
  rintro ⟨s, p, _, he⟩
  exact sourceImage_guide_ne k r (s + 2) p (congrFun he (guideFace (s + 2)))

end Tile.Construction.Seed.ApexSeamSeedPreservation



end

-- source: Tile.Construction.Seed.AllFrameStockTransport
section

set_option autoImplicit false

namespace Tile.Construction.Seed.AllFrameStockTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile)

open Tile.Construction.Seed.OddRuntimeTransport (sourceImage)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The catalog/importer compatibility equation: branch `k`'s source image is the
standard frame image of the side `sideIdx k` it serves. -/
theorem seedRuntimeImage_eq_sourceImage (k : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Family.F0.seedRuntimeImage (Tile.Construction.Seed.MacroSeedLane.sideIdx k)
        u = sourceImage k u := by
  fin_cases k <;> rfl

/-- Runtime-only numeric labels acquire tag k without entering the private
SEED relabelling branch. The equality holds on all four frames. -/
theorem runtime_tile_sourceImage (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      sourceImage k (mapTile labelName t) := by
  funext d
  simp only [sourceImage, mapTile, rotateTile, GlueLift.liftTile_apply,
    Option.map_map]
  cases he : t ((qt k).inverse.rotateDirection d) with
  | none => rfl
  | some a =>
    have ha := hr _ a he
    simp [runtimeLabel, sideLabel, Nat.not_lt.mpr ha]

/-- Every transformed source role has its installed F owner, frame `sideIdx k`, on
every side.  This consumes the explicit source-role index inclusion, not a carried stock
premise. -/
theorem odd_sourceImage_mem_inventory (k : Fin 4)
    (r : SourceRole) : sourceImage k (sourceTile r) ∈ r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.f (Tile.Construction.Seed.MacroSeedLane.sideIdx k), ?_⟩
  change sourceImage k (sourceTile r) ∈
    (Tile.Construction.Family.F0.family (Tile.Construction.Seed.MacroSeedLane.sideIdx k)).stock
  rw [← seedRuntimeImage_eq_sourceImage]
  exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- The exact native source witness supplies all-frame runtime stock. -/
theorem runtime_sourceRole_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) (r : SourceRole)
    (hrole : mapTile labelName t = sourceTile r) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rw [runtime_tile_sourceImage k t hr, hrole]
  exact odd_sourceImage_mem_inventory k r

/-- The original source classification gives old-catalog membership on every
side. Keep this witness independent of the repaired platform. -/
theorem sideKey_mem_old_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact seed_mem_inventory hs
  · exact runtime_sourceRole_stock k t hr r hrole

/-- Actual seed and runtime source roles exclude all six removed P5 keys,
without restricting the productive mask or the macroseed frame. -/
theorem sideKey_not_delete6 (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact Tile.Construction.Seed.ApexSeamSeedPreservation.seed_not_delete6 _ hs
  · rw [runtime_tile_sourceImage k t hr, hrole]
    exact Tile.Construction.Seed.ApexSeamSeedPreservation.sourceImage_not_delete6 k r

/-- All SideKeys remain installed after the physical six-key replacement.
Their old source witness and unconditional key exclusion supply the transfer. -/
theorem sideKey_uses_platform (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _
    (sideKey_mem_old_stock k t ht) (sideKey_not_delete6 k t ht)

/-- The exact hstockS interface of codeDataOfSeed at the installed runtime
label map; instantiate mask with the actual input.mask hcode. -/
theorem productiveSideKey_uses_platform (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  intro k _ t ht
  exact sideKey_uses_platform k t ht

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory

end Tile.Construction.Seed.AllFrameStockTransport



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest mem_seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile raw_eq_some_mem)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- **The native simulator's seed is the emitted manifest** (`decodeSeed_eq_raw`), with
the stock hypotheses supplied by the installed all-code bridges. -/
theorem native_seed_eq (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
        decoder).simulator.seed
      = (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length
          (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words
              hcode)).raw := by
  change (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
      Tile.Construction.Seed.Inventory.runtimeLabel
      code.tiles.length (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).decodeSeed
        Tile.Construction.Platform.TileNumbering.tileIndex = _
  exact decodeSeed_eq_raw ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
      hseed).words_length hcode)
    ((Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    ((Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_stock_iff_generator
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    scalePred decoder

end SeedEq

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- Reading a generator tile: the face value is one of its six entries, the sixth only on
`+z`. -/
theorem tile_face (f : Fin 6 → GluePort String) (d : Direction 3) (a : String)
    (h : Tile.Construction.Family.Seed.tile f d = some a) :
    ∃ k : Fin 6, f k = some a ∧ (k.val = 5 → d = Tile.Construction.Seed.Closure.up) := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h with h0 h1 h2 h3 h4
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨2, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨3, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨4, h, fun h' => absurd h' (by decide)⟩
  · refine ⟨5, h, fun _ => ?_⟩
    rcases d with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, Tile.Construction.Seed.Closure.up]

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

/-- Two replacements whose patterns cannot start inside a separating literal
keep it as the stem. -/
theorem lit_two_replace (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : Sep L) :
    Stem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

/-- The side rename keeps a separating stem on every CBP-native entry. -/
theorem cbp_sideSpell_stem (d : Fin 4) (x : String) (hx : CBPNative x) :
    Stem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

/-- The invalid-code fallback keeps its `~` stem under the side rename. -/
theorem cbp_invalid_stem (d : Fin 4) (n : Nat) :
    Stem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- Station branch: under the codebook certificate, every source CBP station
spelling has a separating stem, for every side and every structured label. -/
theorem cbp_spell_stem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    Stem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_stem d l.2.1
  | some x => exact cbp_sideSpell_stem d x (cbp_native_class hcb l.1 l.2 x h)

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A stemmed label is not in the BF namespace.** -/
theorem Stem.not_BFNs {ℓ : String} (h : Stem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  have hp : p.toList <+: (p ++ rest).toList := by
    rw [String.toList_append]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hb with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem FaceB.noBF {F : Tile.Construction.Family.Family String} (h : FaceB F) : NoBF F :=
  fun i e l hl => (h i e l hl).not_BFNs

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

theorem seed_launch_stem : Stem Tile.Construction.Family.Seed.launch := by
  unfold Tile.Construction.Family.Seed.launch; exact Stem.lit (by decide)

theorem tdnLaunch_stem : Stem Tile.Construction.Family.SeedFrozenRoots.tdnLaunch := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnLaunch; exact Stem.lit (by decide)

theorem normalize_stem {s : String} (h : Stem s) :
    Stem (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact seed_launch_stem
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact h

theorem bond_stem (k : Nat) (a : String) (h : Tile.Construction.Family.Seed.bond k = some a) :
    Stem a := by
  simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at h
  subst h
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem rawLaunch_stem (t : Fin 5) : Stem (Tile.Construction.Family.Seed.rawLaunch t) := by
  unfold Tile.Construction.Family.Seed.rawLaunch
  exact seed_launch_stem.append _

theorem tile_stem (f : Fin 6 → GluePort String) (hf : ∀ k a, f k = some a → Stem a)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.Seed.tile f d = some a) :
        Stem a := by
  obtain ⟨k, hk, -⟩ := Tile.Construction.Seed.RootedNative.tile_face f d a h
  exact hf k a hk

theorem rootAtLaunch_stem (p : Fin 5) (m : Fin 16) (launch : String) (hl : Stem launch)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m
        launch d = some a) :
    Stem a := by
  unfold Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch at h
  refine tile_stem _ ?_ _ _ h
  intro k b hb
  try dsimp only at hb
  split_ifs at hb
  all_goals first | exact bond_stem _ _ hb | (cases hb; exact hl) | cases hb

/-- **SEED: no BF-namespace label on any face.** -/
theorem seed_faceB : FaceB (r5Inventory.family .seed) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l h with
    ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.node at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.root at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | (cases hb; exact rawLaunch_stem _) | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.centre at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ tdnLaunch_stem _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Take.LastClosed
section

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

theorem storeLabel_head (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold Tile.Construction.Labels.SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName)
    (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF d (Tile.Construction.Frames.Frozen.label j
        (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ Tile.Construction.Frames.Frozen.suffix j, ?_⟩
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR]
  simp only [storeHead, Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc]

end Tile.Construction.Take.LastClosed



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Existing source centre membership in U5, retained as the physical
comparison reference for re-indexing. -/
theorem old_centre_stock (mask : Fin 4 → Bool) :
    ∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet :=
  (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input mask).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC mask)

theorem decodeSeed_eq_raw (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (fullM runtimeLabel n y₀ mask words).raw := by
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.Platform.platform)
    (index := Tile.Construction.Platform.Platform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder

/-- Numeric ids may change; decoding the old and new emitted programs
still gives exactly the same physical seed at every lattice cell. -/
theorem decodeSeed_eq_old (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
          runtimeLabel n y₀ mask words).decodeSeed
        Tile.Construction.Platform.TileNumbering.tileIndex := by
  rw [decodeSeed_eq_raw scalePred decoder n y₀ mask words hlen]
  symm
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.TileNumbering.platform)
    (index := Tile.Construction.Platform.TileNumbering.tileIndex) (ι := runtimeLabel) (n := n)
        (y₀ := y₀)
    (mask := mask) (words := words) hlen (old_centre_stock mask)
    (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_uses_platform mask) scalePred
        decoder

end Tile.Construction.Seed.Seed



end

-- source: Tile.Construction.Labels.LabelHead
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

/-- A framed store label is in the BF namespace. -/
theorem storeLabel_BFNs (i : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.BFNs (Tile.Construction.Frames.Frozen.label j
        (storeLabel i p bp s t)) :=
  (Tile.Construction.Take.LastClosed.storeLabel_digit i p bp s t j).BFNs

/-- **A label that is not the SEED centre bond.** -/
theorem NS.ne_seed {l : String} (h : NS l) : l ≠ "SEED:zm" := by
  obtain ⟨p, rest, ⟨hne, hS, -, -⟩, rfl⟩ := h
  intro he
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
  have hl := congrArg String.toList he
  rw [String.toList_append, hc] at hl
  have h1 : c = 'S' := by
    have := congrArg List.head? hl
    simpa using this
  apply hS
  rw [hc, h1]
  rfl

/-- The source SEED centre carries `SEED:zm` on `-z`. -/
theorem sourceCentre_zm :
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre Tile.Checker.TreeStock.zm =
        some "SEED:zm" := by
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre
  rw [GlueLift.liftTile_apply]
  have h : Tile.Construction.Family.Seed.centre 15 Tile.Checker.TreeStock.zm =
      some ("SEED:" ++ "zm") := by
    unfold Tile.Construction.Family.Seed.centre Tile.Construction.Family.Seed.tile
    simp only [Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp]
    decide
  rw [h]
  decide

end Tile.Construction.Labels.LabelHead



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Select.SeedFree
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeedFree

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.SelExhaustion (DigitBF)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.Construction.Seed.MacroSeedValid (fullM centreTiles SideKey)

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

theorem sideKey_seedF (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    mapTile (Tile.Construction.Seed.Inventory.runtimeLabel ∘
        Tile.Construction.Seed.MacroSeedValid.sideLabel k)
      (rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈ seedFStock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
      hs | ⟨hr, r, hrole⟩
  · exact Finset.mem_union_left _ hs
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨sideIdx k, Finset.mem_univ _, ?_⟩
    change _ ∈ (Tile.Construction.Family.F0.family (sideIdx k)).stock
    rw [Tile.Construction.Seed.AllFrameStockTransport.runtime_tile_sourceImage k t hr, hrole,
      ← Tile.Construction.Seed.AllFrameStockTransport.seedRuntimeImage_eq_sourceImage]
    exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- **Every native seed tile is a SEED or an F tile.** -/
theorem seed_tile_family (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    {q : Position 3} {τ : TileType 3 (GluePort String)}
    (h : (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
        decoder).simulator.seed
      q = some τ) : τ ∈ seedFStock := by
  rw [Tile.Construction.Seed.RootedNative.native_seed_eq] at h
  obtain ⟨c, hc, -, rfl⟩ := Tile.Construction.Seed.MacroSeedGlue.raw_eq_some_mem h
  exact Tile.Construction.Seed.MacroSeedValid.fullM_tiles (platform := seedFPlatform)
    (fun t ht => Finset.mem_union_left _
      (Tile.Construction.Seed.AllCodeSeedStockCentre.centre_seed_stock _ t ht))
    (fun k _ t ht => sideKey_seedF k t ht) c hc

/-- SEED and F tiles carry no BF-namespace face. -/
theorem seedF_no_bf {τ : TileType 3 (GluePort String)} (hτ : τ ∈ seedFStock) (e : Direction 3)
    (ℓ : String) (h : τ e = some ℓ) : ¬ Tile.Construction.Labels.BFNamespaceCensus.BFNs ℓ := by
  rcases Finset.mem_union.mp hτ with hs | hf
  · obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
    exact Tile.Construction.Labels.BFNamespaceCensus.seed_faceB.noBF idx e ℓ h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hj
    exact (Tile.Construction.Labels.BFNamespaceCensus.f_faceB j).noBF idx e ℓ h

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4)

end Tile.Construction.Select.SeedFree



end

-- source: Tile.Construction.Passes.Cbp.Static45
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Static45

theorem cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced

end Tile.Construction.Passes.Cbp.Static45



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

/-- Physical seed equality does not assert equality of indices, ids or systems. -/
theorem simulator_seed_eq_native :
    (simulator code hcode hseed scalePred decoder).seed =
      (Tile.Construction.Take.LastNative.ND code hcode hseed scalePred decoder).simulator.seed := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  change (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.Platform.tileIndex =
    (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
        Tile.Construction.Seed.Inventory.runtimeLabel
      code.tiles.length input.origin (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.TileNumbering.tileIndex
  exact Tile.Construction.Seed.Seed.decodeSeed_eq_old scalePred decoder code.tiles.length
      input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

/-- The fixed certificate's all-stock clause is the existing PNI predicate
on S*, with the exact same carrier and whole-fibre predecessor relation. -/
theorem Valid.identified {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourIdentified (Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 [])
      (@tileOf certificate) (@pred certificate) (@Prev certificate) := by
  intro role neighbour direction hstock hpositive
  have hstock' : neighbour ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    rw [← Tile.Construction.Platform.Construction.simulator_stock code hcode hseed 0 []]
    exact hstock
  rw [Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []] at hpositive
  exact valid.contact role neighbour direction hstock' hpositive

/-- Forget matching while preserving the fixed all-role orientation. -/
theorem Valid.oriented {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourOriented (Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 [])
      (@tileOf certificate) (@pred certificate) := by
  intro role neighbour direction hstock hpositive
  rcases valid.identified code hcode hseed role neighbour direction hstock hpositive with
    ⟨hpred,_⟩ | hchild
  · exact Or.inl hpred
  · exact Or.inr hchild

/-- The initial base is occupancy, for every alias, including the actual
seed root. This theorem does not assert initially matching glues. -/
theorem Valid.seed_closed {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate)
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState.val := by
  rw [seedState_raw]
  intro position role hvalue
  have occupied : InitiallyOccupied certificate code hcode hseed position role := by
    by_cases hroot : position = initialRoot code hseed
    · exact valid.root_base code hcode htemp hseed position role hroot hvalue
    · exact valid.other_base code hcode htemp hseed position role hroot hvalue
  obtain ⟨neighbour,hneighbour⟩ := occupied
  change (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
    (nbr position (pred role)) ≠ none
  rw [hneighbour]
  exact Option.some_ne_none neighbour

/-- Every finite prefix has the weak occupied-predecessor invariant. -/
theorem Valid.finite_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).State}
    (history : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0
        []).FiniteProduces
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.PredecessorClosed.finiteProduces _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

/-- The existing finite/omega production API supplies the same weak
invariant without a new scheduler or an omega concatenation. -/
theorem Valid.produces_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).State}
    (history : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).Produces
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.predecessorClosed_of_producible _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Every direction is one of the six enumerated faces. -/
theorem direction_surj (e : Direction 3) : ∃ k : Fin 6, Tile.Construction.Family.Seed.direction k =
    e := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- A stock tile with one glued face is in the certificate domain. -/
theorem mem_nonblankStock (t : TileType 3 (GluePort String))
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
        (e : Direction 3) (l : String)
    (he : t e = some l) : t ∈ nonblankStock := by
  unfold nonblankStock
  refine Finset.mem_filter.mpr ⟨ht, ?_⟩
  obtain ⟨k, hk⟩ := direction_surj e
  unfold nonblank
  refine List.any_eq_true.mpr ⟨k, List.mem_finRange k, ?_⟩
  rw [hk, he]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **The chosen raw parent is present in the finite past of the child.** -/
theorem past_parent_present (raw : RawSkeleton history) (child : history.NonseedOccurrence)
    (past : history.FinitePast child) :
    past.state.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hbound := (raw.parent child).atom.bound
  have hearlier := (raw.parent child).atom.earlier
  generalize (raw.parent child).atom.ref = ref at hbound hearlier
  generalize (raw.parent child).atom.position = position at hbound ⊢
  generalize (raw.parent child).atom.tile = tile at hbound ⊢
  obtain ⟨state, prun⟩ := past
  change state.1 position = some tile
  cases ref with
  | seed q =>
    obtain ⟨rfl, hq⟩ := hbound
    exact prun.isSubconfiguration (simulator code hcode hseed) q tile hq
  | birth n =>
    change history.lookup n = some (position, tile) at hbound
    change n < history.rank child at hearlier
    cases history with
    | finite placements run =>
      change Fin placements.length at child
      change placements[n]?.map (fun pl => (pl.position, pl.tile)) = some (position, tile)
        at hbound
      change n < child.val at hearlier
      obtain ⟨pl, hpl, hpt⟩ := Option.map_eq_some_iff.mp hbound
      have h' : (placements.take child.val)[n]? = some pl := by
        rw [List.getElem?_take_of_lt hearlier]; exact hpl
      have hmem : pl ∈ placements.take child.val := List.mem_of_getElem? h'
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      simp only [Prod.mk.injEq] at hpt
      rw [← hpt.1, ← hpt.2]
      exact this
    | omega source trace finish_eq =>
      change Nat at child
      change some ((trace.placement n).position, (trace.placement n).tile) = some (position, tile)
        at hbound
      change n < child at hearlier
      simp only [Option.some.injEq, Prod.mk.injEq] at hbound
      have hmem : trace.placement n ∈ trace.prefixPlacements child := by
        unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
        exact List.mem_ofFn.mpr ⟨⟨n, hearlier⟩, rfl⟩
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      rw [← hbound.1, ← hbound.2]
      exact this

variable (htemp : code.temperature = 1)

include htemp

/-- **The raw parent lies across the predecessor face of every certificate role of the
child's tile.** -/
theorem parent_direction {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (child : history.NonseedOccurrence) (r : Role certificate)
    (hr : tileOf r = (history.placement child).tile) :
    (raw.parent child).direction = pred r := by
  obtain ⟨past⟩ := history.finitePast_nonempty child
  have closed := valid.finite_occupied code hcode htemp hseed
    (past.run.toFiniteProduces (simulator code hcode hseed))
  have hval := past_parent_present raw child past
  have hstock : (raw.parent child).atom.tile ∈ (simulator code hcode hseed).tileSet :=
    past.state.property.1 _ _ hval
  have hpos : 0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
      (tileOf r) (raw.parent child).atom.tile (raw.parent child).direction := by
    rw [hr]; exact (raw.parent child).positive
  rcases valid.identified code hcode hseed r _ _ hstock hpos with
    ⟨hpred, _⟩ | ⟨c', htile, hchild⟩
  · exact hpred
  · exfalso
    have hvalue : past.state.1 (raw.parent child).atom.position = some (tileOf c') := by
      rw [← htile]; exact hval
    have hback := closed _ c' hvalue
    have hadj : (raw.parent child).atom.position =
        nbr (history.placement child).position (raw.parent child).direction :=
      (raw.parent child).adjacent.symm
    change past.state.1 (nbr (raw.parent child).atom.position (pred c')) ≠ none at hback
    rw [← hchild, hadj, nbr_nbr_opposite] at hback
    exact hback (past_canAttach child past).2.1

/-- **A present occurrence has its raw parent present**, in every predecessor-closed
substate of the final assembly. -/
theorem parent_present {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hclosed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) st.1)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (child : history.NonseedOccurrence)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hstock := history.placement_mem child
  obtain ⟨l, hl, -, -⟩ := (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue
      ((history.placement child).tile (raw.parent child).direction)
      ((raw.parent child).atom.tile (raw.parent child).direction.opposite)).mp (by
    have h := (raw.parent child).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue] at h
    exact h)
  have hmem := mem_nonblankStock _ hstock _ l hl
  obtain ⟨δ, hδ⟩ := valid.coverage ⟨_, hmem⟩
  let r : Role certificate := ⟨⟨_, hmem⟩, ⟨δ, hδ⟩⟩
  have hdir := parent_direction htemp valid raw child r rfl
  have h := hclosed _ r hchild
  change st.1 (nbr (history.placement child).position (pred r)) ≠ none at h
  rw [← hdir] at h
  have hadj : nbr (history.placement child).position (raw.parent child).direction =
      (raw.parent child).atom.position := (raw.parent child).adjacent
  rw [hadj] at h
  obtain ⟨past⟩ := history.finitePast_nonempty child
  have hfin := past_sub child past _ _ (past_parent_present raw child past)
  cases hst : st.1 (raw.parent child).atom.position with
  | none => exact absurd hst h
  | some t =>
    have := hsub _ _ hst
    rw [hfin] at this
    rw [Option.some.inj this]

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

/-- **Every raw ancestor of a present occurrence is present**, in every
predecessor-closed substate of the final assembly. -/
theorem ancestor_present {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hclosed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) st.1)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    {ancestor child : history.NonseedOccurrence}
    (hanc : Relation.ReflTransGen (ParentOf raw) ancestor child)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (history.placement ancestor).position = some (history.placement ancestor).tile := by
  induction hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hchild
  | head hpc _ ih =>
    have h := parent_present htemp valid raw st hclosed hsub _ ih
    obtain ⟨hp, ht⟩ := parentOf_node raw hpc
    rw [hp, ht] at h
    exact h

/-- **In every producible substate of the final assembly**, e.g. the BEFORE state of a
one-step event into it, every raw ancestor of a present occurrence is present. -/
theorem ancestor_present_producible {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    {ancestor child : history.NonseedOccurrence}
    (hanc : Relation.ReflTransGen (ParentOf raw) ancestor child)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (history.placement ancestor).position = some (history.placement ancestor).tile :=
  ancestor_present htemp valid raw st (valid.produces_occupied code hcode htemp hseed hst) hsub
    hanc hchild

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

theorem NSTile.ne_sourceCentre {t : TileType 3 (GluePort String)} (h : NSTile t) :
    t ≠ Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  intro he
  have hz : t Tile.Checker.TreeStock.zm = some "SEED:zm" := by
    rw [he]; exact sourceCentre_zm
  exact (h _ _ hz).ne_seed rfl

theorem nsTile_cbp (side : Fin 4) (odd : Bool) (t : PTile) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          t)) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (Tile.Construction.Seed.RootedNative.cbp_spell_stem
      Tile.Construction.Passes.Cbp.Static45.cbp side (odd, a)).append _

end Tile.Construction.Passes.Cbp.TakeExclusion



end

-- source: Tile.Construction.Take.Classification
section

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem exit_extra_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.extraMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.extraMoves, List.mem_singleton] at hm
  subst hm
  exact ⟨nsTile_cbp _ _ _, fun i k => head_not_takePrime _ _ _ i k⟩

theorem exit_return_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.returnMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.returnMoves, List.mem_map] at hm
  obtain ⟨x, -, rfl⟩ := hm
  exact ⟨nsTile_keyed _ _ _ _, fun i k => keyed_not_takePrime _ _ _ _ i k⟩

theorem selectReturn_excl (role : SelectReturnRole) : Excl role.tile := by
  have hm : role.localMove ∈ role.moves := List.get_mem _ _
  unfold SelectReturnRole.tile
  unfold SelectReturnRole.moves at hm
  split at hm
  · exact exit_extra_excl role.exit hm
  · exact exit_return_excl role.exit hm

/-- **No registered source tile is the SEED centre.** -/
theorem source_nsTile {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (src : AuthSource code hcode hseed) : NSTile src.move.2 := by
  cases src with
  | receiver context role => exact (receiver_excl hcode hseed context role).1
  | selectStation role choice => exact nsTile_cbp _ _ _
  | selectReturn role choice => exact (selectReturn_excl role).1
  | dispatch role => exact (dispatch_excl role.source role.localMove (List.getElem_mem _)).1
  | outgoing role =>
      exact (outgoing_excl role.frame.turn role.source role.localMove (List.getElem_mem _)).1

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The tile of every nonseed occurrence of an authenticated history is not the SEED centre. -/
theorem occurrence_ne_sourceCentre {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence) :
    (history.placement child).tile ≠
        Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  have htile : (ancestry.registration child).source.move.2 = (history.placement child).tile :=
    congrArg Prod.snd (ancestry.registration child).node_eq
  rw [← htile]
  exact (source_nsTile _).ne_sourceCentre

/-- **(C) No seed-centre birth**, the exact statement consumed by first-decode legality. -/
theorem noSeedCentreBirth : Tile.Construction.Invariant.FirstDecodeLocal.NoSeedCentreBirth code
    hcode hseed := by
  intro finish history raw ancestry child
  change Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed
      (history.placement child).tile = none
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
  rw [if_neg (occurrence_ne_sourceCentre code hcode hseed ancestry child)]

/-- **(C) The native seed has no prime TAKE tile.** -/
theorem seedNoTakePrime : Tile.Construction.Invariant.FirstDecodeChronology.SeedNoTakePrime code
    hcode hseed := by
  intro p τ d k hτ hprime
  obtain ⟨s, u, -, hz⟩ := hprime
  rw [Tile.Construction.Platform.Construction.simulator_seed_eq_native code hcode hseed 0 []] at hτ
  have hmem := Tile.Construction.Select.SeedFree.seed_tile_family code hcode hseed 0 [] hτ
  exact Tile.Construction.Select.SeedFree.seedF_no_bf hmem _ _ hz
    (storeLabel_BFNs (Tile.Construction.Seed.MacroSeedLane.sideIdx d) .e true s u _)

end Tile.Construction.Take.Classification



end

-- source: Tile.Construction.Invariant.FirstDecodeReduced
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeReduced

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput Tile.Construction.Take.Auth

open Tile.Construction.Passes.Cbp.Adm0

/-- **The exact type of `I2Open.first_decode_legality`** from `TravelSourceEncoded` alone,
under the field's own static premises. -/
theorem first_decode_legality_of
    (hTravel : ∀ (certificate :
        Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      TravelSourceEncoded code hcode hseed) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x = some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed before after event
    hbefore history raw ancestry materials x tile h0 hx alpha _ hα
  exact first_decode_of_residuals code hcode hseed h1 valid
    (Tile.Construction.Take.Classification.takeClassification code hcode hseed)
    (Tile.Construction.Take.Classification.seedNoTakePrime code hcode hseed)
    (Tile.Construction.Take.Classification.noSeedCentreBirth code hcode hseed) event hbefore
        ancestry
    (hTravel certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed event hbefore
      history raw ancestry materials)
    x tile h0 hx alpha hα

end Tile.Construction.Invariant.FirstDecodeReduced



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An occurrence not at the event's position is present in the BEFORE state. -/
theorem present_before {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} (x : history.NonseedOccurrence)
    (hne : (history.placement x).position ≠ event.position) :
    before.1 (history.placement x).position = some (history.placement x).tile := by
  have h := history.nodeAtFinal x
  rw [Tile.Blocks.event_after_raw_eq_place event, Configuration.place_of_ne _ _ hne] at h
  exact h

/-- **The residual of `first_decode_legality`**
(`Tile.Construction.Invariant.FirstDecodeReduced.TravelSourceEncoded`) from the sender induction:
every receiver of the AFTER history fed by an earlier TRAVEL route has an encoded source whose exact
witness is already in the BEFORE state. -/
theorem travelSourceEncoded (F : ChainFacts code hcode hseed) (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate) :
    Tile.Construction.Invariant.FirstDecodeReduced.TravelSourceEncoded code hcode hseed := by
  intro before after event hbefore history raw ancestry _materials src context index hsrc _htravel
  have hinv := inv_all F ancestry src
  rw [hsrc] at hinv
  obtain ⟨head, hanc, ⟨col, idx, hhead, -, -⟩, dig, p, s, hp, hEnc, -, b, hb, w, hback⟩ := hinv
  refine ⟨p, s, hEnc, ?_⟩
  have hsub : Configuration.IsSubconfiguration before.1 after.1 := by
    intro q t h
    rw [Tile.Blocks.event_after_raw_eq_place event]
    by_cases hq : q = event.position
    · subst hq; rw [event.canAttach.2.1] at h; exact absurd h (by simp)
    · rw [Configuration.place_of_ne _ _ hq]; exact h
  -- a present occurrence below `src` of which `head` is an ancestor
  have hchild : ∃ child : history.NonseedOccurrence, Anc raw head child ∧
      before.1 (history.placement child).position = some (history.placement child).tile := by
    by_cases hne : (history.placement src).position = event.position
    · have hne' : head ≠ src := by
        intro heq
        rw [heq, hsrc] at hhead
        cases hhead
      rcases hanc.cases_tail with heq | ⟨c, hhc, hcs⟩
      · exact absurd heq.symm hne'
      · refine ⟨c, hhc, present_before event c ?_⟩
        intro hcpos
        have hadj := (raw.parent src).adjacent
        obtain ⟨hp', -⟩ := parentOf_node raw hcs
        rw [hp', hcpos, ← hne] at hadj
        have hstep : (raw.parent src).direction.step = 0 := by
          have := congrArg (fun q => q - (history.placement src).position) hadj
          simpa [Position.translate] using this
        exact Direction.step_ne_zero _ hstep
    · exact ⟨src, hanc, present_before event src hne⟩
  obtain ⟨child, hhc, hpres⟩ := hchild
  have hpres : ∀ cell ∈ w.cells, before.1 (cellPos b cell) ≠ none := by
    intro cell hcell
    rcases hback cell hcell with hseedc | ⟨a, hapos, haanc, -⟩
    · intro hnone
      cases hsc : (simulator code hcode hseed).seed (cellPos b cell) with
      | none => exact hseedc hsc
      | some τ =>
        have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore _ _ hsc
        rw [hnone] at this
        cases this
    · have := ancestor_present_producible htemp valid raw before hbefore hsub (haanc.trans hhc)
        hpres
      rw [hapos] at this
      rw [this]
      exact Option.some_ne_none _
  rw [← hb]
  exact (w.of_present before hsub hpres).represented_eq

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Chain.FactsOfEnvelope
section

set_option autoImplicit false

namespace Tile.Construction.Chain.FactsOfEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Transport.SenderPrime Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`TravelSourceEncoded`** from the envelope and the receiver geometry. -/
theorem travelSourceEncoded (hgeo : ReceiverGeometry code hcode hseed)
    (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate) :
    Tile.Construction.Invariant.FirstDecodeReduced.TravelSourceEncoded code hcode hseed :=
  Tile.Construction.Transport.SenderPrime.travelSourceEncoded (chainFacts hgeo) htemp valid

/-- **The exact type of `I2Open.first_decode_legality`** from the receiver geometry of the handoff
(every code), through `Tile.Construction.Invariant.FirstDecodeReduced.first_decode_legality_of`. -/
theorem first_decode_legality
    (hgeo : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1),
      ReceiverGeometry code hcode hseed) :
    ∀ (certificate : Certificate), Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x =
              some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile :=
  Tile.Construction.Invariant.FirstDecodeReduced.first_decode_legality_of
    (fun _certificate valid _ _ _ _ _ _ _ code hcode h1 hseed =>
      travelSourceEncoded (hgeo code hcode hseed) h1 valid)

end

end Tile.Construction.Chain.FactsOfEnvelope



end

-- source: Tile.Construction.Transport.ReceiverGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Transport.ReceiverGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Out.CarriedWord (outSide)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`I2Open.first_decode_legality`**, exact type, no premise. -/
theorem first_decode_legality_proof :
    ∀ (certificate : Certificate), Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x =
              some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile :=
  Tile.Construction.Chain.FactsOfEnvelope.first_decode_legality receiverGeometry

end Tile.Construction.Transport.ReceiverGeometry



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Transport in
open Tile.Construction.Transport.ReceiverGeometry in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingLegs in
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Fan.StructuralWord (chainId) in
open Tile.Construction.Passes.Out.CarriedWord (outSide) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid) in
theorem solution :
    ∀ (certificate : Certificate), Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x =
              some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile :=
  @Tile.Construction.Transport.ReceiverGeometry.first_decode_legality_proof
end
