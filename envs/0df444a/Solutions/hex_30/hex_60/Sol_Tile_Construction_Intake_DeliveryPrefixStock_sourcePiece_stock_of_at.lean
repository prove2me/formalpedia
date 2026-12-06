-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixStock.sourcePiece_stock_of_at
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:12:04.777554+00:00
-- url     : https://prove2.me/submissions/f462de49-f539-4471-ba13-5cfc00ae415d

import Definitions.hex_02.hex_7e.Def_Tile_Construction_Passes_Delay_NativeLaw
import Theorems.hex_46.hex_80.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_shearedRoute_eq
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Theorems.hex_5f.hex_75.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_eq
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Theorems.hex_f5.hex_89.Thm_Tile_Construction_Intake_DeliveryPrefixStock_tdmRoute_stock
import Theorems.hex_2b.hex_c7.Thm_Tile_Construction_Intake_DeliveryPrefixStock_tdmStation_stock
import Theorems.hex_7e.hex_80.Thm_Tile_Construction_Intake_DeliveryPrefixStock_travelStation_stock
import Theorems.hex_69.hex_a1.Thm_Tile_Construction_Intake_DeliveryPrefixStock_travelRoute_stock
import Theorems.hex_58.hex_a9.Thm_Tile_Construction_Intake_DeliveryPrefixStock_lft_mem_star
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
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

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

set_option backward.isDefEq.respectTransparency false in
theorem stock_product {Label' : Type} [DecidableEq Label'] (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.product P φ).stock = Finset.univ.biUnion fun a => F.stock.image (φ a) := by
  ext t
  simp only [stock, product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, i, h⟩ => ⟨a, F.gen i, ⟨i, rfl⟩, h⟩,
    fun ⟨a, s, ⟨i, hi⟩, hs⟩ => ⟨a, i, by rw [hi, hs]⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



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

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Passes.Tdn.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.Core

theorem guideFamily_stock :
    guideFamily.stock = Finset.univ.biUnion fun q : Params =>
      Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.stock.image
        (GlueLift.liftTile (guideRelabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (guideRelabel q) t)
    Tile.Construction.Passes.Tdm.GuideFamily.baseFamily

end Tile.Construction.Passes.Tdn.GuideFork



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

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem headCorners_shiftX (x d : Int) :
    headCorners (x + d) 0 = (headCorners x 0).map (shiftX d) := by
  simp [headCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem headPoints_shiftX (x d : Int) :
    headPoints (x + d) 0 = (headPoints x 0).map (shiftX d) := by
  unfold headPoints
  rw [headCorners_shiftX, polyline_shiftX]

theorem headPoints_length (x : Int) :
    (headPoints x 0).length = (headPoints (-1) 0).length := by
  have h := congrArg List.length (headPoints_shiftX (-1) (x + 1))
  simpa using h

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem headTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (headPoints x 0).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile μ p k
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile μ p k
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (-1) 0
      ⟨i.val, by simpa only [headPoints_length x] using i.isLt⟩ := by
  have hp := headPoints_shiftX (-1) (x + 1)
  have hx : (-1 : Int) + (x + 1) = x := by omega
  simp only [hx] at hp
  change serialTile (headPoints x 0) (x,8,5)
    (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
    (some (zp, Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k)) i = _
  have h := serialTile_shiftX (x + 1) (headPoints (-1) 0) (-1,8,5)
    (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
    (some (zp, Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k))
    ⟨i.val, by simpa only [headPoints_length x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

theorem role_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (r : Role (keyOf s)) :
    roleTile μ p (keyOf s) r ∈ routeFamily.stock := by
  simpa only [routeFamily] using
    (Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),r⟩)

theorem prefixPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ prefixPiece μ p (keyOf s) x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change prefixTile μ p (keyOf s) x 0 i ∈ routeFamily.stock
  rw [prefixTile_eq]
  exact role_mem μ p s hlive (.prefix _)

theorem lower_serial_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    lowerTile μ p (keyOf s) first 31 0 i ∈ routeFamily.stock := by
  cases first with
  | false => simpa only [roleTile] using
      role_mem μ p s hlive (.lowerMiddle hcont i)
  | true => simpa only [roleTile] using
      role_mem μ p s hlive (.lowerFirst hcont i)

theorem lowerPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ lowerPiece μ p (keyOf s) first x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change lowerTile μ p (keyOf s) first x 0 i ∈ routeFamily.stock
  rw [lowerTile_eq]
  exact lower_serial_mem μ p s hlive hcont first _

theorem westPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ westPiece μ p (keyOf s) x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  exact role_mem μ p s hlive (.west hcont i)

theorem headPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s)) x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) x 0 i ∈ _
  rw [headTile_eq]
  exact role_mem μ p s hlive (.head hcont _)

theorem segmentPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ segmentPiece μ p (keyOf s) first x 0) :
    a.2 ∈ routeFamily.stock := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hprefix | hlast
  rcases List.mem_append.mp hprefix with hlower | hwest
  · exact lowerPiece_mem μ p s hlive hcont first x a hlower
  · exact westPiece_mem μ p s hlive hcont x a hwest
  · simp only [List.mem_singleton] at hlast
    subst a
    exact role_mem μ p s hlive (.middleFork hcont)

theorem continuingPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (ox : Int) (n : Nat)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ continuingPiece μ p (keyOf s) ox 0 n) :
    a.2 ∈ routeFamily.stock := by
  unfold continuingPiece at ha
  rcases List.mem_append.mp ha with hprefix | hhead
  rcases List.mem_append.mp hprefix with hfirst | hsegments
  rcases List.mem_append.mp hfirst with htail | hfork
  · exact prefixPiece_mem μ p s hlive _ a htail
  · simp only [List.mem_singleton] at hfork
    subst a
    exact role_mem μ p s hlive (.tailFork hcont)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hsegments
    exact segmentPiece_mem μ p s hlive hcont
      (decide (i + 1 = n)) _ a hi
  · exact headPiece_mem μ p s hlive hcont _ a hhead

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Family.F0DelayTagged
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0DelayTagged

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Control

theorem stock_dlyTagged_image :
    dlyTagged.stock =
      Tile.Construction.Passes.Delay.Inventory.delayFamily.stock.image
        (Tile.ATAM.GlueLift.liftTile taggedSpell) := by
  exact Tile.Construction.Family.Family.stock_lift taggedSpell _

theorem mem_dlyTagged_iff (t : PhysicalTile 3 FGlue) :
    t ∈ dlyTagged.stock ↔
      ∃ s ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
        Tile.ATAM.GlueLift.liftTile taggedSpell s = t := by
  rw [stock_dlyTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0DelayTagged



end

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Decimal rendering followed by a nondigit delimiter preserves both the
numeric field and its suffix, with no bound or finite check on the number. -/
theorem nat_field_inj (sep : Char) (hsep : sep.isDigit = false)
    (m n : Nat) (s t : String)
    (h : toString m ++ String.singleton sep ++ s =
      toString n ++ String.singleton sep ++ t) : m = n ∧ s = t := by
  obtain ⟨hnum,htail⟩ := string_separator_inj sep _ _ _ _
    (nat_separator_absent m sep hsep) (nat_separator_absent n sep hsep) h
  exact ⟨Nat.repr_injective hnum, htail⟩

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- Fixed-width suffix fields, including mode suffixes, are equally recoverable. -/
theorem string_fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- A decimal prefix cannot begin with a nondigit constructor tag. -/
theorem nat_start_ne (n : Nat) (s t : String) (c : Char)
    (hc : c.isDigit = false) :
    toString n ++ s ≠ String.singleton c ++ t := by
  intro h
  have hp := congrArg (fun x : String => x.toList.takeWhile Char.isDigit) h
  have hd : ∀ d ∈ (toString n).toList, d.isDigit := by
    intro d hh
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hh)
  simp only [String.toList_append, String.toList_singleton,
    List.takeWhile_append_of_pos hd, List.singleton_append, List.takeWhile_cons,
    hc, Bool.false_eq_true, ↓reduceIte] at hp
  have he : (toString n).toList = [] := (List.append_eq_nil_iff.mp hp).1
  have hn : (toString n).toList ≠ [] := by simp
  exact hn he

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Passes.Delay.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e
      (.route μ p k port) t ht

end Tile.Construction.Passes.Delay.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.WestReceivers

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Construction.Passes.Delay.Inventory

end Tile.Construction.Passes.Delay.StructuralWestJoint



end

-- source: Tile.Construction.Passes.Lift.Lft1Shear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

/-- The stations of `b :: bs`: station `i` for `b`, then the run from the next state. -/
theorem stationRun_cons_fst (p : Parity) (s : State) (i : Nat) (b : Bool) (bs : List Bool) :
    (stationRun p s i (b :: bs)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) bs).1 := by
  simp only [stationRun]

end Tile.Construction.Passes.Lift.Lft1Shear



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

section Shear

variable (base : LL → String)

theorem crossedGlue_relabel (a : MoveL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellW base) a) up =
      spellW base (crossedGlueL a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueL, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (beforeBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (afterBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabel (a b : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellW base) a)
        (relabelMove (spellW base) b) (spellW base c) up =
      (bridgeMovesL a b c up).map (relabelMove (spellW base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesL, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileL, relabel]
  split_ifs <;> rfl

theorem shearGo_relabel : ∀ (L : List MoveL) (o sp : MoveL),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellW base) o)
        (relabelMove (spellW base) sp) (L.map (relabelMove (spellW base))) =
      (shearGoL o sp L).map (relabelMove (spellW base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesUpL o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesDownL o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellW base) cur) =
        relabelMove (spellW base) (shiftedL cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoL, hup, hdn,
        hsh,
      crossedGlue_relabel]
    split_ifs
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [shearGo_relabel rest cur]
      simp

/-- **The shear commutes with spelling**: shearing the spelled moves is
spelling the sheared local moves (crossed glues and bridge labels included). -/
theorem shearMoves_relabel (L : List MoveL) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellW base))) =
      (shearMovesL L).map (relabelMove (spellW base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesL]
    exact shearGo_relabel base rest first (shiftedL first)

end Shear

/-- **Mirror of the sheared station**: `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece
p s b` is the sheared local station of shape `(p, b, written s b)`, spelled in
context `(p, s, b)`. -/
theorem shearedStationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b =
      (stationL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece, stationPiece_eq, stationL]
  exact shearMoves_relabel (baseL p s b) _

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

end Tile.Construction.Family.F0Four



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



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

/-- Every original generator is installed in its family. -/
theorem base_stock_subset (j : Fin 4) : (baseFamily j).stock ⊆ (family j).stock :=
  Finset.Subset.refl _

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

theorem guideHead_prefix : ∀ p : Bool, (guideHead p).toList <+: (guideLabel p).toList := by
  decide +kernel

theorem GStem.lit {l : String} (h : GSep l) : GStem l := ⟨l, "", h, by simp⟩

theorem GStem.append {l : String} (h : GStem l) (x : String) : GStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem utf8Encode_data_toList (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  rw [List.utf8Encode, List.data_toByteArray, List.toList_toArray]

/-- **Transfer.** A successful ASCII decode of the UTF-8 bytes of `l` returns `l`. -/
theorem asciiDecode_flatMap :
    ∀ (l cs : List Char), asciiDecode (l.flatMap String.utf8EncodeChar) = some cs → l = cs
  | [], cs, h => by
      simp only [List.flatMap_nil, asciiDecode, Option.some.injEq] at h
      exact h
  | c :: l, cs, h => by
      rw [List.flatMap_cons] at h
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · simp only [List.cons_append, List.nil_append, asciiDecode] at h
        have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
          rw [UInt8.toNat_ofNat']
          omega
        rw [if_pos hlt] at h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [asciiDecode_flatMap l cs' hcs']
        have hn : (UInt8.ofNat c.val.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat', Char.toNat_val]
          rw [← Char.toNat_val]
          omega
        rw [hn, Char.ofNat_toNat]
      all_goals
        simp only [List.cons_append, asciiDecode] at h
        rw [if_neg (by rw [UInt8.toNat_ofNat']; omega)] at h
        cases h

theorem asciiDecode_toList (s : String) (cs : List Char)
    (h : asciiDecode s.toByteArray.data.toList = some cs) : s.toList = cs := by
  rw [← String.utf8Encode_toList, utf8Encode_data_toList] at h
  exact asciiDecode_flatMap _ _ h

theorem guideHead_false_toList : (guideHead false).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'e', ',', 'P'] := by decide +kernel

theorem guideHead_true_toList : (guideHead true).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'o', ',', 'P'] := by decide +kernel

theorem gsepB_spec (l : String) (h : gsepB l = true) : GSep l := by
  unfold gsepB at h
  split at h
  · rename_i cs hcs
    rw [← asciiDecode_toList l cs hcs] at h
    simp only [incomparable, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isPrefixOf_iff_prefix, Bool.eq_false_iff, ne_eq] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [guideHead_false_toList]; exact fun hp => h.1.2 (by simpa using hp)
    · rw [guideHead_false_toList]; exact fun hp => h.1.1 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.2 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.1 (by simpa using hp)
  · cases h

theorem GStem.litB {l : String} (h : gsepB l = true) : GStem l := GStem.lit (gsepB_spec l h)

/-- **Stemmed labels are guide-free**, in every pair of frames. -/
theorem GStem.guideFree {l : String} (hl : GStem l) : GuideFree l := by
  obtain ⟨h, rest, hsep, rfl⟩ := hl
  intro s j p heq
  have hlist := congrArg String.toList heq
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.append_assoc]
      at hlist
  have hh : h.toList <+: (guideLabel p).toList ++ (Tile.Construction.Frames.Frozen.suffix
      j).toList :=
    ⟨_, hlist⟩
  have hg : (guideHead p).toList <+: (guideLabel p).toList ++
      (Tile.Construction.Frames.Frozen.suffix j).toList :=
    (guideHead_prefix p).trans (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix hh hg with h' | h'
  · cases p
    · exact hsep.1.1 h'
    · exact hsep.2.1 h'
  · cases p
    · exact hsep.1.2 h'
    · exact hsep.2.2 h'

/-- Both guide labels end in `]`. -/
theorem guideLabel_last : ∀ p : Bool, (guideLabel p).toList.getLast? = some ']' := by
  decide +kernel

theorem frameTile_apply (s : Fin 4) (t : PhysicalTile 3 String) (d : Direction 3) :
    frameTile s t d =
      (t (((FrameAction.standard String).rotDir s).symm d)).map
          (Tile.Construction.Frames.Frozen.label s) := by
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, FrameAction.tag0, FrameAction.standard_rotLabel, FrameAction.tagAdd,
    Equiv.coe_fn_mk, zero_add, Tile.Construction.Family.F0TaggedCore.render,
        Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp [String.append_assoc]

/-- **No guide-free source tile is a deleted key in any frame.** -/
theorem frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : ∀ e l, t e = some l → GuideFree l) : ¬ Delete6 (frameTile s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [oldKey, oldFork_guide, frameTile_apply] at hf
  obtain ⟨l, hl, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact ht _ l hl s (side + 2) p hlab

/-- The guide-fork argument of a TRV guide port begins with `TRV.`. -/
theorem trv_stateName_head (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header m => cases m
                · exact ⟨"HD", by decide⟩
                · exact ⟨"HT", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Travel.TrvControl.renderFinalKey k) (by decide)⟩

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;> unfold northPortSpell <;> dsimp only <;> ((try simp only [← String.append_assoc]) <;>
      ((repeat (first | unfold northBase | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- Every TRAVEL guide port begins with a literal guide/edge head. The guide-fork head runs
through the parity and the `TRV.` state-name head, so it differs from the RACE55 guide argument
`PROBE6…` at its first character. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : GStem (guidePortSpell p next g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := trv_stateName_head next
    unfold guidePortSpell
    dsimp only
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    GStem (resetStartSpell p s) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold resetStartSpell | (fail "p5gf_unfold: nothing to unfold")))) <;>
      (try dsimp only) <;> (try simp only [← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    GStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;>
      (try dsimp only) <;> (try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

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

/-- The guide-fork argument of a LIFT_1 guide port begins with `LFT1.`. -/
theorem lft_stateName_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ r, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT1." ++ r := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) (by decide)⟩

theorem northPort_lstem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;>
    ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold northPortSpell | (first | unfold northBase | (fail "p5gf_unfold: nothing to unfold"))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    GStem (guidePortSpell p q g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := lft_stateName_head q
    unfold guidePortSpell
    (try dsimp only)
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

end Generic

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)
      | (intro i _; exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn GStem t) :
    TileIn GStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn GStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn GStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn GStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn GStem t) :
    TileIn GStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : GStem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : GStem g₁) (h₂ : GStem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : GStem g₁) (h₂ : GStem g₂) (h₃ : GStem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : GStem incoming) (hedge : ∀ n, GStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → GStem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

theorem northBase_stem (raw : String) : GStem (northBase raw) := by
  unfold northBase; ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : GStem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo; exact northBase_stem _

theorem q6serLaunch_stem (p : Parity) : GStem (q6serLaunch p) := by
  unfold q6serLaunch; exact northBase_stem _

theorem nextLaunch_stem (j : Pass) (p : Parity) : GStem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

theorem shear_stem (crossed : String) (k : Nat) : GStem (shearSpelling crossed k) := by
  unfold shearSpelling; ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem guideIn_stem (j : Pass) (p : Parity) : GStem (guideIn j p) := by
  unfold guideIn; ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : GStem (guideEdge j p k) := by
  unfold guideEdge; ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- The TDN guide fork `c43-r1-guide-fork[p,TDN.k]`: its stem runs through `TDN.`, which
differs from the RACE55 guide argument `PROBE6…` at its first character. -/
theorem guideFork_stem (j : Pass) (p : Parity) : GStem (guideFork j p) := by
  unfold guideFork passName
  cases p <;> unfold parityName <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc] <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem resetStart_stem (j : Pass) (p : Parity) : GStem (resetStart j p) := by
  unfold resetStart; ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem baseLab_stem (family : String) (fields : List String) :
    GStem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab; exact northBase_stem _

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String) :
    GStem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) :
    GStem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    GStem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    GStem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : GSep ("c43-r1-" ++ family)) :
    GStem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((GStem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.tailEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem tailFork_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    GStem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.lowerEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem westIn_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.westEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem westArrive_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.headEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact localLab_stem _ _ _ _
                                                                                              | exact transitionLab_stem _ _ _ _ _
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact lo_stem _ _ _
                                   | exact nextLaunch_stem _ _
                                   | exact shear_stem _ _
                                   | exact guideIn_stem _ _
                                   | exact guideEdge_stem _ _ _
                                   | exact guideFork_stem _ _
                                   | exact resetStart_stem _ _
                                   | exact localLab_stem _ _ _ _
                                   | exact transitionLab_stem _ _ _ _ _
                                   | exact sa_stem _ _ _
                                   | exact bridgeLab_stem _ _ _ _ _
                                   | exact tailEdge_stem _ _ _
                                   | exact tailFork_stem _ _
                                   | exact lowerStart_stem _ _ _
                                   | exact lowerEdge_stem _ _ _ _
                                   | exact westIn_stem _ _
                                   | exact westEdge_stem _ _ _
                                   | exact westArrive_stem _ _
                                   | exact upperStart_stem _ _
                                   | exact headEdge_stem _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact lo_stem _ _ _
                                                                        | exact nextLaunch_stem _ _
                                                                        | exact shear_stem _ _
                                                                        | exact guideIn_stem _ _
                                                                        | exact guideEdge_stem _ _ _
                                                                        | exact guideFork_stem _ _
                                                                        | exact resetStart_stem _ _
                                                                        | exact localLab_stem _ _ _ _
                                                                        | exact transitionLab_stem _ _ _ _ _
                                                                        | exact sa_stem _ _ _
                                                                        | exact bridgeLab_stem _ _ _ _ _
                                                                        | exact tailEdge_stem _ _ _
                                                                        | exact tailFork_stem _ _
                                                                        | exact lowerStart_stem _ _ _
                                                                        | exact lowerEdge_stem _ _ _ _
                                                                        | exact westIn_stem _ _
                                                                        | exact westEdge_stem _ _ _
                                                                        | exact westArrive_stem _ _
                                                                        | exact upperStart_stem _ _
                                                                        | exact headEdge_stem _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact lo_stem _ _ _
            | exact nextLaunch_stem _ _
            | exact shear_stem _ _
            | exact guideIn_stem _ _
            | exact guideEdge_stem _ _ _
            | exact guideFork_stem _ _
            | exact resetStart_stem _ _
            | exact localLab_stem _ _ _ _
            | exact transitionLab_stem _ _ _ _ _
            | exact sa_stem _ _ _
            | exact bridgeLab_stem _ _ _ _ _
            | exact tailEdge_stem _ _ _
            | exact tailFork_stem _ _
            | exact lowerStart_stem _ _ _
            | exact lowerEdge_stem _ _ _ _
            | exact westIn_stem _ _
            | exact westEdge_stem _ _ _
            | exact westArrive_stem _ _
            | exact upperStart_stem _ _
            | exact headEdge_stem _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact lo_stem _ _ _
                                                                                         | exact nextLaunch_stem _ _
                                                                                         | exact shear_stem _ _
                                                                                         | exact guideIn_stem _ _
                                                                                         | exact guideEdge_stem _ _ _
                                                                                         | exact guideFork_stem _ _
                                                                                         | exact resetStart_stem _ _
                                                                                         | exact localLab_stem _ _ _ _
                                                                                         | exact transitionLab_stem _ _ _ _ _
                                                                                         | exact sa_stem _ _ _
                                                                                         | exact bridgeLab_stem _ _ _ _ _
                                                                                         | exact tailEdge_stem _ _ _
                                                                                         | exact tailFork_stem _ _
                                                                                         | exact lowerStart_stem _ _ _
                                                                                         | exact lowerEdge_stem _ _ _ _
                                                                                         | exact westIn_stem _ _
                                                                                         | exact westEdge_stem _ _ _
                                                                                         | exact westArrive_stem _ _
                                                                                         | exact upperStart_stem _ _
                                                                                         | exact headEdge_stem _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact localLab_stem _ _ _ _
                                                                                             | exact transitionLab_stem _ _ _ _ _
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _
  · split
    · exact transitionLab_stem _ _ _ _ _
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact lo_stem _ _ _
                                                                          | exact nextLaunch_stem _ _
                                                                          | exact shear_stem _ _
                                                                          | exact guideIn_stem _ _
                                                                          | exact guideEdge_stem _ _ _
                                                                          | exact guideFork_stem _ _
                                                                          | exact resetStart_stem _ _
                                                                          | exact localLab_stem _ _ _ _
                                                                          | exact transitionLab_stem _ _ _ _ _
                                                                          | exact sa_stem _ _ _
                                                                          | exact bridgeLab_stem _ _ _ _ _
                                                                          | exact tailEdge_stem _ _ _
                                                                          | exact tailFork_stem _ _
                                                                          | exact lowerStart_stem _ _ _
                                                                          | exact lowerEdge_stem _ _ _ _
                                                                          | exact westIn_stem _ _
                                                                          | exact westEdge_stem _ _ _
                                                                          | exact westArrive_stem _ _
                                                                          | exact upperStart_stem _ _
                                                                          | exact headEdge_stem _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact lo_stem _ _ _
                                        | exact nextLaunch_stem _ _
                                        | exact shear_stem _ _
                                        | exact guideIn_stem _ _
                                        | exact guideEdge_stem _ _ _
                                        | exact guideFork_stem _ _
                                        | exact resetStart_stem _ _
                                        | exact localLab_stem _ _ _ _
                                        | exact transitionLab_stem _ _ _ _ _
                                        | exact sa_stem _ _ _
                                        | exact bridgeLab_stem _ _ _ _ _
                                        | exact tailEdge_stem _ _ _
                                        | exact tailFork_stem _ _
                                        | exact lowerStart_stem _ _ _
                                        | exact lowerEdge_stem _ _ _ _
                                        | exact westIn_stem _ _
                                        | exact westEdge_stem _ _ _
                                        | exact westArrive_stem _ _
                                        | exact upperStart_stem _ _
                                        | exact headEdge_stem _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact nextLaunch_stem _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact localLab_stem _ _ _ _
          | exact transitionLab_stem _ _ _ _ _
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact nextLaunch_stem _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact localLab_stem _ _ _ _
                                      | exact transitionLab_stem _ _ _ _ _
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact nextLaunch_stem _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact localLab_stem _ _ _ _
                                      | exact transitionLab_stem _ _ _ _ _
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact lo_stem _ _ _
                                    | exact nextLaunch_stem _ _
                                    | exact shear_stem _ _
                                    | exact guideIn_stem _ _
                                    | exact guideEdge_stem _ _ _
                                    | exact guideFork_stem _ _
                                    | exact resetStart_stem _ _
                                    | exact localLab_stem _ _ _ _
                                    | exact transitionLab_stem _ _ _ _ _
                                    | exact sa_stem _ _ _
                                    | exact bridgeLab_stem _ _ _ _ _
                                    | exact tailEdge_stem _ _ _
                                    | exact tailFork_stem _ _
                                    | exact lowerStart_stem _ _ _
                                    | exact lowerEdge_stem _ _ _ _
                                    | exact westIn_stem _ _
                                    | exact westEdge_stem _ _ _
                                    | exact westArrive_stem _ _
                                    | exact upperStart_stem _ _
                                    | exact headEdge_stem _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact nextLaunch_stem _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact localLab_stem _ _ _ _
          | exact transitionLab_stem _ _ _ _ _
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS
    (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact localLab_stem _ _ _ _
                                                                                             | exact transitionLab_stem _ _ _ _ _
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> (((repeat (first | unfold Tile.Construction.Passes.Tdn.GuideFork.guideRelabel | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only)) <;>
          ((
              repeat (with_reducible first
                  | apply tile2_TS
                  | apply tile3_TS
                  | apply ite_TS
                  | apply withFace_TS
                  | exact OS_none
                  | apply OS_some
                  | exact lo_stem _ _ _
                  | exact nextLaunch_stem _ _
                  | exact shear_stem _ _
                  | exact guideIn_stem _ _
                  | exact guideEdge_stem _ _ _
                  | exact guideFork_stem _ _
                  | exact resetStart_stem _ _
                  | exact localLab_stem _ _ _ _
                  | exact transitionLab_stem _ _ _ _ _
                  | exact sa_stem _ _ _
                  | exact bridgeLab_stem _ _ _ _ _
                  | exact tailEdge_stem _ _ _
                  | exact tailFork_stem _ _
                  | exact lowerStart_stem _ _ _
                  | exact lowerEdge_stem _ _ _ _
                  | exact westIn_stem _ _
                  | exact westEdge_stem _ _ _
                  | exact westArrive_stem _ _
                  | exact upperStart_stem _ _
                  | exact headEdge_stem _ _ _
                  | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact nextLaunch_stem _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact localLab_stem _ _ _ _
          | exact transitionLab_stem _ _ _ _ _
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact nextLaunch_stem _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact localLab_stem _ _ _ _
                                             | exact transitionLab_stem _ _ _ _ _
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact nextLaunch_stem _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact localLab_stem _ _ _ _
                                             | exact transitionLab_stem _ _ _ _ _
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact nextLaunch_stem _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact localLab_stem _ _ _ _
                                             | exact transitionLab_stem _ _ _ _ _
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> ((try simp only [baseTile, clearAndSet]) <;> ((repeat (first | unfold shearLabel | (fail "p5gf_unfold: nothing to unfold")))) <;>
      (try dsimp only) <;> (try simp only [baseTile, clearAndSet])) <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact lo_stem _ _ _
                                                                                     | exact nextLaunch_stem _ _
                                                                                     | exact shear_stem _ _
                                                                                     | exact guideIn_stem _ _
                                                                                     | exact guideEdge_stem _ _ _
                                                                                     | exact guideFork_stem _ _
                                                                                     | exact resetStart_stem _ _
                                                                                     | exact localLab_stem _ _ _ _
                                                                                     | exact transitionLab_stem _ _ _ _ _
                                                                                     | exact sa_stem _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _
                                                                                     | exact tailEdge_stem _ _ _
                                                                                     | exact tailFork_stem _ _
                                                                                     | exact lowerStart_stem _ _ _
                                                                                     | exact lowerEdge_stem _ _ _ _
                                                                                     | exact westIn_stem _ _
                                                                                     | exact westEdge_stem _ _ _
                                                                                     | exact westArrive_stem _ _
                                                                                     | exact upperStart_stem _ _
                                                                                     | exact headEdge_stem _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

end FLCTdn

/-- **TDN.** No catalog frame image of a TDN component stock tile is a deleted terminal-fork
key. -/
theorem tdn_frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) : ¬ Delete6 (frameTile s t) :=
  frameTile_not_delete6 s t
    (fun e l h => (FLCTdn.TdnStem.component_stock_TS t ht e l h).guideFree)

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Passes.Delay.FrameExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FrameExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.WestSpelling

theorem guidePortSpell_mode_suffix
    (μ : Mode) (p : Parity) (s : DState) (g : GuidePort) :
    ∃ stem : String,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p s g =
        stem ++ modeSpell μ := by
  cases g with
  | entrance =>
      refine ⟨"c43-r1-guide-in[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "]~", ?_⟩
      rfl
  | edge i =>
      refine ⟨"c43-r1-edge[guide," ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "," ++
        toString i.val ++ "]~", ?_⟩
      rfl
  | fork =>
      refine ⟨"c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "]~", ?_⟩
      rfl

theorem query_spell_mode_suffix
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    ∃ (stem : String) (μ : Mode), spell g = stem ++ modeSpell μ := by
  cases hq with
  | north μ port =>
      refine ⟨Tile.Construction.Passes.Delay.NorthSpelling.portSpell port ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
        String.append_assoc]
  | guide μ p s port =>
      obtain ⟨stem, hs⟩ := guidePortSpell_mode_suffix μ p s port
      exact ⟨stem, μ, hs⟩
  | resetStart μ p token =>
      refine ⟨"c43-r1-reset-start[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token ++
        "]~", μ, ?_⟩
      rfl
  | west g =>
      rcases g with ⟨μ, p, k, port⟩
      refine ⟨Tile.Construction.Passes.Delay.WestSpelling.portSpell p port ++
        "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,
        String.append_assoc]
  | route μ p k port =>
      refine ⟨routePortSpell p port ++ "#" ++
        Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell, routeSpell, String.append_assoc]

end Tile.Construction.Passes.Delay.FrameExclusion



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

theorem isRole_iff {t : RT} (h : isRole t = true) : ∃ r, t = .role r := by
  cases t with
  | role r => exact ⟨r, rfl⟩
  | lu => simp [isRole] at h
  | stand => simp [isRole] at h

theorem pieces_role : (tailPiece.all fun x => isRole x.2) = true ∧
    ((segPiece .first).all fun x => isRole x.2) = true ∧
    ((segPiece .middle).all fun x => isRole x.2) = true ∧
    (headPiece.all fun x => isRole x.2) = true := by
  decide

theorem role_of_piece {l : List (Pt × RT)} (h : (l.all fun x => isRole x.2) = true) (s : Pt) :
    ∀ mv ∈ l.map (toMove s), ∃ r, mv.2 = sourceFaces r := by
  intro mv hmv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨r, hr⟩ := isRole_iff (List.all_eq_true.mp h x hx)
  exact ⟨r, by simp [toMove, hr, tileOf]⟩

theorem segsM_role : ∀ k, ∀ mv ∈ segsM k, ∃ r, mv.2 = sourceFaces r
  | 0, mv, h => by simp [segsM] at h
  | k + 1, mv, h => by
    rw [segsM, List.mem_append] at h
    rcases h with h | h
    · exact role_of_piece pieces_role.2.2.1 _ mv h
    · exact segsM_role k mv h

theorem bodyM_role (m : ℕ) : ∀ mv ∈ bodyM m, ∃ r, mv.2 = sourceFaces r := by
  intro mv h
  simp only [bodyM, List.mem_append] at h
  rcases h with h | h | h | h
  · exact role_of_piece pieces_role.1 _ mv h
  · exact role_of_piece pieces_role.2.1 _ mv h
  · exact segsM_role m mv h
  · exact role_of_piece pieces_role.2.2.2 _ mv h

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

/-- **The driver's stations are the source stations**: with the source
spelling, the template of `(s, b)` is `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p
s b` translated by `v`. -/
theorem template_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).template s b =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (translateMove v) := by
  rw [shearedStationPiece_eq, ← ents_map]
  simp only [liftDriver, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

theorem shearGo_append (b : SMove) (B : List SMove) (hb : b.1 1 < 13) :
    ∀ (A : List SMove) (o sp : SMove), (lastOf o A).1 1 < 13 →
      shearGo o sp (A ++ b :: B) = shearGo o sp A ++ shearGo b (shifted b) B
  | [], o, sp, ho => by
    have hu : crossesUp o b = false := by
      simp only [crossesUp, decide_eq_false_iff_not, not_and, not_le]; intro; exact hb
    have hd : crossesDown o b = false := by
      simp only [crossesDown, decide_eq_false_iff_not, not_and, not_lt]
      intro h; simp only [lastOf] at ho; omega
    simp [shearGo, hu, hd]
  | a :: A, o, sp, ho => by
    have ih := shearGo_append b B hb A a
    simp only [List.cons_append, shearGo]
    split_ifs <;> simp [ih _ ho]

theorem shearMoves_append (A B : List SMove) (a : SMove) (b : SMove)
    (ha : (lastOf a A).1 1 < 13) (hb : b.1 1 < 13) :
    shearMoves ((a :: A) ++ (b :: B)) = shearMoves (a :: A) ++ shearMoves (b :: B) := by
  simp only [List.cons_append, shearMoves]
  exact shearGo_append b B hb A a (shifted a) ha

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem shearGo_tx (d : ℤ) : ∀ (A : List SMove) (o sp : SMove),
    shearGo (tx d o) (tx d sp) (A.map (tx d)) = (shearGo o sp A).map (tx d)
  | [], _, _ => rfl
  | a :: A, o, sp => by
    have hu : crossesUp (tx d o) (tx d a) = crossesUp o a := by rfl
    have hd : crossesDown (tx d o) (tx d a) = crossesDown o a := by rfl
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    have hg : ∀ up, crossedGlue (tx d o) up = crossedGlue o up := fun _ => rfl
    have hbb : ∀ m g up, beforeBridge (tx d m) g up = tx d (beforeBridge m g up) :=
      fun _ _ _ => rfl
    have hab : ∀ m g up, afterBridge (tx d m) g up = tx d (afterBridge m g up) :=
      fun _ _ _ => rfl
    have hbm : ∀ m m' g up, bridgeMoves (tx d m) (tx d m') g up =
        (bridgeMoves m m' g up).map (tx d) := by
      intro m m' g up
      simp [bridgeMoves, tx, List.map_map, Function.comp_def]
    simp only [List.map_cons, shearGo, hu, hd, hs, hg]
    split_ifs <;> simp [hbb, hab, hbm, shearGo_tx d A]

theorem shearMoves_tx (d : ℤ) (A : List SMove) :
    shearMoves (A.map (tx d)) = (shearMoves A).map (tx d) := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [List.map_cons, shearMoves]
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    rw [hs, shearGo_tx]

theorem lastOf_append (o z : SMove) : ∀ (X : List SMove), lastOf o (X ++ [z]) = z
  | [] => rfl
  | a :: X => lastOf_append a z X

theorem lastOf_map_tx (d : ℤ) : ∀ (o : SMove) (X : List SMove),
    lastOf (tx d o) (X.map (tx d)) = tx d (lastOf o X)
  | _, [] => rfl
  | _, a :: X => lastOf_map_tx d a X

/-- A source station starts at the LU `(-1,1,1)` and ends at the fork `(31,1,0)`. -/
theorem stationPiece_ends (p : Parity) (s : State) (b : Bool) :
    ∃ a A, Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b = a :: A ∧ a.1 1 = 1 ∧
      (lastOf a A).1 1 = 1 := by
  rw [stationPiece_eq]
  refine ⟨relabelMove (spellC p s b) (pos (-1) 1 1, readerTileL b .lu),
    ((((readerPieceL b).tail ++ nativeStorePieceL p b (written s b) ++
      nativeReturnPieceL p (written s b)) ++ guidePieceL)).map (relabelMove (spellC p s b)) ++
      [relabelMove (spellC p s b) (pos 31 1 0, forkTileL)], ?_, rfl, ?_⟩
  · simp [stationPieceL, nativeStationPieceL, readerPieceL,
      Tile.Construction.Passes.Lift.Lft1Reader.readerPos, List.map_append]
  · rw [lastOf_append]
    rfl

theorem stationAt_ends (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    ∃ a A, stationAt p s b i = a :: A ∧ a.1 1 = 1 ∧ (lastOf a A).1 1 = 1 := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p s b
  refine ⟨tx (32 * (i : ℤ)) a, A.map (tx (32 * (i : ℤ))), ?_, ?_, ?_⟩
  · simp only [stationAt, h, List.map_cons]
    rfl
  · simpa [tx] using ha
  · rw [lastOf_map_tx]
    simpa [tx] using hl

theorem shearMoves_stationAt (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    shearMoves (stationAt p s b i) =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (tx (32 * (i : ℤ))) := by
  have : stationAt p s b i =
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map (tx (32 * (i : ℤ))) := rfl
  rw [this, shearMoves_tx]
  rfl

/-- The source keyed route starts at the reset tail's first cell, `y = 2`. -/
theorem routePieceN_head (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : ℕ) :
    ∃ r R, Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n = r :: R ∧ r.1 1 = 2 := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,
    Tile.Construction.Passes.Lift.Lft1Route.tailPiece,
        Tile.Construction.Passes.Lift.Lft1Route.serialPiece,
    Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  simp only [List.length_cons, List.finRange_succ, List.map_cons,
    List.cons_append]
  exact ⟨_, _, rfl, by simp [Tile.Construction.Passes.Lift.Lft1Route.point]⟩

theorem translate_tx (p : Parity) (v : Position 3) (k : ℕ) (d : ℤ) (m : SMove)
    (hv : v = P (d + 32 * (k : ℤ), 0, 0)) :
    translateMove ((liftDriver (relabel spellG) p v).origin k) (translateMove v m) =
      tx d m := by
  have ho : ∀ a, (liftDriver (relabel spellG) p v).origin k a = (k : ℤ) * P (-32, 0, 0) a :=
    fun a => Tile.Construction.Passes.Driver.Driver.origin_apply _ k a
  simp only [translateMove, tx, Prod.mk.injEq, and_true]
  funext a
  rw [Position.translate_apply, Position.translate_apply, ho, hv]
  fin_cases a <;> simp [P] <;> ring

/-- **The station part of the source pass is the driver's row.**  For a word
`bits` read from state `s`, with station `j` at `x + 32 (i + j)`, the shear of
the station sequence is the driver's station moves at offset
`32 (i + |bits| - 1)`. -/
theorem shear_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : State) (i : ℕ) (v : Position 3), bits ≠ [] →
      v = P (32 * ((i : ℤ) + bits.length - 1), 0, 0) →
      shearMoves (stationRun p s i bits).1 = passMoves (liftDriver (relabel spellG) p v) s bits
  | [], _, _, _, h, _ => absurd rfl h
  | [b], s, i, v, _, hv => by
    simp only [stationRun, List.append_nil, passMoves, List.length_nil]
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v 0 (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
  | b :: b' :: w, s, i, v, _, hv => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hr1, -⟩ := stationAt_ends p (step s b) b' (i + 1)
    have hrest : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
        r :: (R ++ (stationRun p (step (step s b) b') (i + 1 + 1) w).1) := by
      simp only [stationRun, hr, List.cons_append]
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hrest,
      shearMoves_append A _ a r (by rw [hl]; norm_num) (by rw [hr1]; norm_num), ← ha, ← hrest,
      shear_stationRun p (b' :: w) (step s b) (i + 1) v (by simp)
        (by rw [hv]; congr 2; simp; ring)]
    change _ = (liftDriver (relabel spellG) p v).placed s b (b' :: w).length ++ _
    congr 1
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v (b' :: w).length (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
    ring

theorem lastOf_append_cons (o c : SMove) : ∀ (A C : List SMove),
    lastOf o (A ++ c :: C) = lastOf c C
  | [], _ => rfl
  | a :: A, C => lastOf_append_cons a c A C

theorem stationRun_ends (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ), bits ≠ [] →
    ∃ a A, (stationRun p s i bits).1 = a :: A ∧ (lastOf a A).1 1 = 1
  | [], _, _, h => absurd rfl h
  | [b], s, i, _ => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    exact ⟨a, A, by simp [stationRun, ha], hl⟩
  | b :: b' :: w, s, i, _ => by
    obtain ⟨a, A, ha, -, -⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hl⟩ := stationRun_ends p (b' :: w) (step s b) (i + 1) (by simp)
    refine ⟨a, A ++ r :: R, ?_, by rw [lastOf_append_cons]; exact hl⟩
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hr]
    rfl

/-- **The source LIFT_1 pass is the driver's row followed by the keyed route**:
`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits` (read from `initial`, stations at
`x = 32 j`, one shear of the whole sequence) is the driver's station moves at
offset `32 (|bits| - 1)` followed by the sheared keyed route. -/
theorem shearedPass_source (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      passMoves (liftDriver (relabel spellG) p (P (32 * ((bits.length : ℤ) - 1), 0, 0)))
          initial bits ++
        shearMoves (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k bits.length) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨r, R, hr, hr1⟩ := routePieceN_head p k (b :: w).length
  obtain ⟨a', A', hA', hl⟩ := stationRun_ends p (b :: w) initial 0 hb
  rw [shearedPass, orderedPass, hA', hr,
    shearMoves_append A' R a' r (by rw [hl]; norm_num) (by rw [hr1]; norm_num),
    ← hA', ← hr, shear_stationRun p (b :: w) initial 0
      (P (32 * (((b :: w).length : ℤ) - 1), 0, 0)) hb (by simp)]

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

open Tile.Construction.Passes.Lift.Lift1J (pos_apply0 pos_apply1 pos_apply2)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_append shearMoves_tx lastOf_append_cons lastOf_map_tx pos_apply0 pos_apply1 pos_apply2)

theorem shear_app {X Y : List SMove} (hX : Low X) (hY : ∀ b B, Y = b :: B → b.1 1 < 13) :
    shearMoves (X ++ Y) = shearMoves X ++ shearMoves Y := by
  cases X with
  | nil => rfl
  | cons a A =>
    cases Y with
    | nil => rw [List.append_nil, show shearMoves ([] : List SMove) = [] from rfl, List.append_nil]
    | cons b B => exact shearMoves_append A B a b (hX.2 a A rfl) (hY b B rfl)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_tx)

end LocalRoute

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3 P_P3 relabel_relabel)

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

end Tile.Construction.Passes.Delay.DepositRepairLabels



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

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem noAt_nat (n : Nat) : NoAt (toString n) :=
  nat_separator_absent n '@' (by decide)

theorem noAt_append_iff (s t : String) : NoAt (s ++ t) ↔ NoAt s ∧ NoAt t := by
  simp only [NoAt,String.toList_append,List.mem_append,not_or]

theorem noAt_mode (μ : Mode) : NoAt (modeSpell μ) := by
  cases μ <;> unfold NoAt modeSpell <;> decide

theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p <;> unfold NoAt paritySpell <;> decide

theorem noAt_bit (b : Bool) : NoAt (bitSpell b) := by
  cases b <;> unfold NoAt bitSpell <;> decide

theorem noAt_key (k : DKey) : NoAt (keySpell k) := by
  cases k with
  | idle ph =>
    simp only [keySpell,noAt_append_iff,noAt_nat,and_true]
    unfold NoAt; decide
  | dormant => unfold NoAt keySpell; decide
  | deposit ph bit first final =>
    simp only [keySpell,noAt_append_iff,noAt_nat,noAt_bit,and_true]
    cases first <;> cases final <;> unfold NoAt <;> decide

theorem noAt_resetToken (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) := by
  cases token with
  | live k => exact noAt_key k
  | dormant s =>
    cases hv : Tile.Construction.Passes.Delay.StateView.view s with
    | idle ph =>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
      unfold NoAt; decide
    | output ph first held seen =>
      cases seen <;> cases held <;>
        simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,
            Bool.false_eq_true,↓reduceIte]
      all_goals first
      | (unfold NoAt; decide)
      | (simp only [noAt_append_iff,noAt_nat,and_true]
         cases first <;> unfold NoAt <;> decide)

theorem noAt_reset (μ : Mode) (p : Parity) (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p token) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_resetToken,and_true]
  unfold NoAt; decide

theorem noAt_tail (μ : Mode) (p : Parity) (k : DKey) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_key,and_true]
  unfold NoAt; decide

theorem modeSpell_injective : Function.Injective modeSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [modeSpell]

theorem paritySpell_injective : Function.Injective paritySpell := by
  intro a b h; cases a <;> cases b <;> simp_all [paritySpell]

theorem bitSpell_injective : Function.Injective bitSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [bitSpell]

theorem flags_injective (f z f' z' : Bool)
    (h : (if f then "F" else "") ++ (if z then "Z" else "") =
      (if f' then "F" else "") ++ (if z' then "Z" else "")) : f = f' ∧ z = z' := by
  cases f <;> cases z <;> cases f' <;> cases z' <;> simp_all

theorem keySpell_deposit_reflect (m n : Nat) (b c f g z w : Bool)
    (h : keySpell (.deposit m b f z) = keySpell (.deposit n c g w)) :
    m = n ∧ b = c ∧ f = g ∧ z = w := by
  have hblit : "b" = String.singleton 'b' := by decide
  have h0 : toString m ++ String.singleton 'b' ++
        (bitSpell b ++ ((if f then "F" else "") ++ (if z then "Z" else ""))) =
      toString n ++ String.singleton 'b' ++
        (bitSpell c ++ ((if g then "F" else "") ++ (if w then "Z" else ""))) := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hblit,String.append_assoc] using h
  obtain ⟨hm,ht⟩ := nat_field_inj 'b' (by decide) _ _ _ _ h0
  obtain ⟨hb,hfz⟩ := string_fixed_prefix_inj (bitSpell b) _ (bitSpell c) _
    (by cases b <;> cases c <;> decide) ht
  obtain ⟨hf,hz⟩ := flags_injective f z g w hfz
  exact ⟨hm,bitSpell_injective hb,hf,hz⟩

theorem keySpell_deposit_ne_dormant (ph : Nat) (bit first final : Bool) :
    keySpell (.deposit ph bit first final) ≠ keySpell .dormant := by
  intro h
  have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
  have h0 : toString ph ++ ("b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else "")) =
      String.singleton 'o' ++ "rmant" := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hlit,String.append_assoc] using h
  exact nat_start_ne ph _ "rmant" 'o' (by decide) h0

theorem keySpell_idle_ne_deposit (m n : Nat) (bit first final : Bool) :
    keySpell (.idle m) ≠ keySpell (.deposit n bit first final) := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_idle_ne_dormant (m : Nat) :
    keySpell (.idle m) ≠ keySpell .dormant := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_injective : Function.Injective keySpell := by
  intro a b h
  cases a with
  | idle m =>
    cases b with
    | idle n =>
      apply congrArg DKey.idle
      apply Nat.repr_injective
      exact (String.append_right_inj "DLYi").mp h
    | deposit n bit first final => exact False.elim (keySpell_idle_ne_deposit m n bit first final h)
    | dormant => exact False.elim (keySpell_idle_ne_dormant m h)
  | deposit m bit first final =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_deposit n m bit first final h.symm)
    | deposit n bit' first' final' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := keySpell_deposit_reflect m n bit bit' first first' final final' h
      rfl
    | dormant => exact False.elim (keySpell_deposit_ne_dormant m bit first final h)
  | dormant =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_dormant n h.symm)
    | deposit n bit first final => exact False.elim (keySpell_deposit_ne_dormant n bit first
        final h.symm)
    | dormant => rfl

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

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

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedStationPiece stationAt stationRun finalRouteKey)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellC tag relabel relabelMove ents ents_map stationL exitCell exitTile t0Tile routeG shearedStationPiece_eq spellG_comp_tag relabel_relabel readerTileL readerTile_eq tx lastOf stationAt_ends shearMoves_stationAt parentC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (Low shear_app)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

theorem stationAt_low (p : Parity) (s : State) (b : Bool) (i : ℕ) : Low (stationAt p s b i) := by
  obtain ⟨a, A, h, ha, hl⟩ := stationAt_ends p s b i
  refine ⟨fun b' B hb => ?_, fun a' A' ha' => ?_⟩
  · rw [h] at hb
    cases hb
    omega
  · rw [h] at ha'
    cases ha'
    omega

/-- **The shear of the source station run is the station list.** -/
theorem shear_stationRun (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ),
    shearMoves (stationRun p s i bits).1 = stationsAt p s i bits
  | [], _, _ => rfl
  | [b], s, i => by
      simp only [stationRun, List.append_nil, stationsAt]
      rw [shearMoves_stationAt]
  | b :: b' :: w, s, i => by
      have hrest : (stationRun p s i (b :: b' :: w)).1 =
          stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 :=
        Tile.Construction.Passes.Lift.Lft1Shear.stationRun_cons_fst p s i b (b' :: w)
      rw [hrest, shear_app (stationAt_low p s b i), shearMoves_stationAt,
        shear_stationRun p (b' :: w) (step s b) (i + 1)]
      · rfl
      · intro c C hc
        obtain ⟨a, A, h, ha, -⟩ := stationAt_ends p (step s b) b' (i + 1)
        have hr : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
            stationAt p (step s b) b' (i + 1) ++
              (stationRun p (step (step s b) b') (i + 1 + 1) w).1 :=
          Tile.Construction.Passes.Lift.Lft1Shear.stationRun_cons_fst p (step s b) (i + 1) b' w
        rw [hr, h] at hc
        cases hc
        omega

end

end Tile.Construction.Passes.Lift.PaintLiftStation



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem foreign_framed (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => ∃ a k, Separated a ∧
        Tile.Construction.Labels.SourceSpell.frame a k = s)) :
    Foreign F := by
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.2 μ p j k h.symm

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver shearedPass_source)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- **The source LIFT_1 pass is the station list, then the sheared route.** -/
theorem lift1_pass_eq (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      stationsAt p initial 0 bits ++ shearMoves (routePieceN p k bits.length) := by
  rw [shearedPass_source p k bits hb, ← shear_stationRun p bits initial 0]
  congr 2
  refine (Tile.Construction.Passes.Lift.Lift1J.shear_stationRun p bits initial 0 _ hb ?_).symm
  simp

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass shearedStationPiece shearedRoutePiece shearedStationFamily shearedRouteFamily lift1Family)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode lftFamily copyFamily sourceBits)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabelMove tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR LR shearedRoute_eq)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftPass (lift1_pass_eq)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt copy_pass_eq)

noncomputable section

theorem lift1_station_mem (p : Parity) (s : State) (b : Bool) (m : SMove)
    (hm : m ∈ shearedStationPiece p s b) : Gen m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨Sum.inl (Sum.inl ⟨(p, s, b), ⟨i, hi⟩⟩), rfl⟩

theorem stationsAt_mem (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ) (m : SMove),
    m ∈ stationsAt p s i bits → Gen m.2
  | [], _, _, _, hm => by simp [stationsAt] at hm
  | b :: w, s, i, m, hm => by
      simp only [stationsAt, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩ | hm
      · exact lift1_station_mem p s b x hx
      · exact stationsAt_mem p w (step s b) (i + 1) m hm

/-- The tiles of a sheared local route over any `n` are tiles of the two-station route. -/
theorem route_block_mem (g : LR → String) (n : ℕ) (m : SMove)
    (hm : m ∈ (routeR n).map (relabelMove g)) :
    ∃ m' ∈ (routeR 2).map (relabelMove g), m'.2 = m.2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h2 : routeR 2 = TR.map (txR 32) ++
      ((LoR true ++ WR).map (txR 32) ++ (LoR false ++ WR).map (txR 0)) ++ HR := by
    simp only [routeR, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
      List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [routeR, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with (⟨y, hy, rfl⟩ | ⟨i, hi, y, hy, rfl⟩) | hx
  · refine ⟨relabelMove g (txR 32 y), ?_, rfl⟩
    rw [h2]
    exact List.mem_map_of_mem (by simp [List.mem_map_of_mem hy])
  · cases hd : decide (i + 1 = n)
    · rw [hd] at hy
      refine ⟨relabelMove g (txR 0 y), ?_, rfl⟩
      rw [h2]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append.mpr hy)))))
    · rw [hd] at hy
      refine ⟨relabelMove g (txR 32 y), ?_, rfl⟩
      rw [h2]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append.mpr hy)))))
  · refine ⟨relabelMove g x, ?_, rfl⟩
    rw [h2]
    exact List.mem_map_of_mem (by simp [hx])

/-- The two-station sheared route is the installed route generator of length index `1`. -/
theorem shearedRoutePiece_two (p : Parity) (k : RouteKey) :
    shearedRoutePiece p k ⟨1, by decide⟩ = (routeR 2).map
        (relabelMove (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k)) :=
  shearedRoute_eq p k 2 (by decide)

theorem lift1_route_mem (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) (m : SMove)
    (hm : m ∈ shearMoves (routePieceN p k n)) : Gen m.2 := by
  rw [shearedRoute_eq p k n hn] at hm
  obtain ⟨m', hm', hmm⟩ := route_block_mem (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) n
      m hm
  rw [← shearedRoutePiece_two] at hm'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm'
  exact ⟨Sum.inl (Sum.inr ⟨(p, k, ⟨1, by decide⟩), ⟨i, hi⟩⟩), hmm⟩

/-- **Every move of a source LIFT_1 pass is painted by a generator of the LIFT family.** -/
theorem lift1_pass_mem (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ [])
    (m : SMove) (hm : m ∈ shearedPass p k bits) : Gen m.2 := by
  rw [lift1_pass_eq p k bits hb, List.mem_append] at hm
  rcases hm with hm | hm
  · exact stationsAt_mem p bits initial 0 m hm
  · exact lift1_route_mem p k bits.length (List.length_pos_of_ne_nil hb) m hm

theorem sourceBits_one : sourceBits ⟨1, by decide⟩ false false = [true, false] := rfl

theorem copyRef_mem (p : Parity) (j : Pass) (mu : Mode) (m : SMove) (hm : m ∈ copyRef p j mu) :
    Gen m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  refine ⟨Sum.inr ⟨(p, j, mu, ⟨1, by decide⟩, false, false), ⟨i, hi⟩⟩, ?_⟩
  show ((copyRef p j mu).getD i (pos 0 0 0, fun _ => none)).2 = _
  rw [List.getD_eq_getElem _ _ hi]

/-- Every copy station tile is a tile of the reference copy pass. -/
theorem copyStation_ref (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (m : SMove)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b) :
    ∃ m' ∈ copyRef p j mu, m'.2 = m.2 := by
  rw [copyRef, sourceBits_one, copy_pass_eq p j mu [true, false] (by simp)]
  cases b
  · refine ⟨tx (32 * ((1 : ℕ) : ℤ)) m, ?_, rfl⟩
    simp only [copyStationsAt, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr (Or.inl ⟨m, hm, rfl⟩))
  · refine ⟨tx (32 * ((0 : ℕ) : ℤ)) m, ?_, rfl⟩
    simp only [copyStationsAt, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨m, hm, rfl⟩)

theorem copyStationsAt_ref (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ) (m : SMove), m ∈ copyStationsAt p j mu i bits →
      ∃ m' ∈ copyRef p j mu, m'.2 = m.2
  | [], _, _, hm => by simp [copyStationsAt] at hm
  | b :: w, i, m, hm => by
      simp only [copyStationsAt, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩ | hm
      · exact copyStation_ref p j mu b x hx
      · exact copyStationsAt_ref p j mu w (i + 1) m hm

/-- **Every move of a source copy pass is painted by a generator of the LIFT family.** -/
theorem copy_pass_mem (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ [])
    (m : SMove) (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits) :
        Gen m.2 := by
  rw [copy_pass_eq p j mu bits hb, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨m', hm', hmm⟩ := copyStationsAt_ref p j mu bits 0 m hm
    rw [← hmm]
    exact copyRef_mem p j mu m' hm'
  · obtain ⟨m', hm', hmm⟩ := route_block_mem _ bits.length m hm
    rw [← hmm]
    refine copyRef_mem p j mu m' ?_
    rw [copyRef, sourceBits_one, copy_pass_eq p j mu [true, false] (by simp)]
    exact List.mem_append_right _ hm'

end

end Tile.Construction.Passes.Lift.PaintLiftStock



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

-- source: Tile.Construction.Native.KeyParams
section

set_option autoImplicit false

namespace Tile.Construction.Native.KeyParams

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (transitionLab rawNative nativeStation outerBaseMoves outerBaseMove stationBaseFamily shearedStationFamily)

open Tile.Construction.Passes.Tdm.North (tile2 sourceStoreY)

open Tile.Construction.Native.KeyData (headLen headLen_eq)

/-- **Any member of the F0 `TDN` component, put in frame `s`, is a platform
tile** (tagged family → `baseFamily s` → `family s` → catalog row `.f s`). -/
theorem frameTile_mem_platform (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    frameTile s t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  have htag : GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock := by
    rw [Tile.Construction.Family.F0.tagged_stock]
    exact Finset.mem_union_right _
      ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)
  have hb : frameTile s t ∈ (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, htag, rfl⟩
  have h : frameTile s t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
      (.f s)).stock := by
    change frameTile s t ∈ (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : frameTile s t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s, h⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm
    (Tile.Construction.Family.ApexSeamF0GuideFree.tdn_frameTile_not_delete6 s t ht)

end Tile.Construction.Native.KeyParams



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem relabel_setFaceR (g : LR → String) (t : PhysicalTile 3 LR) (d : Direction 3)
    (o : Option LR) :
    relabel g (setFaceR t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceR, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem serialTile_relabel (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) :
    relabel g (serialTileR xs producer incoming edge finalPort i) =
      Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) i := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile, serialTileR, relabel,
    Tile.Construction.Passes.Lift.Lft1Route.point, Tile.Construction.Passes.Lift.Lft1Route.prior,
    Tile.Construction.Passes.Tdm.RouteFamily.point, Tile.Construction.Passes.Tdm.RouteFamily.prior]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem roleTileU_spell (j : Pass) (p : Bool) (r : Role) :
    relabel (spellT j p) (roleTileU r) = Tile.Construction.Passes.Tdn.Route.roleTile j p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdn.Route.roleTile,
      Tile.Construction.Passes.Tdn.Route.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR, Tile.Construction.Passes.Tdn.Route.roleTile,
      Tile.Construction.Passes.Tdn.Route.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdn.Route.roleTile,
      Tile.Construction.Passes.Tdn.Route.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

/-- **The local role tiles spelled are the TDN source role tiles**, every pass
and parity. -/
theorem roleTileL_spell (j : Pass) (p : Bool) (r : ShearedRole) :
    relabel (spellT j p) (roleTileL r) = Tile.Construction.Passes.Tdn.Route.shearedRoleTile j p
        r := by
  cases r with
  | base r =>
    have hb := roleTileU_spell j p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
          Tile.Construction.Passes.Tdn.Route.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdn.Route.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdn.Route.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
          Tile.Construction.Passes.Tdn.Route.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdn.Route.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdn.Route.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
          Tile.Construction.Passes.Tdn.Route.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdn.Route.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdn.Route.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    funext e
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
      Tile.Construction.Passes.Tdn.Route.bridgeTile,
          Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
      Tile.Construction.Passes.Tdm.North.tile2] <;>
    split_ifs <;> simp only
                    [relabel, tile2R,
                    Tile.Construction.Passes.Tdm.North.tile2] <;> split_ifs <;> rfl

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem tilesEqR_sound : ∀ {A B : List (PhysicalTile 3 LR)}, tilesEqR A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [tilesEqR, Bool.and_eq_true] at h
    rw [tileEqR_sound h.1, tilesEqR_sound h.2]
  | [], _ :: _, h => by simp [tilesEqR] at h
  | _ :: _, [], h => by simp [tilesEqR] at h

theorem blk_T : tilesEqR (eT.map EntR.t) (rT.map roleTileL) = true := by decide +kernel

theorem blk_Lt : tilesEqR ((eLo true).map EntR.t) ((rLo true).map roleTileL) = true := by
  decide +kernel

theorem blk_Lf : tilesEqR ((eLo false).map EntR.t) ((rLo false).map roleTileL) = true := by
  decide +kernel

theorem blk_W : tilesEqR (eW.map EntR.t) (rW.map roleTileL) = true := by decide +kernel

theorem blk_H : tilesEqR (eH.map EntR.t) (rH.map roleTileL) = true := by decide +kernel

/-- **The five fixed blocks are the role blocks.** -/
theorem blocks_roles : eT.map EntR.t = rT.map roleTileL ∧
    (∀ f, (eLo f).map EntR.t = (rLo f).map roleTileL) ∧
    eW.map EntR.t = rW.map roleTileL ∧ eH.map EntR.t = rH.map roleTileL :=
  ⟨tilesEqR_sound blk_T, fun f => match f with
    | true => tilesEqR_sound blk_Lt
    | false => tilesEqR_sound blk_Lf, tilesEqR_sound blk_W, tilesEqR_sound blk_H⟩

theorem flatMap_replicate_flatten {α β : Type} (f : α → List β) (l : List α) :
    ∀ n : ℕ, (List.replicate n l).flatten.flatMap f = (List.replicate n (l.flatMap f)).flatten
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, List.flatMap_append,
      flatMap_replicate_flatten f l n]

/-- **The source role order, by blocks.** -/
theorem shearedRoleOrder_blocks (n0 : ℕ) :
    shearedRoleOrder n0 = rT ++ rLo true ++ rW ++
      (List.replicate n0 (rLo false ++ rW)).flatten ++ rH := by
  simp only [shearedRoleOrder, routeRoleOrder, firstBlock, middleBlock, List.flatMap_append,
    flatMap_replicate_flatten, rT, rLo, rW, rH, if_true, Bool.false_eq_true, if_false,
    List.append_assoc]

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

omit [DecidableEq L'] in
theorem map_snd_mvS (M : PhysicalTile 3 LR → PhysicalTile 3 L') (s : Pt) (L : List EntR) :
    (L.map (mvS M s)).map Prod.snd = (L.map EntR.t).map M := by
  simp [mvS, List.map_map, Function.comp_def]

omit [DecidableEq L'] in
theorem segG_snd (M : PhysicalTile 3 LR → PhysicalTile 3 L') :
    ∀ m n : ℕ, m ≤ n → (segG eLo eW M n m).map Prod.snd =
      ((if m = n ∧ 1 ≤ n then
          (Tile.Construction.Passes.Tdn.RouteJ.rLo true ++ rW) ++
            (List.replicate (m - 1) (rLo false ++ rW)).flatten
        else (List.replicate m (rLo false ++ rW)).flatten).map roleTileL).map M
  | 0, n, _ => by
    have h0 : ¬ (0 = n ∧ 1 ≤ n) := by omega
    rw [if_neg h0]; simp [segG]
  | m + 1, n, hm => by
    rw [segG_succ, List.map_append, segG_snd M m n (by omega)]
    obtain ⟨-, hLo, hW, -⟩ := blocks_roles
    simp only [List.map_append, map_snd_mvS, hLo, hW]
    have h2 : ¬ (m = n ∧ 1 ≤ n) := by omega
    rw [if_neg h2]
    by_cases h : m + 1 = n
    · rw [show decide (m + 1 = n) = true by simp [h], if_pos ⟨h, by omega⟩]
      simp only [Nat.add_sub_cancel, List.map_append, List.append_assoc]
    · rw [show decide (m + 1 = n) = false by simp [h], if_neg (by omega)]
      simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.append_assoc]

/-- **The tiles of the route over `n` stations, in order, are the source
roles `shearedRoleOrder (n - 1)`** (one first and `n - 1` middle segments). -/
theorem routeBody_roles (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) (hn : 1 ≤ n) :
    (routeBody M n).map Prod.snd = ((shearedRoleOrder (n - 1)).map roleTileL).map M := by
  obtain ⟨hT, -, -, hH⟩ := blocks_roles
  rw [routeBody, List.map_append, List.map_append, map_snd_mvS, map_snd_mvS, hT, hH,
    segG_snd M n n le_rfl, if_pos ⟨rfl, hn⟩, shearedRoleOrder_blocks]
  simp only [List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

theorem faceHead_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem noAt_firstWord (b : Bool) : NoAt (if b then "first" else "middle") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_routePort (p : Parity) (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,noAt_firstWord,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_route (μ : Mode) (p : Parity) (key : DKey)
    (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p key port) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
  simp only [noAt_append_iff,noAt_routePort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_querySpell (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) :
    NoAt (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q) := by
  cases q with
  | reset μ p token => exact noAt_reset μ p token
  | tail μ p key => exact noAt_tail μ p key
  | excursion μ p ph b f z n => exact noAt_route μ p (.deposit ph b f z) (.excursionEdge n)

theorem dly_render_query_reflect (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q r) :
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q ∧
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g)).2 = r := by
  apply Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _ _ _
    (noAt_taggedSpell g) (noAt_querySpell q)
  exact h

/-- Decimal edge indices and complete control keys are decoded symbolically;
the old excursion signature has no bounded-index or scheduled-row premise. -/
theorem excursionSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey) (m n : Nat)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge m) =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l (.excursionEdge n)) :
    μ = ν ∧ p = q ∧ m = n ∧ k = l := by
  obtain ⟨hbody,hmode⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ "," ++
      toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++ "," ++
      toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        ("," ++ toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            k) =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++
        ("," ++ toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
    apply (String.append_right_inj "c43-r1-edge[dlyx,").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hrest⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) _
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  have hnum : toString m ++ String.singleton ']' ++ ("#" ++
      Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
      toString n ++ String.singleton ']' ++
          ("#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l) := by
    have hlit : "]" = String.singleton ']' := rfl
    have hrest' : "," ++
        (toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
        "," ++ (toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
      simpa only [String.append_assoc] using hrest
    have he := (String.append_right_inj ",").mp hrest'
    simpa only [hlit,String.append_assoc] using he
  obtain ⟨hm,hkey⟩ := Tile.Construction.Passes.Delay.SpellingFields.nat_field_inj ']' (by decide) m
      n _ _ hnum
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,hm,
    keySpell_injective ((String.append_right_inj "#").mp hkey)⟩

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Passes.Delay.DepositTdnBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdnBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Tdn.Core

theorem tdn_lo_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (n : Nat) :
    Head (Tile.Construction.Passes.Tdn.Core.lo j p n) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.parityName,Tile.Construction.Passes.Tdn.Core.stateName,
        Tile.Construction.Passes.Tdn.Core.passName] <;>
    (open Tile.Construction.Passes.Delay.Control in (
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_guideIn_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.guideIn j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.guideIn]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_guideEdge_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (n : Fin 62) :
    Head (Tile.Construction.Passes.Tdn.Core.guideEdge j p n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.guideEdge]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_guideFork_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.guideFork j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.guideFork]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_reset_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.resetStart j p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Core.parityName,
    Tile.Construction.Passes.Tdn.Core.keyName]
  all_goals split_ifs <;> (open Tile.Construction.Passes.Delay.Control in (
                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_q6Launch_head (p : Bool) : Head (Tile.Construction.Passes.Tdn.Core.q6serLaunch p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.parityName] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_nextLaunch_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split_ifs
  · exact tdn_lo_head _ _ _
  · exact tdn_q6Launch_head _

theorem tdn_shear_head (s : String) (n : Nat) : Head
    (Tile.Construction.Passes.Tdn.Core.shearSpelling s n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.shearSpelling]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The family argument is checked at its literal constructor at each call;
arbitrary field payloads are then appended symbolically. -/
theorem tdn_baseLab_head (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  have h := ((hf.append (String.intercalate "," fields)).append "]").append "]]"
  apply Head.of_prefix
  dsimp only [Tile.Construction.Passes.Tdn.Station.baseLab,
      Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Station.rawLab]
  simpa only [String.append_assoc] using h

theorem tdn_localLab_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
        tdn_baseLab_head _ _ hf

theorem tdn_transitionLab_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
        tdn_baseLab_head _ _ hf

theorem tdn_bridgeLab_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (n : Fin 2) (outgoing : Bool) : Head (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n
        outgoing) := by
  dsimp only [Tile.Construction.Passes.Tdn.Station.bridgeLab]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tdn_sa_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    Head (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  apply tdn_localLab_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Head g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Head g₁) (h₂ : Head g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Head g₁) (h₂ : Head g₂) (h₃ : Head g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Head incoming) (hedge : ∀ n, Head (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Head g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-- Route families are checked at their actual literal constructor. -/
theorem routeLabel_head (j : Pass) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-" ++ family ++ "[")) :
    Head (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  apply Head.of_prefix
  have h := (((hf.append (String.intercalate "," fields)).append "]").append "#").append
    (keyName j)
  dsimp only [Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
  simpa only [String.append_assoc] using h

theorem tailEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.tailEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem lowerEdge_head (j : Pass) (p : Bool) (first : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.lowerEdge j p first i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem westEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem headEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  dsimp only [Tile.Construction.Passes.Tdn.Route.headEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  (open Tile.Construction.Passes.Delay.Control in (
      (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                         ← String.append_assoc, String.reduceAppend]
                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                               (by decide +kernel))) | apply PrefixHead.append)))))))

theorem tailFork_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.tailFork j p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed,parityName,keyName]
  all_goals simp only [Bool.false_eq_true,↓reduceIte,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  all_goals split_ifs <;> (open Tile.Construction.Passes.Delay.Control in (
                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))))

theorem lowerStart_head (j : Pass) (p : Bool) (first : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.lowerStart j p first) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem westIn_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.westIn j p) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem westArrive_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.westArrive j p) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem upperStart_head (j : Pass) (p : Bool) :
    Head (Tile.Construction.Passes.Tdn.Route.upperStart j p) := by
  apply routeLabel_head
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact tdn_lo_head _ _ _
                                                                                              | exact tdn_nextLaunch_head _ _
                                                                                              | exact tdn_shear_head _ _
                                                                                              | exact tdn_guideIn_head _ _
                                                                                              | exact tdn_guideEdge_head _ _ _
                                                                                              | exact tdn_guideFork_head _ _
                                                                                              | exact tdn_reset_head _ _
                                                                                              | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                       ← String.append_assoc, String.reduceAppend]
                                                                                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                         exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                             (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                              | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                              | exact tdn_sa_head _ _ _
                                                                                              | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                              | exact tailEdge_head _ _ _
                                                                                              | exact tailFork_head _ _
                                                                                              | exact lowerStart_head _ _ _
                                                                                              | exact lowerEdge_head _ _ _ _
                                                                                              | exact westIn_head _ _
                                                                                              | exact westEdge_head _ _ _
                                                                                              | exact westArrive_head _ _
                                                                                              | exact upperStart_head _ _
                                                                                              | exact headEdge_head _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact tdn_lo_head _ _ _
                                   | exact tdn_nextLaunch_head _ _
                                   | exact tdn_shear_head _ _
                                   | exact tdn_guideIn_head _ _
                                   | exact tdn_guideEdge_head _ _ _
                                   | exact tdn_guideFork_head _ _
                                   | exact tdn_reset_head _ _
                                   | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                            ← String.append_assoc, String.reduceAppend]
                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                                   | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                                   | exact tdn_sa_head _ _ _
                                   | exact tdn_bridgeLab_head _ _ _ _ _
                                   | exact tailEdge_head _ _ _
                                   | exact tailFork_head _ _
                                   | exact lowerStart_head _ _ _
                                   | exact lowerEdge_head _ _ _ _
                                   | exact westIn_head _ _
                                   | exact westEdge_head _ _ _
                                   | exact westArrive_head _ _
                                   | exact upperStart_head _ _
                                   | exact headEdge_head _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact tdn_lo_head _ _ _
                                                                        | exact tdn_nextLaunch_head _ _
                                                                        | exact tdn_shear_head _ _
                                                                        | exact tdn_guideIn_head _ _
                                                                        | exact tdn_guideEdge_head _ _ _
                                                                        | exact tdn_guideFork_head _ _
                                                                        | exact tdn_reset_head _ _
                                                                        | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                 ← String.append_assoc, String.reduceAppend]
                                                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                                                                        | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                                                        | exact tdn_sa_head _ _ _
                                                                        | exact tdn_bridgeLab_head _ _ _ _ _
                                                                        | exact tailEdge_head _ _ _
                                                                        | exact tailFork_head _ _
                                                                        | exact lowerStart_head _ _ _
                                                                        | exact lowerEdge_head _ _ _ _
                                                                        | exact westIn_head _ _
                                                                        | exact westEdge_head _ _ _
                                                                        | exact westArrive_head _ _
                                                                        | exact upperStart_head _ _
                                                                        | exact headEdge_head _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact tdn_lo_head _ _ _
            | exact tdn_nextLaunch_head _ _
            | exact tdn_shear_head _ _
            | exact tdn_guideIn_head _ _
            | exact tdn_guideEdge_head _ _ _
            | exact tdn_guideFork_head _ _
            | exact tdn_reset_head _ _
            | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))
            | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                          ← String.append_assoc, String.reduceAppend]
                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                (by decide +kernel))) | apply PrefixHead.append)))))
            | exact tdn_sa_head _ _ _
            | exact tdn_bridgeLab_head _ _ _ _ _
            | exact tailEdge_head _ _ _
            | exact tailFork_head _ _
            | exact lowerStart_head _ _ _
            | exact lowerEdge_head _ _ _ _
            | exact westIn_head _ _
            | exact westEdge_head _ _ _
            | exact westArrive_head _ _
            | exact upperStart_head _ _
            | exact headEdge_head _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact tdn_lo_head _ _ _
                                                                                         | exact tdn_nextLaunch_head _ _
                                                                                         | exact tdn_shear_head _ _
                                                                                         | exact tdn_guideIn_head _ _
                                                                                         | exact tdn_guideEdge_head _ _ _
                                                                                         | exact tdn_guideFork_head _ _
                                                                                         | exact tdn_reset_head _ _
                                                                                         | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                  ← String.append_assoc, String.reduceAppend]
                                                                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                        (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                         | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                       ← String.append_assoc, String.reduceAppend]
                                                                                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                         exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                             (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                         | exact tdn_sa_head _ _ _
                                                                                         | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                         | exact tailEdge_head _ _ _
                                                                                         | exact tailFork_head _ _
                                                                                         | exact lowerStart_head _ _ _
                                                                                         | exact lowerEdge_head _ _ _ _
                                                                                         | exact westIn_head _ _
                                                                                         | exact westEdge_head _ _ _
                                                                                         | exact westArrive_head _ _
                                                                                         | exact upperStart_head _ _
                                                                                         | exact headEdge_head _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact tdn_lo_head _ _ _
                                                                                             | exact tdn_nextLaunch_head _ _
                                                                                             | exact tdn_shear_head _ _
                                                                                             | exact tdn_guideIn_head _ _
                                                                                             | exact tdn_guideEdge_head _ _ _
                                                                                             | exact tdn_guideFork_head _ _
                                                                                             | exact tdn_reset_head _ _
                                                                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | exact tdn_sa_head _ _ _
                                                                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                             | exact tailEdge_head _ _ _
                                                                                             | exact tailFork_head _ _
                                                                                             | exact lowerStart_head _ _ _
                                                                                             | exact lowerEdge_head _ _ _ _
                                                                                             | exact westIn_head _ _
                                                                                             | exact westEdge_head _ _ _
                                                                                             | exact westArrive_head _ _
                                                                                             | exact upperStart_head _ _
                                                                                             | exact headEdge_head _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · apply tdn_transitionLab_head; (open Tile.Construction.Passes.Delay.Control in (
                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                         ← String.append_assoc, String.reduceAppend]
                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                               (by decide +kernel))) | apply PrefixHead.append))))
  · split
    · apply tdn_transitionLab_head; (open Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append))))
    · exact tdn_lo_head _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Bool) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact tdn_lo_head _ _ _
                                                                          | exact tdn_nextLaunch_head _ _
                                                                          | exact tdn_shear_head _ _
                                                                          | exact tdn_guideIn_head _ _
                                                                          | exact tdn_guideEdge_head _ _ _
                                                                          | exact tdn_guideFork_head _ _
                                                                          | exact tdn_reset_head _ _
                                                                          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))
                                                                          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                          | exact tdn_sa_head _ _ _
                                                                          | exact tdn_bridgeLab_head _ _ _ _ _
                                                                          | exact tailEdge_head _ _ _
                                                                          | exact tailFork_head _ _
                                                                          | exact lowerStart_head _ _ _
                                                                          | exact lowerEdge_head _ _ _ _
                                                                          | exact westIn_head _ _
                                                                          | exact westEdge_head _ _ _
                                                                          | exact westArrive_head _ _
                                                                          | exact upperStart_head _ _
                                                                          | exact headEdge_head _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact tdn_lo_head _ _ _
                                        | exact tdn_nextLaunch_head _ _
                                        | exact tdn_shear_head _ _
                                        | exact tdn_guideIn_head _ _
                                        | exact tdn_guideEdge_head _ _ _
                                        | exact tdn_guideFork_head _ _
                                        | exact tdn_reset_head _ _
                                        | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                                        | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                        | exact tdn_sa_head _ _ _
                                        | exact tdn_bridgeLab_head _ _ _ _ _
                                        | exact tailEdge_head _ _ _
                                        | exact tailFork_head _ _
                                        | exact lowerStart_head _ _ _
                                        | exact lowerEdge_head _ _ _ _
                                        | exact westIn_head _ _
                                        | exact westEdge_head _ _ _
                                        | exact westArrive_head _ _
                                        | exact upperStart_head _ _
                                        | exact headEdge_head _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Bool) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_lo_head _ _ _
          | exact tdn_nextLaunch_head _ _
          | exact tdn_shear_head _ _
          | exact tdn_guideIn_head _ _
          | exact tdn_guideEdge_head _ _ _
          | exact tdn_guideFork_head _ _
          | exact tdn_reset_head _ _
          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))
          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                        ← String.append_assoc, String.reduceAppend]
                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                              (by decide +kernel))) | apply PrefixHead.append)))))
          | exact tdn_sa_head _ _ _
          | exact tdn_bridgeLab_head _ _ _ _ _
          | exact tailEdge_head _ _ _
          | exact tailFork_head _ _
          | exact lowerStart_head _ _ _
          | exact lowerEdge_head _ _ _ _
          | exact westIn_head _ _
          | exact westEdge_head _ _ _
          | exact westArrive_head _ _
          | exact upperStart_head _ _
          | exact headEdge_head _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Bool) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact tdn_lo_head _ _ _
                                      | exact tdn_nextLaunch_head _ _
                                      | exact tdn_shear_head _ _
                                      | exact tdn_guideIn_head _ _
                                      | exact tdn_guideEdge_head _ _ _
                                      | exact tdn_guideFork_head _ _
                                      | exact tdn_reset_head _ _
                                      | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                               ← String.append_assoc, String.reduceAppend]
                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                      | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                    ← String.append_assoc, String.reduceAppend]
                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply PrefixHead.append)))))
                                      | exact tdn_sa_head _ _ _
                                      | exact tdn_bridgeLab_head _ _ _ _ _
                                      | exact tailEdge_head _ _ _
                                      | exact tailFork_head _ _
                                      | exact lowerStart_head _ _ _
                                      | exact lowerEdge_head _ _ _ _
                                      | exact westIn_head _ _
                                      | exact westEdge_head _ _ _
                                      | exact westArrive_head _ _
                                      | exact upperStart_head _ _
                                      | exact headEdge_head _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Bool) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact tdn_lo_head _ _ _
                                      | exact tdn_nextLaunch_head _ _
                                      | exact tdn_shear_head _ _
                                      | exact tdn_guideIn_head _ _
                                      | exact tdn_guideEdge_head _ _ _
                                      | exact tdn_guideFork_head _ _
                                      | exact tdn_reset_head _ _
                                      | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                               ← String.append_assoc, String.reduceAppend]
                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                      | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                    ← String.append_assoc, String.reduceAppend]
                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply PrefixHead.append)))))
                                      | exact tdn_sa_head _ _ _
                                      | exact tdn_bridgeLab_head _ _ _ _ _
                                      | exact tailEdge_head _ _ _
                                      | exact tailFork_head _ _
                                      | exact lowerStart_head _ _ _
                                      | exact lowerEdge_head _ _ _ _
                                      | exact westIn_head _ _
                                      | exact westEdge_head _ _ _
                                      | exact westArrive_head _ _
                                      | exact upperStart_head _ _
                                      | exact headEdge_head _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact tdn_lo_head _ _ _
                                    | exact tdn_nextLaunch_head _ _
                                    | exact tdn_shear_head _ _
                                    | exact tdn_guideIn_head _ _
                                    | exact tdn_guideEdge_head _ _ _
                                    | exact tdn_guideFork_head _ _
                                    | exact tdn_reset_head _ _
                                    | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                             ← String.append_assoc, String.reduceAppend]
                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                    | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                  ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                        (by decide +kernel))) | apply PrefixHead.append)))))
                                    | exact tdn_sa_head _ _ _
                                    | exact tdn_bridgeLab_head _ _ _ _ _
                                    | exact tailEdge_head _ _ _
                                    | exact tailFork_head _ _
                                    | exact lowerStart_head _ _ _
                                    | exact lowerEdge_head _ _ _ _
                                    | exact westIn_head _ _
                                    | exact westEdge_head _ _ _
                                    | exact westArrive_head _ _
                                    | exact upperStart_head _ _
                                    | exact headEdge_head _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Bool) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_lo_head _ _ _
          | exact tdn_nextLaunch_head _ _
          | exact tdn_shear_head _ _
          | exact tdn_guideIn_head _ _
          | exact tdn_guideEdge_head _ _ _
          | exact tdn_guideFork_head _ _
          | exact tdn_reset_head _ _
          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))
          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                        ← String.append_assoc, String.reduceAppend]
                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                              (by decide +kernel))) | apply PrefixHead.append)))))
          | exact tdn_sa_head _ _ _
          | exact tdn_bridgeLab_head _ _ _ _ _
          | exact tailEdge_head _ _ _
          | exact tailFork_head _ _
          | exact lowerStart_head _ _ _
          | exact lowerEdge_head _ _ _ _
          | exact westIn_head _ _
          | exact westEdge_head _ _ _
          | exact westArrive_head _ _
          | exact upperStart_head _ _
          | exact headEdge_head _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact tdn_lo_head _ _ _
                                                                                             | exact tdn_nextLaunch_head _ _
                                                                                             | exact tdn_shear_head _ _
                                                                                             | exact tdn_guideIn_head _ _
                                                                                             | exact tdn_guideEdge_head _ _ _
                                                                                             | exact tdn_guideFork_head _ _
                                                                                             | exact tdn_reset_head _ _
                                                                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                             | exact tdn_sa_head _ _ _
                                                                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                             | exact tailEdge_head _ _ _
                                                                                             | exact tailFork_head _ _
                                                                                             | exact lowerStart_head _ _ _
                                                                                             | exact lowerEdge_head _ _ _ _
                                                                                             | exact westIn_head _ _
                                                                                             | exact westEdge_head _ _ _
                                                                                             | exact westArrive_head _ _
                                                                                             | exact upperStart_head _ _
                                                                                             | exact headEdge_head _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> (dsimp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> (try dsimp only)) <;>
          ((
              repeat (with_reducible first
                  | apply tile2_TS
                  | apply tile3_TS
                  | apply ite_TS
                  | apply withFace_TS
                  | exact OS_none
                  | apply OS_some
                  | exact tdn_lo_head _ _ _
                  | exact tdn_nextLaunch_head _ _
                  | exact tdn_shear_head _ _
                  | exact tdn_guideIn_head _ _
                  | exact tdn_guideEdge_head _ _ _
                  | exact tdn_guideFork_head _ _
                  | exact tdn_reset_head _ _
                  | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                  | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                ← String.append_assoc, String.reduceAppend]
                                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                      (by decide +kernel))) | apply PrefixHead.append)))))
                  | exact tdn_sa_head _ _ _
                  | exact tdn_bridgeLab_head _ _ _ _ _
                  | exact tailEdge_head _ _ _
                  | exact tailFork_head _ _
                  | exact lowerStart_head _ _ _
                  | exact lowerEdge_head _ _ _ _
                  | exact westIn_head _ _
                  | exact westEdge_head _ _ _
                  | exact westArrive_head _ _
                  | exact upperStart_head _ _
                  | exact headEdge_head _ _ _
                  | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_lo_head _ _ _
          | exact tdn_nextLaunch_head _ _
          | exact tdn_shear_head _ _
          | exact tdn_guideIn_head _ _
          | exact tdn_guideEdge_head _ _ _
          | exact tdn_guideFork_head _ _
          | exact tdn_reset_head _ _
          | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))
          | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                        ← String.append_assoc, String.reduceAppend]
                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                              (by decide +kernel))) | apply PrefixHead.append)))))
          | exact tdn_sa_head _ _ _
          | exact tdn_bridgeLab_head _ _ _ _ _
          | exact tailEdge_head _ _ _
          | exact tailFork_head _ _
          | exact lowerStart_head _ _ _
          | exact lowerEdge_head _ _ _ _
          | exact westIn_head _ _
          | exact westEdge_head _ _ _
          | exact westArrive_head _ _
          | exact upperStart_head _ _
          | exact headEdge_head _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Bool) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (tdn_reset_head _ _) (tailEdge_head _ _)
        (fun d g h => by cases h; exact tailFork_head _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact tdn_lo_head _ _ _
                                             | exact tdn_nextLaunch_head _ _
                                             | exact tdn_shear_head _ _
                                             | exact tdn_guideIn_head _ _
                                             | exact tdn_guideEdge_head _ _ _
                                             | exact tdn_guideFork_head _ _
                                             | exact tdn_reset_head _ _
                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]
                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                             | exact tdn_sa_head _ _ _
                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                             | exact tailEdge_head _ _ _
                                             | exact tailFork_head _ _
                                             | exact lowerStart_head _ _ _
                                             | exact lowerEdge_head _ _ _ _
                                             | exact westIn_head _ _
                                             | exact westEdge_head _ _ _
                                             | exact westArrive_head _ _
                                             | exact upperStart_head _ _
                                             | exact headEdge_head _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_head _ _ _) (lowerEdge_head _ _ _)
        (fun d g h => by cases h; exact westIn_head _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_head _ _ _) (lowerEdge_head _ _ _)
        (fun d g h => by cases h; exact westIn_head _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact tdn_lo_head _ _ _
                                             | exact tdn_nextLaunch_head _ _
                                             | exact tdn_shear_head _ _
                                             | exact tdn_guideIn_head _ _
                                             | exact tdn_guideEdge_head _ _ _
                                             | exact tdn_guideFork_head _ _
                                             | exact tdn_reset_head _ _
                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]
                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                             | exact tdn_sa_head _ _ _
                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                             | exact tailEdge_head _ _ _
                                             | exact tailFork_head _ _
                                             | exact lowerStart_head _ _ _
                                             | exact lowerEdge_head _ _ _ _
                                             | exact westIn_head _ _
                                             | exact westEdge_head _ _ _
                                             | exact westArrive_head _ _
                                             | exact upperStart_head _ _
                                             | exact headEdge_head _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact tdn_lo_head _ _ _
                                             | exact tdn_nextLaunch_head _ _
                                             | exact tdn_shear_head _ _
                                             | exact tdn_guideIn_head _ _
                                             | exact tdn_guideEdge_head _ _ _
                                             | exact tdn_guideFork_head _ _
                                             | exact tdn_reset_head _ _
                                             | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                      ← String.append_assoc, String.reduceAppend]
                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))
                                             | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                           ← String.append_assoc, String.reduceAppend]
                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                                             | exact tdn_sa_head _ _ _
                                             | exact tdn_bridgeLab_head _ _ _ _ _
                                             | exact tailEdge_head _ _ _
                                             | exact tailFork_head _ _
                                             | exact lowerStart_head _ _ _
                                             | exact lowerEdge_head _ _ _ _
                                             | exact westIn_head _ _
                                             | exact westEdge_head _ _ _
                                             | exact westArrive_head _ _
                                             | exact upperStart_head _ _
                                             | exact headEdge_head _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_head _ _) (headEdge_head _ _)
        (fun d g h => by cases h; exact tdn_nextLaunch_head _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Bool) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> dsimp only [baseTile,clearAndSet]
  all_goals (try split_ifs) <;> first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_shear_head _ _
          | (dsimp only [shearLabel]; exact tdn_shear_head _ _)
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact tdn_lo_head _ _ _
                                                                                     | exact tdn_nextLaunch_head _ _
                                                                                     | exact tdn_shear_head _ _
                                                                                     | exact tdn_guideIn_head _ _
                                                                                     | exact tdn_guideEdge_head _ _ _
                                                                                     | exact tdn_guideFork_head _ _
                                                                                     | exact tdn_reset_head _ _
                                                                                     | (apply tdn_localLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                              ← String.append_assoc, String.reduceAppend]
                                                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                    (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply tdn_transitionLab_head; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact tdn_sa_head _ _ _
                                                                                     | exact tdn_bridgeLab_head _ _ _ _ _
                                                                                     | exact tailEdge_head _ _ _
                                                                                     | exact tailFork_head _ _
                                                                                     | exact lowerStart_head _ _ _
                                                                                     | exact lowerEdge_head _ _ _ _
                                                                                     | exact westIn_head _ _
                                                                                     | exact westEdge_head _ _ _
                                                                                     | exact westArrive_head _ _
                                                                                     | exact upperStart_head _ _
                                                                                     | exact headEdge_head _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Tile.Construction.Family.Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

theorem component_head : FaceHead Tile.Construction.Family.F0Tdn.componentFamily := by
  apply faceHead_of_stock
  exact component_stock_TS

theorem tdn_foreign (j : Fin 4) : Foreign (tdnComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Family.F0Tdn.componentFamily.gen i))) e = some s at h
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he

end Tile.Construction.Passes.Delay.DepositTdnBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dly_state_prefix (s : DState) : SourcePrefix "DLY."
    (Tile.Construction.Passes.Delay.Control.stateName s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val <;> ((repeat (first | apply sourcePrefix_append | decide)))

theorem dly_lo_head (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (dly_state_prefix s)
  have he : (Parity.even == Parity.even) = true := rfl
  have ho : (Parity.odd == Parity.even) = false := rfl
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,ho,↓reduceIte,ht,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals ((
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem dly_north_head (μ : Mode) (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n => exact dly_lo_head μ p s n
  | _ => dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
         ((
             (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))))

theorem other_dly_head (g : Tile.Construction.Passes.Delay.Core.Label) (hg : OtherDly g) :
    Head (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  cases g with
  | north μ port => exact dly_north_head μ port
  | guide μ p s port =>
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> ((
                                                                           (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                              ← String.append_assoc, String.reduceAppend]
                                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                    (by decide +kernel))) | apply PrefixHead.append)))))))
  | excursion μ p s b =>
    change Head "UNUSED-EXCURSION-LABEL"
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | west g =>
    rcases g with ⟨μ,p,k,port⟩
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;> ((
                                                                         (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))))
  | route μ p k port =>
    cases port <;> try exact False.elim hg
    all_goals dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart μ p t => exact False.elim hg
  | gate μ p => exact False.elim hg

theorem dly_boundary_cases (g : Tile.Construction.Passes.Delay.Core.Label) (hg : ¬ OtherDly g) :
    (∃ μ p t, g = .resetStart μ p t) ∨
    (∃ μ p k, g = .route μ p k .tailFork) ∨
    (∃ μ p k n, g = .route μ p k (.excursionEdge n)) ∨
    (∃ μ p, g = .gate μ p) := by
  cases g with
  | resetStart μ p t => exact Or.inl ⟨μ,p,t,rfl⟩
  | gate μ p => exact Or.inr (Or.inr (Or.inr ⟨μ,p,rfl⟩))
  | route μ p k port =>
    cases port with
    | tailFork => exact Or.inr (Or.inl ⟨μ,p,k,rfl⟩)
    | excursionEdge n => exact Or.inr (Or.inr (Or.inl ⟨μ,p,k,n,rfl⟩))
    | _ => exact False.elim (hg trivial)
  | _ => exact False.elim (hg trivial)

theorem reset_chars (μ : Mode) (p : Parity) (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[13]? =
        some 's' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem tail_chars (μ : Mode) (p : Parity) (k : DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[13]? =
        some 't' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem excursion_char (μ : Mode) (p : Parity) (k : DKey) (n : Nat) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge n)).toList[7]? =
        some 'e' := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  repeat (apply char_append)
  decide

theorem dly_excursion_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.excursion μ p ph b f z n) r) :
    g = .route μ p (.deposit ph b f z) (.excursionEdge n) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
    (.excursion μ p ph b f z n) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query
      (query_stem (.excursion μ p ph b f z n)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,m,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · obtain ⟨hν,hq,hm,hl⟩ := Tile.Construction.Passes.Delay.DepositSignature.excursionSpell_reflect
        ν μ q p l (.deposit ph b f z) m n hb
      subst ν; subst q; subst m; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

theorem dlyRendered_not_E (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hno : ∀ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat),
      t e ≠ some (.route μ p (.deposit ph b f z) (.excursionEdge n))) :
    dlyRenderedTile j t ∉ Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro ht
  obtain ⟨e,μ,p,ph,b,f,z,n,r,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  rw [dlyRenderedTile_face] at he
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl,_⟩ := dly_excursion_preimage g j r μ p ph b f z n hspell
  exact hno _ μ p ph b f z n hg

end Tile.Construction.Passes.Delay.DepositFBoundary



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

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Whole physical deletion is impossible for any family whose actual
face classifier excludes every framed excursion signature. -/
theorem foreign_not_E (F : Tile.Construction.Family.Family String) (hF : Foreign F)
    (t : PhysicalTile 3 String) (ht : t ∈ F.stock) : t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      hE
  have hm : t ∈ F.fibre e (some (framedQuery (.excursion μ p ph b f z n) j)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hF.1 (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

end Tile.Construction.Seed.Seed



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

theorem tdn_station_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ ht))

theorem tdn_guide_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ht))

theorem tdn_fork_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)

theorem tdn_role_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (r : Tile.Construction.Passes.Tdn.Route.ShearedRole) :
    Tile.Construction.Passes.Tdn.Route.shearedRoleTile j p r ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_right _
    (Tile.Construction.Family.Family.mem_stock.mpr ⟨((j, p), r), rfl⟩)

theorem tdn_outerBase_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.Station.nativeStation j p b) :
    (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m).2 ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have hmove : Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m ∈
      Tile.Construction.Passes.Tdn.Station.outerBaseMoves j p b :=
    List.mem_map_of_mem hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmove
  have hbase : (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m).2 ∈
      Tile.Construction.Passes.Tdn.Station.stationBaseFamily.stock :=
    Tile.Construction.Family.Family.mem_stock.mpr
      ⟨⟨((j, p), b), i⟩, congrArg Prod.snd hi⟩
  apply tdn_station_summand
  rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_left _ hbase

theorem tdn_bridge_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdn.Station.bridgeTile j p b c k ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  apply tdn_station_summand
  rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Family.Family.mem_stock.mpr ⟨(((j, p), b), c, k), rfl⟩)

theorem tdn_srcOrdered_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation j p b) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hm
  have hb := tdn_outerBase_mem j p b v hv
  dsimp only at hm
  split_ifs at hm with hN hR
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
          Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .north k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .north k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
          Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .returning k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .returning k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · have h := List.mem_singleton.mp hm
    subst m
    exact hb

theorem tdn_srcGuide_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcGuide j p) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  apply tdn_guide_summand
  rw [Tile.Construction.Passes.Tdn.GuideFork.guideFamily_stock]
  refine Finset.mem_biUnion.mpr ⟨(j, p), Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr
    ⟨Tile.Construction.Passes.Tdm.GuideFamily.baseTile i,
      Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩, rfl⟩

theorem tdn_srcStation_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcStation j p b) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have h : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation j p b ∨
      m ∈ Tile.Construction.Passes.Tdn.StructJ.srcGuide j p ∨
      m = (Tile.Checker.TreeStock.pos 31 1 0,
        Tile.Construction.Passes.Tdn.GuideFork.forkTile j p) := by
    simpa only [Tile.Construction.Passes.Tdn.StructJ.srcStation, List.mem_append,
      List.mem_singleton, or_assoc] using hm
  rcases h with ho | hg | rfl
  · exact tdn_srcOrdered_mem j p b m ho
  · exact tdn_srcGuide_mem j p m hg
  · exact tdn_fork_summand
      (Tile.Construction.Family.Family.mem_stock.mpr ⟨(j, p), rfl⟩)

end

end Tile.Construction.Family.InstalledTdn



end

-- source: Tile.Construction.Passes.Delay.NativeLaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.NativeLaw

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control (Mode Parity DState)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Native.RotatedRef (faceMap dirR SpellFaithful FaceRel)

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.Stage.J (refDly)

theorem dlyN_faceMap (s : Fin 4) : dlyN s = faceMap (dirR s.val) (gS s) := by
  funext t d
  simp only [dlyN, faceMap, gS, GlueLift.liftTile_apply,
      Tile.Construction.Family.FrameAction.rotateTile_apply,
    Tile.Construction.Family.FrameAction.standard_rotDir_symm_apply,
        Tile.Construction.Family.FrameAction.standard_rotLabel, Option.map_map]
  have hs : s.val % 4 = s.val := Nat.mod_eq_of_lt s.isLt
  simp only [dirR, hs]
  rfl

open Tile.Construction.Passes.Delay.SpellFacts (StockLabel SpellFacts)

theorem lastC_append (x y : String) (hy : y ≠ "") : lastC (x ++ y) = lastC y := by
  have hy' : y.toList ≠ [] := by
    intro h; apply hy; exact String.toList_eq_nil_iff.mp h
  simp only [lastC, String.toList_append]
  rw [List.getLast?_append_of_ne_nil _ hy']

theorem lastC_gateBase (μ : Mode) (p : Parity) :
    lastC (Tile.Construction.Family.F0DelayTagged.gateBase μ p) = some ']' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  rw [lastC_append _ _ (by decide)]
  decide

theorem render_ne_zero (x : String) (k : Fin 4) (hk : k.val ≠ 0) :
    Tile.Construction.Family.F0TaggedCore.render (x, k) = x ++ ("@F" ++ toString k.val) := by
  simp [Tile.Construction.Family.F0TaggedCore.render, hk, String.append_assoc]

theorem lastC_tag (x : String) (k : Fin 4) (hk : k.val ≠ 0) :
    lastC (Tile.Construction.Family.F0TaggedCore.render (x, k)) =
      (if k.val = 1 then some '1' else if k.val = 2 then some '2' else some '3') := by
  rw [render_ne_zero x k hk, lastC_append _ _ (by fin_cases k <;> simp_all <;> decide)]
  fin_cases k <;> simp_all <;> decide

theorem render_zero (x : String) : Tile.Construction.Family.F0TaggedCore.render (x, 0) = x := by
  simp [Tile.Construction.Family.F0TaggedCore.render]

/-- **The frame rendering is injective on digit-free stems.** -/
theorem render_inj (x y : String) (k j : Fin 4) (hx : NoDigit x) (hy : NoDigit y)
    (h : Tile.Construction.Family.F0TaggedCore.render (x, k) =
        Tile.Construction.Family.F0TaggedCore.render (y, j)) :
    x = y ∧ k = j := by
  by_cases hk : k.val = 0 <;> by_cases hj : j.val = 0
  · have hk' : k = 0 := Fin.ext hk
    have hj' : j = 0 := Fin.ext hj
    subst hk' hj'
    simpa [Tile.Construction.Family.F0TaggedCore.render] using h
  · exfalso
    have hl := congrArg lastC h
    have hk' : k = 0 := Fin.ext hk
    subst hk'
    rw [render_zero, lastC_tag y j hj] at hl
    obtain ⟨h1, h2, h3⟩ := hx
    split_ifs at hl <;> simp_all
  · exfalso
    have hl := congrArg lastC h
    have hj' : j = 0 := Fin.ext hj
    subst hj'
    rw [render_zero, lastC_tag x k hk] at hl
    obtain ⟨h1, h2, h3⟩ := hy
    split_ifs at hl <;> simp_all
  · have hl := congrArg lastC h
    rw [lastC_tag x k hk, lastC_tag y j hj] at hl
    have hkj : k = j := by
      apply Fin.ext
      have hk4 := k.isLt
      have hj4 := j.isLt
      split_ifs at hl <;> simp_all <;> omega
    subst hkj
    rw [render_ne_zero x k hk, render_ne_zero y k hk] at h
    exact ⟨(String.append_left_inj _).mp h, rfl⟩

/-- A frozen frame label is the tagged rendering of its source label in that frame. -/
theorem label_eq_render (j : Fin 4) (x : String) :
    Tile.Construction.Frames.Frozen.label j x = Tile.Construction.Family.F0TaggedCore.render
        (x, j) := by
  by_cases hj : j.val = 0 <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Family.F0TaggedCore.render, hj,
      String.append_assoc]

/-- The RACE55 guide labels end in `]`, so they are digit-free. -/
theorem noDigit_guide (p : Bool) : NoDigit (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel
    p) := by
  have h : lastC (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) = some ']' :=
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel_last p
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> decide

/-- A spelling with a DELAY mode suffix is digit-free and is no guide label. -/
theorem modeSuffix_base {g : Label}
    (hq : Tile.Construction.Passes.Delay.FrameExclusion.InternalReceiverQuery zm g) :
    NoDigit (Tile.Construction.Passes.Delay.Spelling.spell g) ∧
      ∀ p, Tile.Construction.Passes.Delay.Spelling.spell g ≠
          Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p := by
  obtain ⟨stem, μ, hs⟩ := Tile.Construction.Passes.Delay.FrameExclusion.query_spell_mode_suffix hq
  have hl : lastC (Tile.Construction.Passes.Delay.Spelling.spell g) = some 'D' ∨
      lastC (Tile.Construction.Passes.Delay.Spelling.spell g) = some 'T' := by
    rw [hs]
    cases μ
    · left; rw [lastC_append _ _ (by decide)]; decide
    · right; rw [lastC_append _ _ (by decide)]; decide
  refine ⟨?_, fun p hp => ?_⟩
  · rcases hl with h | h <;> (refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> decide)
  · have hg : lastC (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) = some ']' :=
      Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel_last p
    rw [hp, hg] at hl
    rcases hl with h | h <;> exact absurd (Option.some.inj h) (by decide)

/-- A guide-separated stem is no guide label (frame zero of `GStem.guideFree`). -/
theorem gstem_ne_guide {x : String} (hx : Tile.Construction.Family.ApexSeamF0GuideFree.GStem x)
    (p : Bool) :
    x ≠ Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p := by
  intro h
  apply hx.guideFree 0 0 p
  rw [h]

/-- **The tagged base of every DELAY label** is digit-free and is no RACE55 guide label. -/
theorem taggedBase_ne_guide (g : Label) :
    NoDigit (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 ∧
      ∀ p, (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 ≠
          Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p := by
  cases g with
  | north μ a => exact modeSuffix_base (.north zm μ a)
  | guide μ p s a => exact modeSuffix_base (.guide zm μ p s a)
  | resetStart μ p k => exact modeSuffix_base (.resetStart zm μ p k)
  | west w => exact modeSuffix_base (.west zm w)
  | route μ p k a => exact modeSuffix_base (.route zm μ p k a)
  | excursion μ p k a =>
    have hx : Tile.Construction.Family.ApexSeamF0GuideFree.GStem "UNUSED-EXCURSION-LABEL" :=
      Tile.Construction.Family.ApexSeamF0GuideFree.GStem.litB (by decide +kernel)
    have hd : NoDigit "UNUSED-EXCURSION-LABEL" := by refine ⟨?_, ?_, ?_⟩ <;> decide
    exact ⟨hd, gstem_ne_guide hx⟩
  | gate μ p =>
    have hx : Tile.Construction.Family.ApexSeamF0GuideFree.GStem
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
      unfold Tile.Construction.Family.F0DelayTagged.gateBase
      repeat (first
        | exact Tile.Construction.Family.ApexSeamF0GuideFree.GStem.litB (by decide +kernel)
        | apply Tile.Construction.Family.ApexSeamF0GuideFree.GStem.append)
    refine ⟨?_, gstem_ne_guide hx⟩
    change NoDigit (Tile.Construction.Family.F0DelayTagged.gateBase μ p)
    refine ⟨?_, ?_, ?_⟩ <;> rw [lastC_gateBase] <;> decide

/-- **No native DELAY face is a framed RACE55 guide label**, in any pair of frames. -/
theorem gS_ne_guide (s : Fin 4) (l : Label) (j : Fin 4) (p : Bool) :
    gS s l ≠
        Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) := by
  intro h
  rw [label_eq_render] at h
  have h' : Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell l).1,
      (Tile.Construction.Family.F0DelayTagged.taggedSpell l).2 + s) =
      Tile.Construction.Family.F0TaggedCore.render
          (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p, j) := h
  have hb := taggedBase_ne_guide l
  exact hb.2 p (render_inj _ _ _ _ hb.1 (noDigit_guide p) h').1

/-- **No native DELAY tile is a deleted fork key**: on the guide face of the deleted key the
native tile shows either no glue or a non-guide label (`gS_ne_guide`). -/
theorem dlyN_not_delete6 (s : Fin 4) (t : PhysicalTile 3 Label) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (dlyN s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldKey,
      Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide, dlyN_faceMap] at hf
  dsimp only [faceMap] at hf
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp hf
  exact gS_ne_guide s l (side + 2) p hl

theorem dlyN_mem_platform (s : Fin 4) (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock) :
    dlyN s t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  have htag : GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell t ∈
      Tile.Construction.Family.F0.taggedFamily.stock := by
    rw [Tile.Construction.Family.F0.tagged_stock]
    refine Finset.mem_union_left _ ?_
    rw [Tile.Construction.Family.F0Four.mem_stock_iff]
    exact Or.inr (Or.inl ((Tile.Construction.Family.F0DelayTagged.mem_dlyTagged_iff _).mpr
        ⟨t, ht, rfl⟩))
  have hb : dlyN s t ∈ (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, htag, rfl⟩
  have h : dlyN s t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.f s)).stock := by
    change dlyN s t ∈ (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : dlyN s t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s, h⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm
      (dlyN_not_delete6 s t)

end Tile.Construction.Passes.Delay.NativeLaw



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Odd.PaintBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Odd.PaintBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Select.Select

open Tile.Construction.Chain.LiftOutBox (bfData outTables)

noncomputable section

/-- The repair changes no tile of the elbowed stock. -/
theorem corrected_stock (side : Fin 4) :
    (correctedOddData side).stock =
      (Tile.Construction.Family.Select.oddData side).elbow.stock := rfl

end

end Tile.Construction.Odd.PaintBoundary



end

-- source: Tile.Construction.Passes.Lift.ElbowRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ElbowRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Construction.Odd.PaintBoundary (correctedOddData)

noncomputable section

theorem data_odd_stock (side : Fin 4) :
    (sourceData side true).stock =
      (Tile.Construction.Family.Select.oddData side).elbow.stock :=
  Tile.Construction.Odd.PaintBoundary.corrected_stock side

theorem sourceString_mem (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (sourceData side odd).stock) :
    sourceString side odd t ∈
      (Tile.Construction.Family.Select.stationStringFamily side).stock := by
  have hp : GlueLift.liftTile (fun l => (odd, l)) t ∈
      (Tile.Construction.Passes.Cbp.Elbow.cbp side).stock := by
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
    cases odd with
    | false =>
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    | true =>
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift]
  exact Finset.mem_image.mpr ⟨_, hp, rfl⟩

end

end Tile.Construction.Passes.Lift.ElbowRows



end

-- source: Tile.Construction.Odd.RowStock
section

set_option autoImplicit false

namespace Tile.Construction.Odd.RowStock

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling (spell sideSpell nativeSpell?)

open Tile.Construction.Family.ApexSeamF0GuideFree (GSep GStem GuideFree)

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

open Tile.Construction.Passes.Lift.ElbowRows (render sourceString sourceData)

noncomputable section

/-- Two replacements that never start inside a guide-separated literal keep it as
the stem (the `GSep` twin of `Tile.Construction.Family.AlphabetPresenter.lit_two_replace_z`). -/
theorem lit_two_replace_g (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : GSep L) :
    GStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

/-- A CBP-native side-zero spelling, re-sided, is guide-stemmed. -/
theorem cbp_sideSpell_gstem (d : Fin 4) (x : String) (hx : CBPNative x) :
    GStem (sideSpell d x) := by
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
    exact lit_two_replace_g _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

/-- The invalid marker, re-sided, is guide-stemmed. -/
theorem cbp_invalid_gstem (d : Fin 4) (n : Nat) :
    GStem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Every CBP face spelling is guide-stemmed**, given the codebook certificate. -/
theorem cbp_spell_gstem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    GStem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_gstem d l.2.1
  | some x => exact cbp_sideSpell_gstem d x (cbp_native_class hcb l.1 l.2 x h)

end

end Tile.Construction.Odd.RowStock



end

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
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

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

/-- The seam repair of a tile of a non-F family is not a deleted DELAY tile. -/
theorem seam_not_E {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  by_cases h : ∃ (k : Fin 4) (p : Bool), T =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p
  · obtain ⟨k,p,rfl⟩ := h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    intro hE
    obtain ⟨e,μ,q,ph,b,f',z,n,j,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _
        hE
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_ne_seamFork _ j k p e he
  · push Not at h
    rw [Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne T h]
    exact Tile.Construction.Seed.Seed.foreign_not_E _
        (Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign f hf) T hT

/-- **The seam step**: the seam repair of a tile of a non-F family is a U* tile. -/
theorem seam_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (seam_mem_U5 hT)
      (seam_not_E hf hT)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Passes.Cbp.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Stock

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.StationLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The station rendering is the `Tile.Construction.Passes.Lift.ElbowRows` rendering. -/
theorem render_eq (side : Fin 4) (odd : Bool) (t : PTile) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            t) =
      Tile.Construction.Passes.Lift.ElbowRows.render side odd t := by
  unfold Tile.Construction.Passes.Lift.ElbowRows.render
      Tile.Construction.Passes.Lift.ElbowRows.sourceString
  congr 1
  funext q
  simp only [GlueLift.liftTile_apply, Option.map_map]
  rfl

theorem source_stock (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (cbpData side odd).stock) : t ∈ (Tile.Construction.Passes.Lift.ElbowRows.sourceData
        side odd).stock := by
  cases odd with
  | false => exact ht
  | true => rw [Tile.Construction.Passes.Lift.ElbowRows.data_odd_stock]; exact ht

/-- **No rendered CBP tile is an old fork.** -/
theorem render_ne_oldFork (side : Fin 4) (odd : Bool) (t : PTile) :
    ∀ (j : Fin 4) (p : Bool), Tile.Construction.Passes.Lift.ElbowRows.render side odd t ≠
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
  intro j p he
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
  rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
  simp only [Tile.Construction.Passes.Lift.ElbowRows.render,
      Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Passes.Lift.ElbowRows.sourceString,
    GlueLift.liftTile_apply, Option.map_map] at hf
  obtain ⟨l, -, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact Tile.Construction.Family.ApexSeamF0GuideFree.GStem.guideFree
    (Tile.Construction.Odd.RowStock.cbp_spell_gstem
        Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced side (odd, l))
    _ _ p hlab

/-- **A rendered tile of the side's stock is a U* tile.** -/
theorem render_mem_star (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (cbpData side odd).stock) :
    Tile.Construction.Passes.Lift.ElbowRows.render side odd t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : Tile.Construction.Passes.Lift.ElbowRows.render side odd t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).stock := by
    change Tile.Construction.Passes.Lift.ElbowRows.render side odd t ∈
        (Tile.Construction.Family.Select.physicalFamily side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union.mpr
    left
    exact Tile.Construction.Passes.Lift.ElbowRows.sourceString_mem side odd t
        (source_stock side odd t ht)
  have hfix := Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _
      (render_ne_oldFork side odd t)
  rw [← hfix]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .cbp side) trivial hfam

/-- The heads of the live keys are extras. -/
theorem exitHeadB_mem (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    ∀ k ∈ D.liveKeys, D.head k ∈ D.extras := by
  intro k hk
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact (List.mem_filter.mp hmem).1

theorem wf_head_mem {D : Data} (hW : D.WF) : ∀ k ∈ D.liveKeys, D.head k ∈ D.extras := by
  obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
  exact exitHeadB_mem D hhd

theorem cbp_head_mem (side : Fin 4) (odd : Bool) :
    ∀ k ∈ (cbpData side odd).liveKeys, (cbpData side odd).head k ∈ (cbpData side odd).stock := by
  intro k hk
  apply ((cbpData side odd).mem_stock _).2 (Or.inr ?_)
  unfold cbpData at hk ⊢
  cases odd with
  | false => exact wf_head_mem (even_wf side) k hk
  | true => exact wf_head_mem (odd_wf side) k hk

end Tile.Construction.Passes.Cbp.Stock



end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

/-- A continuing route splits into its prefix and the rest. -/
theorem mem_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L) :
    m ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece μ p k
        (0 - 1 + 32 * (L : ℤ)) 0 ∨
      m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece at hm
  simp only [List.mem_append] at hm ⊢
  tauto

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Intake.DeliveryPrefixStock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

open Tile.Construction.Intake.DeliveryMoves

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem stationRaw_stock (side : Fin 4) (odd : Bool) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) (hr : r ∈ (cbpData side odd).rows) :
    ∀ m ∈ stationRaw side odd L c r, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Cbp.Stock.render_eq]
  exact Tile.Construction.Passes.Cbp.Stock.render_mem_star side odd _
    ((cbpData side odd).tile_mem_stock r hr slot hslot)

open Tile.Construction.Family.ApexSeamF0GuideFree in
theorem route_spell_guideFree (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    Tile.Construction.Family.ApexSeamF0GuideFree.GuideFree
        (Tile.Construction.Family.SelectKeyedRoute.spell side odd key p) := by
  apply GStem.guideFree
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case bterm =>
      cases odd <;> exact GStem.litB (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.parityName]; decide)
    all_goals
      simp only [Tile.Construction.Seed.RootedNative.str_toString, ← String.append_assoc]
      (open Tile.Construction.Family Tile.Construction.Family.ApexSeamF0GuideFree Tile.Construction.Prefix.ProbeTailForkReplacementDesign in (repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Seed.RootedNative.str_toString]
    (open Tile.Construction.Family Tile.Construction.Family.ApexSeamF0GuideFree Tile.Construction.Prefix.ProbeTailForkReplacementDesign in (repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem routeTile_mem_star (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    routeTile side odd key r ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfam : routeTile side odd key r ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
      (.cbp side)).stock := by
    change routeTile side odd key r ∈ (Tile.Construction.Family.Select.physicalFamily side).stock
    apply Tile.Construction.Frames.Frozen.mem_stock_image
    rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union.mpr
    right
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Family.SelectKeyedRoute.stringFamily side) ⟨odd,key,r⟩
  have hn : ∀ (j : Fin 4) (p : Bool), routeTile side odd key r ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j p he
    have hf := congrFun he (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm)
    rw [Tile.Construction.Family.ApexSeamF0GuideFree.oldFork_guide] at hf
    simp only [routeTile, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply,
        Option.map_map] at hf
    obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hf
    exact route_spell_guideFree side odd key l _ _ p hlabel
  rw [← Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ hn]
  exact Tile.Construction.Intake.Stock.seam_mem_star (f := .cbp side) trivial hfam

/-- Every reset key has one of the four live key ids. -/
theorem keyId_mem (key : Tile.Construction.Family.SelectKeyedRoute.Key) : keyId key ∈
    [0, 1, 2, 3] := by
  cases key <;> decide

theorem key_mem (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    keyId key ∈ (cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys side odd]
  exact keyId_mem key

open Tile.Construction.Seed.RootedNative (replace_hit replace_keep)

theorem native_mem_star_of_queryfree (F : Tile.Construction.Family.Family String)
    (t : PhysicalTile 3 String)
    (hnative : t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (j : Fin 4)
        (e : Direction 3),
      F.fibre e (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
          j)) = ∅) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      he
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem tdn_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent
      turn)
  · exact Tile.Construction.Native.KeyParams.frameTile_mem_platform turn t ht
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent turn) i
  · exact (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdn_foreign turn).1

theorem tdnStation_stock (w : WordVersion) (pass : Fin 12) (p : Bool)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.tdnStation w pass p c).moves
        turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact tdn_mem_star turn _ (Tile.Construction.Family.InstalledTdn.tdn_srcStation_mem pass p _ b hb)

theorem tdnRoute_stock (w : WordVersion) (pass : Fin 12) (p : Bool) (turn : Fin 4)
    (hw : 0 < w.bits.length) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.tdnRoute w pass p).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p)) w.bits.length).map
          Prod.snd :=
    List.mem_map_of_mem ha
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeBody_roles _ _ hw] at hs
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  apply tdn_mem_star
  rw [show GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL r) =
    Tile.Construction.Passes.Tdn.Route.shearedRoleTile pass p r from
        Tile.Construction.Passes.Tdn.RouteJ.roleTileL_spell pass p r]
  exact Tile.Construction.Family.InstalledTdn.tdn_role_mem pass p r

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

/-- Exact installed U* implication for any typed source member
whose physical faces exclude E's characteristic signature. -/
theorem old_delay_mem_star (j : Fin 4)
    (T : PhysicalTile 3 Label)
    (hstock : T ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (hno : NoExc T) :
    delayTile j T ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star
  · change Tile.Construction.Passes.Delay.NativeLaw.dlyN j T ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet
    exact Tile.Construction.Passes.Delay.NativeLaw.dlyN_mem_platform j T hstock
  · change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j T ∉
      Tile.Construction.Passes.Delay.DepositRepairStock.E
    exact Tile.Construction.Passes.Delay.DepositFBoundary.dlyRendered_not_E j T hno

theorem station_no_exc (T : PhysicalTile 3 Label)
    (hT : T ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock) : NoExc T := by
  intro e ν q ph bit first final n
  exact Tile.Construction.Passes.Delay.StructuralWestExclusion.stationFamily_noRoute
    e ν q (.deposit ph bit first final) (.excursionEdge n) T hT

/-- Entire genuine station list; the arbitrary control state is safe,
because this list is never the DELAY keyed deposit-prefix route. -/
theorem delayStation_mem_star (run : DelayRun)
    (col : Fin run.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayStation run col).moves j) :
    m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change m ∈
    (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits col.val)
      (run.word.bits[col.val]'col.isLt)).map
      (fun a => (Position.translate (columnOrigin run.word.bits.length col.val) a.1,
        delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock :=
    (Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff a.2).mpr
      ⟨run.mode, run.parity,
        Engine.stateAt (.delay run.initial) run.word.bits col.val,
        run.word.bits[col.val]'col.isLt, a.1, ha⟩
  have hfull : a.2 ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock :=
    (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff a.2).mpr (Or.inl hs)
  exact old_delay_mem_star j a.2 hfull (station_no_exc a.2 hs)

theorem serial_no_exc
    (xs : List Tile.Construction.Passes.Delay.StructuralRouteGeometry.Pt)
    (producer : Tile.Construction.Passes.Delay.StructuralRouteGeometry.Pt)
    (incoming : Label) (edge : Nat → Label)
    (last : Option (Direction 3 × Label))
    (i : Fin xs.length)
    (hi : SafeLabel incoming)
    (he : ∀ q, SafeLabel (edge q))
    (hl : ∀ d g, last = some (d,g) → SafeLabel g) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile xs producer incoming edge
        last i) := by
  intro e ν q ph bit first final n
  exact Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    xs producer incoming edge last i
    (.route ν q (.deposit ph bit first final) (.excursionEdge n))
    (hi ν q ph bit first final n)
    (fun l => he l ν q ph bit first final n)
    (fun d g hf => hl d g hf ν q ph bit first final n) e

theorem lower_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x 0
        first).length) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first
        x 0 i) := by
  change NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun r => .route μ p k (.lowerEdge first r))
    (some (Tile.Checker.TreeStock.xm,
      .west ⟨μ,p,k,.entrance⟩)) i)
  apply serial_no_exc
  · intro ν q ph bit b f n; simp
  · intro r ν q ph bit b f n; simp
  · intro d g hf ν q ph bit b f n
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp

theorem head_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (x : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints x 0).length) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile μ p k
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) x 0 i) := by
  change NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints x 0) (x,8,5)
    (.route μ p k .upperStart)
    (fun r => .route μ p k (.headEdge r))
    (some (Tile.Checker.TreeStock.zp,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k)) i)
  apply serial_no_exc
  · intro ν q ph bit b f n; simp
  · intro r ν q ph bit b f n; simp
  · intro d g hf ν q ph bit b f n
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp [Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch]

theorem prefix_idle_no_exc (μ : Mode) (p : Parity) (ph : Nat)
    (x : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x 0
        (.idle ph)).length) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p (.idle ph) x 0
        i) := by
  change NoExc (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x 0 (.idle ph)) (x,1,0)
    (.resetStart μ p (.live (.idle ph)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p (.idle ph))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p (.idle ph)) i)
  apply serial_no_exc
  · intro ν q phase bit b f n; simp
  · intro r ν q phase bit b f n
    simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
  · intro d g hf ν q phase bit b f n
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
      Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨_, rfl⟩
    simp

theorem fork_no_exc (μ : Mode) (p : Parity) (k : DKey) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k) := by
  intro e ν q ph bit b f n h
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile] at h
  split_ifs at h <;> cases h

theorem middle_no_exc (μ : Mode) (p : Parity) (k : DKey) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile μ p k) := by
  intro e ν q ph bit b f n h
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile] at h
  split_ifs at h <;> cases h

theorem west_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) :
    NoExc (Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p k i) := by
  intro e ν q ph bit b f n h
  change (Tile.Construction.Passes.Delay.West.westTile μ p k i e).map Label.west =
    some (.route ν q (.deposit ph bit b f) (.excursionEdge n)) at h
  cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
  | none => simp [hw] at h
  | some w => simp [hw] at h

theorem segment_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) {a : Position 3 × PhysicalTile 3 Label}
    (ha : a ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k first
        x 0) : NoExc a.2 := by
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact lower_no_exc μ p k first x i
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact west_no_exc μ p k i
  · have he := List.mem_singleton.mp ha
    subst a
    exact middle_no_exc μ p k

theorem continuing_after_prefix_no_exc (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) {a : Position 3 × PhysicalTile 3 Label}
    (ha : a ∈ (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L).drop
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L : Int)-1) 0
          k).length) : NoExc a.2 := by
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · have he := List.mem_singleton.mp ha
      subst a
      exact fork_no_exc μ p k
    · obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
      exact segment_no_exc μ p k _ _ ha
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact head_no_exc μ p k _ i

/-- All emitted idle-route tiles survive. The actual key equality from
the constructor supplies every semantic premise. -/
theorem delayIdle_mem_star (run : DelayRun) (ph : Nat)
    (hkey : run.key = .idle ph) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayIdle run ph hkey).moves j) :
    m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change m ∈
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity (.idle ph) 0 0 run.word.bits.length).map
      (fun a => (a.1, delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hk : keyOf run.finalState = .idle ph := hkey
  have hlive : (keyOf run.finalState).live = true := by rw [hk]; rfl
  have hcont : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true := by
    rw [hk]; rfl
  have ha' : a ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity (keyOf run.finalState) 0 0 run.word.bits.length := by
    simpa only [hk] using ha
  have hr : a.2 ∈ Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily.stock :=
    Tile.Construction.Passes.Delay.StructuralRouteCoverage.continuingPiece_mem
      run.mode run.parity run.finalState hlive hcont
      0 run.word.bits.length a ha'
  have hfull : a.2 ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock :=
    (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff a.2).mpr (Or.inr hr)
  have hno : NoExc a.2 := by
    rcases Tile.Construction.Passes.Delay.Cube.mem_continuing run.mode run.parity (.idle ph)
      run.word.bits.length ha with hpref | hrest
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpref
      exact prefix_idle_no_exc run.mode run.parity ph
        (0 - 1 + 32 * (run.word.bits.length : Int)) i
    · apply continuing_after_prefix_no_exc run.mode run.parity
        (.idle ph) run.word.bits.length
      rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
      exact hrest
  exact old_delay_mem_star j a.2 hfull hno

/-- A continuing deposit uses NO old excursion prefix: that prefix
has been consumed by delayNew's newTile list. -/
theorem delayTail_mem_star (run : DelayRun)
    (dep : ∃ ph bit first final,
      run.key = .deposit ph bit first final)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (j : Fin 4) {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.delayTail run dep hcont).moves j) :
    m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change m ∈
    ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity run.key 0 0 run.word.bits.length).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
          (32 * (run.word.bits.length : Int) - 1) 0 run.key).length).map
      (fun a => (a.1, delayTile j a.2)) at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hlive : (keyOf run.finalState).live = true := by
    change run.key.live = true
    obtain ⟨ph, bit, first, final, hk⟩ := dep
    rw [hk]; rfl
  have hc : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true := hcont
  have hraw : a ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity (keyOf run.finalState) 0 0 run.word.bits.length :=
    List.mem_of_mem_drop ha
  have hr : a.2 ∈ Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily.stock :=
    Tile.Construction.Passes.Delay.StructuralRouteCoverage.continuingPiece_mem
      run.mode run.parity run.finalState hlive hc
      0 run.word.bits.length a hraw
  have hfull : a.2 ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock :=
    (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff a.2).mpr (Or.inr hr)
  exact old_delay_mem_star j a.2 hfull
    (continuing_after_prefix_no_exc
      run.mode run.parity run.key run.word.bits.length ha)

theorem delayNew_mem_star (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) : ∀ m ∈ (SourcePiece.delayNew run dep).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact Tile.Construction.Passes.Delay.DepositRepairStock.new_mem_star _ turn i

theorem outStation_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (c : Fin w.bits.length) (tr : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side odd
        w.bits c)
    (turn : Fin 4) : ∀ m ∈ (SourcePiece.outStation w side odd c tr).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  stationRaw_stock side odd w.bits.length c.val tr.row tr.row_mem

theorem outExtra_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.outExtra w side odd ex).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  have he := List.mem_singleton.mp hm
  subst m
  dsimp only
  rw [Tile.Construction.Passes.Cbp.Stock.render_eq]
  apply Tile.Construction.Passes.Cbp.Stock.render_mem_star
  apply Tile.Construction.Passes.Cbp.Stock.cbp_head_mem
  rw [ex.live]
  exact key_mem side odd .bterm

theorem bterm_stock (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) (turn : Fin 4) :
    ∀ m ∈ (SourcePiece.bterm w side odd ex).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role _ a ha
  dsimp only
  rw [hr]
  exact routeTile_mem_star side odd .bterm r

theorem at_bits_nonempty
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext} {frame : NativeFrame}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx frame) :
    ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The actual whole-pass shear is covered by the installed LIFT family. -/
theorem lift1_stock (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 w.bits) = some key)
    (turn : Fin 4) (hw : w.bits ≠ []) :
    ∀ m ∈ (SourcePiece.lift1 w p key live).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact lft_mem_star turn _ (Tile.Construction.Family.Family.mem_stock.mpr
    (Tile.Construction.Passes.Lift.PaintLiftStock.lift1_pass_mem p key w.bits hw a ha))

/-- COPY retains its actual word and final launch; only its tile types use
reference-pass generator witnesses. -/
theorem copy_stock (w : WordVersion) (p : Parity) (pass : Fin 2) (mode : Bool)
    (turn : Fin 4) (hw : w.bits ≠ []) :
    ∀ m ∈ (SourcePiece.copy w p pass mode).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact lft_mem_star turn _ (Tile.Construction.Family.Family.mem_stock.mpr
    (Tile.Construction.Passes.Lift.PaintLiftStock.copy_pass_mem p pass mode w.bits hw a ha))

/-- Every actual arm source piece is installed. `At` supplies the positive
word length needed by whole-pass and keyed-route coverage. -/
theorem sourcePiece_stock_of_at_proof {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (P : SourcePiece) (frame : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context frame) :
    ∀ m ∈ P.moves frame.turn, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  cases P with
  | outStation w side odd c tr => exact outStation_stock w side odd c tr frame.turn
  | outExtra w side odd ex => exact outExtra_stock w side odd ex frame.turn
  | bterm w side odd ex => exact bterm_stock w side odd ex frame.turn
  | lift1 w p key live => exact lift1_stock w p key live frame.turn (at_bits_nonempty hA)
  | copy w p pass mode => exact copy_stock w p pass mode frame.turn (at_bits_nonempty hA)
  | travelStation w p mode c => exact travelStation_stock w p mode c frame.turn
  | travelRoute w p mode key live => exact travelRoute_stock w p mode key live frame.turn
  | delayStation run c =>
      intro m hm
      exact delayStation_mem_star run c frame.turn hm
  | delayIdle run phase hk =>
      intro m hm
      exact delayIdle_mem_star run phase hk frame.turn hm
  | delayNew run dep => exact delayNew_mem_star run dep frame.turn
  | delayTail run dep cont =>
      intro m hm
      exact delayTail_mem_star run dep cont frame.turn hm
  | tdmStation w pass mode p c => exact tdmStation_stock w pass mode p c frame.turn
  | tdmRoute w pass mode p =>
      exact tdmRoute_stock w pass mode p frame.turn
        (List.length_pos_of_ne_nil (at_bits_nonempty hA))
  | tdnStation w pass p c => exact tdnStation_stock w pass p c frame.turn
  | tdnRoute w pass p =>
      exact tdnRoute_stock w pass p frame.turn
        (List.length_pos_of_ne_nil (at_bits_nonempty hA))

end

end Tile.Construction.Intake.DeliveryPrefixStock



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryPrefixStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId) in
open Tile.Construction.Intake.DeliveryLinks (Move) in
open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf) in
open Tile.Construction.Passes.Delay.Core (Label) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (P : SourcePiece) (frame : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context frame),
    ∀ m ∈ P.moves frame.turn, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  @Tile.Construction.Intake.DeliveryPrefixStock.sourcePiece_stock_of_at_proof
end
