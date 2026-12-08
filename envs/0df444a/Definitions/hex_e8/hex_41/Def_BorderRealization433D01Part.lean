-- Prove2me | Definitions.hex_e8.hex_41.Def_BorderRealization433D01Part
-- name    : BorderRealization433D01Part
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:15:53.02892+00:00
-- url     : https://prove2.me/theorems/e841482a-7022-5e52-b0bf-8097afef9aa1
-- title:
--   Residue values and output sites of a signed calculation
-- statement:
--   The range and placement data describe the signed result on a fixed stage of physical memory. They give the residue values and output sites used in the local tally. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalResidueRAMStage.lean

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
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
-- OAI.Computability.BorderVNP.DiagonalAdmissibleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

theorem stretch_one (ρ : ℝ) (n : ℕ) : 1 ≤ stretch ρ n :=
  Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^ρ) from
    by simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Width clipping fixes every admissible source record. -/
theorem Record.clipProfile_eq (r : Record) (hr : r.ProfileWidthOK) : r.clipProfile = r := by
  cases r with
  | profile c p w hist rs => simp [clipProfile, Nat.min_eq_right (show w ≤ hist.length from hr)]
  | zero | equal | box => rfl

/-- The complete native emitter produces the original public guard sequence on admissible data. -/
theorem Directory.clipProfiles_eq (D : Directory) (hd : D.ProfileWidths) : D.clipProfiles = D := by
  have hr : D.records.map Record.clipProfile = D.records := by
    simpa using List.map_congr_left (g := id) (fun r h => r.clipProfile_eq (hd r h))
  unfold clipProfiles
  rw [hr]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectorySigns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Such a factor emits a positive observation on every passing row. -/
def Factor.SignFree : Factor → Prop
  | .sign .. => False
  | _ => True

/-- All tables physically stored in this packet have positive observations. -/
def Directory.SignFree (D : Directory) : Prop := ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.SignFree

theorem Factor.observe_sign {f : Factor} (h : f.SignFree) (bank : ℕ → Bool) (off copy : ℕ)
    {o : Bool × Option ℕ} (ho : f.observe bank off copy = some o) : o.1 = false := by
  cases f with
  | sign => cases h
  | truth ws rs | unary ws rs =>
    simp only [observe] at ho
    split at ho
    · cases ho; rfl
    · cases ho
  | gadget ws rs =>
    simp only [observe] at ho
    cases he : rs[word bank (ws.map (off+·))]? <;> simp only [he,Option.map_none,Option.map_some] at ho
    all_goals cases ho <;> rfl

theorem occurrence_factor {D : Directory} (h : D.SignFree) {o : Occurrence} (hm : o ∈ D.occurrences) :
    o.factor.SignFree := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hm
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
    obtain ⟨_,_,hmapped⟩ := List.mem_flatMap.mp hr
    obtain ⟨f,hf,eqo⟩ := List.mem_map.mp hmapped
    subst o
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem D.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) _ hf
    · rw [List.getD_eq_default D.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hr

theorem all_signs (xs : List Occurrence) (h : ∀ a ∈ xs, a.factor.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)}
    (hm : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) = some os) :
    ∀ o ∈ os, o.1 = false := by
  induction xs generalizing os with
  | nil => simp at hm; subst os; simp
  | cons a xs ih =>
    cases ha : a.factor.observe bank a.offset a.copy with
    | none => simp [List.mapM_cons,ha] at hm
    | some b =>
      cases hs : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) with
      | none => simp [List.mapM_cons,ha,hs] at hm
      | some bs =>
        simp [List.mapM_cons,ha,hs] at hm
        subst os
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ht
        · exact Factor.observe_sign (h _ List.mem_cons_self) bank a.offset a.copy ha
        · exact ih (fun x hx => h _ (.tail _ hx)) hs o ht

theorem Directory.SignFree.signs {D : Directory} (h : D.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)} (hs : D.observations bank = some os) : ∀ o ∈ os, o.1=false :=
  all_signs D.occurrences (fun _ ha => occurrence_factor h ha) bank hs

theorem xor_false (xs : List (Bool × Option ℕ)) (h : ∀ x ∈ xs, x.1 = false) :
    (xs.map Prod.fst).foldl Bool.xor false = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.foldl_cons,h a List.mem_cons_self]
    exact ih fun x hx => h x (.tail _ hx)

/-- The local signed sum contributes exactly one on each passing assignment;
this includes every selected zero-valued field coefficient. -/
theorem Directory.SignFree.weight_eq {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.observations bank = some os ∧ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧
      countsValid bank D.reportedCounts os then 1 else 0 := by
  classical
  unfold Directory.weight
  cases hs : D.observations bank with
  | none => simp
  | some os => simp only [Option.some.injEq,exists_eq_left',xor_false os (h.signs bank hs),Bool.false_eq_true,ite_false]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCellEntries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {Param Gadget E : Type*} [CommSemiring E]

/-- The tagged version of an original gadget table position. -/
theorem interpret_gadget (value : Gadget → E) (g : Gadget) :
    interpret (Param := Param) value (gadget g) = C (value g) := by
  rw [gadget, interpret_passed]
  simp

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- The ordinary parameter-ring contraction is the sum of the interpreted
counter records of its complete bit assignments. -/
theorem value_eq_tag_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z, interpret value (assignmentEntry N tags z outside) := by
  simp [Network.value, assignmentEntry, Network.read]

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingSelectorProfile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- Each word has a unique valid fixed-width bit encoding. -/
theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

/-- The origin accepts precisely one assignment of selector bits per word. -/
theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in
/-- Contraction over all binary spokes sums each word once, even when
some field-valued local weights cancel. Unused codes contribute zero. -/
theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

/-- The contraction equals the ordinary product of the `j` selected
network tensors on their original external slots. -/
theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in
/-- The histogram network, including all binary selector spokes and the
ordinal banks of internal assignments, realizes the profile tensor of
Definition 3.1 with no multiplicity factors. -/
theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped BigOperators Classical

variable {A B R : Type*}

/-- Insert the live bits at their selected slots and put zero in every unused slot. -/
noncomputable def zeroExtend (e : A ↪ B) (w : A → Bool) : B → Bool :=
  Function.extend e w (fun _ => false)

/-- The extended assignment agrees with the original bit in each live slot. -/
@[simp] theorem zeroExtend_image (e : A ↪ B) (w : A → Bool) (a : A) :
    zeroExtend e w (e a) = w a := e.injective.extend_apply w _ a

/-- An unused position receives the pinned bit zero. -/
theorem zeroExtend_unused (e : A ↪ B) (w : A → Bool) {b : B} (h : b ∉ Set.range e) :
    zeroExtend e w b = false := Function.extend_apply' w _ b h

/-- Restricting the zero extension to live positions gives back the entire assignment. -/
@[simp] theorem zeroExtend_restrict (e : A ↪ B) (w : A → Bool) : zeroExtend e w ∘ e = w :=
  funext (zeroExtend_image e w)

/-- A padded assignment that satisfies all unused pins is reconstructed by restriction. -/
theorem zeroExtend_of_pinned (e : A ↪ B) (w : B → Bool)
    (h : ∀ b ∉ Set.range e, w b = false) : zeroExtend e (w ∘ e) = w := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    exact zeroExtend_image e _ a
  · exact (zeroExtend_unused e _ hb).trans (h b hb).symm

/-- Summing over the padded words with all unused bits pinned to zero retains
exactly one copy of each original word's weight. -/
theorem sum_pinned [Fintype A] [Fintype B] [AddCommMonoid R]
    (e : A ↪ B) (weight : (A → Bool) → R) :
    (∑ a : B → Bool, if (∀ s ∉ Set.range e, a s = false) then weight (a ∘ e) else 0) =
      ∑ y : A → Bool, weight y := by
  symm
  apply Fintype.sum_of_injective (zeroExtend e)
  · intro u v h
    simpa only [zeroExtend_restrict] using congrArg (fun w : B → Bool => w ∘ e) h
  · intro w hw
    apply ite_eq_right
    intro hp
    exact hw ⟨w ∘ e, zeroExtend_of_pinned e w hp⟩
  · intro y
    rw [ite_eq_left (fun _ h => zeroExtend_unused e y h), zeroExtend_restrict]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Chart coordinates obtained by moving the nonzero coordinate `x k` to the front. -/
def chart (k : ι) (x : ι → K) : ι → K :=
  fun i => (if i = k then 1 else x i) / x k

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

variable {h β H w : ℕ}

/-- Extending a contribution by zero on all rejected binary indices preserves
its finite sum. This includes all extra rows of the padded matrix. -/
theorem PinCodec.sum_decode {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}
    (codec : PinCodec I d) (f : I → A) :
    ∑ b, (codec.decode b).elim 0 f = ∑ i, f i := by
  have henc (i) := (codec.decode_eq_some (codec.encode i) i).mpr rfl
  let inc : I ↪ (Fin d → Bool) := ⟨codec.encode, fun i j he =>
    Option.some.inj ((henc i).symm.trans (he ▸ henc j))⟩
  calc
    _ = ∑ b ∈ Finset.univ.map inc, (codec.decode b).elim 0 f := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro b _ hb
      cases h : codec.decode b with
      | none => rfl
      | some i =>
        exact (hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ((codec.decode_eq_some _ _).mp h).symm⟩)).elim
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (codec.decode (codec.encode i)).elim 0 f = _
      rw [henc]
      rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingIdentity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- The bundled antipodal tensor is the product of the equality tests on all its slots. -/
theorem antipodalTensor_bundle (x : Ports (fun _ : Fin D × Bool => t * m)) :
    antipodalTensor K D (t*m) x =
      ∏ j : Fin t, antipodalTensor K D m (fun p => Network.portSlices x (j,p)) := by
  classical
  have hslice : (∀ i : Fin D, x (i, false) = x (i, true)) ↔
      ∀ (j : Fin t) (i : Fin D),
        Network.portSlices x (j, (i,false)) = Network.portSlices x (j, (i,true)) := by
    constructor
    · intro h j i
      funext k
      exact congrFun (h i) _
    · intro h i
      funext k
      obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (h j i) l
  unfold antipodalTensor
  by_cases h : ∀ i : Fin D, x (i,false) = x (i,true)
  · simp [h, hslice.mp h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt hslice.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- For each pin, compose its query polynomial with the universal integral
parse table and then take coefficients in the chosen characteristic. -/
noncomputable def substituted (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    MvPolynomial
      (VPVNP.GrammarLabel (Fin (k + 1) × Bool) (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1)) K :=
  ∑ links, ∏ proc,
    map (Int.castRingHom K) (ParseTable.table _ k s (pairedQuery layout pins links proc))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)}

namespace PowerWords

variable (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N)

/-- Extract each selected bit at its one physical owner. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := words.site (t,p,j)
  words.selected v (edges v) (ports v) (t,p,j)

/-- Even if a single box contains many unary occurrences and opposite
endpoints receive different words, every parameter power is tallied once. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (words.localUse edges ports t) := by
  simp_rw [words.exact]
  rw [Finset.sum_comm]
  have h (w : PowerSlot Team Param b) :
      (∑ v, slotPower w (words.selected v (edges v) (ports v) w)) =
        slotPower w (words.selected (words.site w) (edges _) (ports _) w) := by
    apply Finset.sum_eq_single (words.site w)
    · intro v _ hv
      have hfalse : words.selected v (edges v) (ports v) w = false := by
        cases hbit : words.selected v (edges v) (ports v) w with
        | false => rfl
        | true => exact False.elim (hv (words.located v _ _ w hbit).symm)
      simp [hfalse]
    · simp
  simp_rw [h]
  simp only [PowerSlot, Fintype.sum_prod_type, slotPower, batchExponent,
    Finsupp.single_finsetSum, localUse]
  rfl

variable {Extra E : Type*} [Fintype Extra] (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- The subtotals of the actual grouped host factors and the extra cube positions. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := words.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Every passing grouped host and packet term evaluates to the monomial
specified by the subtotals of the respective cells and cube vertices. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (words.localTally edges ports extra owner).exponents
        ((words.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (words.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact words.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- Transport grouped words across cutting and sewing. New local boxes
may contain arbitrarily many scalar gadget factors. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerWords Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site w := .inl (words.site w)
  selected := (N.cut S).sewTables G (N.cutTables S words.selected) (fun _ _ _ _ => false)
  located v z x w hbit := by
    rcases v with old | new
    · exact congrArg Sum.inl (words.located old _ _ w hbit)
    · contradiction
  exact v z x := by
    rcases v with old | new
    · exact words.exact old _ _
    · change (counters (inner new _ _)).1 = ∑ w, slotPower w false
      simp only [slotPower_false, Finset.sum_const_zero]
      exact hzero new _ _

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- There is at most one contribution per position. -/
theorem count_le (m : ℕ → Bool) (i : ℕ) : count m i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : m i <;> simp [count,h] <;> omega

theorem next_canonical (m : ℕ → Bool) (i k : ℕ) :
    next (m i) (fun s => decide (count m i = s)) k = decide (count m (i+1) = k) := by
  cases hm : m i <;> cases k <;> simp [next,count,hm]

/-- Each auxiliary bit has the unique value prescribed by the true prefix count. -/
theorem valid_iff (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) :
    Valid copies cap m flags ↔ ∀ i ≤ copies, ∀ k ≤ cap, flags i k = decide (count m i = k) := by
  constructor
  · rintro ⟨h₀,hs⟩ i
    induction i with
    | zero =>
      intro _ k hk
      simpa [count, eq_comm] using h₀ k hk
    | succ i ih =>
      intro hi k hk
      rw [hs i (by omega) k hk, ← next_canonical, next, next, ih (by omega) k hk, ih (by omega) (k-1) (by omega)]
  · intro h
    refine ⟨fun k hk => ?_, fun i hi k hk => ?_⟩
    · simpa [count, eq_comm] using h 0 (Nat.zero_le _) k hk
    · rw [h (i+1) (by omega) k hk, ← next_canonical, next, next, h i hi.le k hk, h i hi.le (k-1) (by omega)]

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- This test includes the full range check, so out-of-width rows cannot alias
in-range rows. -/
theorem wordIs_correct («as» : List NatExpr) (j : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    (wordIs «as» j).eval e bank = true ↔ word bank («as».map (NatExpr.eval e)) = j := by
  induction «as» generalizing j with
  | nil => simp [wordIs, Term.eval, word, eq_comm]
  | cons a «as» ih =>
    simp only [wordIs, Term.eval, Bool.and_eq_true, Term.eval_equal,
      List.map_cons, word]
    rw [ih]
    by_cases hb : bank (a.eval e) = true
    · simp [hb]; omega
    · have hz := Bool.eq_false_iff.mpr hb
      simp [hz]; omega

/-- Table selection reads precisely the row addressed by the local bits. -/
theorem rowTest_correct {α : Type} («as» : List NatExpr) (test : α → Bool) (rows : List α)
    (e : List ℕ) (bank : ℕ → Bool) :
    (rowTest «as» test rows).eval e bank = true ↔
      ∃ v, rows[word bank («as».map (NatExpr.eval e))]? = some v ∧ test v = true := by
  simp only [rowTest, Term.eval_any, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨⟨v, i⟩, hm, hv⟩, ht⟩
    cases h : test v <;> simp [h] at hv
    subst_vars
    rw [wordIs_correct] at ht
    refine ⟨v, ?_, h⟩
    simpa [ht] using (List.mem_zipIdx_iff_getElem?.mp hm)
  · rintro ⟨v, hv, h⟩
    let i := word bank («as».map (NatExpr.eval e))
    exact ⟨wordIs «as» i, ⟨(v, i), List.mem_zipIdx_iff_getElem?.mpr hv, by simp [h]⟩,
      (wordIs_correct ..).mpr rfl⟩

/-- The selected row address uses the same actual wire numbers as the one-copy
table's denotation. -/
theorem tableWires_eval (offset : NatExpr) (wires : List ℕ) (e : List ℕ) :
    (tableWires offset wires).map (NatExpr.eval e) = wires.map (offset.eval e + ·) := by
  simp [tableWires, List.map_map, Function.comp_def, NatExpr.eval]

/-- The compiled validity check accepts just the successful one-copy reads. -/
theorem factorPass_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorPass off copy f).eval e bank = true ↔
      (f.observe bank (off.eval e) (copy.eval e)).isSome := by
  cases f with
  | truth wires rows => simp [factorPass, Factor.observe, rowTest_correct, tableWires_eval]
  | sign wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | gadget wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | unary i p => simp [factorPass, Factor.observe, Term.eval, NatExpr.eval]; exact decide_eq_true_iff

/-- The bit emitted into the sign accumulator is the sign of the selected row. -/
theorem factorSign_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (b : Bool) (g : Option ℕ) (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSign off f).eval e bank = b := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSign, rowTest_correct, tableWires_eval, hv]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGuessBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- A block of actual binary guess instructions sums once over every physical
top-of-stack vector, in the order in which offsets subsequently address it. -/
theorem value_guessBlock (n : ℕ) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (List.replicate n .guess ++ ops) f bank =
      ∑ x : Fin n → Bool, value ops f (List.ofFn x ++ bank) := by
  induction n generalizing ops with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [value, Fin.consEquiv, Finset.sum_add_distrib, add_comm]

/-- Failed acceptance remains zero through arbitrary guesses and later tests. -/
theorem value_failed (ops : List Op) (minus : Bool) (v : List Bool) :
    value ops ⟨false, minus⟩ v = 0 := by
  induction ops generalizing minus v with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [value, Op.effect, ih]

/-- Discarding a block restores the untouched data and preserves both flags. -/
theorem value_discardBlock (pushed bank : List Bool) (ops : List Op) (f : Flags) :
    value (discardBlock pushed.length ++ ops) f (pushed ++ bank) = value ops f bank := by
  induction pushed with
  | nil => rfl
  | cons b xs ih =>
    change value (([.literal false, .nand, .guard] ++ discardBlock xs.length) ++ ops) f
      (b :: xs ++ bank) = _
    rw [List.append_assoc]
    cases b <;> cases f with | mk ok minus => cases ok <;> exact ih

end CellMacro

namespace CellSparse

/-- Stack lookup agrees with a finite vector at every address in the freshly
guessed prefix. The remaining stack may have arbitrary contents. -/
theorem lookup_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    lookup (List.ofFn x ++ tail) i.val = x i := by
  simp [lookup, List.head?_drop, List.getElem?_append_left, i.isLt]

/-- An offset past the guessed prefix reads the untouched continuation bank,
including the zero extension past its end. -/
theorem lookup_after_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : ℕ) :
    lookup (List.ofFn x ++ tail) (n + i) = lookup tail i := by
  simp [lookup, List.drop_append, List.drop_eq_nil_of_le]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

/-- At a binary row the first consumed bit uniquely determines the child dictionary. -/
theorem mem_choose_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (l h : Q) (op : C q = .choose l h) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w (t+1) q s ↔
      (∃ tail, bs = false :: tail ∧ (tail,v) ∈ leaves C w t l s) ∨
      (∃ tail, bs = true :: tail ∧ (tail,v) ∈ leaves C w t h s) := by
  rw [leaves,op]
  simp only [Finset.mem_disjUnion,mem_prefix]

end FieldReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalEnds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- Before expanding any packets, their two end words agree. This is a
bijection between all shared bit assignments on padded slots and the
singleton bits together with one word per antipodal pair in every packet. -/
def commonEquiv (n d blocks width : ℕ) :
    (Slot n d blocks width → Bool) ≃
      (SingleSlot n d blocks width → Bool) ×
        (Packet n d blocks → Vertex n → Fin width → Bool) :=
  ((splitSlot n d blocks width).arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.prodComm _ _).trans
      ((Equiv.refl _).prodCongr ((Equiv.curry _ _ _).trans
        (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))))

/-- With shared antipodal bits, reading either end is inverse to the slot
reindexing, including pairs with no live wires and empty block families. -/
theorem readEnd_common {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (pairs : Packet n d blocks → Vertex n → Fin width → Bool) (dst : Bool)
    (slot : Slot n d blocks width) :
    readEnd single (fun p e => pairs p e.1) dst slot =
      (commonEquiv n d blocks width).symm (single, pairs) slot := by
  change _ = Sum.elim (fun s => pairs s.1 s.2.1 s.2.2) single (splitSlot n d blocks width slot)
  unfold readEnd
  cases splitSlot n d blocks width slot <;> rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTableSpecialization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

/-- One integral equation per demand-tensor coordinate. Its variables are the
matrix positions, so even equal-valued entries retain distinct addresses. -/
noncomputable def tableEquation (K s : ℕ) (a : ∀ v, DemandBasis n b h v) :
    MvPolynomial (TableEntry n b h K s) ℤ :=
  C (targetCoeff a) - ∑ u : Selector n K h, term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a

theorem eval_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    eval₂Hom (Int.castRingHom R) x (term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a) =
      term x u a := by
  simp only [term, map_sum, map_prod, eval₂Hom_X']

/-- The vanishing of the explicit integral equations is equivalent to the exact
ordinary tensor identity over the current coefficient ring. -/
theorem validTables_iff_equations (x : TableEntry n b h K s → R) :
    ValidTables x ↔ ∀ a, eval₂Hom (Int.castRingHom R) x (tableEquation K s a) = 0 := by
  simp only [ValidTables, tableEquation, map_sub, eval₂Hom_C, map_sum, eval_term, sub_eq_zero]

/-- Read the fixed cube matrices using one shared index per supply edge.
The right side tests every original antipodal wire and allows loops to retain
their separate endpoint slots. -/
theorem ValidTables.read {x : TableEntry n b h K s → R} (hx : ValidTables x)
    (a : ∀ v, DemandBasis n b h v) :
    (∑ u : Selector n K h, ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
      ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩) =
      ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then (1 : R) else 0 := by
  calc
    _ = ∑ u, term x u a := by
      apply Finset.sum_congr rfl
      intro u _
      unfold term
      apply Finset.sum_congr _ fun _ _ => rfl
      exact congrArg (@Fintype.elems ((e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e)))
        (Subsingleton.elim _ _)
    _ = (Int.castRingHom R) (targetCoeff a) := (hx a).symm
    _ = _ := by simp only [targetCoeff, map_prod, apply_ite, map_one, map_zero]

/-- Specialize all local matrices without changing the underlying cube, its
ports, any edge width, or its exact ordinary sum. -/
theorem ValidTables.specialize {E : Type*} [CommRing E] {x : TableEntry n b h K s → R}
    (hx : ValidTables x) (y : TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (TableEntry n b h K s) ℤ, eval₂Hom (Int.castRingHom R) x q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables y :=
  (validTables_iff_equations y).mpr fun a => hrel _ ((validTables_iff_equations x).mp hx a)

/-- Joint relations of the paid shortening and cube tuple preserve the latter
as well, using the right-hand block of the same specialization. -/
theorem ValidTables.specializeWith {F E : Type*} [Field F] [Field E] {D m : ℕ}
    (e : Crossing.PaidIdentity F D m) {x : TableEntry n b h K s → F} (hx : ValidTables x)
    (y : e.Entry ⊕ TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (e.Entry ⊕ TableEntry n b h K s) ℤ,
      eval₂Hom (Int.castRingHom F) (Sum.elim e.entry x) q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables (y ∘ Sum.inr) := by
  apply hx.specialize
  intro q hq
  have hs := hrel (rename (Sum.inr : TableEntry n b h K s → e.Entry ⊕ TableEntry n b h K s) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using hs

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridRepeat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

/-- Split every physical cable word into its consecutive one-copy words. -/
def repeatWords : (N.repeatGrid b).Assignment ≃ (Fin b → N.Assignment) where
  toFun z i e := Profile.blocks (z e) i
  invFun a e := Profile.blocks.symm (fun i => a i e)
  left_inv z := funext fun e => Profile.blocks.symm_apply_apply (z e)
  right_inv a := by funext i e; exact congrFun (Profile.blocks.apply_symm_apply (fun j => a j e)) i

variable {R : Type*} [CommSemiring R]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

/-- The same chosen entries, cast into the finite chart field, satisfy every
joint relation from the original shortening and cube. -/
theorem AdvisedBranch.preserves_tables {R : CommonField G aux q k s ord}
    (chart : AdvisedBranch R) :
    PreservesTables G aux (algebraMap R.E₀ chart.E ∘ R.entry) := by
  intro f hf
  have h := congrArg (algebraMap R.E₀ chart.E) (R.preserves f hf)
  rw [map_zero] at h
  have hc : (algebraMap R.E₀ chart.E).comp (Int.castRingHom R.E₀) =
      Int.castRingHom chart.E := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hc, Function.comp_def] using h

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellStackTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

theorem stay_eq (t : Tapes m) (q : Control Q m) :
    (stay q (head t)).apply none t = t := by funext i; rfl

theorem push_eq (e : K ≃ Fin m) (k : K) (b : Bool) (q : Q) (t : Tapes m) :
    let u := (seek q (e k) b (head t)).apply none t
    values e ((write q (e k) b (head u)).apply none u) =
      Function.update (values e t) k (b :: values e t k) := by
  dsimp only
  funext j
  by_cases hj : j = k
  · subst j
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, hj, hn]

theorem tail_digits (xs : List (Option Bool)) :
    digits (xs.head?.getD none :: xs.tail) = digits xs := by
  cases xs <;> rfl

theorem pop_eq (e : K ≃ Fin m) (k : K) (f : Option Bool → Q) (t : Tapes m) :
    values e ((pop f (e k) (head t)).apply none t) =
      Function.update (values e t) k (values e t k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    cases h : (t (e k)).head <;>
      simp [values, pop, TapeCommand.apply, head, SymbolTape.move, digits, h, tail_digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, pop, TapeCommand.apply, head, SymbolTape.move, hj, hn]

omit [DecidableEq K] in
theorem head_eq (e : K ≃ Fin m) (k : K) (t : Tapes m) :
    (values e t k).head? = (t (e k)).head := by cases h : (t (e k)).head <;> simp [values, h, digits]

/-- At twice the stack clock the native machine has precisely the same signed count and
stops on every branch exactly when the stack machine does. -/
theorem simulation (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool)
    (fuel : ℕ) (q : Q) (t : Tapes m) :
    (TapeStops (table e program neg) none (2*fuel) (.ready q) t ↔
      StopsWithin program fuel q (values e t)) ∧
    tapePaths (table e program neg) none (2*fuel) (.ready q) t =
      TeamStack.paths program neg fuel q (values e t) := by
  induction fuel generalizing q t with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : program q with
    | halt ok => simp [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h]
    | goto r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ih r t
    | choose l r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ⟨and_congr (ih l t).1 (ih r t).1, congrArg₂ (· + ·) (ih l t).2 (ih r t).2⟩
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, pop, stay]
      rw [← pop_eq e k f t, head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u)
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, seek, write]
      rw [← push_eq e k b r t]
      exact hp

theorem digits_map (xs : List Bool) : digits (xs.map some) = xs := by
  induction xs with | nil => rfl | cons b xs ih => simp [digits, ih]

/-- Loading the ordinary private input tape places exactly the incoming bit string on its
named port, with all the other stacks empty. -/
theorem values_input (e : K ≃ Fin m) (i : K) (xs : List Bool) :
    values e (input none some (e i) xs) = Function.update (fun _ => []) i xs := by
  funext k
  by_cases h : k = i
  · subst k
    cases xs with
    | nil => simp [values, input, digits]
    | cons b xs => simp [values, input, digits, digits_map]
  · have he : e k ≠ e i := fun eq => h (e.injective eq)
    simp [values, input, h, he, digits]

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFieldDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.FieldDecoder

open VPVNP.RAMTape

theorem pop_input (bits bits' : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .input bits' = bank bits' a s := by
  funext k; cases k <;> simp [bank]

theorem pop_count (bits : List Bool) (a s a' : ℕ) :
    Function.update (bank bits a s) .count (List.replicate a' true) = bank bits a' s := by
  funext k; cases k <;> simp [bank]

theorem pop_scratch (bits : List Bool) (a s s' : ℕ) :
    Function.update (bank bits a s) .scratch (List.replicate s' true) = bank bits a s' := by
  funext k; cases k <;> simp [bank]

theorem push_count (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .count (true :: List.replicate a true) = bank bits (a+1) s := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

theorem push_scratch (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .scratch (true :: List.replicate s true) = bank bits a (s+1) := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

theorem double_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (3*a+1) (.double b) (bank bits a s)
      (.restore b) (bank bits 0 (2*a+s)) := by
  induction a generalizing s with
  | zero =>
    simp only [mul_zero, zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact .nil ..
  | succ a ih =>
    rw [Nat.mul_succ, show 3*a+3+1 = (3*a+1)+1+1+1 by omega, Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    rw [show 2*a+2+s = 2*a+(s+1+1) by omega]; exact ih _

theorem restore_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (2*s+1) (.restore b) (bank bits a s) (.low b) (bank bits (s+a) 0) := by
  induction s generalizing a with
  | zero =>
    simp only [mul_zero, zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact .nil ..
  | succ s ih =>
    rw [Nat.mul_succ, show 2*s+2+1 = (2*s+1)+1+1 by omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    rw [show s+1+a = s+(a+1) by omega]; exact ih _

/-- The finite-control parser expands the compact binary field privately and preserves
the following fields, including for a zero-length digit string and leading zeroes. -/
theorem run (bs suffix : List Bool) (a : ℕ) :
    StackRuns code (steps a bs) .tag (bank (frame bs ++ suffix) a 0) .done
      (bank suffix (magnitude a bs) 0) := by
  induction bs generalizing a with
  | nil =>
    simp only [frame, steps, magnitude, List.cons_append, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact .nil ..
  | cons b bs ih =>
    let s := frame bs ++ suffix
    have d := double_run s b a 0
    rw [Nat.add_zero] at d
    have r := restore_run s b 0 (2*a)
    rw [Nat.add_zero] at r
    have lo : StackRuns code 1 (.low b) (bank s (2*a) 0) .tag (bank s (2*a+b.toNat) 0) := by
      cases b <;> ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one]) <;> exact .nil ..
    have next := (((d.trans r).trans lo).trans (ih (2*a+b.toNat)))
    rw [steps, show 7*a+5+steps (2*a+b.toNat) bs =
      ((3*a+1 + (2*(2*a)+1) + 1) + steps (2*a+b.toNat) bs)+1+1 by omega]
    simp only [frame, List.cons_append, magnitude]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact next

theorem magnitude_ge (a : ℕ) (bs : List Bool) : a ≤ magnitude a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact le_trans (by omega : a ≤ 2*a+b.toNat) (ih _)

/-- The tape cost is linear in the number of digits times the magnitude actually used.
This permits small local offsets to be supplied in a common padded word format. -/
theorem steps_le (a : ℕ) (bs : List Bool) :
    steps a bs ≤ (7*magnitude a bs+5)*bs.length+1 := by
  induction bs generalizing a with
  | nil => simp [steps, magnitude]
  | cons b bs ih =>
    have hg := magnitude_ge (2*a+b.toNat) bs
    have hr := ih (2*a+b.toNat)
    simp only [steps, magnitude, List.length_cons, Nat.mul_succ]
    omega

end CellMacro.FieldDecoder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK effect effect_runs)

/-- Coordinate and increment words at the successive record addresses. -/
def RecordsAt {w : ℕ} (m : Memory w) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | p, r :: rs => (m p).val = r.1 ∧ (m (p+1)).val = r.2 ∧ RecordsAt m (p+2) rs

/-- Total natural increment delivered to one physical tally address. -/
def incrementAt (base a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => (if base+r.1 = a then r.2 else 0) + incrementAt base a rs

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteCellCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

theorem idFacts (vs : List ℕ) :
    ((vs.map fun v => (false,some v)).filterMap Prod.snd) = vs ∧
    (((vs.map fun v => (false,some v)).map Prod.fst).foldl Bool.xor false) = false := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    constructor
    · change v :: _ = v :: vs
      rw [ih.1]
    · exact ih.2

variable [Field F]

end FieldDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSignedResult
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

theorem map_read_some {α β : Type*} (read : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM read = some ys) : xs.map read = ys.map some := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map (List.map some)) h
  | cons x xs ih =>
    cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs] at h
    subst ys
    simp [hx, ih _ hs]

theorem all_present_iff {α β : Type*} (read : α → Option β) (xs : List α) :
    xs.all (fun x => (read x).isSome) = (xs.mapM read).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs, ih]

theorem fold_ok {α : Type*} (read : α → Option (Bool × Option ℕ)) (xs : List α) (f : Flags) :
    (xs.foldl (fun flags o => updateObservation (read o) flags) f).ok =
      (f.ok && xs.all (fun x => (read x).isSome)) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    exact Bool.and_assoc ..

/-- After an absent factor the success flag stays false, regardless of the incoming flags. -/
theorem factorFlags_none (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (hobs : D.observations bank = none) : (D.factorFlags bank f).ok = false := by
  unfold Directory.factorFlags
  rw [fold_ok, all_present_iff]
  change (f.ok && (D.observations bank).isSome) = false
  simp [hobs]

theorem fold_present (obs : List (Bool × Option ℕ)) (f : Flags) :
    (obs.map some).foldl (fun flags z => updateObservation z flags) f =
      ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  induction obs generalizing f with
  | nil => rfl
  | cons z zs ih => simpa [updateObservation] using ih (updateObservation (some z) f)

/-- Successful reads retain the input guard and accumulate exactly the recorded sign bits. -/
theorem factorFlags_some (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (obs : List (Bool × Option ℕ)) (hobs : D.observations bank = some obs) :
    D.factorFlags bank f = ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  have hm := map_read_some (readObservation bank) D.occurrences obs hobs
  change D.occurrences.foldl _ f = _
  have h := fold_present obs f
  rw [← hm, List.foldl_map] at h
  exact h

theorem selected_in_list (obs : List (Bool × Option ℕ)) (id : ℕ) :
    (obs.map some).countP (fun z => (z.bind Prod.snd) == some id) =
      (obs.filterMap Prod.snd).count id := by
  induction obs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o <;> simp [List.countP_cons, List.count_cons, ih]

/-- Count each selected gadget exactly once per occurrence, with repetitions retained. -/
theorem selected_count (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (id : ℕ) :
    D.occurrences.countP (selected id bank) = (obs.filterMap Prod.snd).count id := by
  have h := selected_in_list obs id
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.countP_map] at h
  exact h

theorem range_in_list (obs : List (Bool × Option ℕ)) (limit : ℕ) :
    (obs.map some).all (fun z => (z.bind Prod.snd).all (fun a => decide (a < limit))) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  induction obs with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o with
    | none => exact ih
    | some a =>
      change (decide (a < limit) && _) = true ↔ ∀ x ∈ a :: zs.filterMap Prod.snd, x < limit
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons]

/-- Scanning all selected identifiers detects precisely the out-of-range observations. -/
theorem selectedInRange_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (limit : ℕ) :
    D.occurrences.all (selectedInRange limit bank) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  have h := range_in_list obs limit
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.all_map] at h
  exact h

/-- The full range and per-position equality tests are exactly the directory's count predicate. -/
theorem countsValid_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) :
    countsValid bank D.reportedCounts obs ↔
      D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
        ∀ id : Fin D.reportedCounts.length,
          D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id] := by
  simp only [countsValid, selectedInRange_iff D bank obs hobs, selected_count D bank obs hobs]

/-- Combine any implementations of the record, count and range tests with the actual factor
sweep. The signed output is the incoming multiplicity times the exact directory weight. -/
theorem Directory.weight_eq_signedGuards (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (wires counts : Bool)
    (hw : wires = true ↔ ∀ r ∈ D.records, r.Valid D.boxes bank)
    (hc : counts = true ↔ D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
      ∀ id : Fin D.reportedCounts.length,
        D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id]) :
    let g := D.factorFlags bank ⟨f.ok && wires, f.minus⟩
    TeamTape.haltWeight (g.ok && counts) g.minus =
      TeamTape.haltWeight f.ok f.minus * D.weight bank := by
  dsimp only
  cases hobs : D.observations bank with
  | none => simp [factorFlags_none D bank _ hobs, Directory.weight, hobs, TeamTape.haltWeight]
  | some obs =>
    have hpass : wires = true ∧ counts = true ↔
        (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs :=
      and_congr hw (hc.trans (countsValid_iff D bank obs hobs).symm)
    rw [factorFlags_some D bank _ obs hobs]
    have hxor (b : Bool) : (obs.map Prod.fst).foldl Bool.xor b =
        (b ^^ (obs.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := obs.map Prod.fst) (a₁ := b) (a₂ := false))
    simp only [Directory.weight, hobs, ← hpass, hxor f.minus, TeamTape.haltWeight]
    cases f.ok <;> cases f.minus <;> cases wires <;> cases counts <;>
      cases (obs.map Prod.fst).foldl Bool.xor false <;> decide

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMValues
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Natural tally row associated to one fully specified team's unary bits and
gadget counts. This is the precise data used by the final residue entry. -/
noncomputable def tallyRow {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (i : Fin R) (j : Fin (h+u)) : ℕ :=
  Fin.append (fun p => ∑ k : Fin b, if t.powers i p k then 2^k.val else 0) (t.counts i) j

/-- The parameter part of the column sum is the exponent of the actual formal monomial. -/
theorem tallyRow_parameter {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (p : Fin h) : (∑ i, tallyRow t i (Fin.castAdd u p)) = t.exponents p := by
  classical
  simp [tallyRow, Fin.append_left, Diagonal.Tally.exponents, Diagonal.batchExponent,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Each chosen gadget entry contributes its multiplicity even if that entry has value zero. -/
theorem tallyRow_gadget {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (g : Fin u) : (∑ i, tallyRow t i (Fin.natAdd h g)) = ∑ i, t.counts i g := by
  simp only [tallyRow, Fin.append_right]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Read the four actual physical frame words and preserve the packed base
for the next stage. This takes fifteen instructions on any starting bank. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : packFrame pub m dense start count)
    (hb : (pub 0).val+30 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m packRegisters
  have hpub : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w],Runs.localStep _ rfl rfl,by simp [TraceOK,tick]⟩
  have htrace : TraceOK e.trace [] 14 := by simp [e,packRegisters,readField,Code.block,effect,TraceOK,tick]
  have hrest : Exact pub mac packRegisters t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m packRegisters (by decide),htrace⟩
  refine ⟨e.bank,hpub.seq hrest,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 30) :
      ((pub 0) + word w n).val = (pub 0).val + n := by
    have hv := word_val w n (by omega)
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  simp only [e,packRegisters,readField,Code.block,effect]
  simp [BinaryOp.eval, t, Function.update]
  change m ((pub 0)+word w 28).val = _ ∧ m ((pub 0)+word w 19).val = _ ∧
    m ((pub 0)+word w 29).val = _ ∧ m ((pub 0)+word w 30).val = _ ∧ _ ∧ _
  rw [val 28 (by decide),val 19 (by decide),val 29 (by decide),val 30 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 19).val = _
  rw [val 19 (by decide)]; exact h₁

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end


