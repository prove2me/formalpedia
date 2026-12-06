-- Prove2me | solution 1 for Tile.Construction.Passes.Out.BtermLiftContact.copy_route_label_ne_initial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:05:53.996688+00:00
-- url     : https://prove2.me/submissions/8fae735d-f156-4cb6-82e0-bee4161225fc

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Theorems.hex_23.hex_66.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_RouteDomain_RouteFace_not_shear_launch
import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
import Theorems.hex_1b.hex_c6.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_baseWord_good
import Theorems.hex_6e.hex_71.Thm_Tile_Construction_Passes_Delay_SpellFaithful2_spellG_inj
import Theorems.hex_36.hex_cc.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_paint_routeWord

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem concat_nil : concat [] = "" := rfl

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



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

theorem shallow_of_B {l : LR} (h : shallowB l = true) : Shallow l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
  case shear =>
    rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | trivial | exact absurd h (by simp [shallowB, notShearB])
  all_goals first | trivial | exact absurd h (by simp [shallowB])

/-- Every face label of the fixed local route blocks is shallow (fixed blocks, not a stock). -/
theorem allE_shallowB : (allE.all fun en =>
    (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
      match en.t e with | some l => shallowB l | none => true)) = true := by
  decide +kernel

theorem allE_shallow (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ allE)
    (e : Direction 3) (l : LR) (hl : en.t e = some l) : Shallow l := by
  have h1 := List.all_eq_true.mp allE_shallowB en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact shallow_of_B h2

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

theorem liftCode_injective : Function.Injective liftCode := by
  intro a b h
  rcases a with n | _ | (_ | _ | _) <;> rcases b with n' | _ | (_ | _ | _) <;>
    simp only [liftCode] at h <;>
    first
    | rfl
    | (congr 1; omega)
    | omega

/-- The one kernel run of the LIFT_1 name checker. -/
theorem liftMask_true : liftMask = true := by decide +kernel

/-- **`LiftNameCodebook`**: the 161 LIFT_1 state names are distinct. -/
theorem liftName : Tile.Construction.Passes.Delay.SpellFaithful2.LiftNameCodebook :=
  injective_of_nodup stateName liftCode liftCode_injective (maskCheck_nodup liftMask_true)

/-- The one kernel run of the LIFT_1 final-key checker. -/
theorem liftFinal_true : liftFinalCheck = true := by decide +kernel

theorem lift_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp liftFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`LiftFinalCodebook`**: a LIFT_1 final key is carried by one state only. -/
theorem liftFinal : Tile.Construction.Passes.Delay.SpellFaithful2.LiftFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply liftName
  rw [lift_final_name x k hk, lift_final_name x' k (h ▸ hk)]

end Lift

end Tile.Construction.Family.FStationCodebook



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG Ent LL relabel inLab isPriv dirF FaceF relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

end Tile.Construction.Passes.Lift.Lft1StationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append)

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr notBr_append not_endsBr_notBr)

theorem north_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;> (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem shear_c7 (x : String) (k : ℕ) :
    Char7 's' (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]; simp []

theorem rst_c7 (p : Parity) (k : RouteKey) : Char7 'r'
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Route.resetStart]; simp []

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem keyName_notBr (k : RouteKey) : NotBr (routeKeyName k) ∧ (routeKeyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : RouteKey) (base : String) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem launch_notBr (p : Parity) (k : RouteKey) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  cases k
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)

/-- A base (non-shear) route label: keyed, the launch, or the reset start. -/
theorem base_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) := by
  cases l with
  | resetStart => exact Or.inr ⟨rfl, rfl⟩
  | launch => exact Or.inl (launch_notBr p k)
  | shear l k => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact Or.inl (keyed_notBr k _)

/-- The classes of a shallow LIFT_1 route label. -/
theorem route_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) ∨
    (∃ x n, spellR p k l = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n ∧
      (NotBr x ∨ x = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k)) := by
  cases l with
  | shear l' n =>
    refine Or.inr (Or.inr ⟨spellR p k l', n, rfl, ?_⟩)
    rcases base_class p k l' hl with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  | missing => exact (hl : False).elim
  | resetStart => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | launch => exact Or.inl (launch_notBr p k)
  | _ => exact Or.inl (keyed_notBr k _)

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem noHot_nat (n : Nat) : NoHot (toString n) := by
  intro c hc
  have hd : c.isDigit = true :=
    Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst c
    exact (by decide : ('L' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('T' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('~' : Char).isDigit ≠ true) hd

theorem NoHot.append {a b : String} (ha : NoHot a) (hb : NoHot b) :
    NoHot (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

/-- This append law requires a clean left piece. It is not an arbitrary
append homomorphism: the whole ~D/~T tokens must stay together. -/
theorem unpaintChars_clean_append (xs tail : List Char)
    (hx : ∀ c ∈ xs, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~') :
    unpaintChars (xs ++ tail) = xs ++ unpaintChars tail := by
  revert hx
  induction xs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hx
    have hc := hx c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ 'L' ∧ x ≠ 'T' ∧ x ≠ '~' :=
      fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [List.cons_append]
    conv_lhs => unfold unpaintChars
    simp only [if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2]
    rw [ih hcs]

/-- Each complete token can be read before an arbitrary tail. -/
theorem unpaint_atom_append (a : Atom) (ha : GoodAtom a) (tail : List Char) :
    unpaintChars ((atomSpell a).toList ++ tail) =
      (oldAtomSpell a).toList ++ unpaintChars tail := by
  cases a with
  | txt s => exact unpaintChars_clean_append s.toList tail ha
  | state j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passName,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | key j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passKey,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | mode mu =>
    cases mu <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.modeName,
          unpaintChars]
  | trvHeader mu =>
    cases mu <;> simp [atomSpell, oldAtomSpell, unpaintChars]

theorem unpaint_word_append (w : List Atom) (hw : GoodWord w) (tail : List Char) :
    unpaintChars ((paintWord w).toList ++ tail) =
      (oldWord w).toList ++ unpaintChars tail := by
  revert hw
  induction w with
  | nil => intro _; rfl
  | cons a w ih =>
    intro hw
    have ha : GoodAtom a := hw a (List.mem_cons_self ..)
    have ht : GoodWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    change unpaintChars (((atomSpell a ++ paintWord w).toList) ++ tail) =
      (oldAtomSpell a ++ oldWord w).toList ++ unpaintChars tail
    simp only [String.toList_append, List.append_assoc]
    rw [unpaint_atom_append a ha, ih ht]

theorem unpaint_word (w : List Atom) (hw : GoodWord w) :
    unpaint (paintWord w) = oldWord w := by
  have h := unpaint_word_append w hw []
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk concat_cons concat_nil)

theorem Cold.app {a b : String} (ha : Cold a) (hb : Cold b) : Cold (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoHot.append ha.2 hb.2⟩

theorem cold_par (p : Parity) : Cold (paritySpell p) := by
  cases p <;> exact ⟨by decide, by simp [NoHot, paritySpell]⟩

theorem cold_nat (n : Nat) : Cold (toString n) :=
  ⟨noByte_toString 76 (by decide) n, noHot_nat n⟩

theorem cold_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Cold a) (hb : Cold b) : Cold (if c then a else b) := by
  split <;> assumption

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]
  omega

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

theorem good_cons_key {w : List Piece} (hw : GoodW w) : GoodW (.key :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · trivial
  · exact hw x hx

theorem good_cons_txt {s : String} {w : List Piece}
    (hs : 0 < s.utf8ByteSize) (hc : Cold s) (hw : GoodW w) : GoodW (.txt s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hs, hc.1, hc.2⟩
  · exact hw x hx

theorem identity_source :
    Tile.Construction.Passes.Lift.Lft1Control.sourceStateName identityState = oldState := rfl

theorem identity_reset :
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell identityState = oldKey := rfl

theorem baseL_word (p : Parity) (b : Bool) (l : LL) :
    Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l =
        renderW oldState oldKey (baseWord p b l) := by
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL, baseWord, stateWord, transitionWord,
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionOf, renderW, pieceStr, List.map] <;>
    simp only [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
        Tile.Construction.Passes.Lift.CopyFamily.identity_written,
      ite_self, identity_source, identity_reset, concat_cons, concat_nil,
      String.append_empty, String.empty_append, String.append_assoc]

theorem baseR_word (p : Parity) (l : LR) (hne : l ≠ .launch) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l =
        renderW oldState oldKey (routeBaseWord p l) := by
  cases l <;> (try exact (hne rfl).elim) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR, routeBaseWord, keyedWord,
      Tile.Construction.Passes.Lift.Lft1Route.resetStart,
          Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
          Tile.Construction.Passes.Lift.Lft1Route.tailFork,
      Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
          Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westIn,
      Tile.Construction.Passes.Lift.Lft1Route.westEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westArrive,
          Tile.Construction.Passes.Lift.Lft1Route.upperStart,
      Tile.Construction.Passes.Lift.Lft1Route.headEdge,
          Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
          Tile.Construction.Passes.Lift.Lft1Route.keyed,
      Tile.Construction.Passes.Lift.Lft1Route.routeKeyName, oldKey, renderW, pieceStr, List.map] <;>
    simp only [concat_cons, concat_nil, String.append_empty, String.empty_append,
      String.append_assoc]

theorem routeBaseWord_good (p : Parity) (l : LR) : GoodW (routeBaseWord p l) := by
  cases l <;>
    simp only [routeBaseWord, keyedWord, Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;> ((
                                                                        repeat (first
                                                                            | exact good_nil
                                                                            | refine good_cons_state ?_
                                                                            | refine good_cons_key ?_
                                                                            | (refine good_cons_txt ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                          first
                                                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                                                              | (refine ⟨?_, ?_⟩
                                                                                                 · decide
                                                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot]))))); skip]))))

theorem concat_append (u v : List String) : concat (u ++ v) = concat u ++ concat v := by
  induction u with
  | nil => simp only [List.nil_append, concat_nil, String.empty_append]
  | cons s u ih =>
      simp only [List.cons_append, concat_cons, ih, String.append_assoc]

theorem paint_append (u v : List Atom) :
    paintWord (u ++ v) = paintWord u ++ paintWord v := by
  simp only [paintWord, List.map_append, concat_append]

theorem old_append (u v : List Atom) : oldWord (u ++ v) = oldWord u ++ oldWord v := by
  simp only [oldWord, List.map_append, concat_append]

theorem old_txt (s : String) : oldWord [.txt s] = s := by
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell, String.append_empty]

theorem paint_atoms (j : Pass) (w : List Piece) :
    paintWord (w.map (toAtom j)) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w := by
  have h : atomSpell ∘ toAtom j =
      pieceStr (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) := by
    funext a
    cases a <;> rfl
  simp only [paintWord, renderW, List.map_map, h]

theorem old_atoms (j : Pass) (w : List Piece) :
    oldWord (w.map (toAtom j)) = renderW oldState oldKey w := by
  have h : oldAtomSpell ∘ toAtom j = pieceStr oldState oldKey := by
    funext a
    cases a <;> rfl
  simp only [oldWord, renderW, List.map_map, h]

theorem good_append {u v : List Atom} (hu : GoodWord u) (hv : GoodWord v) :
    GoodWord (u ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

theorem good_txt (s : String) (hs : NoHot s) : GoodWord [.txt s] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact hs

theorem good_mode (mu : Mode) : GoodWord [.mode mu] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  trivial

theorem good_atoms (j : Pass) (w : List Piece) (hw : GoodW w) :
    GoodWord (w.map (toAtom j)) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  cases x with
  | state => trivial
  | key => trivial
  | txt s => exact (hw _ hx).2.2

theorem old_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) :
    oldWord (copyAtoms j mu w) = renderW oldState oldKey w := by
  rw [copyAtoms, old_append, old_atoms]
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell,
    String.append_empty]

theorem good_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    GoodWord (copyAtoms j mu w) := good_append (good_atoms j w hw) (good_mode mu)

theorem old_shearWord (w : List Atom) (k : Nat) :
    oldWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (oldWord w) k := by
  rw [shearWord, old_append, old_append, old_txt, old_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]

theorem good_shearWord (w : List Atom) (k : Nat) (hw : GoodWord w) :
    GoodWord (shearWord w k) := by
  have hp : Cold "c43-r1-shear[lft," := by ((
                                               repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                   first
                                                       | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                       | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                       | (refine ⟨?_, ?_⟩
                                                          · decide
                                                          · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have ht : Cold ("," ++ toString k ++ "]") := by ((
                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                          first
                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                              | (refine ⟨?_, ?_⟩
                                                                 · decide
                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  exact good_append (good_append (good_txt _ hp.2) hw) (good_txt _ ht.2)

theorem old_baseAtoms (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    oldWord (copyAtoms j mu (baseWord p b l)) = Tile.Construction.Passes.Lift.Lift1J.baseL p
        identityState b l := by
  rw [old_copyAtoms, baseL_word]

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

theorem trv_parity (p : Parity) :
    Tile.Construction.Travel.TrvSpelling.paritySpell p = paritySpell p := by
  cases p <;> rfl

theorem trv_source_mode (mu : Mode) :
    Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) =
      (if mu then "TRV.HT" else "TRV.HD") := by
  cases mu
  · exact congrArg Tile.Construction.Travel.TrvControl.renderStateName
      Tile.Construction.Travel.TrvControl.stateName_initial_D
  · exact congrArg Tile.Construction.Travel.TrvControl.renderStateName
      Tile.Construction.Travel.TrvControl.stateName_initial_T

theorem paint_trvWord (p : Parity) (mu : Mode) :
    paintWord (trvWord p mu) = Tile.Construction.Travel.TrvRoute.trvLaunch p
        (if mu then .T else .D) := by
  dsimp only [trvWord, paintWord, List.map, atomSpell, Tile.Construction.Travel.TrvRoute.trvLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [trv_source_mode, trv_parity, concat_cons, concat_nil,
    String.append_empty, String.append_assoc]

theorem old_trvWord (p : Parity) (mu : Mode) :
    oldWord (trvWord p mu) = Tile.Construction.Passes.Lift.Lift1J.spellG
        (.rdr p identityState (.lo false 3)) := by
  dsimp only [trvWord, oldWord, List.map, oldAtomSpell, Tile.Construction.Passes.Lift.Lift1J.spellG,
    Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
    Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  simp only [identity_source, oldState, concat_cons, concat_nil,
    String.append_empty, String.append_assoc]

theorem good_trvWord (p : Parity) (mu : Mode) : GoodWord (trvWord p mu) := by
  have hp : Cold ("c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++ "," ++
      paritySpell p ++ ":k") := by (open Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling in (
                                       repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                           first
                                               | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                               | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                               | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                               | (refine ⟨?_, ?_⟩
                                                  · decide
                                                  · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have ht : Cold ("," ++ toString (3 : Nat) ++ "]" ++ "]]") := by (open Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling in (
                                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                          first
                                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                                              | (refine ⟨?_, ?_⟩
                                                                                 · decide
                                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have hh : GoodWord [.trvHeader mu] := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    trivial
  exact good_append (good_append (good_txt _ hp.2) hh) (good_txt _ ht.2)

theorem pass1_lo (p : Parity) :
    renderW (Tile.Construction.Passes.Lift.CopyFamily.passName 1)
        (Tile.Construction.Passes.Lift.CopyFamily.passKey 1)
      (baseWord p false (.lo false 3)) =
      "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++
        paritySpell p ++ ":kLFT.3,3]]]" := by
  have hp : Tile.Construction.Passes.Lift.CopyFamily.passName 1 = "LFT.3" := by decide
  dsimp only [renderW, baseWord, stateWord, pieceStr, List.map]
  simp only [hp, concat_cons, concat_nil, String.append_empty,
    show toString (3 : Nat) = "3" from rfl,
    String.append_assoc, String.reduceAppend] <;>
    simp only [← String.append_assoc, String.reduceAppend]

theorem paint_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    paintWord (launchWord p j mu) = Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu := by
  by_cases hj : j.val = 0
  · simp only [launchWord, Tile.Construction.Passes.Lift.CopyFamily.nextLaunch, if_pos hj]
    rw [copyAtoms, paint_append, paint_atoms, pass1_lo]
    simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell, String.append_empty, String.append_assoc]
  · simpa only [launchWord, Tile.Construction.Passes.Lift.CopyFamily.nextLaunch, if_neg hj]
      using paint_trvWord p.flip mu

theorem old_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    oldWord (launchWord p j mu) =
      Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p.flip identityState (.lo false 3)) := by
  by_cases hj : j.val = 0
  · simpa only [launchWord, if_pos hj, Tile.Construction.Passes.Lift.Lift1J.baseL,
      Tile.Construction.Passes.Lift.Lift1J.spellG,
      Bool.false_eq_true, if_false]
      using old_baseAtoms p.flip 1 mu false (.lo false 3)
  · simpa only [launchWord, if_neg hj] using old_trvWord p.flip mu

theorem good_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    GoodWord (launchWord p j mu) := by
  by_cases hj : j.val = 0
  · simpa only [launchWord, if_pos hj]
      using good_copyAtoms 1 mu _ (baseWord_good p.flip false (.lo false 3))
  · simpa only [launchWord, if_neg hj] using good_trvWord p.flip mu

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_nextLaunch (p : Parity) (j : Pass) (mu : Mode) :
    unpaint (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) =
      Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p.flip identityState (.lo false 3)) := by
  rw [← SourceWord.paint_launchWord,
    unpaint_word _ (SourceWord.good_launchWord p j mu), SourceWord.old_launchWord]

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

theorem good_routeWord (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    GoodWord (routeWord p j mu l) := by
  induction l
  case launch => exact good_launchWord p j mu
  case shear l k ih => exact good_shearWord _ _ ih
  case missing => exact good_txt _ (by simp [NoHot])
  all_goals exact good_copyAtoms _ _ _ (routeBaseWord_good _ _)

theorem old_routeWord_noLaunch (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    NoLaunch l → oldWord (routeWord p j mu l) = Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
        p .D l := by
  induction l
  case launch => intro h; exact h.elim
  case shear l k ih =>
    intro h
    simpa only [routeWord, old_shearWord, Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR] using
      congrArg (fun s => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k) (ih h)
  case missing => intro _; exact old_txt _
  all_goals
    intro _
    simp only [routeWord, old_copyAtoms, Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    symm
    apply baseR_word
    intro h
    cases h

theorem noLaunch_of_shallow (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) : NoLaunch l := by
  cases l
  case launch => exact (hne rfl).elim
  case shear a n =>
    change NoLaunch a
    change Tile.Construction.Passes.Lift.SpellFaithful.NotShear a at hl
    cases a
    case launch => exact (hbad n rfl).elim
    case shear a m => exact hl.elim
    case missing => exact hl.elim
    all_goals trivial
  all_goals trivial

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_route_nonlaunch (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) :
    unpaint (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p .D l := by
  rw [← SourceWord.paint_routeWord,
    unpaint_word _ (SourceWord.good_routeWord p j mu l)]
  exact SourceWord.old_routeWord_noLaunch p j mu l
    (SourceWord.noLaunch_of_shallow l hl hne hbad)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem RouteFace_shallow {l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR} (h : RouteFace l) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen e l he

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

theorem noR_append {xs ys : List Char} (hx : NoR xs) (hy : NoR ys) :
    NoR (xs ++ ys) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hx c) (hy c)

theorem old_cold (s : String) (hc : NoHot s) (hr : NoR s.toList) : Old s :=
  ⟨hr, fun tail _ => unpaintChars_clean_append _ tail hc⟩

theorem old_append {s t : String} (hs : Old s) (ht : Old t) : Old (s ++ t) := by
  refine ⟨?_, ?_⟩
  · simpa only [String.toList_append] using noR_append hs.1 ht.1
  · intro tail htail
    simp only [String.toList_append, List.append_assoc]
    rw [hs.2 _ (noR_append ht.1 htail), ht.2 _ htail]

theorem old_lft1 : Old "LFT1" := by
  refine ⟨by simp [NoR], ?_⟩
  intro tail _
  simp [unpaintChars]
  exact unpaintChars_clean_append ['1'] tail (by simp)

theorem old_T : Old "T" := by
  refine ⟨by simp [NoR], ?_⟩
  intro tail htail
  change unpaintChars ('T' :: tail) = 'T' :: unpaintChars tail
  conv_lhs => unfold unpaintChars
  simp only [show ('T' : Char) ≠ 'L' by decide, if_false, if_true]
  split <;> simp_all [NoR]

theorem old_nat (n : Nat) : Old (toString n) := by
  refine old_cold _ (noHot_nat n) ?_
  intro c hc he
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  subst c
  exact (by decide : ('R' : Char).isDigit ≠ true) hd

theorem old_par (p : Parity) : Old (paritySpell p) := by
  cases p <;> exact old_cold _ (by simp [NoHot, paritySpell]) (by simp [NoR, paritySpell])

theorem old_bit (b : Bool) : Old (bitSpell b) := by
  cases b <;> exact old_cold _ (by simp [NoHot, bitSpell]) (by simp [NoR, bitSpell])

theorem old_edge (e : StoreEdge) : Old (storeEdgeSpell e) := by
  cases e <;> exact old_cold _ (by simp [NoHot, storeEdgeSpell]) (by simp [NoR, storeEdgeSpell])

theorem old_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Old a) (hb : Old b) : Old (if c then a else b) := by
  split <;> assumption

theorem old_key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    Old (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  cases k
  · change Old ("LFT1" ++ "D")
    exact old_append old_lft1 (old_cold _ (by simp [NoHot]) (by simp [NoR]))
  · change Old ("LFT1" ++ "T")
    exact old_append old_lft1 old_T
  · exact old_cold _ (by simp [Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey, NoHot])
      (by simp [Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey, NoR])

theorem old_state (s : State) :
    Old (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q n =>
    change Old (("LFT1" ++ ".q") ++ toString n)
    exact old_append (old_append old_lft1
      (old_cold _ (by simp [NoHot]) (by simp [NoR]))) (old_nat n)
  | header =>
    change Old ("LFT1" ++ ".H")
    exact old_append old_lft1 (old_cold _ (by simp [NoHot]) (by simp [NoR]))
  | final k =>
    change Old (("LFT1" ++ ".END.") ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
    exact old_append (old_append old_lft1
      (old_cold _ (by simp [NoHot]) (by simp [NoR]))) (old_key k)

theorem old_fixed {s : String} (hs : Old s) : unpaint s = s := by
  have h := hs.2 [] (by simp [NoR])
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

theorem old_resetToken (s : State) : Old (resetTokenSpell s) := by
  unfold resetTokenSpell
  cases Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    apply old_append (old_cold _ (by simp [NoHot]) (by simp [NoR]))
    exact old_state s
  | some k =>
    cases k with
    | D => exact old_key .D
    | T => exact old_key .T
    | dormantBad => exact old_key .dormantBad

attribute [local irreducible] Old

theorem old_scopedState (p : Parity) (s : State) :
    Old (Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
          first
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
              | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                  simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                    Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

theorem old_transition (tr : Transition) : Old (transitionTuple tr) := by
  dsimp only [transitionTuple, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
          first
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
              | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                  simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                    Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

/-- Reuse the actual common north wrapper instead of re-expanding its
literal prefix independently in each semantic NorthPort constructor. -/
theorem old_northBase (s : String) (hs : Old s) : Old (northBase s) := by
  dsimp only [northBase]
  exact old_append
    (old_append (old_cold _ (by simp [NoHot]) (by simp [NoR])) hs)
    (old_cold _ (by simp [NoHot]) (by simp [NoR]))

theorem old_north (g : NorthPort) : Old (northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
            first
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_scopedState _ _
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_transition _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
                      first
                          | with_reducible_and_instances
                              apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                          | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                          | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                              simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))))
  all_goals
    dsimp only [northPortSpell]
    apply old_northBase
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
            first
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_scopedState _ _
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_transition _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
                      first
                          | with_reducible_and_instances
                              apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                          | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                          | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                              simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))))

theorem old_guide (p : Parity) (s : State) (g : GuidePort) :
    Old (guidePortSpell p s g) := by
  cases g <;> dsimp only [guidePortSpell] <;> ((
                                                  repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
                                                      first
                                                          | with_reducible_and_instances
                                                              apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                                                          | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                                                          | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                                                              simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                                                Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

theorem old_reset (p : Parity) (s : State) : Old (resetStartSpell p s) := by
  dsimp only [resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
          first
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
              | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                  simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                    Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

theorem old_shear (s : String) (n : Nat) (hs : Old s) :
    Old (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible_and_instances
                                         apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                                     | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                                     | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                                         simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                           Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))

theorem old_base (p : Parity) (s : State) (b : Bool) (l : LL) :
    Old (Tile.Construction.Passes.Lift.Lift1J.baseL p s b l) := by
  cases l <;> dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL]
  all_goals first
    | exact old_north _
    | exact old_guide _ _ _
    | exact old_reset _ _
    | exact old_cold _ (by simp [Tile.Construction.Passes.Lift.Lift1J.baseL, NoHot])
        (by simp [Tile.Construction.Passes.Lift.Lift1J.baseL, NoR])

theorem old_station (p : Parity) (s : State) (b : Bool) (l : LL) :
    Old (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) := by
  induction l
  case shear l n ih => exact old_shear _ n ih
  case missing =>
    change Old "<missing-crossing>"
    exact old_cold _ (by simp [NoHot]) (by simp [NoR])
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
        Tile.Construction.Passes.Lift.Lift1J.spellW]
    exact old_base p s b _

theorem unpaint_station (p : Parity) (s : State) (b : Bool) (l : LL) :
    unpaint (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) =
        Tile.Construction.Passes.Lift.Lift1J.spellC p s b l :=
  old_fixed (old_station p s b l)

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Passes.Out.BtermLiftRegistration
section

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Passes.Out.BtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

namespace BtermZ10B

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end BtermZ10B

end Tile.Construction.Passes.Out.BtermLiftOwnership

namespace Tile.Construction.Passes.Out.BtermLiftContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace RouteFace_shallow unpaint_route_nonlaunch unpaint_nextLaunch)

theorem initialLabel_unpaint (p : Parity) :
    unpaint (initialLabel p) = initialLabel p := by
  change unpaint (spellC p initial false (.lo false 3)) =
    spellC p initial false (.lo false 3)
  exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_station
    p initial false (.lo false 3)

theorem route_label_ne_initial
    (p q : Parity) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q key l ≠ initialLabel p := by
  intro h
  have hn := Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 (.lo p initial 3)
  have hb := Tile.Construction.Passes.Lift.Lft1LabelDir.north_endsBr (.lo p initial 3)
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.route_class q key l hl with
    hlast | ⟨hr, _⟩ | ⟨x, i, hx, _⟩
  · rw [h] at hlast
    exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr hb hlast
  · have hc := Tile.Construction.Passes.Lift.Lft1LabelDir.rst_c7 q key
    rw [← hr, h] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hn hc) (by decide)
  · have hc := Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 x i
    rw [← hx, h] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hn hc) (by decide)

theorem identity_label_ne_initial (p q : Parity) :
    northPortSpell (.lo q identityState 3) ≠ initialLabel p := by
  intro h
  have he : GLab.rdr q identityState (.lo false 3) =
      GLab.rdr p initial (.lo false 3) :=
    Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
          Tile.Construction.Family.FStationCodebook.liftFinal
      _ _ rfl rfl h
  have hs : identityState = initial := (GLab.rdr.inj he).2.1
  have hv := congrArg Fin.val hs
  change (0 : Nat) = 3 at hv
  omega

theorem copy_route_label_ne_initial_proof
    (p q : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : RouteFace l) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase q j mu) l ≠
      initialLabel p := by
  intro h
  by_cases hlaunch : l = .launch
  · subst l
    have hu := congrArg unpaint h
    change unpaint (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch q j mu) =
      unpaint (initialLabel p) at hu
    rw [unpaint_nextLaunch, initialLabel_unpaint] at hu
    exact identity_label_ne_initial p q.flip hu
  · have hu := congrArg unpaint h
    rw [unpaint_route_nonlaunch q j mu l
      (RouteFace_shallow hl) hlaunch
      (fun i he =>
        Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch i
          (he ▸ hl)), initialLabel_unpaint] at hu
    exact route_label_ne_initial p q .D l (RouteFace_shallow hl) hu

end Tile.Construction.Passes.Out.BtermLiftContact

namespace Tile.Construction.Passes.Out.BtermLiftCbp

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

end Tile.Construction.Passes.Out.BtermLiftCbp

namespace Tile.Construction.Passes.Out.BtermLiftF

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.F0TaggedCore (FGlue render)

open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU)

end Tile.Construction.Passes.Out.BtermLiftF

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell)

noncomputable section

end

end Tile.Construction.Passes.Out.BtermLiftRegistration

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

end Tile.Construction.Passes.Out.BtermLiftRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.BtermLiftContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Prefix.DropSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL) in
open Tile.Construction.Passes.Lift.Lft1Control (initial) in
open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace) in
theorem solution :
    ∀ (p q : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : RouteFace l),
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase q j mu) l ≠
      initialLabel p :=
  @Tile.Construction.Passes.Out.BtermLiftContact.copy_route_label_ne_initial_proof
end
