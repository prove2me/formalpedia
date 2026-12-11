-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_run_patch_output
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:41:53.991014+00:00
-- url     : https://prove2.me/submissions/edc8c7e1-2392-4b2c-9fe6-4a0ffc823cf1

import Definitions.hex_13.hex_79.Def_DynApproxIdx_Main_NativeFaithfulRunPatchOutput
import Theorems.hex_56.hex_ab.Thm_DynApproxIdx_Main_native_faithful_numeric_output
import Theorems.hex_2f.hex_a6.Thm_DynApproxIdx_Main_native_run_emission_semantics

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulRunPatchOutput
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.NativeRunEmissionSemantics
open DynApproxIdx.Main.NativePatchEmission
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeReplacementTree (namedRows entry)
open DynApproxIdx.Main.NativeNumericFormation (Pass items)
open DynApproxIdx.Main.NativeInternedParsePass (symbols)
open DynApproxIdx.Main.NumericParsePass (spells pack)

theorem solution : NativeFaithfulRunPatchOutput.Spec := by
  intro a b xs t L ss left right L' side width nd nd' pref hin hleft hright mout sout widthGood sideGood
  have append₂ {α β : Type} (R : α → β → Prop) :
      ∀ {as bs cs ds}, List.Forall₂ R as bs → List.Forall₂ R cs ds →
        List.Forall₂ R (as++cs) (bs++ds) := by
    intro as bs cs ds h1 h2
    induction h1 with
    | nil => simpa using h2
    | @cons a b as bs hab htail ih =>
      simpa using List.Forall₂.cons hab ih
  have repSpell (id : ℕ) (z : ParseSymbol) (n : ℕ) (hd : L[id]?=some z) :
      spells L (List.replicate n id) (List.replicate n z) := by
    induction n with
    | zero => simp [spells]
    | succ n ih =>
      change List.Forall₂ (fun id' z' => L[id']?=some z')
        (id::List.replicate n id) (z::List.replicate n z)
      exact List.Forall₂.cons hd ih
  have edgeSpell (e : Edge) (r : Option FragmentRow) (hm : edgeMatches L e r) :
      spells L (full e) (expandRunEdge r) := by
    cases e with
    | none =>
      cases r <;> simp [edgeMatches, full, expandRunEdge, spells] at hm ⊢
    | some idEdge =>
      rcases idEdge with ⟨id,extra⟩
      cases r with
      | none => simp [edgeMatches] at hm
      | some row =>
        rcases row with ⟨z,n⟩
        simp only [edgeMatches] at hm
        rcases hm with ⟨hname,hcount⟩
        subst n
        simpa [full, expandRunEdge, spells] using repSpell id z (extra+1) hname
  have hinput : spells L (expanded a b xs)
      (expandRunEdge left ++ ss ++ expandRunEdge right) := by
    change List.Forall₂ (fun id z => L[id]?=some z)
      (full a ++ xs ++ full b) (expandRunEdge left ++ ss ++ expandRunEdge right)
    exact append₂ _ (append₂ _ (edgeSpell a left hleft) hin) (edgeSpell b right hright)
  have leftPos : ∀ z n,left=some (z,n) → 0<n := by
    intro z n hrow
    subst left
    cases a with
    | none => simp [edgeMatches] at hleft
    | some pair =>
      rcases pair with ⟨id,extra⟩
      simp only [edgeMatches] at hleft
      omega
  have rightPos : ∀ z n,right=some (z,n) → 0<n := by
    intro z n hrow
    subst right
    cases b with
    | none => simp [edgeMatches] at hright
    | some pair =>
      rcases pair with ⟨id,extra⟩
      simp only [edgeMatches] at hright
      omega
  have emitEq := native_run_emission_semantics left right ss leftPos rightPos
  have hout : spells L' (pack t (items Pass.runs side (expanded a b xs))).1
      (symbols Pass.runs ∅ (expandRunEdge left ++ ss ++ expandRunEdge right)) := by
    have h := sout
    rw [emitEq] at h
    simpa [symbols] using h
  have result := native_faithful_numeric_output FragmentPass.runs L L' t ∅ side
    (expanded a b xs) (expandRunEdge left ++ ss ++ expandRunEdge right) width
    nd nd' pref hinput (by intro hp; cases hp) mout hout widthGood sideGood
  simpa [NativeParseInfo.kind, items] using result
