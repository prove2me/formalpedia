-- Prove2me | solution 1 for TCS500.Atlas.TCS6562.Undecidable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-18T09:31:45.734893+00:00
-- url     : https://prove2.me/submissions/656d6133-dd9b-445d-bad1-bf6d336435a1

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata
import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
import Mathlib

/-
Word equations with linear length constraints: a disproof for Atlas TCS-6562.
Word-equation reduction and Atlas adaptation: Qiaoshu Li.
Version 1.0 verification artifact: https://zenodo.org/records/24812262.
Hilbert10 portions: Copyright (c) 2026 Cameron Freer. All rights reserved.
Source: https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf.
The excerpts retain the source declarations, with compatibility edits for the
platform's Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.
Each block identifies its original module. Hilbert10 is distributed under
the following license.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to the Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by the Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding any notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   Copyright 2026 Cameron Freer

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/


-- Source module Hilbert10.Internal.ForMathlib.PrimrecInt
section
set_option autoImplicit true

namespace Primrec

/-- Viewing an integer by its sign case is primitive recursive. -/
theorem intEquivNatSumNat : Primrec (Equiv.intEquivNatSumNat) := by
  have h : ∀ z : ℤ, Encodable.encode (Equiv.intEquivNatSumNat z) = Encodable.encode z := by
    intro z
    cases z <;> rfl
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun z => (h z).symm)

/-- Rebuilding an integer from its sign case is primitive recursive. -/
theorem intEquivNatSumNat_symm : Primrec (Equiv.intEquivNatSumNat.symm) := by
  have h : ∀ s : ℕ ⊕ ℕ,
      Encodable.encode (Equiv.intEquivNatSumNat.symm s) = Encodable.encode s := by
    rintro (m | n) <;> rfl
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun s => (h s).symm)

/-- `Int.natAbs` is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs := by
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (m : ℕ) => m) (h := fun _ (n : ℕ) => n + 1)
    Primrec.snd (Primrec.succ.comp Primrec.snd)
  exact h.of_eq fun z => by cases z <;> rfl

/-- `Int.toNat` is primitive recursive. -/
theorem int_toNat : Primrec Int.toNat := by
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (m : ℕ) => m) (h := fun _ (_ : ℕ) => 0)
    Primrec.snd (Primrec.const 0)
  exact h.of_eq fun z => by cases z <;> rfl

/-- Nonnegativity of an integer is a primitive recursive predicate. -/
theorem int_nonneg : PrimrecPred fun z : ℤ => 0 ≤ z := by
  refine primrecPred_iff_primrec_decide.mpr ?_
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (_ : ℕ) => true) (h := fun _ (_ : ℕ) => false)
    (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun z => by cases z <;> rfl

/-- The cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) := by
  have h := intEquivNatSumNat_symm.comp (Primrec.sumInl (β := ℕ) (α := ℕ))
  exact h.of_eq fun n => rfl

/-- The difference of two natural numbers, valued in `ℤ`, is primitive recursive. Note the
result is a genuine integer difference, not truncated subtraction. -/
theorem int_subNat : Primrec₂ fun a b : ℕ => ((a : ℤ) - b) := by
  have h : Primrec fun q : ℕ × ℕ =>
      if q.2 ≤ q.1 then Equiv.intEquivNatSumNat.symm (Sum.inl (q.1 - q.2))
      else Equiv.intEquivNatSumNat.symm (Sum.inr (q.2 - q.1 - 1)) := by
    refine Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) ?_ ?_
    · exact intEquivNatSumNat_symm.comp
        (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    · exact intEquivNatSumNat_symm.comp
        (Primrec.sumInr.comp
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
            (Primrec.const 1)))
  refine h.of_eq fun q => ?_
  obtain ⟨a, b⟩ := q
  by_cases hba : b ≤ a
  · simp only [hba, ite_true]
    change (((a - b : ℕ) : ℤ)) = ((a : ℤ) - b)
    omega
  · simp only [hba, ite_false]
    change Int.negSucc (b - a - 1) = ((a : ℤ) - b)
    rw [Int.negSucc_eq]
    omega

/-- Integer negation is primitive recursive. Written through the positive/negative parts, since
the shim's only integer primitive is `int_subNat`. -/
theorem int_neg : Primrec (fun z : ℤ => -z) := by
  have h : Primrec fun z : ℤ => ((z.natAbs - z.toNat : ℕ) : ℤ) - ((z.toNat : ℕ) : ℤ) :=
    Primrec₂.comp (f := fun a b : ℕ => ((a : ℤ) - b)) int_subNat
      (Primrec.nat_sub.comp int_natAbs int_toNat) int_toNat
  exact h.of_eq fun z => by omega

end Primrec

end

-- Source module Solutions.AtlasComputability
section
set_option autoImplicit true

set_option autoImplicit false

namespace QiaoshuLi.AtlasBridge

open AtlasA

/-- Determinism makes the oracle argument in the Atlas evaluator irrelevant. -/
theorem deterministic_exec_oracle (M : TM) (hM : Deterministic M)
    (x : Bits) (a b : Nat → Bool) (fuel : Nat) (s : Config M) :
    M.exec x a fuel s = M.exec x b fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨op, hop⟩ := hM s.q (symbolAt x s.p) (fun i => s.tape i (s.head i))
    simp only [TM.exec, hop]
    cases op with
    | halt answer => rfl
    | step q idir write move emit => exact ih _

/-- The Atlas recursive-language definition supplies a total evaluator with the
constant-false oracle and the same acceptance condition. -/
theorem recursive_false_spec (L : Lang) (hL : Recursive L) :
    ∃ M : TM, Deterministic M ∧
      (∀ x, ∃ fuel r, M.exec x (fun _ => false) fuel (initial M) = some r) ∧
      (∀ x, L x ↔ ∃ fuel r,
        M.exec x (fun _ => false) fuel (initial M) = some r ∧ r.yes = true) := by
  obtain ⟨M, hdet, h⟩ := hL
  have hd : Deterministic M := hdet rfl
  refine ⟨M, hd, ?_, ?_⟩
  · intro x
    obtain ⟨fuel, r, he, _, _⟩ := (h x).1 (fun _ => false)
    exact ⟨fuel, r, he⟩
  · intro x
    rw [(h x).2]
    constructor
    · rintro ⟨choices, fuel, r, he, hy⟩
      exact ⟨fuel, r, (deterministic_exec_oracle M hd x choices (fun _ => false)
        fuel (initial M)) ▸ he, hy⟩
    · rintro ⟨fuel, r, he, hy⟩
      exact ⟨fun _ => false, fuel, r, he, hy⟩

/-- A finite write history, using the most recent binding at each cell. -/
abbrev Writes (M : TM) := Fin M.tapes → List (Int × Fin (M.symbols + 1))

/-- Finite configurations sufficient to compute the acceptance bit. -/
abbrev State (M : TM) :=
  Fin (M.states + 1) × Int × (Fin M.tapes → Int) × Writes M

def readCell (M : TM) (w : Writes M) (i : Fin M.tapes) (j : Int) :
    Fin (M.symbols + 1) := ((w i).lookup j).getD 0

def initialState (M : TM) : State M := (0, 0, (fun _ => 0), (fun _ => []))

def Matches (M : TM) (t : State M) (s : Config M) : Prop :=
  t.1 = s.q ∧ t.2.1 = s.p ∧ t.2.2.1 = s.head ∧
    ∀ i j, readCell M t.2.2.2 i j = s.tape i j

theorem initial_matches (M : TM) : Matches M (initialState M) (initial M) := by
  simp [Matches, initialState, initial, readCell, List.lookup]

theorem primrec_readCell (M : TM) :
    Primrec (fun t : Writes M × (Fin M.tapes × Int) => readCell M t.1 t.2.1 t.2.2) := by
  exact (Primrec.option_getD.comp
    (Primrec.listLookup.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fin_app.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
    (Primrec.const 0))

def leftBranch {A : Type} : Branch A → A
  | .one a => a
  | .two a _ => a

abbrev Instruction (M : TM) := Bool ⊕
  (Fin (M.states + 1) × Motion × (Fin M.tapes → Fin (M.symbols + 1)) ×
    (Fin M.tapes → Motion))

def instruction (M : TM)
    (v : Fin (M.states + 1) × InSym × (Fin M.tapes → Fin (M.symbols + 1))) :
    Instruction M :=
  match leftBranch (M.table v.1 v.2.1 v.2.2) with
  | .halt b => .inl b
  | .step q d write move _ => .inr (q, d, write, move)

def nextState (M : TM) (x : Bits) (s : State M)
    (op : Fin (M.states + 1) × Motion × (Fin M.tapes → Fin (M.symbols + 1)) ×
      (Fin M.tapes → Motion)) : State M :=
  (op.1,
   max 0 (min ((x.length+1 : Nat) : Int) (shift s.2.1 op.2.1)),
   (fun i => shift (s.2.2.1 i) (op.2.2.2 i)),
   (fun i => (s.2.2.1 i, op.2.2.1 i) :: s.2.2.2 i))

def stepState (M : TM) (x : Bits) (s : State M) : Bool ⊕ State M :=
  match instruction M (s.1, symbolAt x s.2.1, fun i => readCell M s.2.2.2 i (s.2.2.1 i)) with
  | .inl b => .inl b
  | .inr op => .inr (nextState M x s op)

def runState (M : TM) (x : Bits) : Nat → State M → Option Bool
  | 0, _ => none
  | fuel+1, s => match stepState M x s with
    | .inl b => some b
    | .inr t => runState M x fuel t

/-- Omitting output and resource accounting does not change the answer bit. -/
theorem runState_exec (M : TM) (x : Bits) (fuel : Nat)
    (t : State M) (s : Config M) (h : Matches M t s) :
    runState M x fuel t = (M.exec x (fun _ => false) fuel s).map Result.yes := by
  induction fuel generalizing t s with
  | zero => rfl
  | succ fuel ih =>
    rcases h with ⟨hq, hp, hh, ht⟩
    have hr : (fun i => readCell M t.2.2.2 i (t.2.2.1 i)) =
        fun i => s.tape i (s.head i) := by
      funext i
      rw [hh, ht]
    simp only [runState, stepState, instruction, hq, hp, hr, TM.exec]
    cases e : M.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i)) with
    | one op =>
      cases op with
      | halt b => rfl
      | step q d write move emit =>
        simp only [leftBranch]
        apply ih
        refine ⟨rfl, ?_, ?_, ?_⟩
        · exact congrArg (fun p => max 0 (min ((x.length+1 : Nat) : Int) (shift p d))) hp
        · funext i
          simp only [nextState, hh]
        · intro i j
          simp only [nextState, readCell, List.lookup_cons]
          by_cases hj : j = s.head i
          · simp [hh, hj]
          · simp only [hh, beq_eq_false_iff_ne.mpr hj, if_neg hj]
            exact ht i j
    | two op other =>
      cases op with
      | halt b => rfl
      | step q d write move emit =>
        simp only [Bool.false_eq_true, ↓reduceIte, leftBranch]
        apply ih
        refine ⟨rfl, ?_, ?_, ?_⟩
        · exact congrArg (fun p => max 0 (min ((x.length+1 : Nat) : Int) (shift p d))) hp
        · funext i
          simp only [nextState, hh]
        · intro i j
          simp only [nextState, readCell, List.lookup_cons]
          by_cases hj : j = s.head i
          · simp [hh, hj]
          · simp only [hh, beq_eq_false_iff_ne.mpr hj, if_neg hj]
            exact ht i j

instance motionFintype : Fintype Motion :=
  ⟨{.left, .stay, .right}, by intro x; cases x <;> simp⟩

deriving instance DecidableEq for InSym

instance inSymFintype : Fintype InSym :=
  ⟨{.left, .right, .bit false, .bit true}, by
    intro x
    cases x with
    | left => simp
    | right => simp
    | bit b => cases b <;> simp⟩

noncomputable instance motionPrimcodable : Primcodable Motion :=
  Primcodable.ofEquiv (Fin (Fintype.card Motion)) (Fintype.equivFin Motion)

noncomputable instance inSymPrimcodable : Primcodable InSym :=
  Primcodable.ofEquiv (Fin (Fintype.card InSym)) (Fintype.equivFin InSym)

theorem primrec_int_add : Primrec₂ (fun a b : Int => a+b) := by
  change Primrec (fun p : Int × Int => p.1+p.2)
  have hp : Primrec fun p : Int × Int => p.1.toNat + p.2.toNat :=
    Primrec.nat_add.comp (Primrec.int_toNat.comp Primrec.fst)
      (Primrec.int_toNat.comp Primrec.snd)
  have hn : Primrec fun p : Int × Int =>
      (p.1.natAbs-p.1.toNat)+(p.2.natAbs-p.2.toNat) :=
    Primrec.nat_add.comp
      (Primrec.nat_sub.comp (Primrec.int_natAbs.comp Primrec.fst)
        (Primrec.int_toNat.comp Primrec.fst))
      (Primrec.nat_sub.comp (Primrec.int_natAbs.comp Primrec.snd)
        (Primrec.int_toNat.comp Primrec.snd))
  exact (Primrec.int_subNat.comp hp hn).of_eq fun p => by dsimp; omega

theorem primrec_int_le : PrimrecRel (fun a b : Int => a ≤ b) := by
  exact (Primrec.int_nonneg.comp
    (primrec_int_add.comp Primrec.snd (Primrec.int_neg.comp Primrec.fst))).of_eq
      fun p => by omega

theorem primrec_int_min : Primrec₂ (min : Int → Int → Int) := by
  exact (Primrec.ite (primrec_int_le.comp Primrec.fst Primrec.snd)
    Primrec.fst Primrec.snd).of_eq fun p => by simp [min_def]

theorem primrec_int_max : Primrec₂ (max : Int → Int → Int) := by
  exact (Primrec.ite (primrec_int_le.comp Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst).of_eq fun p => by simp [max_def]

def delta : Motion → Int
  | .left => -1
  | .stay => 0
  | .right => 1

theorem primrec_shift : Primrec₂ shift := by
  exact (primrec_int_add.comp Primrec.fst
    ((Primrec.dom_finite delta).comp Primrec.snd)).of_eq fun p => by
      rcases p with ⟨i,d⟩
      cases d <;> simp [shift, delta] <;> omega

theorem primrec_symbolAt : Primrec₂ symbolAt := by
  have index : Primrec fun p : Bits × Int => p.2.toNat-1 :=
    Primrec.nat_sub.comp (Primrec.int_toNat.comp Primrec.snd) (Primrec.const 1)
  have entry := Primrec.list_getElem?.comp Primrec.fst index
  exact (Primrec.ite (primrec_int_le.comp Primrec.snd (Primrec.const 0))
    (Primrec.const InSym.left)
    (Primrec.option_casesOn entry (Primrec.const InSym.right)
      ((Primrec.dom_finite InSym.bit).comp Primrec.snd).to₂)).of_eq fun p => by
        simp only [symbolAt]
        split
        · rfl
        · cases p.1[p.2.toNat-1]? <;> rfl

theorem primrec_instruction (M : TM) : Primrec (instruction M) :=
  Primrec.dom_finite _

theorem primrec_fin_lambda {A B : Type} [Primcodable A] [Primcodable B]
    {n : Nat} {f : A → Fin n → B}
    (h : ∀ i, Primrec (fun a => f a i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr h).swap

abbrev StepInstruction (M : TM) :=
  Fin (M.states + 1) × Motion × (Fin M.tapes → Fin (M.symbols + 1)) ×
    (Fin M.tapes → Motion)

theorem primrec_nextState {A : Type} [Primcodable A] (M : TM)
    {x : A → Bits} {s : A → State M} {op : A → StepInstruction M}
    (hx : Primrec x) (hs : Primrec s) (ho : Primrec op) :
    Primrec (fun a => nextState M (x a) (s a) (op a)) := by
  have hp : Primrec (fun a => (s a).2.1) := Primrec.fst.comp (Primrec.snd.comp hs)
  have hh : Primrec (fun a => (s a).2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hw : Primrec (fun a => (s a).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hq : Primrec (fun a => (op a).1) := Primrec.fst.comp ho
  have hd : Primrec (fun a => (op a).2.1) := Primrec.fst.comp (Primrec.snd.comp ho)
  have hwrite : Primrec (fun a => (op a).2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  have hmove : Primrec (fun a => (op a).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  have hn : Primrec (fun a => ((x a).length + 1 : Nat)) :=
    Primrec.nat_add.comp (Primrec.list_length.comp hx) (Primrec.const 1)
  have hpos : Primrec (fun a => max 0
      (min (((x a).length+1 : Nat) : Int) (shift (s a).2.1 (op a).2.1))) :=
    primrec_int_max.comp (Primrec.const 0)
      (primrec_int_min.comp (Primrec.int_natCast.comp hn) (primrec_shift.comp hp hd))
  have hheads : Primrec (fun a i => shift ((s a).2.2.1 i) ((op a).2.2.2 i)) :=
    primrec_fin_lambda fun i => primrec_shift.comp
      (Primrec.fin_app.comp hh (Primrec.const i))
      (Primrec.fin_app.comp hmove (Primrec.const i))
  have hwrites : Primrec (fun a i =>
      ((s a).2.2.1 i, (op a).2.2.1 i) :: (s a).2.2.2 i) :=
    primrec_fin_lambda fun i => Primrec.list_cons.comp
      ((Primrec.fin_app.comp hh (Primrec.const i)).pair
        (Primrec.fin_app.comp hwrite (Primrec.const i)))
      (Primrec.fin_app.comp hw (Primrec.const i))
  exact hq.pair (hpos.pair (hheads.pair hwrites))

theorem primrec_stepState (M : TM) : Primrec₂ (stepState M) := by
  have hs : Primrec (fun p : Bits × State M => p.2) := Primrec.snd
  have hin : Primrec (fun p : Bits × State M =>
      (p.2.1, symbolAt p.1 p.2.2.1,
       fun i => readCell M p.2.2.2.2 i (p.2.2.2.1 i))) := by
    refine (Primrec.fst.comp hs).pair ((primrec_symbolAt.comp Primrec.fst
      (Primrec.fst.comp (Primrec.snd.comp hs))).pair ?_)
    apply primrec_fin_lambda
    intro i
    exact (primrec_readCell M).comp
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))).pair
        ((Primrec.const i).pair (Primrec.fin_app.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))) (Primrec.const i))))
  have ho := (primrec_instruction M).comp hin
  exact (Primrec.sumCasesOn ho
    (Primrec.sumInl.comp Primrec.snd).to₂
    (Primrec.sumInr.comp (primrec_nextState M
      (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq
    fun p => by
      unfold stepState
      cases instruction M (p.2.1, symbolAt p.1 p.2.2.1,
        fun i => readCell M p.2.2.2.2 i (p.2.2.2.1 i)) <;> rfl

def advance (M : TM) (x : Bits) : Bool ⊕ State M → Bool ⊕ State M
  | .inl b => .inl b
  | .inr s => stepState M x s

def outcome (M : TM) : Bool ⊕ State M → Option Bool
  | .inl b => some b
  | .inr _ => none

def walk (M : TM) (x : Bits) (fuel : Nat) : Bool ⊕ State M :=
  (advance M x)^[fuel] (.inr (initialState M))

theorem primrec_advance (M : TM) : Primrec₂ (advance M) := by
  exact (Primrec.sumCasesOn Primrec.snd
    (Primrec.sumInl.comp Primrec.snd).to₂
    ((primrec_stepState M).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun p => by cases p.2 <;> rfl

theorem primrec_outcome (M : TM) : Primrec (outcome M) := by
  exact (Primrec.sumCasesOn Primrec.id
    (Primrec.option_some.comp Primrec.snd).to₂ (Primrec.const none).to₂).of_eq
    fun p => by cases p <;> rfl

theorem primrec_walk (M : TM) : Primrec₂ (walk M) := by
  exact Primrec.nat_iterate Primrec.snd
    (Primrec.const (Sum.inr (initialState M) : Bool ⊕ State M))
    ((primrec_advance M).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem outcome_iterate (M : TM) (x : Bits) (fuel : Nat) (s : State M) :
    outcome M ((advance M x)^[fuel] (.inr s)) = runState M x fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    simp only [advance, runState]
    cases h : stepState M x s with
    | inl b =>
      rw [Function.iterate_fixed (show advance M x (.inl b) = .inl b from rfl)]
      rfl
    | inr t => exact ih t

theorem walk_exec (M : TM) (x : Bits) (fuel : Nat) :
    outcome M (walk M x fuel) =
      (M.exec x (fun _ => false) fuel (initial M)).map Result.yes := by
  exact (outcome_iterate M x fuel (initialState M)).trans
    (runState_exec M x fuel _ _ (initial_matches M))

theorem runState_unique (M : TM) (x : Bits) (n m : Nat) (s : State M)
    (b c : Bool) (hn : runState M x n s = some b)
    (hm : runState M x m s = some c) : b = c := by
  induction n generalizing m s with
  | zero => simp [runState] at hn
  | succ n ih =>
    cases m with
    | zero => simp [runState] at hm
    | succ m =>
      simp only [runState] at hn hm
      cases h : stepState M x s with
      | inl a =>
        simp only [h] at hn hm
        exact Option.some.inj (hn.symm.trans hm)
      | inr t =>
        simp only [h] at hn hm
        exact ih m t hn hm

/-- Every total deterministic Atlas machine decides a computable predicate in
Mathlib's standard sense. The proof uses a finite tape history and total search
for a halting fuel, rather than assuming a correspondence of machine models. -/
theorem recursive_computable (L : Lang) (hL : Recursive L) : ComputablePred L := by
  obtain ⟨M, _, htotal, haccept⟩ := recursive_false_spec L hL
  have hhalt : ∀ x, ∃ n, (outcome M (walk M x n)).isSome = true := by
    intro x
    obtain ⟨n, r, he⟩ := htotal x
    refine ⟨n, ?_⟩
    rw [walk_exec, he]
    rfl
  have hout : Computable (fun p : Bits × Nat => outcome M (walk M p.1 p.2)) :=
    ((primrec_outcome M).comp (primrec_walk M)).to_comp
  have hc : ComputablePred (fun p : Bits × Nat =>
      (outcome M (walk M p.1 p.2)).isSome = true) := by
    exact ComputablePred.computable_iff.mpr
      ⟨_, Primrec.option_isSome.to_comp.comp hout, rfl⟩
  have hfind : Computable (fun x => Nat.find (hhalt x)) := Computable.find hc hhalt
  let answer (x : Bits) := (outcome M (walk M x (Nat.find (hhalt x)))).getD false
  have hselected : Computable (fun x => outcome M (walk M x (Nat.find (hhalt x)))) :=
    Computable.comp (f := fun p : Bits × Nat => outcome M (walk M p.1 p.2))
      (g := fun x : Bits => (x, Nat.find (hhalt x)))
      hout ((Computable.id : Computable (fun x : Bits => x)).pair hfind)
  have ha : Computable answer := by
    change Computable (fun x => (outcome M (walk M x (Nat.find (hhalt x)))).getD false)
    exact Computable₂.comp (Primrec.option_getD (α := Bool)).to_comp
      hselected (Computable.const false)
  apply ComputablePred.computable_iff.mpr
  refine ⟨answer, ha, funext fun x => propext ?_⟩
  have hn := Nat.find_spec (hhalt x)
  cases he : outcome M (walk M x (Nat.find (hhalt x))) with
  | none => simp [he] at hn
  | some b =>
    have hb : answer x = b := by simp [answer, he]
    change L x ↔ answer x = true
    rw [hb, haccept x]
    have hrun : runState M x (Nat.find (hhalt x)) (initialState M) = some b := by
      rw [← outcome_iterate]
      exact he
    constructor
    · rintro ⟨n, r, hr, hy⟩
      have hrun' : runState M x n (initialState M) = some true := by
        rw [runState_exec M x n _ _ (initial_matches M), hr]
        simp [hy]
      exact runState_unique M x _ _ _ b true hrun hrun'
    · intro hbtrue
      have hm := (walk_exec M x (Nat.find (hhalt x))).symm.trans he
      cases hr : M.exec x (fun _ => false) (Nat.find (hhalt x)) (initial M) with
      | none => simp [hr] at hm
      | some r =>
        refine ⟨Nat.find (hhalt x), r, hr, ?_⟩
        simp only [hr, Option.map_some, Option.some.injEq] at hm
        exact hm.trans hbtrue

end QiaoshuLi.AtlasBridge

end

-- Source module Solutions.AtlasEncoding
section
set_option autoImplicit true

set_option autoImplicit false

namespace QiaoshuLi.AtlasBridge

open AtlasA

theorem unary_delimiter_injective (n m : Nat) (u v : Bits)
    (h : List.replicate n true ++ false :: u = List.replicate m true ++ false :: v) :
    n = m ∧ u = v := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      have ht : List.replicate n true ++ false :: u =
          List.replicate m true ++ false :: v := by
        simpa [List.replicate_succ] using h
      obtain ⟨rfl, rfl⟩ := ih m ht
      exact ⟨rfl, rfl⟩

/-- A packed field determines both its payload and the unread suffix. -/
theorem pack_prefix_injective (a b c d : Bits)
    (h : pack a ++ b = pack c ++ d) : a = c ∧ b = d := by
  have h' : List.replicate a.length true ++ false :: (a ++ b) =
      List.replicate c.length true ++ false :: (c ++ d) := by
    simpa [pack, List.append_assoc] using h
  obtain ⟨hl, ht⟩ := unary_delimiter_injective _ _ _ _ h'
  have hac : a = c := by
    have hh := congrArg (List.take a.length) ht
    simpa [hl] using hh
  subst c
  exact ⟨rfl, List.append_cancel_left ht⟩

theorem tuple_injective : Function.Injective tuple := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hh := congrArg List.length h
      simp [tuple, pack] at hh
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hh := congrArg List.length h
      simp [tuple, pack] at hh
    | cons y ys =>
      change pack x ++ tuple xs = pack y ++ tuple ys at h
      obtain ⟨rfl, ht⟩ := pack_prefix_injective _ _ _ _ h
      exact congrArg (List.cons x) (ih ht)

theorem pair_injective (x y z w : Bits) (h : pair x y = pair z w) :
    x = z ∧ y = w := pack_prefix_injective _ _ _ _ h

theorem nat_lt_pow_log2 (n : Nat) : n < 2^(n.log2+1) := by
  by_cases hn : n = 0
  · subst n
    decide
  · exact ((Nat.log2_eq_iff hn).mp rfl).2

theorem bin_injective : Function.Injective bin := by
  intro m n h
  have hl : m.log2+1 = n.log2+1 := by
    simpa [bin] using congrArg List.length h
  have hr : (List.range (m.log2+1)).map m.testBit =
      (List.range (n.log2+1)).map n.testBit := by
    simpa [bin] using congrArg List.reverse h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m.log2+1
  · have hi' : i < n.log2+1 := hl ▸ hi
    have hv := congrArg (fun xs => xs[i]?) hr
    simpa [List.getElem?_map, List.getElem?_range, hi, hi'] using hv
  · have hm : m < 2^i := lt_of_lt_of_le (nat_lt_pow_log2 m)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hn : n < 2^i := lt_of_lt_of_le (nat_lt_pow_log2 n)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hm, Nat.testBit_lt_two_pow hn]

theorem codeNat_prefix_injective (m n : Nat) (u v : Bits)
    (h : codeNat m ++ u = codeNat n ++ v) : m = n ∧ u = v := by
  obtain ⟨hb, hs⟩ := pack_prefix_injective _ _ _ _ h
  exact ⟨bin_injective hb, hs⟩

theorem intCode_prefix_injective (m n : Int) (u v : Bits)
    (h : intCode m ++ u = intCode n ++ v) : m = n ∧ u = v := by
  have hd : decide (m < 0) = decide (n < 0) ∧
      codeNat m.natAbs ++ u = codeNat n.natAbs ++ v := by
    simpa [intCode, List.append_assoc] using h
  obtain ⟨ha, huv⟩ := codeNat_prefix_injective _ _ _ _ hd.2
  refine ⟨?_, huv⟩
  cases m <;> cases n <;> simp_all <;> omega

theorem natListCode_injective : Function.Injective natListCode := by
  intro xs ys h
  apply List.map_injective_iff.mpr bin_injective
  exact tuple_injective h

theorem scode_injective {a r : Nat} : Function.Injective (@scode a r) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => congr 1; apply Fin.ext; simpa [scode] using h
    | inr y => have := x.isLt; simp [scode] at h; omega
  | inr x =>
    cases y with
    | inl y => have := y.isLt; simp [scode] at h; omega
    | inr y => congr 1; apply Fin.ext; simpa [scode] using h

theorem patternCode_injective {a r : Nat} :
    Function.Injective (@patternCode a r) := by
  intro u v h
  exact (List.map_injective_iff.mpr scode_injective) (natListCode_injective h)

def intListCode (xs : List Int) : Bits := (xs.map intCode).flatten

theorem intList_prefix_injective (xs ys : List Int) (u v : Bits)
    (hlen : xs.length = ys.length)
    (h : intListCode xs ++ u = intListCode ys ++ v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    exact ⟨rfl, h⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hh : intCode x ++ (intListCode xs ++ u) =
          intCode y ++ (intListCode ys ++ v) := by
        simpa [intListCode, List.append_assoc] using h
      obtain ⟨rfl, ht⟩ := intCode_prefix_injective _ _ _ _ hh
      obtain ⟨rfl, hv⟩ := ih ys (by simpa using hlen) ht
      exact ⟨rfl, hv⟩

theorem lengthAtom_code_injective {r : Nat} :
    Function.Injective (@LengthAtom.code r) := by
  rintro ⟨c, b, e⟩ ⟨d, f, g⟩ h
  have hh : e = g ∧
      intCode b ++ intListCode (List.ofFn c) =
      intCode f ++ intListCode (List.ofFn d) := by
    simpa [LengthAtom.code, intListCode, List.append_assoc, Function.comp_def] using h
  obtain ⟨rfl, hp⟩ := hh
  obtain ⟨rfl, hc⟩ := intCode_prefix_injective _ _ _ _ hp
  have hcd : List.ofFn c = List.ofFn d :=
    (intList_prefix_injective _ _ [] [] (by simp) (by simpa using hc)).1
  have heq : c = d := List.ofFn_inj.mp hcd
  subst d
  rfl

structure Input where
  alphabet : Nat
  varCount : Nat
  equations : List (Pattern alphabet varCount × Pattern alphabet varCount)
  constraints : List (LengthAtom varCount)

def Input.code (i : Input) : Bits :=
  codeNat i.alphabet ++ codeNat i.varCount ++
    pair (tuple (i.equations.map fun (u,v) => pair (patternCode u) (patternCode v)))
      (tuple (i.constraints.map LengthAtom.code))

def Input.Sat (i : Input) : Prop :=
  ∃ σ : Fin i.varCount → Word i.alphabet,
    (∀ e ∈ i.equations, subst σ e.1 = subst σ e.2) ∧
    ∀ c ∈ i.constraints,
      let z := ∑ j, c.coeff j * ((σ j).length : Int)
      if c.equality then z = c.bound else z ≤ c.bound

theorem Input.code_injective : Function.Injective Input.code := by
  rintro ⟨a, r, es, cs⟩ ⟨b, s, fs, ds⟩ h
  have hh : codeNat a ++ (codeNat r ++
      pair (tuple (es.map fun (u,v) => pair (patternCode u) (patternCode v)))
        (tuple (cs.map LengthAtom.code))) =
      codeNat b ++ (codeNat s ++
      pair (tuple (fs.map fun (u,v) => pair (patternCode u) (patternCode v)))
        (tuple (ds.map LengthAtom.code))) := by
    simpa [Input.code, List.append_assoc] using h
  obtain ⟨rfl, hh⟩ := codeNat_prefix_injective _ _ _ _ hh
  obtain ⟨rfl, hh⟩ := codeNat_prefix_injective _ _ _ _ hh
  obtain ⟨he, hc⟩ := pair_injective _ _ _ _ hh
  have he' : es = fs := by
    apply List.map_injective_iff.mpr _ (tuple_injective he)
    rintro ⟨u,v⟩ ⟨x,y⟩ hxy
    obtain ⟨h1,h2⟩ := pair_injective _ _ _ _ hxy
    exact Prod.ext (patternCode_injective h1) (patternCode_injective h2)
  have hc' : cs = ds :=
    (List.map_injective_iff.mpr lengthAtom_code_injective) (tuple_injective hc)
  cases he'
  cases hc'
  rfl

def InputLanguage (x : Bits) : Prop :=
  ∃ i : Input, 1 ≤ i.alphabet ∧ x = i.code ∧ i.Sat

theorem encoded_input_sat (i : Input) (ha : 1 ≤ i.alphabet) :
    InputLanguage i.code ↔ i.Sat := by
  constructor
  · rintro ⟨j, _, h, hs⟩
    exact (Input.code_injective h).symm ▸ hs
  · intro hs
    exact ⟨i, ha, rfl, hs⟩

theorem atlas_target_iff : AtlasA.TCS6562 ↔ Recursive InputLanguage := by
  have he : (fun x => ∃ (a r : Nat) (eqs : List (Pattern a r × Pattern a r))
      (cs : List (LengthAtom r)),
      a ≥ 1 ∧ x = codeNat a ++ codeNat r ++
        pair (tuple (eqs.map fun (u,v) => pair (patternCode u) (patternCode v)))
          (tuple (cs.map LengthAtom.code)) ∧
      ∃ σ : Fin r → Word a, (∀ e ∈ eqs, subst σ e.1 = subst σ e.2) ∧
        ∀ c ∈ cs, let z := ∑ j, c.coeff j * ((σ j).length : Int)
          if c.equality then z = c.bound else z ≤ c.bound) = InputLanguage := by
    funext x
    apply propext
    constructor
    · rintro ⟨a, r, es, cs, ha, hc, hs⟩
      exact ⟨⟨a,r,es,cs⟩, ha, hc, hs⟩
    · rintro ⟨⟨a,r,es,cs⟩, ha, hc, hs⟩
      exact ⟨a,r,es,cs,ha,hc,hs⟩
  unfold AtlasA.TCS6562
  rw [he]

end QiaoshuLi.AtlasBridge

end

-- Source module LengthUD.Core
section
set_option autoImplicit true

namespace LengthUD

structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def Pos (v : Vec) : Prop := 0 < v.a ∧ 0 < v.b ∧ 0 < v.c

def size (v : Vec) : ℤ := v.a + v.b + v.c

def diag (g : ℤ) : Vec := ⟨g, g, g⟩

def L0 (v : Vec) : Vec := ⟨size v, v.b, v.c⟩

def L1 (v : Vec) : Vec := ⟨v.a, size v, v.c⟩

def L2 (v : Vec) : Vec := ⟨v.a, v.b, size v⟩

def rot (v : Vec) : Vec := ⟨v.c, v.a, v.b⟩

def M (v : Vec) : Vec := ⟨size v, v.a, v.b⟩

def A (v : Vec) : Vec :=
  ⟨11*v.a+8*v.b+6*v.c, 6*v.a+5*v.b+2*v.c, 2*v.a+4*v.b+3*v.c⟩

def B (v : Vec) : Vec :=
  ⟨19*v.a+15*v.b+9*v.c, 9*v.a+10*v.b+6*v.c, 6*v.a+3*v.b+4*v.c⟩

inductive Cone : Vec → Prop where
  | base (g : ℤ) (hg : 0 < g) : Cone (diag g)
  | grow0 {v : Vec} : Cone v → Cone (L0 v)
  | grow1 {v : Vec} : Cone v → Cone (L1 v)
  | grow2 {v : Vec} : Cone v → Cone (L2 v)

def wrap (n x : ℤ) : ℤ := if x < n then x else x-n

def localSwap (a b c x : ℤ) : ℤ :=
  if x < a then x+a else
  if x < 2*a then x-a else
  if x < 2*a+b then x+b else
  if x < 2*a+2*b then x-b else
  if x < 2*a+2*b+c then x+c else x-c

def ar (a b c x : ℤ) : ℤ :=
  wrap (2*(a+b+c)) (localSwap a b c x+a+b+c)

def domain (a b c x : ℤ) : Prop := 0 ≤ x ∧ x < 2*(a+b+c)

def Reach {X : Type*} (f : X → X) (x y : X) : Prop := ∃ n : ℕ, (f^[n]) x = y

def Heads (v : Vec) : Prop :=
  Reach (ar v.a v.b v.c) 0 (2*v.a) ∧
  Reach (ar v.a v.b v.c) 0 (2*(v.a+v.b))

abbrev Word := List Bool

inductive Token (V : Type*) where
  | letter : Bool → Token V
  | var : V → Token V
  deriving DecidableEq

def evalWord {V : Type*} (rho : V → Word) (ts : List (Token V)) : Word :=
  ts.flatMap fun t => match t with
  | .letter b => [b]
  | .var v => rho v

def FixedSat {V : Type*} (len : V → ℕ) (lhs rhs : List (Token V)) : Prop :=
  ∃ rho : V → Word, (∀ v, (rho v).length = len v) ∧ evalWord rho lhs = evalWord rho rhs

end LengthUD

end

-- Source module LengthUD.LinearSyntax
section
set_option autoImplicit true

namespace LengthUD

/-- Integer affine syntax: the only products have a literal coefficient. -/
inductive Lin (X : Type) where
  | const : ℤ → Lin X
  | var : X → Lin X
  | add : Lin X → Lin X → Lin X
  | scale : ℤ → Lin X → Lin X

namespace Lin

def eval {X : Type} (eta : X → ℤ) : Lin X → ℤ
  | .const k => k
  | .var x => eta x
  | .add a b => eval eta a + eval eta b
  | .scale k a => k * eval eta a

def subst {X Y : Type} (f : X → Lin Y) : Lin X → Lin Y
  | .const k => .const k
  | .var x => f x
  | .add a b => .add (subst f a) (subst f b)
  | .scale k a => .scale k (subst f a)

def rename {X Y : Type} (f : X → Y) : Lin X → Lin Y := subst (.var ∘ f)

@[simp] theorem eval_subst {X Y : Type} (f : X → Lin Y) (eta : Y → ℤ) (e : Lin X) :
    eval eta (subst f e) = eval (fun x => eval eta (f x)) e := by
  induction e <;> simp_all [eval, subst]

@[simp] theorem eval_rename {X Y : Type} (f : X → Y) (eta : Y → ℤ) (e : Lin X) :
    eval eta (rename f e) = eval (eta ∘ f) e := by
  simp [rename, Function.comp_def, eval]

end Lin

inductive Presburger : Type → Type 1 where
  | equal {X : Type} : Lin X → Lin X → Presburger X
  | le {X : Type} : Lin X → Lin X → Presburger X
  | conj {X : Type} : Presburger X → Presburger X → Presburger X
  | existsInt {X : Type} : Presburger (Option X) → Presburger X

namespace Presburger

def Holds {X : Type} (eta : X → ℤ) : Presburger X → Prop
  | .equal a b => a.eval eta = b.eval eta
  | .le a b => a.eval eta ≤ b.eval eta
  | .conj p q => Holds eta p ∧ Holds eta q
  | .existsInt p => ∃ k : ℤ, Holds (Option.elim · k eta) p

def rename {X Y : Type} (f : X → Y) : Presburger X → Presburger Y
  | .equal a b => .equal (a.rename f) (b.rename f)
  | .le a b => .le (a.rename f) (b.rename f)
  | .conj p q => .conj (rename f p) (rename f q)
  | .existsInt p => .existsInt (rename (Option.map f) p)

@[simp] theorem holds_rename {X Y : Type} (f : X → Y) (eta : Y → ℤ) (p : Presburger X) :
    Holds eta (rename f p) ↔ Holds (eta ∘ f) p := by
  induction p generalizing Y with
  | equal a b => simp [rename, Holds]
  | le a b => simp [rename, Holds]
  | conj p q hp hq => simp [rename, Holds, hp, hq]
  | existsInt p hp =>
    simp only [rename, Holds]
    apply exists_congr
    intro k
    rw [hp]
    have he : (fun o => Option.elim (Option.map f o) k eta) =
        (fun o => Option.elim o k (eta ∘ f)) := by funext o; cases o <;> rfl
    change Holds (fun o => Option.elim (Option.map f o) k eta) p ↔ _
    rw [he]

end Presburger

/-- Positive existential formulas with a single geometric predicate. -/
inductive ConeFormula : Type → Type 1 where
  | equal {X : Type} : Lin X → Lin X → ConeFormula X
  | le {X : Type} : Lin X → Lin X → ConeFormula X
  | cone {X : Type} : Lin X → Lin X → Lin X → ConeFormula X
  | conj {X : Type} : ConeFormula X → ConeFormula X → ConeFormula X
  | existsInt {X : Type} : ConeFormula (Option X) → ConeFormula X

namespace ConeFormula

def Holds {X : Type} (eta : X → ℤ) : ConeFormula X → Prop
  | .equal a b => a.eval eta = b.eval eta
  | .le a b => a.eval eta ≤ b.eval eta
  | .cone a b c => Cone ⟨a.eval eta, b.eval eta, c.eval eta⟩
  | .conj p q => Holds eta p ∧ Holds eta q
  | .existsInt p => ∃ k : ℤ, Holds (Option.elim · k eta) p

def rename {X Y : Type} (f : X → Y) : ConeFormula X → ConeFormula Y
  | .equal a b => .equal (a.rename f) (b.rename f)
  | .le a b => .le (a.rename f) (b.rename f)
  | .cone a b c => .cone (a.rename f) (b.rename f) (c.rename f)
  | .conj p q => .conj (rename f p) (rename f q)
  | .existsInt p => .existsInt (rename (Option.map f) p)

@[simp] theorem holds_rename {X Y : Type} (f : X → Y) (eta : Y → ℤ) (p : ConeFormula X) :
    Holds eta (rename f p) ↔ Holds (eta ∘ f) p := by
  induction p generalizing Y with
  | equal a b => simp [rename, Holds]
  | le a b => simp [rename, Holds]
  | cone a b c => simp [rename, Holds]
  | conj p q hp hq => simp [rename, Holds, hp, hq]
  | existsInt p hp =>
    simp only [rename, Holds]
    apply exists_congr
    intro k
    rw [hp]
    have he : (fun o => Option.elim (Option.map f o) k eta) =
        (fun o => Option.elim o k (eta ∘ f)) := by funext o; cases o <;> rfl
    change Holds (fun o => Option.elim (Option.map f o) k eta) p ↔ _
    rw [he]

end ConeFormula

end LengthUD

end

-- Source module LengthUD.WordAssembly
section
set_option autoImplicit true

namespace LengthUD

namespace Assembly

def wordVars {V : Type} (ts : List (Token V)) : List V :=
  ts.filterMap (fun | .letter _ => none | .var v => some v)

def renToken {V W : Type} (f : V → W) : Token V → Token W
  | .letter b => .letter b
  | .var v => .var (f v)

def rename {V W : Type} (f : V → W) (ts : List (Token V)) := ts.map (renToken f)

@[simp] theorem wordVars_append {V : Type} (xs ys : List (Token V)) :
    wordVars (xs++ys) = wordVars xs ++ wordVars ys := by simp [wordVars]

@[simp] theorem wordVars_rename {V W : Type} (f : V → W) (ts : List (Token V)) :
    wordVars (rename f ts) = (wordVars ts).map f := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp_all [wordVars, rename, renToken]

@[simp] theorem eval_append {V : Type} (rho : V → Word) (xs ys : List (Token V)) :
    evalWord rho (xs++ys) = evalWord rho xs ++ evalWord rho ys := by
  simp [evalWord]

@[simp] theorem eval_rename {V W : Type} (f : V → W) (rho : W → Word) (ts : List (Token V)) :
    evalWord rho (rename f ts) = evalWord (rho ∘ f) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp_all [rename, renToken, evalWord]

theorem balanced_of_perm {V : Type} {lhs rhs : List (Token V)} (hp : lhs.Perm rhs)
    (rho : V → Word) : (evalWord rho lhs).length = (evalWord rho rhs).length := by
  exact (hp.flatMap (fun _ _ => List.Perm.refl _)).length_eq

theorem sum_nodup {V W : Type} (xs : List V) (ys : List W)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    ((xs.map Sum.inl : List (V ⊕ W)) ++ ys.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  refine ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

/-- A literal finite word equation and an ordinary Presburger guard.
    The syntactic certificates ensure one occurrence per side. -/
structure Model (P : Type) where
  V : Type
  decEq : DecidableEq V
  lhs : List (Token V)
  rhs : List (Token V)
  guard : Presburger (P ⊕ V)
  perm : lhs.Perm rhs
  nodup : (wordVars lhs).Nodup
  covers : ∀ v : V, v ∈ wordVars lhs

namespace Model

def valuation {P : Type} (m : Model P) (eta : P → ℤ) (rho : m.V → Word) : P ⊕ m.V → ℤ :=
  Sum.elim eta (fun v => (rho v).length)

def Realizes {P : Type} (m : Model P) (eta : P → ℤ) (rho : m.V → Word) : Prop :=
  evalWord rho m.lhs = evalWord rho m.rhs ∧ m.guard.Holds (m.valuation eta rho)

def Sat {P : Type} (m : Model P) (eta : P → ℤ) : Prop := ∃ rho, m.Realizes eta rho

theorem rhs_nodup {P : Type} (m : Model P) : (wordVars m.rhs).Nodup := by
  exact (m.perm.filterMap _).nodup_iff.mp m.nodup

theorem rhs_covers {P : Type} (m : Model P) (v : m.V) : v ∈ wordVars m.rhs := by
  exact (m.perm.filterMap _).mem_iff.mp (m.covers v)

def join {P : Type} (m n : Model P) : Model P where
  V := m.V ⊕ n.V
  decEq := by letI := m.decEq; letI := n.decEq; infer_instance
  lhs := rename Sum.inl m.lhs ++ rename Sum.inr n.lhs
  rhs := rename Sum.inl m.rhs ++ rename Sum.inr n.rhs
  guard := .conj
    (m.guard.rename (Sum.map id Sum.inl))
    (n.guard.rename (Sum.map id Sum.inr))
  perm := (m.perm.map _).append (n.perm.map _)
  nodup := by simp only [wordVars_append, wordVars_rename]; exact sum_nodup _ _ m.nodup n.nodup
  covers := by
    intro v
    cases v with
    | inl v => simp only [wordVars_append, wordVars_rename, List.mem_append];
                exact Or.inl (List.mem_map.mpr ⟨v,m.covers v,rfl⟩)
    | inr v => simp only [wordVars_append, wordVars_rename, List.mem_append];
                exact Or.inr (List.mem_map.mpr ⟨v,n.covers v,rfl⟩)

theorem join_realizes {P : Type} (m n : Model P) (eta : P → ℤ) (rho : m.V ⊕ n.V → Word) :
    (m.join n).Realizes eta rho ↔
      m.Realizes eta (rho ∘ Sum.inl) ∧ n.Realizes eta (rho ∘ Sum.inr) := by
  simp only [Realizes, join, eval_append, eval_rename, Presburger.Holds,
    Presburger.holds_rename]
  have hm : valuation m eta (rho ∘ Sum.inl) =
      (fun z => (Sum.elim eta (fun v => (rho v).length)) (Sum.map id Sum.inl z)) := by
    funext z; cases z <;> rfl
  have hn : valuation n eta (rho ∘ Sum.inr) =
      (fun z => (Sum.elim eta (fun v => (rho v).length)) (Sum.map id Sum.inr z)) := by
    funext z; cases z <;> rfl
  rw [hm,hn]
  have bal := balanced_of_perm m.perm (rho ∘ Sum.inl)
  constructor
  · rintro ⟨he,hg⟩
    have hh := List.append_inj he bal
    exact ⟨⟨hh.1,hg.1⟩,⟨hh.2,hg.2⟩⟩
  · rintro ⟨⟨he,hg⟩,⟨hf,hh⟩⟩
    exact ⟨by rw [he,hf],hg,hh⟩

@[simp] theorem join_sat {P : Type} (m n : Model P) (eta : P → ℤ) :
    (m.join n).Sat eta ↔ m.Sat eta ∧ n.Sat eta := by
  constructor
  · rintro ⟨rho,hr⟩
    have hh := (join_realizes m n eta rho).mp hr
    exact ⟨⟨rho ∘ Sum.inl,hh.1⟩,⟨rho ∘ Sum.inr,hh.2⟩⟩
  · rintro ⟨⟨rho,hr⟩,⟨sigma,hs⟩⟩
    refine ⟨Sum.elim rho sigma, (join_realizes m n eta _).mpr ?_⟩
    exact ⟨hr,hs⟩

def atom {P : Type} (p : Presburger P) : Model P where
  V := Empty
  decEq := inferInstance
  lhs := []
  rhs := []
  guard := p.rename Sum.inl
  perm := .nil
  nodup := .nil
  covers := by intro v; exact v.elim

@[simp] theorem atom_sat {P : Type} (p : Presburger P) (eta : P → ℤ) :
    (atom p).Sat eta ↔ p.Holds eta := by
  simp only [Sat, Realizes, atom, evalWord, List.flatMap_nil, true_and,
    Presburger.holds_rename]
  constructor
  · rintro ⟨_,h⟩; exact h
  · intro h; exact ⟨Empty.elim,h⟩

def bindMap {P V : Type} : Option P ⊕ V → Option (P ⊕ V)
  | .inl none => none
  | .inl (some p) => some (.inl p)
  | .inr v => some (.inr v)

def bind {P : Type} (m : Model (Option P)) : Model P where
  V := m.V
  decEq := m.decEq
  lhs := m.lhs
  rhs := m.rhs
  guard := .existsInt (m.guard.rename bindMap)
  perm := m.perm
  nodup := m.nodup
  covers := m.covers

@[simp] theorem bind_sat {P : Type} (m : Model (Option P)) (eta : P → ℤ) :
    m.bind.Sat eta ↔ ∃ k : ℤ, m.Sat (Option.elim · k eta) := by
  have hg (rho : m.V → Word) (k : ℤ) :
      (fun z => Option.elim (bindMap z) k (Sum.elim eta (fun v => (rho v).length))) =
      m.valuation (Option.elim · k eta) rho := by
    funext z
    cases z with
    | inl p => cases p <;> rfl
    | inr v => rfl
  simp only [Sat, Realizes, bind, Presburger.Holds, Presburger.holds_rename]
  constructor
  · rintro ⟨rho,he,k,hk⟩
    refine ⟨k,rho,he,?_⟩
    change m.guard.Holds ((fun o => Option.elim o k (Sum.elim eta (fun v => (rho v).length))) ∘ bindMap) at hk
    change m.guard.Holds (m.valuation (Option.elim · k eta) rho)
    simpa only [Function.comp_def, hg] using hk
  · rintro ⟨k,rho,he,hk⟩
    refine ⟨rho,he,k,?_⟩
    change m.guard.Holds ((fun o => Option.elim o k (Sum.elim eta (fun v => (rho v).length))) ∘ bindMap)
    simpa only [Function.comp_def, hg] using hk

end Model

end Assembly

end LengthUD

end

-- Source module LengthUD.RawTarget
section
set_option autoImplicit true

namespace LengthUD

/-- An ordinary first-order Presburger syntax on numbered variables.
    Existential binding uses de Bruijn index zero. -/
inductive RawPA where
  | equal : Lin ℕ → Lin ℕ → RawPA
  | le : Lin ℕ → Lin ℕ → RawPA
  | conj : RawPA → RawPA → RawPA
  | existsInt : RawPA → RawPA

namespace RawPA

def Holds (eta : ℕ → ℤ) : RawPA → Prop
  | .equal a b => a.eval eta = b.eval eta
  | .le a b => a.eval eta ≤ b.eval eta
  | .conj p q => Holds eta p ∧ Holds eta q
  | .existsInt p => ∃ k : ℤ, Holds (Nat.casesOn · k eta) p

def encode {X : Type} (names : X → ℕ) : Presburger X → RawPA
  | .equal a b => .equal (a.rename names) (b.rename names)
  | .le a b => .le (a.rename names) (b.rename names)
  | .conj p q => .conj (encode names p) (encode names q)
  | .existsInt p => .existsInt (encode (Option.elim · 0 (Nat.succ ∘ names)) p)

theorem encode_correct {X : Type} (names : X → ℕ) (p : Presburger X) (eta : ℕ → ℤ) :
    (encode names p).Holds eta ↔ p.Holds (eta ∘ names) := by
  induction p generalizing eta with
  | equal a b => simp [encode,Holds,Presburger.Holds]
  | le a b => simp [encode,Holds,Presburger.Holds]
  | conj p q hp hq => simp [encode,Holds,Presburger.Holds,hp,hq]
  | existsInt p hp =>
    simp only [encode,Holds,Presburger.Holds]
    apply exists_congr
    intro k
    rw [hp]
    have hh : (Nat.casesOn · k eta) ∘ (Option.elim · 0 (Nat.succ ∘ names)) =
        (Option.elim · k (eta ∘ names)) := by funext x; cases x <;> rfl
    rw [hh]

end RawPA

namespace Assembly

namespace Model

def relabel {P Q : Type} (f : P → Q) (m : Model P) : Model Q where
  V := m.V
  decEq := m.decEq
  lhs := m.lhs
  rhs := m.rhs
  guard := m.guard.rename (Sum.map f id)
  perm := m.perm
  nodup := m.nodup
  covers := m.covers

@[simp] theorem relabel_sat {P Q : Type} (f : P → Q) (m : Model P) (eta : Q → ℤ) :
    (m.relabel f).Sat eta ↔ m.Sat (eta ∘ f) := by
  simp only [Sat,Realizes,relabel,Presburger.holds_rename]
  apply exists_congr
  intro rho
  apply and_congr_right
  intro _
  change m.guard.Holds ((Sum.elim eta (fun v => ((rho v).length : ℤ))) ∘ Sum.map f id) ↔
    m.guard.Holds (Sum.elim (eta ∘ f) (fun v => ((rho v).length : ℤ)))
  have hh : (Sum.elim eta (fun v => ((rho v).length : ℤ))) ∘ Sum.map f id =
      Sum.elim (eta ∘ f) (fun v => ((rho v).length : ℤ)) := by
    funext z; cases z <;> rfl
  rw [hh]

def name {P : Type} (m : Model P) (v : m.V) : ℕ :=
  let _ : DecidableEq m.V := m.decEq
  (wordVars m.lhs).idxOf v

theorem name_lt {P : Type} (m : Model P) (v : m.V) : m.name v < (wordVars m.lhs).length := by
  let _ : DecidableEq m.V := m.decEq
  exact List.idxOf_lt_length_iff.mpr (m.covers v)

theorem name_injective {P : Type} (m : Model P) : Function.Injective m.name := by
  let _ : DecidableEq m.V := m.decEq
  intro v w he
  have hv := List.getElem_idxOf (m.name_lt v)
  have hw := List.getElem_idxOf (m.name_lt w)
  dsimp [name] at he
  have hi : (⟨m.name v,m.name_lt v⟩ : Fin (wordVars m.lhs).length) =
      ⟨m.name w,m.name_lt w⟩ := Fin.ext he
  exact hv.symm.trans ((congrArg (fun i : Fin (wordVars m.lhs).length => (wordVars m.lhs)[i]) hi).trans hw)

def extend {P : Type} (m : Model P) (rho : m.V → Word) (i : ℕ) : Word :=
  if hi : i < (wordVars m.lhs).length then rho ((wordVars m.lhs)[i]) else []

theorem extend_name {P : Type} (m : Model P) (rho : m.V → Word) :
    m.extend rho ∘ m.name = rho := by
  let _ : DecidableEq m.V := m.decEq
  funext v
  dsimp only [Function.comp_def,extend]
  rw [dif_pos (m.name_lt v)]
  congr 1
  exact List.getElem_idxOf (m.name_lt v)

end Model

/-- A genuinely finite target: two finite lists of numbered word tokens,
    and a finite ordinary Presburger formula on their lengths. -/
structure Target where
  lhs : List (Token ℕ)
  rhs : List (Token ℕ)
  guard : RawPA

namespace Target

def Strict (t : Target) : Prop :=
  (wordVars t.lhs).Nodup ∧ (wordVars t.rhs).Nodup ∧
    (wordVars t.lhs).Perm (wordVars t.rhs)

def encode (m : Model Empty) : Target where
  lhs := rename m.name m.lhs
  rhs := rename m.name m.rhs
  guard := RawPA.encode (Sum.elim Empty.elim m.name) m.guard

theorem encode_strict (m : Model Empty) : (encode m).Strict := by
  simp only [Strict,encode,wordVars_rename]
  exact ⟨m.nodup.map m.name_injective, m.rhs_nodup.map m.name_injective,
    (m.perm.filterMap _).map _⟩

/-- The apparently infinite assignment type in Sat is harmless: a witness
    can always be given as a finite list of actual finite binary words. -/
def finiteAssignment (ws : List Word) (i : ℕ) : Word := (ws[i]?).getD []

end Target

end Assembly

end LengthUD

end

-- Source module LengthUD.Algebra
section
set_option autoImplicit true

namespace LengthUD

set_option maxHeartbeats 1000000

def orbit : ℕ → ℤ → Vec
  | 0, g => ⟨g,g,g⟩
  | n+1, g => M (orbit n g)

def Good (x : Vec) : Prop := Cone x ∧ Cone (A x) ∧ Cone (B x)

private def kOne (x : Vec) : Vec :=
  ⟨6*x.a+2*x.b+x.c,4*x.a+5*x.b+8*x.c,9*x.a+3*x.b+7*x.c⟩

private def kTwo (x : Vec) : Vec :=
  ⟨4*x.a+x.c,8*x.a+7*x.b+2*x.c,5*x.a+7*x.b+3*x.c⟩

private def tri (x : Vec) : Prop :=
  x.a ≤ x.b+x.c ∧ x.b ≤ x.a+x.c ∧ x.c ≤ x.a+x.b

theorem algVecExt {x y : Vec} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) :
    x=y := by
  cases x; cases y; simp_all

private theorem positiveL0 {x : Vec} (h : Pos x) : Pos (L0 x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,L0,size]; omega

private theorem positiveL1 {x : Vec} (h : Pos x) : Pos (L1 x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,L1,size]; omega

private theorem positiveL2 {x : Vec} (h : Pos x) : Pos (L2 x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,L2,size]; omega

private theorem positiveRot {x : Vec} (h : Pos x) : Pos (rot x) := by
  exact ⟨h.2.2,h.1,h.2.1⟩

private theorem positiveA {x : Vec} (h : Pos x) : Pos (A x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,A]; omega

private theorem positiveB {x : Vec} (h : Pos x) : Pos (B x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,B]; omega

theorem algConePos {x : Vec} (h : Cone x) : Pos x := by
  induction h with
  | base g hg => exact ⟨hg,hg,hg⟩
  | grow0 _ ih => exact positiveL0 ih
  | grow1 _ ih => exact positiveL1 ih
  | grow2 _ ih => exact positiveL2 ih

private theorem branches {x : Vec} (h : Cone x) :
    (∃ g : ℤ, 0<g ∧ x=⟨g,g,g⟩) ∨
    (∃ y, Cone y ∧ x=L0 y) ∨
    (∃ y, Cone y ∧ x=L1 y) ∨
    (∃ y, Cone y ∧ x=L2 y) := by
  cases h with
  | base g hg => exact .inl ⟨g,hg,rfl⟩
  | grow0 h => exact .inr (.inl ⟨_,h,rfl⟩)
  | grow1 h => exact .inr (.inr (.inl ⟨_,h,rfl⟩))
  | grow2 h => exact .inr (.inr (.inr ⟨_,h,rfl⟩))

private theorem coneTriangle {x : Vec} (h : Cone x) (t : tri x) :
    x.a=x.b ∧ x.b=x.c := by
  rcases branches h with ⟨_,_,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨ha,hb,hc⟩ := algConePos hv
    simp [tri,L0,L1,L2,size] at t
    omega

private theorem inverse0 {x : Vec} (p : Pos x) : Cone (L0 x) ↔ Cone x := by
  refine ⟨?_, fun h => Cone.grow0 h⟩
  intro h
  rcases p with ⟨xa,xb,xc⟩
  rcases branches h with ⟨g,_,e⟩ | ⟨y,hy,e⟩ | ⟨y,hy,e⟩ | ⟨y,hy,e⟩
  · have e0 := congrArg Vec.a e
    have e1 := congrArg Vec.b e
    simp [L0,size] at e0 e1
    omega
  · have e0 := congrArg Vec.a e
    have e1 := congrArg Vec.b e
    have e2 := congrArg Vec.c e
    simp [L0,size] at e0 e1 e2
    have eq : x=y := algVecExt (by omega) e1 e2
    exact eq.symm ▸ hy
  all_goals
    obtain ⟨ya,yb,yc⟩ := algConePos hy
    have e0 := congrArg Vec.a e
    have e1 := congrArg Vec.b e
    have e2 := congrArg Vec.c e
    simp [L0,L1,L2,size] at e0 e1 e2
    omega

private theorem rot3 (x : Vec) : rot (rot (rot x))=x := by cases x; rfl

private theorem rotL0 (x : Vec) : rot (L0 x)=L1 (rot x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem rotL1 (x : Vec) : rot (L1 x)=L2 (rot x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem rotL2 (x : Vec) : rot (L2 x)=L0 (rot x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem coneRotForward {x : Vec} (h : Cone x) : Cone (rot x) := by
  induction h with
  | base g hg => exact Cone.base g hg
  | grow0 _ ih => rw [rotL0]; exact Cone.grow1 ih
  | grow1 _ ih => rw [rotL1]; exact Cone.grow2 ih
  | grow2 _ ih => rw [rotL2]; exact Cone.grow0 ih

private theorem coneRot {x : Vec} : Cone (rot x) ↔ Cone x := by
  refine ⟨fun h => ?_, coneRotForward⟩
  simpa only [rot3] using coneRotForward (coneRotForward h)

private theorem inverse1 {x : Vec} (p : Pos x) : Cone (L1 x) ↔ Cone x := by
  have e : L1 x=rot (L0 (rot (rot x))) := by rw [rotL0,rot3]
  rw [e,coneRot,inverse0 (positiveRot (positiveRot p)),coneRot,coneRot]

private theorem coneM {x : Vec} (p : Pos x) : Cone (M x) ↔ Cone x := by
  have e : M x=L0 (rot x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)
  rw [e,inverse0 (positiveRot p),coneRot]

private theorem commA (x : Vec) : A (M x)=M (A x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem commB (x : Vec) : B (M x)=M (B x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem goodM {x : Vec} (p : Pos x) : Good (M x) ↔ Good x := by
  unfold Good
  rw [commA,commB,coneM p,coneM (positiveA p),coneM (positiveB p)]

private theorem certificate1 (x : Vec) : B (L1 x)=L0 (L1 (kOne x)) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem certificate2 (x : Vec) : A (L2 x)=L0 (kTwo x) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)

private theorem reject1 {x : Vec} (p : Pos x) : ¬ Cone (B (L1 x)) := by
  intro h
  rcases p with ⟨ha,hb,hc⟩
  have pk : Pos (kOne x) := by simp [Pos,kOne]; omega
  rw [certificate1,inverse0 (positiveL1 pk),inverse1 pk] at h
  have t : tri (kOne x) := by simp [tri,kOne]; omega
  obtain ⟨e1,e2⟩ := coneTriangle h t
  simp [kOne] at e1 e2
  omega

private theorem reject2 {x : Vec} (p : Pos x) : ¬ Cone (A (L2 x)) := by
  intro h
  rcases p with ⟨ha,hb,hc⟩
  have pk : Pos (kTwo x) := by simp [Pos,kTwo]; omega
  rw [certificate2,inverse0 pk] at h
  have t : tri (kTwo x) := by simp [tri,kTwo]; omega
  obtain ⟨e1,e2⟩ := coneTriangle h t
  simp [kTwo] at e1 e2
  omega

private theorem goodDiag (g : ℤ) (hg : 0<g) : Good ⟨g,g,g⟩ := by
  let e : Vec := ⟨g,g,g⟩
  have ce : Cone e := Cone.base g hg
  have hA : A e=L0 (L1 (L2 (L2 (L0 e)))) := by dsimp [e]; (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)
  have hB : B e=L0 (L1 (L2 (L1 (L0 (L0 e))))) := by dsimp [e]; (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)
  change Cone e ∧ Cone (A e) ∧ Cone (B e)
  rw [hA,hB]
  exact ⟨ce,Cone.grow0 (Cone.grow1 (Cone.grow2 (Cone.grow2 (Cone.grow0 ce)))),
    Cone.grow0 (Cone.grow1 (Cone.grow2 (Cone.grow1 (Cone.grow0 (Cone.grow0 ce)))))⟩

private theorem smallerStep {x : Vec} (h : Good x) :
    (∃g : ℤ, 0<g ∧ x=⟨g,g,g⟩) ∨
    ∃u : Vec, Good u ∧ x=M u ∧ size u<size x := by
  rcases h with ⟨hc,ha,hb⟩
  rcases branches hc with seed | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact Or.inl seed
  · obtain pv := algConePos hv
    have e : L0 v=M (rot (rot v)) := by (apply algVecExt <;> simp [kOne,kTwo,A,B,M,L0,L1,L2,rot,size] <;> ring)
    have g : Good (L0 v) := ⟨Cone.grow0 hv,ha,hb⟩
    rw [e] at g
    refine Or.inr ⟨rot (rot v),(goodM (positiveRot (positiveRot pv))).mp g,e,?_⟩
    rcases pv with ⟨va,vb,vc⟩
    simp [size,rot,L0]; omega
  · exact (reject1 (algConePos hv) hb).elim
  · exact (reject2 (algConePos hv) ha).elim

/-- Three independent cone witnesses force a single Tribonacci direction. -/
theorem exactLock (x : Vec) : Good x ↔ ∃ (g : ℤ) (n : ℕ), 0<g ∧ x=orbit n g := by
  constructor
  · intro hx
    have small : ∀ (bound : ℕ) (v : Vec), size v ≤ (bound:ℤ) → Good v →
        ∃ (g : ℤ) (n : ℕ), 0<g ∧ v=orbit n g := by
      intro bound
      induction bound with
      | zero =>
        intro v hs hv
        obtain ⟨va,vb,vc⟩ := algConePos hv.1
        simp [size] at hs
        omega
      | succ bound ih =>
        intro v hs hv
        rcases smallerStep hv with ⟨g,hg,rfl⟩ | ⟨u,hu,e,lt⟩
        · exact ⟨g,0,hg,rfl⟩
        · obtain ⟨g,n,hg,h⟩ := ih u (by omega) hu
          exact ⟨g,n+1,hg,by simp only [orbit,e,h]⟩
    exact small (size x).toNat x (by omega) hx
  · rintro ⟨g,n,hg,rfl⟩
    induction n with
    | zero => exact goodDiag g hg
    | succ n ih =>
      exact (goodM (algConePos ih.1)).mpr ih

end LengthUD

end

-- Source module LengthUD.ConeArithmetic
section
set_option autoImplicit true

namespace LengthUD

set_option maxHeartbeats 1000000

def S (n : ℕ) : ℤ := size (orbit n 1)

def InRank (s : ℤ) : Prop := ∃ n : ℕ, s = S n

private theorem ordered (n : ℕ) :
    0 < (orbit n 1).c ∧ (orbit n 1).c ≤ (orbit n 1).b ∧
    (orbit n 1).b ≤ (orbit n 1).a := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [orbit,M,size]
    omega

theorem Spos (n : ℕ) : 0 < S n := by
  obtain ⟨hc,hb,ha⟩ := ordered n
  unfold S size
  omega

theorem Sgap (n : ℕ) : 5 * S n ≤ 3 * S (n+1) := by
  obtain ⟨hc,hb,ha⟩ := ordered n
  simp [S,orbit,M,size]
  omega

private theorem Sstep (n : ℕ) : S n < S (n+1) := by
  have := Sgap n
  have := Spos n
  omega

private theorem Smono : Monotone S :=
  monotone_nat_of_le_succ fun n => (Sstep n).le

private theorem distinctGap {s t : ℤ} (hs : InRank s) (ht : InRank t) (lt : s < t) :
    5*s ≤ 3*t := by
  obtain ⟨i,rfl⟩ := hs
  obtain ⟨j,rfl⟩ := ht
  have hi : i+1 ≤ j := by
    by_contra! h
    have := Smono (show j ≤ i by omega)
    omega
  have := Smono hi
  have := Sgap i
  omega

private theorem ranksUnbounded (b : ℤ) : ∃ n : ℕ, b < S n := by
  have h : ∀ k : ℕ, (k:ℤ)+3 ≤ S k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have := Sstep k
        omega
  exact ⟨b.toNat,by have := h b.toNat; omega⟩

/-- The only non-affine symbol in this formula is the cone. -/
def ConeDiv (t n : ℤ) : Prop := Cone ⟨2*n+t,t,t⟩

private theorem equalTail {v : Vec} (h : Cone v) :
    v.b=v.c → ∃ k : ℕ, v.a=(2*(k:ℤ)+1)*v.b := by
  induction h with
  | base g hg =>
    intro _
    exact ⟨0,by simp [diag]⟩
  | @grow0 x hx ih =>
    intro eq
    change x.b=x.c at eq
    obtain ⟨k,hk⟩ := ih eq
    refine ⟨k+1,?_⟩
    change x.a+x.b+x.c=(2*((k+1:ℕ):ℤ)+1)*x.b
    rw [hk,←eq]
    push_cast
    ring
  | @grow1 x hx ih =>
    intro eq
    obtain ⟨ha,hb,hc⟩ := algConePos hx
    change x.a+x.b+x.c=x.c at eq
    omega
  | @grow2 x hx ih =>
    intro eq
    obtain ⟨ha,hb,hc⟩ := algConePos hx
    change x.b=x.a+x.b+x.c at eq
    omega

private theorem makeEqualTail (t : ℤ) (ht : 0 < t) (k : ℕ) :
    Cone ⟨(2*(k:ℤ)+1)*t,t,t⟩ := by
  induction k with
  | zero => simpa [diag] using Cone.base t ht
  | succ k ih =>
    have h := Cone.grow0 ih
    convert h using 1
    apply algVecExt
    · simp [L0,size]; ring
    · rfl
    · rfl

theorem coneDiv_iff (t n : ℤ) :
    ConeDiv t n ↔ 0 < t ∧ 0 ≤ n ∧ t ∣ n := by
  constructor
  · intro h
    obtain ⟨_,ht,_⟩ := algConePos h
    obtain ⟨k,hk⟩ := equalTail h rfl
    change 0 < t at ht
    change 2*n+t=(2*(k:ℤ)+1)*t at hk
    have e : n=t*(k:ℤ) := by nlinarith only [hk]
    exact ⟨ht,by rw [e]; positivity,⟨(k:ℤ),e⟩⟩
  · rintro ⟨ht,hn,q,hq⟩
    have hq' : 0 ≤ q := by
      by_contra! neg
      have := mul_neg_of_pos_of_neg ht neg
      omega
    have h := makeEqualTail t ht q.toNat
    rw [Int.toNat_of_nonneg hq'] at h
    have e : 2*n+t=(2*q+1)*t := by rw [hq]; ring
    unfold ConeDiv
    rw [e]
    exact h

def Content (t : ℤ) (v : Vec) : Prop :=
  ConeDiv t v.a ∧ ConeDiv t v.b ∧ ConeDiv t v.c ∧
  ∃ u v' w : ℤ, ConeDiv v.a u ∧ ConeDiv v.b v' ∧ ConeDiv v.c w ∧ u+v'=t+w

private def DivAll (t : ℤ) (v : Vec) : Prop := t ∣ v.a ∧ t ∣ v.b ∧ t ∣ v.c

private theorem divAllM (t : ℤ) (v : Vec) : DivAll t (M v) ↔ DivAll t v := by
  change (t ∣ v.a+v.b+v.c ∧ t ∣ v.a ∧ t ∣ v.b) ↔ (t ∣ v.a ∧ t ∣ v.b ∧ t ∣ v.c)
  constructor
  · rintro ⟨hs,ha,hb⟩
    exact ⟨ha,hb,by simpa using dvd_sub hs (dvd_add ha hb)⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨dvd_add (dvd_add ha hb) hc,ha,hb⟩

private theorem divAllOrbit (n : ℕ) (g t : ℤ) :
    DivAll t (orbit n g) ↔ t ∣ g := by
  induction n with
  | zero => simp [DivAll,orbit]
  | succ n ih => exact (divAllM _ _).trans ih

private theorem orbitCombination (n : ℕ) (g : ℤ) :
    ∃ i j k : ℤ, i*(orbit n g).a+j*(orbit n g).b+k*(orbit n g).c=g := by
  induction n with
  | zero => exact ⟨1,0,0,by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨i,j,k,h⟩ := ih
    refine ⟨k,i-k,j-k,?_⟩
    simp only [orbit,M,size]
    linear_combination h

private theorem dvdBound {d n : ℤ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k,hk⟩ := h
  have hkpos : 0 < k := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos hd.le bad
    omega
  have := mul_nonneg hd.le (show 0 ≤ k-1 by omega)
  nlinarith only [this,hk]

private theorem comboWitness {v : Vec} {g : ℤ} (hv : Pos v)
    (h : ∃ i j k : ℤ,i*v.a+j*v.b+k*v.c=g) :
    ∃ u v' w : ℤ, ConeDiv v.a u ∧ ConeDiv v.b v' ∧ ConeDiv v.c w ∧ u+v'=g+w := by
  obtain ⟨ha,hb,hc⟩ := hv
  obtain ⟨i,j,k,H⟩ := h
  let m : ℤ := |i|+|j|+|k|+1
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have mci : 0 ≤ i+m*v.c := by
    have hmc := mul_nonneg hm (show 0 ≤ v.c-1 by omega)
    have hm' : -i ≤ m := by
      dsimp [m]
      have := neg_abs_le i
      have := abs_nonneg j
      have := abs_nonneg k
      omega
    nlinarith only [hmc,hm']
  have mcj : 0 ≤ j+m*v.c := by
    have hmc := mul_nonneg hm (show 0 ≤ v.c-1 by omega)
    have hm' : -j ≤ m := by
      dsimp [m]
      have := neg_abs_le j
      have := abs_nonneg i
      have := abs_nonneg k
      omega
    nlinarith only [hmc,hm']
  have mabk : 0 ≤ m*(v.a+v.b)-k := by
    have hab := mul_nonneg hm (show 0 ≤ v.a+v.b-1 by omega)
    have hm' : k ≤ m := by
      dsimp [m]
      have := le_abs_self k
      have := abs_nonneg i
      have := abs_nonneg j
      omega
    nlinarith only [hab,hm']
  refine ⟨v.a*(i+m*v.c),v.b*(j+m*v.c),v.c*(m*(v.a+v.b)-k),
    (coneDiv_iff _ _).mpr ⟨ha,mul_nonneg ha.le mci,⟨_,rfl⟩⟩,
    (coneDiv_iff _ _).mpr ⟨hb,mul_nonneg hb.le mcj,⟨_,rfl⟩⟩,
    (coneDiv_iff _ _).mpr ⟨hc,mul_nonneg hc.le mabk,⟨_,rfl⟩⟩,?_⟩
  linear_combination H

private theorem contentOrbit (n : ℕ) (g t : ℤ) (hg : 0 < g) :
    Content t (orbit n g) ↔ t=g := by
  have good := (exactLock (orbit n g)).mpr ⟨g,n,hg,rfl⟩
  have hv := algConePos good.1
  obtain ⟨ha,hb,hc⟩ := hv
  have hgall := (divAllOrbit n g g).mpr (dvd_refl g)
  obtain ⟨ga,gb,gc⟩ := hgall
  constructor
  · rintro ⟨ca,cb,cc,u,v,w,cu,cv,cw,e⟩
    obtain ⟨ht,_,ta⟩ := (coneDiv_iff _ _).mp ca
    have tb := ((coneDiv_iff _ _).mp cb).2.2
    have tc := ((coneDiv_iff _ _).mp cc).2.2
    have gu := dvd_trans ga ((coneDiv_iff _ _).mp cu).2.2
    have gv := dvd_trans gb ((coneDiv_iff _ _).mp cv).2.2
    have gw := dvd_trans gc ((coneDiv_iff _ _).mp cw).2.2
    have ez : t=u+v-w := by omega
    have gt : g ∣ t := by rw [ez]; exact dvd_sub (dvd_add gu gv) gw
    have tg := (divAllOrbit n g t).mp ⟨ta,tb,tc⟩
    exact le_antisymm (dvdBound ht hg tg) (dvdBound hg ht gt)
  · intro eq
    subst t
    exact ⟨(coneDiv_iff _ _).mpr ⟨hg,ha.le,ga⟩,
      (coneDiv_iff _ _).mpr ⟨hg,hb.le,gb⟩,
      (coneDiv_iff _ _).mpr ⟨hg,hc.le,gc⟩,
      comboWitness ⟨ha,hb,hc⟩ (orbitCombination n g)⟩

private theorem orbitScale (n : ℕ) (g : ℤ) :
    (orbit n g).a=g*(orbit n 1).a ∧ (orbit n g).b=g*(orbit n 1).b ∧
    (orbit n g).c=g*(orbit n 1).c := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [orbit,M,size]
    exact ⟨by rw [ha,hb,hc]; ring,ha,hb⟩

private theorem sizeScale (n : ℕ) (g : ℤ) : size (orbit n g)=g*S n := by
  obtain ⟨ha,hb,hc⟩ := orbitScale n g
  simp only [size,S]
  rw [ha,hb,hc]
  ring

def ConeMultiplier (t z : ℤ) : Prop :=
  ∃ v : Vec, Good v ∧ Content t v ∧ z=size v

theorem coneMultiplier_iff (t z : ℤ) :
    ConeMultiplier t z ↔ 0 < t ∧ ∃ s : ℤ, InRank s ∧ z=t*s := by
  constructor
  · rintro ⟨v,hgood,hcontent,rfl⟩
    obtain ⟨g,n,hg,rfl⟩ := (exactLock v).mp hgood
    have eq := (contentOrbit n g t hg).mp hcontent
    subst t
    exact ⟨hg,S n,⟨n,rfl⟩,sizeScale n g⟩
  · rintro ⟨ht,s,⟨n,rfl⟩,rfl⟩
    exact ⟨orbit n t,(exactLock _).mpr ⟨t,n,ht,rfl⟩,
      (contentOrbit n t t ht).mpr rfl,(sizeScale n t).symm⟩

/-- This is an existential formula over addition, order, and Cone. -/
def ConeMul (x y z : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ c p : ℤ, x+y+z < c ∧ 2*c ≤ p ∧
  ConeMultiplier (y+2) p ∧ ConeMultiplier (y+3) (p+c) ∧
  (0 < p+z+2*x ∧ ConeDiv (c+x) (p+z+2*x)) ∧
  (0 < p+z+2*x+y+2 ∧ ConeDiv (c+x+1) (p+z+2*x+y+2))

private theorem lockRank {b c p s t : ℤ} (hb : 2 ≤ b) (hc : 0 < c) (hp : 2*c ≤ p)
    (hs : InRank s) (ht : InRank t) (e0 : p=b*s) (e1 : p+c=(b+1)*t) : s=t := by
  have ps : 0 < s := by obtain ⟨i,rfl⟩ := hs; exact Spos i
  rcases lt_trichotomy s t with h | e | h
  · have gap := distinctGap hs ht h
    have h0 := mul_nonneg (show 0 ≤ b+1 by omega) (show 0 ≤ 3*t-5*s by omega)
    have h1 := mul_pos (show 0 < b+10 by omega) ps
    nlinarith only [h0,h1,hp,e0,e1]
  · exact e
  · have gap := distinctGap ht hs h
    have h0 := mul_nonneg (show 0 ≤ b+1 by omega) (show 0 ≤ 3*s-5*t by omega)
    have h1 := mul_pos (show 0 < 2*b-3 by omega) ps
    nlinarith only [h0,h1,hc,e0,e1]

private theorem smallMultiple {z w q t : ℤ} (hz : 0 ≤ z ∧ z < q) (hw : 0 ≤ w ∧ w < q)
    (e : z-w=t*q) : z=w := by
  rcases lt_trichotomy t 0 with neg | zero | pos
  · have h := mul_nonpos_of_nonpos_of_nonneg (show t+1 ≤ 0 by omega) (show 0 ≤ q by omega)
    nlinarith only [h,hz.1,hw.2,e]
  · rw [zero,zero_mul] at e; omega
  · have h := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ q by omega)
    nlinarith only [h,hw.1,hz.2,e]

theorem coneMul_iff (x y z : ℤ) : ConeMul x y z ↔ 0 ≤ x ∧ 0 ≤ y ∧ z=x*y := by
  constructor
  · rintro ⟨hx,hy,hz,c,p,hc,hp,F0,F1,⟨_,D0⟩,⟨_,D1⟩⟩
    obtain ⟨_,s,hs,e0⟩ := (coneMultiplier_iff _ _).mp F0
    obtain ⟨_,t,ht,e1⟩ := (coneMultiplier_iff _ _).mp F1
    have he : s=t := lockRank (b:=y+2) (by omega) (by omega) hp hs ht e0 (by convert e1 using 1; ring)
    subst t
    have cs : c=s := by nlinarith only [e0,e1]
    subst s
    obtain ⟨_,_,k,hk⟩ := (coneDiv_iff _ _).mp D0
    obtain ⟨_,_,l,hl⟩ := (coneDiv_iff _ _).mp D1
    let m := c+x
    have ev : l-(y+2)=(k-l)*m := by dsimp [m]; nlinarith only [hk,hl]
    have delta : z-x*y=(l-(y+2))*(m+1) := by dsimp [m]; nlinarith only [hl,e0]
    rw [ev] at delta
    have hm : 0 < m := by dsimp [m]; omega
    have hzm : z < m := by dsimp [m]; omega
    have hmx : 0 < m-x := by dsimp [m]; omega
    have hmy : 0 ≤ m+1-y := by dsimp [m]; omega
    have kpos : 0 < (m-x)*(m+1) := mul_pos hmx (by omega)
    have kneg := mul_nonneg hx hmy
    have hxy := mul_nonneg hx hy
    have hsq := sq_nonneg m
    refine ⟨hx,hy,smallMultiple (q:=m*(m+1)) (t:=k-l) ⟨hz,?_⟩ ⟨hxy,?_⟩ ?_⟩
    · nlinarith only [hzm,hsq]
    · nlinarith only [kpos,kneg]
    · calc z-x*y = (k-l)*m*(m+1) := delta
           _ = (k-l)*(m*(m+1)) := by ring
  · rintro ⟨hx,hy,rfl⟩
    obtain ⟨n,hn⟩ := ranksUnbounded (x+y+x*y)
    let c := S n
    have hc : 0 < c := Spos n
    have hxy := mul_nonneg hx hy
    have hcy := mul_nonneg hc.le hy
    refine ⟨hx,hy,hxy,c,c*(y+2),hn,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · nlinarith only [hcy]
    · exact (coneMultiplier_iff _ _).mpr ⟨by omega,c,⟨n,rfl⟩,by ring⟩
    · exact (coneMultiplier_iff _ _).mpr ⟨by omega,c,⟨n,rfl⟩,by ring⟩
    · nlinarith only [hc,hcy,hxy,hx]
    · exact (coneDiv_iff _ _).mpr ⟨by omega,by nlinarith only [hc,hcy,hxy,hx],⟨y+2,by ring⟩⟩
    · nlinarith only [hc,hcy,hxy,hx,hy]
    · exact (coneDiv_iff _ _).mpr ⟨by omega,by nlinarith only [hc,hcy,hxy,hx,hy],⟨y+2,by ring⟩⟩

end LengthUD

end

-- Source module LengthUD.ArithmeticFormula
section
set_option autoImplicit true

namespace LengthUD

set_option maxHeartbeats 1000000

private abbrev O2 (X : Type) := Option (Option X)

private abbrev O3 (X : Type) := Option (O2 X)

private def old2 {X : Type} (a : Lin X) : Lin (O2 X) :=
  a.rename (fun i => some (some i))

private def old3 {X : Type} (a : Lin X) : Lin (O3 X) :=
  a.rename (fun i => some (some (some i)))

private def env1 {X : Type} (eta : X → ℤ) (v : ℤ) : Option X → ℤ :=
  (Option.elim · v eta)

private def ex2 {X : Type} (body : Lin (O2 X) → Lin (O2 X) → ConeFormula (O2 X)) :
    ConeFormula X :=
  .existsInt (.existsInt (body (.var (some none)) (.var none)))

private def ex3 {X : Type} (body : Lin (O3 X) → Lin (O3 X) → Lin (O3 X) →
    ConeFormula (O3 X)) : ConeFormula X :=
  .existsInt (.existsInt (.existsInt (body (.var (some (some none))) (.var (some none))
    (.var none))))

@[simp] private theorem ex2sem {X : Type} (eta : X → ℤ)
    (f : Lin (O2 X) → Lin (O2 X) → ConeFormula (O2 X)) :
    ConeFormula.Holds eta (ex2 f) ↔ ∃ x y : ℤ, ConeFormula.Holds (env1 (env1 eta x) y)
      (f (.var (some none)) (.var none)) := Iff.rfl

@[simp] private theorem ex3sem {X : Type} (eta : X → ℤ)
    (f : Lin (O3 X) → Lin (O3 X) → Lin (O3 X) → ConeFormula (O3 X)) :
    ConeFormula.Holds eta (ex3 f) ↔ ∃ x y z : ℤ, ConeFormula.Holds
      (env1 (env1 (env1 eta x) y) z) (f (.var (some (some none))) (.var (some none))
      (.var none)) := Iff.rfl

@[simp] private theorem old2sem {X : Type} (eta : X → ℤ) (x y : ℤ) (t : Lin X) :
    (old2 t).eval (env1 (env1 eta x) y)=t.eval eta := by
  rw [old2,Lin.eval_rename]
  rfl

@[simp] private theorem old3sem {X : Type} (eta : X → ℤ) (x y z : ℤ) (t : Lin X) :
    (old3 t).eval (env1 (env1 (env1 eta x) y) z)=t.eval eta := by
  rw [old3,Lin.eval_rename]
  rfl

@[simp] private theorem env1some {X : Type} (eta : X → ℤ) (k : ℤ) (x : X) :
    env1 eta k (some x)=eta x := rfl

@[simp] private theorem env1none {X : Type} (eta : X → ℤ) (k : ℤ) :
    env1 eta k none=k := rfl

private def lc {X : Type} (i j k : ℤ) (a b c : Lin X) : Lin X :=
  .add (.add (.scale i a) (.scale j b)) (.scale k c)

private def goodFormula {X : Type} (a b c : Lin X) : ConeFormula X :=
  .conj (.cone a b c) (.conj
    (.cone (lc 11 8 6 a b c) (lc 6 5 2 a b c) (lc 2 4 3 a b c))
    (.cone (lc 19 15 9 a b c) (lc 9 10 6 a b c) (lc 6 3 4 a b c)))

private theorem holdsGoodFormula {X : Type} (eta : X → ℤ) (a b c : Lin X) :
    ConeFormula.Holds eta (goodFormula a b c) ↔ Good ⟨a.eval eta,b.eval eta,c.eval eta⟩ :=
  Iff.rfl

private def divFormula {X : Type} (t n : Lin X) : ConeFormula X :=
  .cone (.add (.scale 2 n) t) t t

private theorem holdsDivFormula {X : Type} (eta : X → ℤ) (t n : Lin X) :
    ConeFormula.Holds eta (divFormula t n) ↔ ConeDiv (t.eval eta) (n.eval eta) :=
  Iff.rfl

private def contentFormula {X : Type} (t a b c : Lin X) : ConeFormula X :=
  .conj (divFormula t a) (.conj (divFormula t b) (.conj (divFormula t c)
    (ex3 fun u v w => .conj (divFormula (old3 a) u) (.conj (divFormula (old3 b) v)
      (.conj (divFormula (old3 c) w) (.equal (.add u v) (.add (old3 t) w)))))))

private theorem holdsContentFormula {X : Type} (eta : X → ℤ) (t a b c : Lin X) :
    ConeFormula.Holds eta (contentFormula t a b c) ↔
      Content (t.eval eta) ⟨a.eval eta,b.eval eta,c.eval eta⟩ := by
  simp only [contentFormula,ConeFormula.Holds,holdsDivFormula,ex3sem,
    old3sem,Lin.eval,env1some,env1none,Content]

def multiplierFormula {X : Type} (t z : Lin X) : ConeFormula X :=
  ex3 fun a b c => .conj (goodFormula a b c) (.conj
    (contentFormula (old3 t) a b c) (.equal (old3 z) (.add (.add a b) c)))

theorem holds_multiplierFormula {X : Type} (eta : X → ℤ) (t z : Lin X) :
    ConeFormula.Holds eta (multiplierFormula t z) ↔ ConeMultiplier (t.eval eta) (z.eval eta) := by
  simp only [multiplierFormula,ex3sem,ConeFormula.Holds,holdsGoodFormula,
    holdsContentFormula,Lin.eval,old3sem,env1some,env1none,ConeMultiplier]
  constructor
  · rintro ⟨a,b,c,hg,hc,he⟩
    exact ⟨⟨a,b,c⟩,hg,hc,he⟩
  · rintro ⟨⟨a,b,c⟩,hg,hc,he⟩
    exact ⟨a,b,c,hg,hc,he⟩

private def posFormula {X : Type} (t : Lin X) : ConeFormula X := .le (.const 1) t

/-- The actual syntax tree consists of two nine-cone multiplier formulas and two divisibility
queries. All sums, order tests, and fixed integer multiples are literal syntax. -/
def mulFormula {X : Type} (x y z : Lin X) : ConeFormula X :=
  .conj (.le (.const 0) x) (.conj (.le (.const 0) y) (.conj (.le (.const 0) z)
    (ex2 fun c p =>
      let x' := old2 x
      let y' := old2 y
      let z' := old2 z
      let m := c.add x'
      let u := (p.add z').add (.scale 2 x')
      let v := (u.add y').add (.const 2)
      .conj (.le (((x'.add y').add z').add (.const 1)) c)
        (.conj (.le (.scale 2 c) p) (.conj (multiplierFormula (y'.add (.const 2)) p)
          (.conj (multiplierFormula (y'.add (.const 3)) (p.add c))
            (.conj (.conj (posFormula u) (divFormula m u))
              (.conj (posFormula v) (divFormula (m.add (.const 1)) v)))))))))

private theorem plusOneLe (a b : ℤ) : a+1 ≤ b ↔ a < b := by omega

theorem holds_mulFormula_ConeMul {X : Type} (eta : X → ℤ) (x y z : Lin X) :
    ConeFormula.Holds eta (mulFormula x y z) ↔ ConeMul (x.eval eta) (y.eval eta) (z.eval eta) := by
  simp only [mulFormula,posFormula,ex2sem,ConeFormula.Holds,Lin.eval,old2sem,
    env1some,env1none,holds_multiplierFormula,holdsDivFormula,ConeMul,plusOneLe]
  simp only [Int.lt_iff_add_one_le,zero_add]

theorem holds_mulFormula {X : Type} (eta : X → ℤ) (x y z : Lin X) :
    ConeFormula.Holds eta (mulFormula x y z) ↔
      0 ≤ x.eval eta ∧ 0 ≤ y.eval eta ∧ z.eval eta=x.eval eta*y.eval eta :=
  (holds_mulFormula_ConeMul eta x y z).trans (coneMul_iff _ _ _)

/-- Terms for the natural-number version of Hilbert's tenth problem. -/
inductive NatPoly (X : Type) where
  | const (n : ℕ)
  | var (i : X)
  | add (p q : NatPoly X)
  | mul (p q : NatPoly X)

namespace NatPoly

def eval {X : Type} (f : X → ℕ) : NatPoly X → ℕ
  | .const n => n
  | .var i => f i
  | .add p q => p.eval f+q.eval f
  | .mul p q => p.eval f*q.eval f

/-- Compile a natural-valued term while carrying explicit substitutions for its free variables. -/
def graph {X Y : Type} (p : NatPoly X) (ins : X → Lin Y) (out : Lin Y) : ConeFormula Y :=
  match p with
  | .const n => .equal out (.const (n:ℤ))
  | .var i => .equal out (ins i)
  | .add u v => ex2 fun a b =>
      .conj (u.graph (fun i => old2 (ins i)) a)
        (.conj (v.graph (fun i => old2 (ins i)) b) (.equal (old2 out) (a.add b)))
  | .mul u v => ex2 fun a b =>
      .conj (u.graph (fun i => old2 (ins i)) a)
        (.conj (v.graph (fun i => old2 (ins i)) b) (mulFormula a b (old2 out)))

theorem graph_iff {X : Type} (p : NatPoly X) (f : X → ℕ) :
    ∀ {Y : Type} (eta : Y → ℤ) (ins : X → Lin Y) (out : Lin Y),
      (∀ i, (ins i).eval eta=(f i:ℤ)) →
      (ConeFormula.Holds eta (p.graph ins out) ↔ out.eval eta=(p.eval f:ℤ)) := by
  induction p with
  | const n =>
    intro Y eta ins out hf
    rfl
  | var i =>
    intro Y eta ins out hf
    change (out.eval eta=(ins i).eval eta) ↔ out.eval eta=(f i:ℤ)
    rw [hf]
  | add u v iu iv =>
    intro Y eta ins out hf
    have hu (a b : ℤ) := iu (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var (some none)) (fun i => (old2sem eta a b _).trans (hf i))
    have hv (a b : ℤ) := iv (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var none) (fun i => (old2sem eta a b _).trans (hf i))
    simp only [graph,ex2sem,ConeFormula.Holds,hu,hv,Lin.eval,env1some,env1none,
      old2sem,eval,Nat.cast_add]
    constructor
    · rintro ⟨a,b,rfl,rfl,he⟩
      exact he
    · intro he
      exact ⟨_,_,rfl,rfl,he⟩
  | mul u v iu iv =>
    intro Y eta ins out hf
    have hu (a b : ℤ) := iu (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var (some none)) (fun i => (old2sem eta a b _).trans (hf i))
    have hv (a b : ℤ) := iv (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var none) (fun i => (old2sem eta a b _).trans (hf i))
    simp only [graph,ex2sem,ConeFormula.Holds,hu,hv,holds_mulFormula,Lin.eval,env1some,env1none,
      old2sem,eval,Nat.cast_mul]
    constructor
    · rintro ⟨a,b,rfl,rfl,_,_,he⟩
      exact he
    · intro he
      exact ⟨_,_,rfl,rfl,by positivity,by positivity,he⟩

end NatPoly

private def nonnegativeOn {X : Type} : List X → ConeFormula X
  | [] => .equal (.const 0) (.const 0)
  | i::is => .conj (.le (.const 0) (.var i)) (nonnegativeOn is)

private theorem holds_nonnegativeOn {X : Type} (eta : X → ℤ) (is : List X) :
    ConeFormula.Holds eta (nonnegativeOn is) ↔ ∀ i∈is, 0 ≤ eta i := by
  induction is with
  | nil => simp [nonnegativeOn,ConeFormula.Holds,Lin.eval]
  | cons j js ih => simp [nonnegativeOn,ConeFormula.Holds,Lin.eval,ih]

/-- The only free variables are the original inputs. Each is constrained to be nonnegative. -/
def compileNatEquation {n : ℕ} (p q : NatPoly (Fin n)) : ConeFormula (Fin n) :=
  .conj (nonnegativeOn (List.finRange n)) (.existsInt
    (.conj (p.graph (fun i => .var (some i)) (.var none))
      (q.graph (fun i => .var (some i)) (.var none))))

/-- The compilation also preserves the individual input coordinates, so one may be fixed
to an external parameter without rerunning the construction. -/
theorem holds_compileNatEquation {n : ℕ} (p q : NatPoly (Fin n)) (eta : Fin n → ℤ) :
    ConeFormula.Holds eta (compileNatEquation p q) ↔
      (∀ i, 0 ≤ eta i) ∧ p.eval (fun i => (eta i).toNat)=q.eval (fun i => (eta i).toNat) := by
  let f := fun i : Fin n => (eta i).toNat
  have reads (v : ℤ) (nn : ∀ i, 0 ≤ eta i) (i : Fin n) :
      (Lin.var (some i)).eval (env1 eta v)=(f i:ℤ) := (Int.toNat_of_nonneg (nn i)).symm
  constructor
  · rintro ⟨hg,v,hp,hq⟩
    have nn (i : Fin n) : 0 ≤ eta i := ((holds_nonnegativeOn _ _).mp hg) i (by simp)
    have a := (p.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mp hp
    have b := (q.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mp hq
    change v=(p.eval f:ℤ) at a
    change v=(q.eval f:ℤ) at b
    exact ⟨nn,by change p.eval f=q.eval f; omega⟩
  · rintro ⟨nn,h⟩
    let v : ℤ := (p.eval f:ℤ)
    refine ⟨(holds_nonnegativeOn _ _).mpr (fun i _ => nn i),v,?_,?_⟩
    · exact (p.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mpr rfl
    · apply (q.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mpr
      change (p.eval f:ℤ)=(q.eval f:ℤ)
      exact_mod_cast h

end LengthUD

end

-- Source module LengthUD.WordOrbit
section
set_option autoImplicit true

namespace LengthUD

namespace WordOrbit

variable {X : Type*} {f : X → X} {p q : X}

def switch [DecidableEq X] (f : X → X) (p q x : X) : X :=
  if x = p then f q else if x = q then f p else f x

/-- The target is reached before any visit to the stop, including time zero. -/
def Before (f : X → X) (x target stop : X) : Prop :=
  ∃ n : ℕ, (f^[n]) x = target ∧ ∀ i < n, (f^[i]) x ≠ stop

theorem before_self (_hne : p ≠ q) : Before f p p q :=
  ⟨0, rfl, by omega⟩

theorem not_before_stop (h : p ≠ q) : ¬Before f p q p := by
  rintro ⟨n, hit, avoid⟩
  cases n with
  | zero => exact h hit
  | succ n => exact avoid 0 (by omega) rfl

theorem before_incompatible {x} (h : p ≠ q) :
    Before f x p q → Before f x q p → False := by
  rintro ⟨n, en, an⟩ ⟨m, em, am⟩
  rcases lt_trichotomy n m with hnm | he | hmn
  · exact am n hnm en
  · exact h (en.symm.trans (he ▸ em))
  · exact an m hmn em

theorem before_step {x} (ht : x ≠ q) (hs : x ≠ p) :
    Before f x q p ↔ Before f (f x) q p := by
  constructor
  · rintro ⟨n, hn, ha⟩
    cases n with
    | zero => exact False.elim (ht hn)
    | succ k =>
      refine ⟨k, hn, ?_⟩
      intro i hi
      exact ha (i+1) (by omega)
  · rintro ⟨n, hn, ha⟩
    refine ⟨n+1, hn, ?_⟩
    intro i hi
    cases i with
    | zero => exact hs
    | succ i => exact ha i (by omega)

theorem before_after_departure (hne : p ≠ q) (h : Reach f p q) :
    Before f (f p) q p := by
  classical
  let n := Nat.find h
  have hit : (f^[n]) p = q := Nat.find_spec h
  have minimal : ∀ j, (f^[j]) p = q → n ≤ j := fun _ e => Nat.find_min' h e
  have hn : 0 < n := by
    by_contra! hz
    have e : n=0 := by omega
    rw [e] at hit
    exact hne hit
  refine ⟨n-1, ?_, ?_⟩
  · have e : n-1+1 = n := by omega
    change (f^[n-1+1]) p = q
    rw [e]; exact hit
  · intro i hi hp
    have hp' : (f^[i+1]) p = p := hp
    have le : i+1 ≤ n := by omega
    have tail : (f^[n-(i+1)]) p = q := calc
      _ = (f^[n-(i+1)]) ((f^[i+1]) p) := by rw [hp']
      _ = (f^[n-(i+1)+(i+1)]) p := (Function.iterate_add_apply ..).symm
      _ = q := by rw [Nat.sub_add_cancel le]; exact hit
    have := minimal _ tail
    omega

theorem reverse_on_period (h : Reach f p q) (period : ∃ k : ℕ, 0<k ∧ (f^[k]) p=p) :
    Reach f q p := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k,hk,loop⟩ := period
  have many (j : ℕ) : (f^[j*k]) p=p := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, Function.iterate_add_apply, loop, ih]
  have bound : n ≤ (n+1)*k := by nlinarith
  refine ⟨(n+1)*k-n, ?_⟩
  rw [← hn, ← Function.iterate_add_apply, Nat.sub_add_cancel bound, many]

/-- Only periodicity of the first original pin is needed. The coloring is
    constrained on the finite physical domain and is arbitrary elsewhere. -/
theorem switched_coloring [DecidableEq X] (D : X → Prop)
    (stable : ∀ x, D x → D (f x)) (dp : D p) (dq : D q) (hne : p ≠ q)
    (period : ∃ k : ℕ, 0<k ∧ (f^[k]) p=p) :
    (∃ c : X → Bool, c p=true ∧ c q=false ∧
      ∀ x, D x → c x = c (switch f p q x)) ↔ Reach f p q := by
  classical
  constructor
  · rintro ⟨c, cp, cq, inv⟩
    by_contra nohit
    obtain ⟨k,hk,loop⟩ := period
    have ret : ∃ n : ℕ, (f^[n]) (f p)=p := by
      cases k with
      | zero => omega
      | succ k => exact ⟨k,loop⟩
    let n := Nat.find ret
    have hit : (f^[n]) (f p) = p := Nat.find_spec ret
    have pathD (j : ℕ) : D ((f^[j]) (f p)) := by
      induction j with
      | zero => exact stable p dp
      | succ j ih => rw [Function.iterate_succ_apply']; exact stable _ ih
    have prop (j : ℕ) (hj : j ≤ n) : c ((f^[j]) (f p)) = c (f p) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have np : (f^[j]) (f p) ≠ p := fun e => by
          have := Nat.find_min' ret e
          change n ≤ j at this
          omega
        have nq : (f^[j]) (f p) ≠ q := fun e => nohit ⟨j+1,e⟩
        have step := inv _ (pathD j)
        simp [switch, np, nq] at step
        rw [Function.iterate_succ_apply', ← step]
        exact ih (by omega)
    have eqc := prop n (le_refl n)
    rw [hit] at eqc
    have eqp := inv q dq
    simp [switch, Ne.symm hne] at eqp
    simp_all
  · intro pq
    have qp := reverse_on_period pq period
    let c (x : X) : Bool := if Before f x q p then false else true
    have start := not_before_stop (f:=f) hne
    have finish := before_self (f:=f) (Ne.symm hne)
    refine ⟨c, by simp [c,start], by simp [c,finish], ?_⟩
    intro x _
    by_cases xp : x=p
    · subst x
      have n : ¬ Before f (f q) q p :=
        fun h => before_incompatible hne (before_after_departure (Ne.symm hne) qp) h
      simp [c,switch,start,n]
    by_cases xq : x=q
    · subst x
      have y := before_after_departure hne pq
      simp [c,switch,Ne.symm hne,finish,y]
    · simp [switch,xp,xq,c,before_step xq xp]

end WordOrbit

end LengthUD

end

-- Source module LengthUD.WordTemplate
section
set_option autoImplicit true

namespace LengthUD

inductive SevenBand where
  | al | x0 | x1 | x2 | be | x3 | x4 | x5 | x6
  deriving DecidableEq

namespace SevenBand

def token : SevenBand → Token (Fin 7)
  | .al => .letter true
  | .x0 => .var 0
  | .x1 => .var 1
  | .x2 => .var 2
  | .be => .letter false
  | .x3 => .var 3
  | .x4 => .var 4
  | .x5 => .var 5
  | .x6 => .var 6

def fromVar : Fin 7 → SevenBand := ![.x0,.x1,.x2,.x3,.x4,.x5,.x6]

def width (v : Vec) : SevenBand → ℤ
  | .al => 1
  | .x0 => v.b+v.c-1
  | .x1 => v.a
  | .x2 => size v
  | .be => 1
  | .x3 => v.b-1
  | .x4 => v.b
  | .x5 => v.c
  | .x6 => v.c

def leftOffset (v : Vec) : SevenBand → ℤ
  | .al => 0
  | .x0 => 1
  | .x1 => v.b+v.c
  | .x2 => size v
  | .be => 2*size v
  | .x3 => 2*size v+1
  | .x4 => 2*size v+v.b
  | .x5 => 2*size v+2*v.b
  | .x6 => 2*size v+2*v.b+v.c

def rightOffset (v : Vec) : SevenBand → ℤ
  | .al => v.a+v.b
  | .x0 => 2*size v+v.b+v.c+1
  | .x1 => 0
  | .x2 => size v+v.b+v.c
  | .be => 2*size v+v.b+v.c
  | .x3 => v.a+v.b+1
  | .x4 => v.a
  | .x5 => v.a+2*v.b+v.c
  | .x6 => v.a+2*v.b

def order (left : Bool) : List SevenBand :=
  if left then [.al, .x0, .x1, .x2, .be, .x3, .x4, .x5, .x6] else [.x1, .x4, .al, .x3, .x6, .x5, .x2, .be, .x0]

def offset (left : Bool) := if left then leftOffset else rightOffset

def leftIndex : SevenBand → ℕ
  | .al => 0
  | .x0 => 1
  | .x1 => 2
  | .x2 => 3
  | .be => 4
  | .x3 => 5
  | .x4 => 6
  | .x5 => 7
  | .x6 => 8

def rightIndex : SevenBand → ℕ
  | .al => 2
  | .x0 => 8
  | .x1 => 0
  | .x2 => 6
  | .be => 7
  | .x3 => 3
  | .x4 => 1
  | .x5 => 5
  | .x6 => 4

def index (left : Bool) := if left then leftIndex else rightIndex

def pre (left : Bool) (s : SevenBand) := (order left).take (index left s)

def post (left : Bool) (s : SevenBand) := (order left).drop (index left s + 1)

theorem parts (left : Bool) (s : SevenBand) :
    order left = pre left s ++ s :: post left s := by cases left <;> cases s <;> rfl

theorem nonneg (v : Vec) (hv : Pos v) (s : SevenBand) : 0  ≤  width v s := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> dsimp [width, size] <;> omega

def piece (rho : Fin 7 → Word) (s : SevenBand) : Word :=
  match s.token with
  | .letter b => [b]
  | .var i => rho i

def row (rho : Fin 7 → Word) (ss : List SevenBand) : Word := ss.flatMap (piece rho)

theorem eval_row (rho : Fin 7 → Word) (ss : List SevenBand) :
    evalWord rho (ss.map token) = row rho ss := by
  induction ss with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons,evalWord,row,List.flatMap_cons] at ih ⊢
    rw [ih]
    cases h <;> rfl

end SevenBand

open SevenBand

def sevenLeft := (order true).map token

def sevenRight := (order false).map token

def sevenLength (v : Vec) (i : Fin 7) := (width v (fromVar i)).toNat

def sevenFixed (v : Vec) := FixedSat (sevenLength v) sevenLeft sevenRight

def sevenTotal (v : Vec) := 2*(size v + v.b+v.c)

namespace SevenBand

theorem piece_width {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length = sevenLength v i) (s : SevenBand) :
    ((piece rho s).length : ℤ) = width v s := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> simp [piece, token, h, sevenLength, fromVar, width, size] <;> omega

theorem offset_length {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length = sevenLength v i) (left : Bool) (s : SevenBand) :
    ((row rho (pre left s)).length : ℤ) = offset left v s := by
  have W := piece_width hv h
  cases left <;> cases s <;>
    simp [pre,index,leftIndex,rightIndex,order,row,offset,leftOffset,rightOffset,List.take,
      W,width,size] <;> omega

theorem row_length {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length = sevenLength v i) (left : Bool) :
    ((row rho (order left)).length : ℤ) = sevenTotal v := by
  have W := piece_width hv h
  cases left <;> simp [order,row,W,width,sevenTotal,size] <;> omega

def readAt (w : Word) (x : ℤ) : Bool := (w[x.toNat]?).getD false

private theorem read_parts (l z r : Word) (i : ℤ) (hi : 0 ≤ i ∧ i<z.length) :
    readAt (l++(z++r)) (l.length+i) = readAt z i := by
  have E : (↑l.length+i : ℤ).toNat = l.length+i.toNat := by omega
  have B : i.toNat < z.length := by omega
  simp only [readAt, E]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left B]

theorem row_read {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length=sevenLength v i) (left : Bool) (s : SevenBand) (i : ℤ)
    (hi : 0 ≤ i ∧ i<width v s) :
    readAt (row rho (order left)) (offset left v s+i) = readAt (piece rho s) i := by
  rw [← offset_length hv h left s, parts left s]
  simp only [row,List.flatMap_append,List.flatMap_cons]
  apply read_parts
  have := piece_width hv h s
  omega

theorem covers {v : Vec} (hv : Pos v) (left : Bool) (x : ℤ)
    (hx : 0 ≤ x ∧ x<sevenTotal v) :
    ∃ s i, (0 ≤ i ∧ i<width v s) ∧ x=offset left v s+i := by
  rcases hv with ⟨ha,hb,hc⟩
  unfold sevenTotal at hx
  cases left
  ·
    by_cases h0 : x < v.a
    · exact ⟨.x1, x-(0), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h1 : x < v.a+v.b
    · exact ⟨.x4, x-(v.a), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h2 : x < v.a+v.b+1
    · exact ⟨.al, x-(v.a+v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h3 : x < v.a+2*v.b
    · exact ⟨.x3, x-(v.a+v.b+1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h4 : x < v.a+2*v.b+v.c
    · exact ⟨.x6, x-(v.a+2*v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h5 : x < size v+v.b+v.c
    · exact ⟨.x5, x-(v.a+2*v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h6 : x < 2*size v+v.b+v.c
    · exact ⟨.x2, x-(size v+v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h7 : x < 2*size v+v.b+v.c+1
    · exact ⟨.be, x-(2*size v+v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    exact ⟨.x0, x-(2*size v+v.b+v.c+1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
  ·
    by_cases h0 : x < 1
    · exact ⟨.al, x-(0), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h1 : x < v.b+v.c
    · exact ⟨.x0, x-(1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h2 : x < size v
    · exact ⟨.x1, x-(v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h3 : x < 2*size v
    · exact ⟨.x2, x-(size v), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h4 : x < 2*size v+1
    · exact ⟨.be, x-(2*size v), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h5 : x < 2*size v+v.b
    · exact ⟨.x3, x-(2*size v+1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h6 : x < 2*size v+2*v.b
    · exact ⟨.x4, x-(2*size v+v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h7 : x < 2*size v+2*v.b+v.c
    · exact ⟨.x5, x-(2*size v+2*v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    exact ⟨.x6, x-(2*size v+2*v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩

def paint (c : ℤ → Bool) (o : ℤ) (n : ℕ) : Word :=
  List.ofFn fun i : Fin n => c (o+i.val)

theorem paint_read (c : ℤ → Bool) (o : ℤ) (n : ℕ) (i : ℤ) (hi : 0 ≤ i ∧ i<n) :
    readAt (paint c o n) i = c (o+i) := by
  have h : i.toNat < (paint c o n).length := by simp [paint]; omega
  have hn : i.toNat < n := by omega
  simp [readAt,paint,hn,Int.toNat_of_nonneg hi.1]

def colorSpec (v : Vec) (c : ℤ → Bool) : Prop :=
  c 0=true ∧ c (2*size v)=false ∧ ∀ s i, (0 ≤ i ∧ i<width v s) →
    c (leftOffset v s+i)=c (rightOffset v s+i)

theorem literal_color (v : Vec) (hv : Pos v) :
    sevenFixed v ↔ ∃ c, colorSpec v c := by
  constructor
  · rintro ⟨rho, len, e⟩
    have eqrow : row rho (order true)=row rho (order false) := by
      simpa [sevenLeft,sevenRight,eval_row] using e
    let c := readAt (row rho (order true))
    have readL := row_read hv len true
    have readR := row_read hv len false
    refine ⟨c, ?_, ?_, ?_⟩
    · simpa [c,offset,leftOffset,piece,token,readAt] using (readL .al 0 (by norm_num [width]))
    · simpa [c,offset,leftOffset,piece,token,readAt] using (readL .be 0 (by norm_num [width]))
    · intro s i hi
      change readAt _ _ = readAt _ _
      rw [show readAt (row rho (order true)) (leftOffset v s+i)=_ from readL s i hi]
      rw [eqrow, ← readR s i hi]
      rfl
  · rintro ⟨c,cp,cq,align⟩
    let rho (i : Fin 7) := paint c (leftOffset v (fromVar i)) (sevenLength v i)
    have len (i) : (rho i).length=sevenLength v i := by simp [rho,paint]
    have atL (s : SevenBand) (i : ℤ) (hi : 0 ≤ i ∧ i<width v s) :
        readAt (piece rho s) i=c (leftOffset v s+i) := by
      cases s <;> simp only [width] at hi
      case al =>
        have e : i=0 := by omega
        subst i
        change true = c (0+0)
        simpa using cp.symm
      case be =>
        have e : i=0 := by omega
        subst i
        change false = c (2*size v+0)
        simpa using cq.symm
      all_goals apply paint_read; dsimp [rho,sevenLength,fromVar,width] at *; omega
    refine ⟨rho,len,?_⟩
    change evalWord rho ((order true).map token) = evalWord rho ((order false).map token)
    rw [eval_row,eval_row]
    have lengthL := row_length hv len true
    have lengthR := row_length hv len false
    apply List.ext_getElem (by omega)
    intro j hjl hjr
    have dom : 0 ≤ (j:ℤ) ∧ (j:ℤ)<sevenTotal v := by omega
    obtain ⟨s,i,hi,el⟩ := covers hv true j dom
    obtain ⟨t,k,hk,er⟩ := covers hv false j dom
    have l := row_read hv len true s i hi
    have r := row_read hv len false t k hk
    rw [← el, atL s i hi] at l
    rw [← er, atL t k hk, align t k hk] at r
    have sl : (j:ℤ) = leftOffset v s+i := el
    have sr : (j:ℤ) = rightOffset v t+k := er
    rw [← sl] at l
    rw [← sr] at r
    simpa [readAt,List.getElem?_eq_getElem hjl,List.getElem?_eq_getElem hjr] using l.trans r.symm

end SevenBand

end LengthUD

namespace LengthUD

open SevenBand WordOrbit

private theorem seven_jump (v : Vec) (hv : Pos v) (s : SevenBand) (i : ℤ)
    (hi : 0  ≤  i ∧ i < width v s) :
    switch (ar (size v) v.b v.c) 0 (2*size v) (leftOffset v s+i) = rightOffset v s+i := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> simp only [width,size] at hi <;>
    simp only [switch,ar,localSwap,wrap,leftOffset,rightOffset,size] <;> split_ifs <;> omega

private theorem slotIn (v : Vec) (hv : Pos v) (s : SevenBand) (i : ℤ)
    (hi : 0 ≤ i ∧ i<width v s) : domain (size v) v.b v.c (leftOffset v s+i) := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> dsimp [width,domain,leftOffset,size] at * <;> omega

private theorem arStableWord (u b c : ℤ) (hu : 0<u) (hb : 0<b) (hc : 0<c) (x : ℤ) :
    domain u b c x → domain u b c (ar u b c x) := by
  intro h
  unfold domain ar wrap localSwap at *
  split_ifs <;> omega

theorem seven_fixed_large (v : Vec) (hv : Pos v)
    (period : ∃ k : ℕ, 0<k ∧ ((ar (size v) v.b v.c)^[k]) 0=0) :
    sevenFixed v ↔ Reach (ar (size v) v.b v.c) 0 (2*size v) := by
  rw [SevenBand.literal_color v hv]
  have ⟨ha,hb,hc⟩ := hv
  have hu : 0 < size v := by dsimp [size]; omega
  rw [← switched_coloring (domain (size v) v.b v.c) (arStableWord _ _ _ hu hb hc)
    (p:=0) (q:=2*size v) (by unfold domain; omega) (by unfold domain; omega) (by omega) period]
  constructor
  · rintro ⟨c,cp,cq,align⟩
    refine ⟨c,cp,cq,?_⟩
    intro x hx
    obtain ⟨s,i,hi,hx'⟩ := covers hv true x hx
    change x=leftOffset v s+i at hx'
    rw [hx',seven_jump v hv s i hi]
    exact align s i hi
  · rintro ⟨c,cp,cq,inv⟩
    refine ⟨c,cp,cq,?_⟩
    intro s i hi
    rw [← seven_jump v hv s i hi]
    exact inv _ (slotIn v hv s i hi)

end LengthUD

end

-- Source module LengthUD.Geometry
section
set_option autoImplicit true

namespace LengthUD

namespace ArGeometry

open Function

set_option maxHeartbeats 0

set_option maxRecDepth 8192

private theorem rr {X : Type*} (f : X → X) (x : X) : Reach f x x := ⟨0,rfl⟩

private theorem rt {X : Type*} {f : X → X} {x y z : X}
    (u : Reach f x y) (v : Reach f y z) : Reach f x z := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨j+i, by rw [iterate_add_apply,hi,hj]⟩

private theorem iter_closed {X : Type*} {D : X → Prop} {f : X → X}
    (hf : ∀ x, D x → D (f x)) {x : X} (hx : D x) (n : ℕ) : D (f^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact hf _ ih

private theorem iter_inj_on {X : Type*} {D : X → Prop} {f : X → X}
    (hf : ∀ x, D x → D (f x))
    (inj : ∀ x y, D x → D y → f x = f y → x = y)
    {x y : X} (hx : D x) (hy : D y) (n : ℕ) (e : f^[n] x = f^[n] y) : x=y := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply'] at e
    exact ih (inj _ _ (iter_closed hf hx _) (iter_closed hf hy _) e)

private theorem period_interval (N : ℤ) (f : ℤ → ℤ)
    (hf : ∀ x, 0 ≤ x ∧ x < N → 0 ≤ f x ∧ f x < N)
    (inj : ∀ x y, (0 ≤ x ∧ x < N) → (0 ≤ y ∧ y < N) → f x = f y → x=y)
    (x : ℤ) (hx : 0 ≤ x ∧ x < N) : ∃ n : ℕ, 0 < n ∧ (f^[n]) x = x := by
  let g (i : ℕ) : Fin N.toNat :=
    ⟨(f^[i] x).toNat, by have h := iter_closed hf hx i; omega⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have e : f^[i] x = f^[j] x := by
    have h := congrArg Fin.val he
    change (f^[i] x).toNat = (f^[j] x).toNat at h
    have hi := iter_closed hf hx i
    have hj := iter_closed hf hx j
    omega
  have cut (a b : ℕ) (order : a < b) (eqv : f^[a] x = f^[b] x) :
      ∃ n : ℕ, 0 < n ∧ (f^[n]) x = x := by
    refine ⟨b-a,by omega,?_⟩
    apply iter_inj_on hf inj (iter_closed hf hx (b-a)) hx a
    rw [← iterate_add_apply, show a+(b-a)=b by omega]
    exact eqv.symm
  rcases lt_or_gt_of_ne hne with h|h
  · exact cut i j h e
  · exact cut j i h e.symm

private theorem rev_of_period {X : Type*} {f : X → X} {D : X → Prop}
    (hf : ∀ x, D x → D (f x))
    (per : ∀ x, D x → ∃ n : ℕ, 0 < n ∧ (f^[n]) x=x)
    {x y : X} (hx : D x) (hy : Reach f x y) : Reach f y x := by
  obtain ⟨i,rfl⟩ := hy
  induction i with
  | zero => exact rr f x
  | succ i ih =>
    rw [iterate_succ_apply']
    obtain ⟨k,hk,eh⟩ := per _ (iter_closed hf hx i)
    cases k with
    | zero => omega
    | succ k => exact rt (show Reach f (f (f^[i] x)) (f^[i] x) from ⟨k,eh⟩) ih

private theorem reach_shift {X : Type*} {D : X → Prop} {f : X → X}
    (hf : ∀ x, D x → D (f x)) (inj : ∀ x y, D x → D y → f x=f y → x=y)
    {x y : X} (hx : D x) (hy : D y) : Reach f (f x) (f y) ↔ Reach f x y := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,inj _ _ (iter_closed hf hx n) hy ?_⟩
    rw [← iterate_succ_apply' f n x,iterate_succ_apply]; exact hn
  · rintro ⟨n,rfl⟩
    exact ⟨n, by rw [← iterate_succ_apply f n x,iterate_succ_apply']⟩

private theorem conjugate_reach {X Y : Type*} {D : X → Prop}
    (g : X → X) (r : Y → Y) (h : X → Y)
    (closed : ∀ x,D x → D (g x)) (conj : ∀ x,D x → r (h x)=h (g x))
    (inj : ∀ x y,D x → D y → h x=h y → x=y)
    {x y : X} (hx : D x) (hy : D y) : Reach r (h x) (h y) ↔ Reach g x y := by
  have step (n : ℕ) : r^[n] (h x)=h (g^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply',conj _ (iter_closed closed hx _)]
  constructor
  · rintro ⟨n,e⟩; rw [step] at e; exact ⟨n,inj _ _ (iter_closed closed hx n) hy e⟩
  · rintro ⟨n,e⟩; exact ⟨n,by rw [step,e]⟩

private def induced {X : Type*} (f : X → X) (S : X → Prop) [DecidablePred S] (x : X) : X :=
  if S (f x) then f x else f (f x)

private theorem induced_equiv {X : Type*} (f : X → X) (S : X → Prop) [DecidablePred S]
    (closed : ∀ x,S x → S (induced f S x)) {x y : X} (hx : S x) (hy : S y) :
    Reach (induced f S) x y ↔ Reach f x y := by
  constructor
  · rintro ⟨n,rfl⟩
    clear hy
    induction n with
    | zero => exact rr f x
    | succ n ih =>
      rw [iterate_succ_apply']
      apply rt ih
      unfold induced
      split
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  · rintro ⟨n,e⟩
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      cases n with
      | zero => exact e ▸ rr (induced f S) x
      | succ n =>
        rw [iterate_succ_apply] at e
        by_cases test : S (f x)
        · have first : induced f S x=f x := if_pos test
          exact rt (show Reach (induced f S) x (f x) from ⟨1,first⟩)
            (ih n (by omega) test e)
        · have first : induced f S x=f (f x) := if_neg test
          cases n with
          | zero => exact False.elim (test (by rw [← e] at hy; exact hy))
          | succ m =>
            rw [iterate_succ_apply] at e
            have hff := closed x hx
            rw [first] at hff
            exact rt (show Reach (induced f S) x (f (f x)) from ⟨1,first⟩)
              (ih m (by omega) hff e)

private def embed (a b c y : ℤ) := wrap (2*a) (b+c+y)

private def ret (a b c x : ℤ) :=
  if ar a b c x < 2*a then ar a b c x else ar a b c (ar a b c x)

private def shift (a b c x : ℤ) := wrap (2*(a+b+c)) (x+2*a)

private def half (s x : ℤ) := wrap (2*s) (x+s)

theorem ar_range (a b c x : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : domain a b c (ar a b c x) := by
  unfold domain at *; unfold ar localSwap wrap; constructor <;> ((repeat' (first | omega | split)) <;> omega)

private theorem external_enters {a b c x : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 2*a ≤ x ∧ x < 2*(a+b+c)) : 0 ≤ ar a b c x ∧ ar a b c x < 2*a := by
  unfold ar localSwap wrap; constructor <;> ((repeat' (first | omega | split)) <;> omega)

private theorem embed_range {a b c y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hy : 0 ≤ y ∧ y < 2*a) : 0 ≤ embed a b c y ∧ embed a b c y < 2*a := by
  unfold embed wrap; constructor <;> ((repeat' (first | omega | split)) <;> omega)

private theorem embed_inj {a b c x y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) (hy : 0 ≤ y ∧ y < 2*a) (e : embed a b c x=embed a b c y) : x=y := by
  unfold embed wrap at e; split_ifs at e <;> omega

private theorem shift_inj {a b c x y : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain b c a x) (hy : domain b c a y) (e : shift a b c x=shift a b c y) : x=y := by
  unfold domain at hx hy; unfold shift wrap at e; split_ifs at e <;> omega

private theorem dominant_return {a b c y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hy : 0 ≤ y ∧ y < 2*a) : ret a b c (embed a b c y) = embed a b c (ar (a-b-c) b c y) := by
  unfold ret ar embed localSwap wrap; ((repeat' (first | omega | split)) <;> omega)

private theorem cyclic_conjugacy {a b c x : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain b c a x) : ar a b c (shift a b c x) = shift a b c (ar b c a x) := by
  unfold domain at hx; unfold ar shift localSwap wrap; ((repeat' (first | omega | split)) <;> omega)

private theorem head0 {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c < a) :
    ar a b c (embed a b c 0)=0 := by unfold ar embed localSwap wrap; ((repeat' (first | omega | split)) <;> omega)

private theorem head1 {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a) :
    ar a b c (embed a b c (2*(a-b-c)))=2*a := by unfold ar embed localSwap wrap; ((repeat' (first | omega | split)) <;> omega)

private theorem head2 {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a) :
    ar a b c (embed a b c (2*(a-c)))=2*(a+b) := by unfold ar embed localSwap wrap; ((repeat' (first | omega | split)) <;> omega)

private theorem swap_inv {a b c x : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : localSwap a b c (localSwap a b c x)=x := by
  unfold domain at hx; unfold localSwap; ((repeat' (first | omega | split)) <;> omega)

private theorem swap_range {a b c x : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : domain a b c (localSwap a b c x) := by
  unfold domain at *;unfold localSwap; constructor <;> ((repeat' (first | omega | split)) <;> omega)

private theorem half_inv {s x : ℤ} (hs : 0 < s) (hx : 0 ≤ x ∧ x < 2*s) : half s (half s x)=x := by
  unfold half wrap; ((repeat' (first | omega | split)) <;> omega)

theorem ar_injective {a b c x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) (hy : domain a b c y) (e : ar a b c x=ar a b c y) : x=y := by
  have H (z : ℤ) : ar a b c z=half (a+b+c) (localSwap a b c z) := by
    unfold ar half; congr 1 <;> ring
  rw [H,H] at e
  have e' := congrArg (half (a+b+c)) e
  rw [half_inv hs (swap_range ha hb hc hs hx),half_inv hs (swap_range ha hb hc hs hy)] at e'
  have e'' := congrArg (localSwap a b c) e'
  rwa [swap_inv ha hb hc hs hx,swap_inv ha hb hc hs hy] at e''

theorem period {a b c x : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : ∃ n : ℕ, 0 < n ∧ (ar a b c)^[n] x=x := by
  exact period_interval _ _ (fun z=>ar_range a b c z ha hb hc hs)
    (fun _ _=>ar_injective ha hb hc hs) x hx

private theorem symmetric {a b c x y : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain a b c x) (R : Reach (ar a b c) x y) : Reach (ar a b c) y x := by
  exact rev_of_period (fun z=>ar_range a b c z (by omega) (by omega) (by omega) (by omega))
    (fun _ h=>period (by omega) (by omega) (by omega) (by omega) h) hx R

private theorem ret_section {a b c x : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) : 0 ≤ ret a b c x ∧ ret a b c x < 2*a := by
  have hx' : domain a b c x := by unfold domain; omega
  have h := ar_range a b c x (by omega) (by omega) (by omega) (by omega) hx'
  unfold domain at h
  unfold ret
  split
  · omega
  · apply external_enters hb hc ha; omega

theorem section_equiv {a b c x y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) (hy : 0 ≤ y ∧ y < 2*a) :
    Reach (ar a b c) (embed a b c x) (embed a b c y) ↔ Reach (ar (a-b-c) b c) x y := by
  let S (z : ℤ) := 0 ≤ z ∧ z < 2*a
  have agree (z : ℤ) (hz : S z) : induced (ar a b c) S z = ret a b c z := by
    have hz' : domain a b c z := by change 0 ≤ z ∧ z < 2*a at hz; unfold domain; omega
    have d := ar_range a b c z (by omega) (by omega) (by omega) (by omega) hz'
    unfold domain at d
    simp [induced,S,ret,d.1]
  have cl (z : ℤ) (hz : S z) : S (induced (ar a b c) S z) := by
    rw [agree z hz]; exact ret_section hb hc ha hz
  have E := induced_equiv (ar a b c) S cl (embed_range hb hc ha hx) (embed_range hb hc ha hy)
  rw [← E]
  apply conjugate_reach (D:=S) (ar (a-b-c) b c) (induced (ar a b c) S) (embed a b c)
  · intro z hz
    have hd : domain (a-b-c) b c z := by change 0 ≤ z ∧ z < 2*a at hz;unfold domain;omega
    have out := ar_range (a-b-c) b c z (by omega) (by omega) (by omega) (by omega) hd
    change 0 ≤ _ ∧ _ < 2*a;unfold domain at out;omega
  · intro z hz
    rw [agree _ (embed_range hb hc ha hz)]
    exact dominant_return hb hc ha hz
  · intro z w dz dw h
    exact embed_inj hb hc ha dz dw h
  · exact hx
  · exact hy

private theorem marked_equiv {a b c x y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) (hy : 0 ≤ y ∧ y < 2*a) :
    Reach (ar a b c) (ar a b c (embed a b c x)) (ar a b c (embed a b c y)) ↔
    Reach (ar (a-b-c) b c) x y := by
  have ex := embed_range hb hc ha hx
  have ey := embed_range hb hc ha hy
  have Dx : domain a b c (embed a b c x) := by unfold domain;omega
  have Dy : domain a b c (embed a b c y) := by unfold domain;omega
  exact (reach_shift (fun z=>ar_range a b c z (by omega) (by omega) (by omega) (by omega))
    (fun _ _=>ar_injective (by omega) (by omega) (by omega) (by omega)) Dx Dy).trans
    (section_equiv hb hc ha hx hy)

theorem subtract_first {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c < a) :
    Reach (ar a b c) 0 (2*a) ↔ Reach (ar (a-b-c) b c) 0 (2*(a-b-c)) := by
  have R := marked_equiv (a:=a) (x:=0) (y:=2*(a-b-c)) hb hc (by omega) (by omega) (by omega)
  rwa [head0 hb hc ha,head1 hb hc (by omega)] at R

theorem heads_subtract {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c < a) :
    Heads ⟨a,b,c⟩ ↔ Heads ⟨a-b-c,b,c⟩ := by
  have R := marked_equiv (a:=a) (x:=0) (y:=2*(a-c)) hb hc (by omega) (by omega) (by omega)
  rw [head0 hb hc ha,head2 hb hc (by omega)] at R
  have e : 2*(a-b-c+b)=2*(a-c) := by ring
  change (_ ∧ _) ↔ _ ∧ _
  simpa only [Heads, e] using and_congr (subtract_first hb hc ha) R

private theorem cycle_equiv {a b c x y : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain b c a x) (hy : domain b c a y) :
    Reach (ar a b c) (shift a b c x) (shift a b c y) ↔ Reach (ar b c a) x y := by
  exact conjugate_reach (ar b c a) (ar a b c) (shift a b c)
    (fun z=>ar_range b c a z (by omega) (by omega) (by omega) (by omega))
    (fun _ h=>cyclic_conjugacy ha hb hc h)
    (fun _ _ u v e=>shift_inj ha hb hc u v e) hx hy

private theorem shift_heads {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    shift a b c 0=2*a ∧ shift a b c (2*b)=2*(a+b) ∧ shift a b c (2*(b+c))=0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold shift wrap <;> ((repeat' (first | omega | split)) <;> omega)

theorem heads_rotate {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Heads ⟨a,b,c⟩ ↔ Heads ⟨b,c,a⟩ := by
  obtain ⟨e0,e1,e2⟩ := shift_heads ha hb hc
  have R1 := cycle_equiv (x:=0) (y:=2*b) ha hb hc (by unfold domain; omega) (by unfold domain; omega)
  have R2 := cycle_equiv (x:=0) (y:=2*(b+c)) ha hb hc (by unfold domain;omega) (by unfold domain;omega)
  rw [e0,e1] at R1;rw [e0,e2] at R2
  constructor
  · rintro ⟨h1,h2⟩
    have back := symmetric ha hb hc (x:=0) (by unfold domain;omega) h1
    exact ⟨R1.mp (rt back h2),R2.mp back⟩
  · rintro ⟨h1,h2⟩
    have back := R2.mpr h2
    have h := symmetric ha hb hc (x:=2*a) (by unfold domain;omega) back
    exact ⟨h,rt h (R1.mpr h1)⟩

private def termCut (a b x : ℤ) : Prop :=
  (b ≤ x ∧ x < a+b) ∨ (2*a ≤ x ∧ x < 2*a+b) ∨ (3*a+b ≤ x ∧ x < 4*a)

private theorem saturated_invariant {a b c x : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : a=b+c)
    (hx : domain a b c x) : termCut a b (ar a b c x) ↔ termCut a b x := by
  unfold domain at hx
  unfold termCut ar localSwap wrap
  ((repeat' (first | omega | split)) <;> omega)

private theorem saturated_no {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : a=b+c) :
    ¬Heads ⟨a,b,c⟩ := by
  rintro ⟨⟨n,hn⟩,_⟩
  have start : domain a b c 0 := by unfold domain;omega
  have cl := fun z=>ar_range a b c z (by omega) (by omega) (by omega) (by omega)
  have avoid (j : ℕ) : ¬termCut a b ((ar a b c)^[j] 0) := by
    induction j with
    | zero => change ¬termCut a b 0;unfold termCut;omega
    | succ j ih =>
      rw [iterate_succ_apply']
      exact fun bad => ih ((saturated_invariant hb hc ha (iter_closed cl start j)).mp bad)
  have hn' : (ar a b c)^[n] 0=2*a := hn
  have B := avoid n
  rw [hn'] at B;unfold termCut at B;omega

private theorem tri_cycle {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) (ab : a < b+c) :
    ar a b c (2*a)=a-c ∧ ar a b c (a-c)=3*a+b ∧ ar a b c (3*a+b)=2*a := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold ar localSwap wrap <;> ((repeat' (first | omega | split)) <;> omega)

private theorem triangle_equal {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) (ab : a < b+c) (h : Heads ⟨a,b,c⟩) : a=b ∧ b=c := by
  obtain ⟨p,q,r⟩ := tri_cycle ha hb hc ba ca ab
  let U (x : ℤ) := x=2*a ∨ x=a-c ∨ x=3*a+b
  have inv (x : ℤ) (hx : U x) : U (ar a b c x) := by
    rcases hx with e|e|e <;> subst x <;> simp [U,p,q,r]
  have back := symmetric ha hb hc (x:=0) (by unfold domain;omega) h.1
  obtain ⟨n,en⟩ := back
  have base : U 0 := en ▸ iter_closed inv (show U (2*a) from Or.inl rfl) n
  obtain ⟨m,em⟩ := h.2
  have stop : U (2*(a+b)) := em ▸ iter_closed inv base m
  unfold U at base stop;omega

private theorem heads_diag {g : ℤ} (hg : 0 < g) : Heads (diag g) := by
  obtain ⟨s0,s1,s2⟩ := tri_cycle hg hg hg (le_refl _) (le_refl _) (by omega)
  have z : g-g=0 := by omega
  have k : 3*g+g=2*(g+g) := by omega
  rw [z] at s0 s1;rw [k] at s1 s2
  exact ⟨⟨2,by change ar g g g (ar g g g 0)=2*g;rw [s1,s2]⟩,⟨1,s1⟩⟩

private theorem triangles {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ra : a ≤ b+c) (rb : b ≤ a+c) (rc : c ≤ a+b) (h : Heads ⟨a,b,c⟩) : a=b ∧ b=c := by
  have first {i j k : ℤ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ji : j ≤ i) (ki : k ≤ i)
      (last : i ≤ j+k) (hh : Heads ⟨i,j,k⟩) : i=j ∧ j=k := by
    by_cases strict : i < j+k
    · exact triangle_equal hi hj hk ji ki strict hh
    · exact False.elim (saturated_no hj hk (by omega) hh)
  by_cases ba : b ≤ a
  · by_cases ca : c ≤ a
    · exact first ha hb hc ba ca ra h
    · have k := first hc ha hb (by omega) (by omega) rc ((heads_rotate hc ha hb).mpr h)
      omega
  · by_cases cb : c ≤ b
    · have k := first hb hc ha cb (by omega) (by omega) ((heads_rotate ha hb hc).mp h)
      omega
    · have k := first hc ha hb (by omega) (by omega) rc ((heads_rotate hc ha hb).mpr h)
      omega

private theorem positive_L0 {v : Vec} (h : Pos v) : Pos (L0 v) := by
  rcases v with ⟨a,b,c⟩;simp only [Pos,L0,size] at *;omega

private theorem positive_L1 {v : Vec} (h : Pos v) : Pos (L1 v) := by
  rcases v with ⟨a,b,c⟩;simp only [Pos,L1,size] at *;omega

private theorem positive_L2 {v : Vec} (h : Pos v) : Pos (L2 v) := by
  rcases v with ⟨a,b,c⟩;simp only [Pos,L2,size] at *;omega

private theorem cone_pos {v : Vec} (h : Cone v) : Pos v := by
  induction h with
  | base g hg => exact ⟨hg,hg,hg⟩
  | grow0 h ih => exact positive_L0 ih
  | grow1 h ih => exact positive_L1 ih
  | grow2 h ih => exact positive_L2 ih

private theorem heads_L0 {v : Vec} (hv : Pos v) : Heads (L0 v) ↔ Heads v := by
  obtain ⟨a,b,c⟩:=v
  obtain ⟨ha,hb,hc⟩:=hv
  dsimp only at ha hb hc
  have h:=heads_subtract (a:=a+b+c) hb hc (by omega)
  simpa [size,L0,show a+b+c-b-c=a by omega] using h

private theorem heads_L1 {v : Vec} (hv : Pos v) : Heads (L1 v) ↔ Heads v := by
  rcases v with ⟨a,b,c⟩
  rcases hv with ⟨ha,hb,hc⟩
  dsimp only at ha hb hc
  have h1 := heads_rotate ha (show 0 < a+b+c by omega) hc
  have h2 := heads_subtract (a:=a+b+c) hc ha (by omega)
  have h3 := heads_rotate ha hb hc
  change Heads ⟨a,a+b+c,c⟩ ↔ Heads ⟨a,b,c⟩
  rw [h1,h2,show a+b+c-c-a=b by omega]
  exact h3.symm

private theorem heads_L2 {v : Vec} (hv : Pos v) : Heads (L2 v) ↔ Heads v := by
  rcases v with ⟨a,b,c⟩
  rcases hv with ⟨ha,hb,hc⟩
  dsimp only at ha hb hc
  have h1 := heads_rotate (show 0 < a+b+c by omega) ha hb
  have h2 := heads_subtract (a:=a+b+c) ha hb (by omega)
  have h3 := heads_rotate hc ha hb
  change Heads ⟨a,b,a+b+c⟩ ↔ Heads ⟨a,b,c⟩
  rw [←h1,h2,show a+b+c-a-b=c by omega]
  exact h3

theorem head_cone {v : Vec} (h : Cone v) : Heads v := by
  induction h with
  | base g hg => exact heads_diag hg
  | grow0 h ih => exact (heads_L0 (cone_pos h)).mpr ih
  | grow1 h ih => exact (heads_L1 (cone_pos h)).mpr ih
  | grow2 h ih => exact (heads_L2 (cone_pos h)).mpr ih

theorem cone_of_head {v : Vec} (hv : Pos v) (h : Heads v) : Cone v := by
  have bound (n : ℕ) : ∀ w : Vec, size w ≤ (n:ℤ) → Pos w → Heads w → Cone w := by
    induction n with
    | zero =>
      rintro ⟨a,b,c⟩ hs hp _
      simp only [size,Pos] at hs hp;omega
    | succ n ih =>
      rintro ⟨a,b,c⟩ hs ⟨ha,hb,hc⟩ H
      dsimp only at ha hb hc
      change a+b+c ≤ (n+1:ℕ) at hs
      by_cases Wa : b+c < a
      · let u : Vec := ⟨a-b-c,b,c⟩
        have pu : Pos u := by simp only [u,Pos];omega
        have E : L0 u=⟨a,b,c⟩ := by simp [L0,size,u] <;> omega
        rw [←E] at H ⊢
        exact Cone.grow0 (ih u (by simp only [u,size];omega) pu ((heads_L0 pu).mp H))
      · by_cases Wb : a+c < b
        · let u : Vec := ⟨a,b-a-c,c⟩
          have pu : Pos u := by simp only [u,Pos];omega
          have E : L1 u=⟨a,b,c⟩ := by simp [L1,size,u] <;> omega
          rw [←E] at H ⊢
          exact Cone.grow1 (ih u (by simp only [u,size];omega) pu ((heads_L1 pu).mp H))
        · by_cases Wc : a+b < c
          · let u : Vec := ⟨a,b,c-a-b⟩
            have pu : Pos u := by simp only [u,Pos];omega
            have E : L2 u=⟨a,b,c⟩ := by simp [L2,size,u] <;> omega
            rw [←E] at H ⊢
            exact Cone.grow2 (ih u (by simp only [u,size];omega) pu ((heads_L2 pu).mp H))
          · obtain ⟨e1,e2⟩:=triangles ha hb hc (by omega) (by omega) (by omega) H
            subst b;subst c;exact Cone.base a ha
  exact bound (size v).toNat v (by omega) hv h

end ArGeometry

theorem heads_iff_cone (v : Vec) (hv : Pos v) : Heads v ↔ Cone v :=
  ⟨ArGeometry.cone_of_head hv,ArGeometry.head_cone⟩

theorem ar_periodic (v : Vec) (hv : Pos v) (x : ℤ) (hx : domain v.a v.b v.c x) :
    ∃ n : ℕ, 0 < n ∧ (ar v.a v.b v.c)^[n] x=x := by
  obtain ⟨ha,hb,hc⟩:=hv
  apply ArGeometry.period (by omega) (by omega) (by omega) (by omega) hx

theorem first_head_L0 (v : Vec) (hv : Pos v) :
    Reach (ar (L0 v).a (L0 v).b (L0 v).c) 0 (2*(L0 v).a) ↔ Reach (ar v.a v.b v.c) 0 (2*v.a) := by
  obtain ⟨a,b,c⟩:=v;obtain ⟨ha,hb,hc⟩:=hv
  dsimp only at ha hb hc
  have H:=ArGeometry.subtract_first (a:=a+b+c) hb hc (by omega)
  simpa [L0,size,show a+b+c-b-c=a by omega] using H

theorem right_rotation_first_head (v : Vec) (hv : Pos v) :
    Reach (ar v.c v.a v.b) 0 (2*v.c) ↔ Reach (ar v.a v.b v.c) 0 (2*(v.a+v.b)) := by
  obtain ⟨a,b,c⟩:=v;obtain ⟨ha,hb,hc⟩:=hv
  dsimp only at ha hb hc
  obtain ⟨h0,h1,h2⟩:=ArGeometry.shift_heads hc ha hb
  have E:=ArGeometry.cycle_equiv (x:=0) (y:=2*(a+b)) hc ha hb
    (by unfold domain; omega) (by unfold domain;omega)
  rw [h0,h2] at E
  change Reach (ar c a b) 0 (2*c) ↔ Reach (ar a b c) 0 (2*(a+b))
  constructor
  · intro h
    exact E.mp (ArGeometry.symmetric hc ha hb (x:=0) (by unfold domain;omega) h)
  · intro h
    exact ArGeometry.symmetric hc ha hb (x:=2*c) (by unfold domain;omega) (E.mpr h)

end LengthUD

end

-- Source module LengthUD.WordHead
section
set_option autoImplicit true

namespace LengthUD

/-- The actual nine-token equation, with seven finite word variables, tests
    the first two left endpoints on every positive integral triple. -/
theorem seven_fixed_iff_head (v : Vec) (hv : Pos v) :
    sevenFixed v ↔ Reach (ar v.a v.b v.c) 0 (2 * v.a) := by
  have ⟨ha,hb,hc⟩ := hv
  have posL : Pos (L0 v) := by simp only [Pos,L0,size]; omega
  have inside : domain (L0 v).a (L0 v).b (L0 v).c 0 := by
    simp only [domain,L0,size]; omega
  exact (seven_fixed_large v hv (ar_periodic (L0 v) posL 0 inside)).trans (first_head_L0 v hv)

theorem seven_dual_iff_heads (v : Vec) (hv : Pos v) :
    (sevenFixed v ∧ sevenFixed (rot v)) ↔ Heads v := by
  have ⟨ha,hb,hc⟩ := hv
  have hr : Pos (rot v) := ⟨hc,ha,hb⟩
  rw [seven_fixed_iff_head v hv, seven_fixed_iff_head (rot v) hr]
  exact and_congr_right fun _ => right_rotation_first_head v hv

theorem seven_dual_iff_cone (v : Vec) (hv : Pos v) :
    (sevenFixed v ∧ sevenFixed (rot v)) ↔ Cone v :=
  (seven_dual_iff_heads v hv).trans (heads_iff_cone v hv)

end LengthUD

end

-- Source module LengthUD.ConeEncoding
section
set_option autoImplicit true

namespace LengthUD

namespace Presburger

def all {P : Type} (ps : List (Presburger P)) : Presburger P :=
  ps.foldr .conj (.equal (.const 0) (.const 0))

@[simp] theorem holds_all {P : Type} (ps : List (Presburger P)) (eta : P → ℤ) :
    (all ps).Holds eta ↔ ∀ p ∈ ps, p.Holds eta := by
  induction ps <;> simp_all [all, Holds, Lin.eval]

end Presburger

namespace Assembly

open Model

def sevenWidthExpr {P : Type} (a b c : Lin P) : Fin 7 → Lin P :=
  ![.add (.add b c) (.const (-1)),a,.add (.add a b) c,
    .add b (.const (-1)),b,c,c]

theorem sevenWidthExpr_eval {P : Type} (a b c : Lin P) (eta : P → ℤ) (i : Fin 7) :
    (sevenWidthExpr a b c i).eval eta =
      SevenBand.width ⟨a.eval eta,b.eval eta,c.eval eta⟩ (SevenBand.fromVar i) := by
  fin_cases i <;> simp [sevenWidthExpr,Lin.eval,SevenBand.width,SevenBand.fromVar,size] <;> ring

def positiveGuard {P : Type} (a b c : Lin P) : Presburger P :=
  .conj (.le (.const 1) a) (.conj (.le (.const 1) b) (.le (.const 1) c))

theorem positiveGuard_iff {P : Type} (a b c : Lin P) (eta : P → ℤ) :
    (positiveGuard a b c).Holds eta ↔ Pos ⟨a.eval eta,b.eval eta,c.eval eta⟩ := by
  simp only [positiveGuard,Presburger.Holds,Lin.eval,Pos]
  omega

def sevenGuard {P : Type} (a b c : Lin P) : Presburger (P ⊕ Fin 7) :=
  .conj ((positiveGuard a b c).rename Sum.inl)
    (Presburger.all ((List.finRange 7).map fun i =>
      .equal (.var (.inr i)) ((sevenWidthExpr a b c i).rename Sum.inl)))

theorem sevenGuard_iff {P : Type} (a b c : Lin P) (eta : P → ℤ) (rho : Fin 7 → Word) :
    (sevenGuard a b c).Holds (Sum.elim eta (fun v => (rho v).length)) ↔
      let v : Vec := ⟨a.eval eta,b.eval eta,c.eval eta⟩
      Pos v ∧ ∀ i, (rho i).length = sevenLength v i := by
  simp only [sevenGuard,Presburger.Holds,Presburger.holds_rename,Presburger.holds_all,
    List.forall_mem_map,Lin.eval_rename,Lin.eval]
  change ((positiveGuard a b c).Holds eta ∧
    ∀ i ∈ List.finRange 7, ((rho i).length : ℤ)=(sevenWidthExpr a b c i).eval eta) ↔ _
  rw [positiveGuard_iff]
  simp only [List.mem_finRange,true_implies,sevenWidthExpr_eval]
  constructor
  · rintro ⟨hv,hl⟩
    refine ⟨hv,fun i => ?_⟩
    have := hl i
    unfold sevenLength
    omega
  · rintro ⟨hv,hl⟩
    refine ⟨hv,fun i => ?_⟩
    have hi := SevenBand.nonneg _ hv (SevenBand.fromVar i)
    rw [hl i]
    exact Int.toNat_of_nonneg hi

def sevenModel {P : Type} (a b c : Lin P) : Model P where
  V := Fin 7
  decEq := inferInstance
  lhs := sevenLeft
  rhs := sevenRight
  guard := sevenGuard a b c
  perm := by decide
  nodup := by decide
  covers := by intro i; fin_cases i <;> decide

theorem sevenModel_sat {P : Type} (a b c : Lin P) (eta : P → ℤ) :
    (sevenModel a b c).Sat eta ↔
      let v : Vec := ⟨a.eval eta,b.eval eta,c.eval eta⟩
      Pos v ∧ sevenFixed v := by
  change (∃ rho : Fin 7 → Word, evalWord rho sevenLeft = evalWord rho sevenRight ∧
      (sevenGuard a b c).Holds (Sum.elim eta (fun i => (rho i).length))) ↔ _
  simp only [sevenGuard_iff,sevenFixed,FixedSat]
  aesop

def coneModel {P : Type} (a b c : Lin P) : Model P :=
  (sevenModel a b c).join (sevenModel c a b)

theorem coneModel_sat {P : Type} (a b c : Lin P) (eta : P → ℤ) :
    (coneModel a b c).Sat eta ↔ Cone ⟨a.eval eta,b.eval eta,c.eval eta⟩ := by
  rw [coneModel,join_sat,sevenModel_sat,sevenModel_sat]
  let v : Vec := ⟨a.eval eta,b.eval eta,c.eval eta⟩
  change (Pos v ∧ sevenFixed v) ∧ (Pos (rot v) ∧ sevenFixed (rot v)) ↔ Cone v
  constructor
  · rintro ⟨⟨hv,h1⟩,⟨_,h2⟩⟩
    exact (seven_dual_iff_cone v hv).mp ⟨h1,h2⟩
  · intro h
    have hv := algConePos h
    have hs := (seven_dual_iff_cone v hv).mpr h
    exact ⟨⟨hv,hs.1⟩,⟨⟨hv.2.2,hv.1,hv.2.1⟩,hs.2⟩⟩

/-- Structural compilation; each conjunction receives a fresh disjoint
    namespace, while Presburger quantifiers bind only integers. -/
def compile {P : Type} : ConeFormula P → Model P
  | .equal a b => Model.atom (.equal a b)
  | .le a b => Model.atom (.le a b)
  | .cone a b c => coneModel a b c
  | .conj p q => (compile p).join (compile q)
  | .existsInt p => (compile p).bind

theorem compile_correct {P : Type} (p : ConeFormula P) (eta : P → ℤ) :
    (compile p).Sat eta ↔ p.Holds eta := by
  induction p with
  | equal a b => exact Model.atom_sat _ _
  | le a b => exact Model.atom_sat _ _
  | cone a b c => exact coneModel_sat _ _ _ _
  | conj p q hp hq => simp only [compile,join_sat,ConeFormula.Holds,hp,hq]
  | existsInt p hp => simp only [compile,bind_sat,ConeFormula.Holds,hp]

end Assembly

end LengthUD

end

-- Source module LengthUD.EqualityOnly
section
set_option autoImplicit true

namespace LengthUD

namespace EqualityOnly

def RowsHold {X : Type} (rs : List (Lin X)) (eta : X → ℤ) : Prop :=
  ∀ e ∈ rs, e.eval eta = 0

@[simp] theorem rows_append {X : Type} (a b : List (Lin X)) (eta : X → ℤ) :
    RowsHold (a++b) eta ↔ RowsHold a eta ∧ RowsHold b eta := by
  simp only [RowsHold,List.mem_append];aesop

@[simp] theorem rows_rename {X Y : Type} (rs : List (Lin X)) (f : X → Y) (eta : Y → ℤ) :
    RowsHold (rs.map (Lin.rename f)) eta ↔ RowsHold rs (eta ∘ f) := by
  simp [RowsHold]

@[simp] theorem rows_subst {X Y : Type} (rs : List (Lin X)) (f : X → Lin Y) (eta : Y → ℤ) :
    RowsHold (rs.map (Lin.subst f)) eta ↔ RowsHold rs (fun i => (f i).eval eta) := by
  simp [RowsHold]

structure Pack (X : Type) where
  A : Type
  deq : DecidableEq A
  names : List A
  nodup : names.Nodup
  covers : ∀ a : A, a ∈ names
  rows : List (Lin (X ⊕ A))

namespace Pack

def env {X A : Type} (eta : X → ℤ) (u : A → ℕ) := Sum.elim eta (fun i => (u i : ℤ))

def Sat {X : Type} (p : Pack X) (eta : X → ℤ) := ∃ u : p.A → ℕ, RowsHold p.rows (env eta u)

def sub {X : Type} (a b : Lin X) := a.add (.scale (-1) b)

def equal {X : Type} (a b : Lin X) : Pack X where
  A := Empty
  deq := inferInstance
  names := []
  nodup := .nil
  covers := by intro v;exact v.elim
  rows := [(sub a b).rename Sum.inl]

def le {X : Type} (a b : Lin X) : Pack X where
  A := Unit
  deq := inferInstance
  names := [()]
  nodup := by simp
  covers := by intro i;cases i;simp
  rows := [((sub a b).rename Sum.inl).add (.var (.inr ()))]

@[simp] theorem equal_sat {X : Type} (a b : Lin X) (eta : X → ℤ) :
    (equal a b).Sat eta ↔ a.eval eta=b.eval eta := by
  change (∃ u : Empty → ℕ, RowsHold _ (env eta u)) ↔ _
  have eval_u (u : Empty → ℕ) : (env eta u) ∘ Sum.inl=eta := rfl
  simp only [equal,RowsHold,List.forall_mem_singleton,Lin.eval_rename,eval_u,sub,Lin.eval]
  constructor
  · rintro ⟨_,h⟩;omega
  · intro h;exact ⟨Empty.elim,by omega⟩

@[simp] theorem le_sat {X : Type} (a b : Lin X) (eta : X → ℤ) :
    (le a b).Sat eta ↔ a.eval eta ≤ b.eval eta := by
  change (∃ u : Unit → ℕ, RowsHold _ (env eta u)) ↔ _
  have eval_u (u : Unit → ℕ) : (env eta u) ∘ Sum.inl=eta := rfl
  simp only [le,RowsHold,List.forall_mem_singleton,Lin.eval,Lin.eval_rename,eval_u,sub]
  constructor
  · rintro ⟨u,h⟩; change a.eval eta + -1*b.eval eta + (u () : ℤ)=0 at h;omega
  · intro h
    refine ⟨fun _ => (b.eval eta-a.eval eta).toNat,?_⟩
    change a.eval eta + -1*b.eval eta + ((b.eval eta-a.eval eta).toNat : ℤ)=0
    omega

def combine {X : Type} (p q : Pack X) : Pack X where
  A := p.A ⊕ q.A
  deq := by letI := p.deq; letI := q.deq;infer_instance
  names := p.names.map Sum.inl ++ q.names.map Sum.inr
  nodup := Assembly.sum_nodup _ _ p.nodup q.nodup
  covers := by
    intro a; cases a with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (p.covers i))
    | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (q.covers i))
  rows := p.rows.map (Lin.rename (Sum.map id Sum.inl)) ++ q.rows.map (Lin.rename (Sum.map id Sum.inr))

theorem combine_ok {X : Type} (p q : Pack X) (eta : X → ℤ) :
    (combine p q).Sat eta ↔ p.Sat eta ∧ q.Sat eta := by
  have l (u : p.A ⊕ q.A → ℕ) : env eta u ∘ Sum.map id Sum.inl = env eta (u ∘ Sum.inl) := by
    funext v;cases v <;> rfl
  have r (u : p.A ⊕ q.A → ℕ) : env eta u ∘ Sum.map id Sum.inr = env eta (u ∘ Sum.inr) := by
    funext v;cases v <;> rfl
  simp only [Sat,combine,rows_append,rows_rename,l,r]
  constructor
  · rintro ⟨u,h,k⟩;exact ⟨⟨_,h⟩,⟨_,k⟩⟩
  · rintro ⟨⟨u,h⟩,⟨w,k⟩⟩;exact ⟨Sum.elim u w,h,k⟩

def signedSub {X A : Type} : Option X ⊕ A → Lin (X ⊕ (A ⊕ Bool))
  | .inl none => sub (.var (.inr (.inr false))) (.var (.inr (.inr true)))
  | .inl (some i) => .var (.inl i)
  | .inr a => .var (.inr (.inl a))

def bind {X : Type} (p : Pack (Option X)) : Pack X where
  A := p.A ⊕ Bool
  deq := by letI := p.deq;infer_instance
  names := p.names.map Sum.inl ++ [false,true].map Sum.inr
  nodup := Assembly.sum_nodup _ _ p.nodup (by decide)
  covers := by
    intro a;cases a with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (p.covers i))
    | inr b => cases b <;> simp
  rows := p.rows.map (Lin.subst signedSub)

theorem bind_ok {X : Type} (p : Pack (Option X)) (eta : X → ℤ) :
    (bind p).Sat eta ↔ ∃ k : ℤ, p.Sat (Option.elim · k eta) := by
  have collapse (w : p.A ⊕ Bool → ℕ) :
      (fun i => (signedSub i).eval (env eta w)) =
       env (Option.elim · ((w (.inr false):ℤ)-w (.inr true)) eta) (w ∘ Sum.inl) := by
    funext i
    cases i with
    | inr a => rfl
    | inl x =>
      cases x with
      | some i => rfl
      | none => simp [signedSub,sub,Lin.eval,env,sub_eq_add_neg]
  simp only [Sat,bind,rows_subst,collapse]
  constructor
  · rintro ⟨w,h⟩;exact ⟨_,_,h⟩
  · rintro ⟨k,u,h⟩
    let w : p.A ⊕ Bool → ℕ := Sum.elim u (fun b => if b then (-k).toNat else k.toNat)
    have value : (w (.inr false):ℤ)-w (.inr true)=k := by dsimp [w];omega
    exact ⟨w,by rw [value];exact h⟩

def lower {X : Type} : Presburger X → Pack X
  | .equal a b => equal a b
  | .le a b => le a b
  | .conj p q => combine (lower p) (lower q)
  | .existsInt p => bind (lower p)

theorem lower_correct {X : Type} (p : Presburger X) (eta : X → ℤ) :
    (lower p).Sat eta ↔ p.Holds eta := by
  induction p with
  | equal a b => exact equal_sat _ _ _
  | le a b => exact le_sat _ _ _
  | conj p q hp hq => simp only [lower,combine_ok,Presburger.Holds,hp,hq]
  | existsInt p hp => simp only [lower,bind_ok,Presburger.Holds,hp]

end Pack

end EqualityOnly

end LengthUD

namespace LengthUD.EqualityOnly

open LengthUD.Assembly

def guardRows {V : Type} : List (Lin V) → Presburger V
  | [] => .equal (.const 0) (.const 0)
  | e::es => .conj (.equal e (.const 0)) (guardRows es)

@[simp] theorem guardRows_iff {V : Type} (rs : List (Lin V)) (eta : V → ℤ) :
    (guardRows rs).Holds eta ↔ RowsHold rs eta := by
  induction rs with
  | nil => simp [guardRows,RowsHold,Presburger.Holds,Lin.eval]
  | cons e es ih => simp [guardRows,RowsHold,Presburger.Holds,Lin.eval,ih]

def readouts {V A : Type} (names : List A) : List (Token (V ⊕ A)) :=
  names.map (fun i => .var (.inr i))

@[simp] theorem vars_readouts {V A : Type} (names : List A) :
    wordVars (readouts (V:=V) names)=names.map Sum.inr := by
  induction names with
  | nil => rfl
  | cons h t ih => simp_all [readouts,wordVars]

abbrev withReadouts (m : Model Empty) (p : Pack m.V) : Model Empty where
  V := m.V ⊕ p.A
  decEq := by letI := m.decEq;letI := p.deq;infer_instance
  lhs := rename Sum.inl m.lhs ++ readouts p.names
  rhs := rename Sum.inl m.rhs ++ readouts p.names
  guard := (guardRows p.rows).rename Sum.inr
  perm := (m.perm.map _).append (List.Perm.refl _)
  nodup := by rw [wordVars_append,wordVars_rename,vars_readouts]; exact sum_nodup _ _ m.nodup p.nodup
  covers := by
    intro x;rw [wordVars_append,wordVars_rename,vars_readouts]
    cases x with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (m.covers i))
    | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (p.covers i))

def stripPorts (m : Model Empty) : Presburger m.V := m.guard.rename (Sum.elim Empty.elim id)

theorem stripPorts_iff (m : Model Empty) (rho : m.V → Word) :
    (stripPorts m).Holds (fun i => (rho i).length) ↔ m.guard.Holds (m.valuation Empty.elim rho) := by
  rw [stripPorts,Presburger.holds_rename]
  have e : (fun i => ((rho i).length:ℤ)) ∘ Sum.elim Empty.elim id=m.valuation Empty.elim rho := by
    funext v;cases v with
    | inl x => exact x.elim
    | inr i => rfl
  rw [e]

def normalize (m : Model Empty) := withReadouts m (Pack.lower (stripPorts m))

/-- Each pair is an integer coefficient and a natural-numbered word variable.
    The row is interpreted as the sum of its weighted word lengths equal to rhs. -/
structure Row where
  terms : List (ℤ × ℕ)
  rhs : ℤ
  deriving Repr

def dot (eta : ℕ → ℤ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | (k,i)::ts => k*eta i + dot eta ts

theorem dot_append (eta : ℕ → ℤ) (as bs : List (ℤ × ℕ)) :
    dot eta (as++bs)=dot eta as+dot eta bs := by
  induction as with
  | nil => simp [dot]
  | cons a t ih => cases a; simp only [List.cons_append,dot,ih];ring

def flatten {X : Type} (name : X → ℕ) (k : ℤ) : Lin X → Row
  | .const z => ⟨[], -(k*z)⟩
  | .var x => ⟨[(k,name x)],0⟩
  | .add a b =>
    let l:=flatten name k a
    let r:=flatten name k b
    ⟨l.terms++r.terms,l.rhs+r.rhs⟩
  | .scale h a => flatten name (k*h) a

theorem flatten_eval {X : Type} (name : X → ℕ) (e : Lin X) (eta : ℕ → ℤ) (k : ℤ) :
    dot eta (flatten name k e).terms-(flatten name k e).rhs = k*e.eval (eta ∘ name) := by
  induction e generalizing k with
  | const z => simp [flatten,dot,Lin.eval]
  | var x => simp [flatten,dot,Lin.eval]
  | add a b ha hb =>
    simp only [flatten,Lin.eval,dot_append]
    have h := ha k; have j := hb k
    linarith only [h,j]
  | scale h a ih => simp only [flatten,Lin.eval,ih];ring

theorem flatten_names {X : Type} (name : X → ℕ) (e : Lin X) (k : ℤ) (t : ℤ × ℕ)
    (h : t ∈ (flatten name k e).terms) : ∃ x, t.2=name x := by
  induction e generalizing k with
  | const z => simp [flatten] at h
  | var x => simp only [flatten,List.mem_singleton] at h;exact ⟨x,by subst t;rfl⟩
  | add a b ha hb =>
    change t ∈ (flatten name k a).terms++(flatten name k b).terms at h
    rcases List.mem_append.mp h with h|h
    · exact ha k h
    · exact hb k h
  | scale c a ih => exact ih (k*c) h

structure Equation where
  lhs : List (Token ℕ)
  rhs : List (Token ℕ)
  rows : List Row

namespace Equation

def Holds (t : Equation) (rho : ℕ → Word) : Prop :=
  evalWord rho t.lhs=evalWord rho t.rhs ∧ ∀ r∈t.rows, dot (fun i => (rho i).length) r.terms=r.rhs

/-- Local finite data witness, including every letter of every assigned word. -/
def Sat (t : Equation) : Prop := ∃ ws : List Word, t.Holds (Target.finiteAssignment ws)

def Strict (t : Equation) : Prop :=
  (wordVars t.lhs).Nodup ∧ (wordVars t.rhs).Nodup ∧ (wordVars t.lhs).Perm (wordVars t.rhs) ∧
  ∀ r∈t.rows, ∀ u∈r.terms, u.2 ∈ wordVars t.lhs

def encode (m : Model Empty) : Equation :=
  let p:=Pack.lower (stripPorts m)
  let n:=withReadouts m p
  ⟨rename n.name n.lhs, rename n.name n.rhs, p.rows.map (flatten n.name 1)⟩

theorem encode_strict (m : Model Empty) : (encode m).Strict := by
  let p:=Pack.lower (stripPorts m)
  let n:=withReadouts m p
  obtain ⟨hl,hr,hperm⟩ := Target.encode_strict n
  refine ⟨hl,hr,hperm,?_⟩
  change ∀ r∈p.rows.map (flatten n.name 1), ∀ u∈r.terms, u.2 ∈ wordVars (rename n.name n.lhs)
  intro r h u hu
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,hx⟩ := flatten_names _ _ _ _ hu
  rw [wordVars_rename,hx];exact List.mem_map_of_mem (n.covers x)

theorem holds_rows (m : Model Empty) (rho : ℕ → Word) :
    (encode m).Holds rho ↔
    evalWord rho (Target.encode (normalize m)).lhs=evalWord rho (Target.encode (normalize m)).rhs ∧
    (Target.encode (normalize m)).guard.Holds (fun i => (rho i).length) := by
  let p:=Pack.lower (stripPorts m)
  let n:=withReadouts m p
  apply and_congr_right
  intro _
  change (∀ r∈p.rows.map (flatten n.name 1), dot (fun i => (rho i).length) r.terms=r.rhs) ↔
    (RawPA.encode (Sum.elim Empty.elim n.name) ((guardRows p.rows).rename Sum.inr)).Holds _
  rw [RawPA.encode_correct,Presburger.holds_rename,guardRows_iff]
  simp only [List.forall_mem_map,RowsHold]
  apply forall_congr';intro e
  apply forall_congr';intro _
  have h := flatten_eval n.name e (fun i => (rho i).length) 1
  change _ ↔ e.eval ((fun i => ((rho i).length:ℤ)) ∘ n.name)=0
  omega

end Equation

end LengthUD.EqualityOnly

end

-- Source module Solutions.AtlasRows
section
set_option autoImplicit true

set_option autoImplicit false

namespace QiaoshuLi.AtlasBridge

open AtlasA

open LengthUD (Token evalWord)

open LengthUD.Assembly (wordVars Target)

open LengthUD.EqualityOnly (Row Equation dot)

private def pattern {n : Nat} (f : Nat → Fin n) (p : List (Token Nat)) :
    Pattern 2 n :=
  p.map fun
    | .letter b => .inl (finTwoEquiv.symm b)
    | .var i => .inr (f i)

private theorem subst_pattern {n : Nat} (f : Nat → Fin n) (p : List (Token Nat))
    (σ : Fin n → Word 2) :
    (subst σ (pattern f p)).map finTwoEquiv =
      evalWord (fun i => (σ (f i)).map finTwoEquiv) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    cases t <;> simp_all [pattern, subst, evalWord]

/-- Repeated occurrences of a variable in a sparse row contribute additively. -/
private def coefficients {n : Nat} (f : Nat → Fin n) :
    List (Int × Nat) → Fin n → Int
  | [], _ => 0
  | (k, j) :: ts, i => (if i = f j then k else 0) + coefficients f ts i

private theorem coefficients_dot {n : Nat} (f : Nat → Fin n)
    (ts : List (Int × Nat)) (v : Fin n → Int) :
    ∑ i, coefficients f ts i * v i = dot (v ∘ f) ts := by
  induction ts with
  | nil => simp [coefficients, dot]
  | cons t ts ih =>
    obtain ⟨k, j⟩ := t
    simp [coefficients, dot, add_mul, Finset.sum_add_distrib, ite_mul, ih]

private def atom {n : Nat} (f : Nat → Fin n) (r : Row) : LengthAtom n :=
  ⟨coefficients f r.terms, r.rhs, true⟩

private def rawInput {n : Nat} (f : Nat → Fin n) (q : Equation) : Input :=
  ⟨2, n, [(pattern f q.lhs, pattern f q.rhs)], q.rows.map (atom f)⟩

private theorem rawInput_sat {n : Nat} (f : Nat → Fin n) (q : Equation) :
    (rawInput f q).Sat ↔ ∃ ρ : Fin n → LengthUD.Word, q.Holds (ρ ∘ f) := by
  have wordEq (σ : Fin n → Word 2) :
      subst σ (pattern f q.lhs) = subst σ (pattern f q.rhs) ↔
        evalWord (fun j => (σ (f j)).map finTwoEquiv) q.lhs =
        evalWord (fun j => (σ (f j)).map finTwoEquiv) q.rhs := by
    rw [← subst_pattern, ← subst_pattern]
    exact (List.map_injective_iff.mpr finTwoEquiv.injective).eq_iff.symm
  constructor
  · rintro ⟨σ, hw, hr⟩
    refine ⟨fun i => (σ i).map finTwoEquiv, (wordEq σ).mp (hw _ (List.mem_cons_self ..)), ?_⟩
    intro r hrow
    have h := hr (atom f r) (List.mem_map_of_mem hrow)
    change (∑ i, coefficients f r.terms i * ((σ i).length : Int)) = r.rhs at h
    rw [coefficients_dot] at h
    have lengths : (fun j => (((σ (f j)).map finTwoEquiv).length : Int)) =
        (fun i => ((σ i).length : Int)) ∘ f := by
      funext j
      exact congrArg Int.ofNat (List.length_map finTwoEquiv)
    exact (congrArg (fun v => dot v r.terms) lengths).trans h
  · rintro ⟨ρ, hw, hr⟩
    let σ : Fin n → Word 2 := fun i => (ρ i).map finTwoEquiv.symm
    refine ⟨σ, ?_, ?_⟩
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      apply (wordEq σ).mpr
      simpa [σ, List.map_map, Function.comp_def] using hw
    · intro c hc
      obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp hc
      change (∑ i, coefficients f r.terms i * ((σ i).length : Int)) = r.rhs
      rw [coefficients_dot]
      simpa [σ, Function.comp_def] using hr r hrow

/-- All indices read by either word or any of the length constraints. -/
private def variableIndices (q : Equation) : List Nat :=
  wordVars q.lhs ++ wordVars q.rhs ++ q.rows.flatMap (fun r => r.terms.map Prod.snd)

private def maxVariable (q : Equation) : Nat := (variableIndices q).toFinset.sup id

private theorem variable_lt (q : Equation) {i : Nat} (hi : i ∈ variableIndices q) :
    i < maxVariable q + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr hi))

private theorem evalWord_congr (p : List (Token Nat)) (ρ τ : Nat → LengthUD.Word)
    (h : ∀ i ∈ wordVars p, ρ i = τ i) : evalWord ρ p = evalWord τ p := by
  apply List.flatMap_congr
  intro t ht
  cases t with
  | letter _ => rfl
  | var i => exact h i (List.mem_filterMap.mpr ⟨.var i, ht, rfl⟩)

private theorem dot_congr (ts : List (Int × Nat)) (ρ τ : Nat → Int)
    (h : ∀ u ∈ ts, ρ u.2 = τ u.2) : dot ρ ts = dot τ ts := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    obtain ⟨k, i⟩ := u
    simp only [dot]
    rw [h (k, i) List.mem_cons_self,
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem holds_congr (q : Equation) (ρ τ : Nat → LengthUD.Word)
    (h : ∀ i ∈ variableIndices q, ρ i = τ i) (hq : q.Holds ρ) : q.Holds τ := by
  obtain ⟨hw, hr⟩ := hq
  constructor
  · rw [← evalWord_congr q.lhs ρ τ (fun i hi => h i (by simp [variableIndices, hi])),
      ← evalWord_congr q.rhs ρ τ (fun i hi => h i (by simp [variableIndices, hi]))]
    exact hw
  · intro r hrow
    refine Eq.trans (dot_congr r.terms _ _ ?_) (hr r hrow)
    intro u hu
    have hi : u.2 ∈ q.rows.flatMap (fun s => s.terms.map Prod.snd) :=
      List.mem_flatMap.mpr ⟨r, hrow, List.mem_map_of_mem hu⟩
    rw [h u.2 (by simp [variableIndices, hi])]

/-- An explicit binary Atlas input for a sparse, integer-coefficient equation. -/
def equationInput (q : Equation) : Input :=
  rawInput (Fin.ofNat (maxVariable q + 1)) q

theorem equationInput_sat (q : Equation) : (equationInput q).Sat ↔ q.Sat := by
  rw [equationInput, rawInput_sat]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨List.ofFn ρ, holds_congr q _ _ ?_ hρ⟩
    intro i hi
    have hlt := variable_lt q hi
    change ρ (Fin.ofNat (maxVariable q + 1) i) = ((List.ofFn ρ)[i]?).getD []
    rw [List.getElem?_ofFn, dif_pos hlt]
    exact congrArg ρ (Fin.ext (Nat.mod_eq_of_lt hlt))
  · rintro ⟨ws, hws⟩
    refine ⟨fun i => Target.finiteAssignment ws i.val, holds_congr q _ _ ?_ hws⟩
    intro i hi
    change Target.finiteAssignment ws i = Target.finiteAssignment ws (i % (maxVariable q + 1))
    rw [Nat.mod_eq_of_lt (variable_lt q hi)]

private theorem primrec_twoPow : Primrec (fun k : Nat => (2 : Nat) ^ k) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

private theorem primrec_log2 : Primrec Nat.log2 := by
  apply Primrec.of_graph ⟨id, Primrec.id, Nat.log2_le_self⟩
  have graph : PrimrecRel fun n k : Nat =>
      (n = 0 ∧ k = 0) ∨ (2 ^ k ≤ n ∧ n < 2 ^ (k + 1)) :=
    (PrimrecPred.and (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.eq.comp Primrec.snd (Primrec.const 0))).or
      ((Primrec.nat_le.comp (primrec_twoPow.comp Primrec.snd) Primrec.fst).and
        (Primrec.nat_lt.comp Primrec.fst
          (primrec_twoPow.comp (Primrec.succ.comp Primrec.snd))))
  apply graph.of_eq
  intro n k
  change (n = 0 ∧ k = 0 ∨ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)) ↔ n.log2 = k
  by_cases hn : n = 0
  · subst n
    simp [eq_comm]
  · simp only [hn, false_and, false_or, Nat.log2_eq_iff hn]

private theorem primrec_testBit : Primrec₂ Nat.testBit := by
  exact (Primrec.eq.decide.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_twoPow.comp Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq
    fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

private theorem primrec_bin : Primrec bin :=
  Primrec.list_map (Primrec.list_reverse.comp
    (Primrec.list_range.comp (Primrec.succ.comp primrec_log2))) primrec_testBit

private theorem primrec_pack : Primrec pack := by
  have unary : Primrec (fun n : Nat => List.replicate n true) := by
    refine (Primrec.nat_rec₁ ([] : Bits)
      (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  exact Primrec.list_append.comp (unary.comp Primrec.list_length)
    (Primrec.list_cons.comp (Primrec.const false) Primrec.id)

private theorem primrec_natIntCode : Primrec (fun e : Nat => intCode e) := by
  have sign (n : Nat) : ¬ ((n : Int) < 0) := by omega
  simpa [intCode, codeNat, sign] using
    (Primrec.list_append.comp (Primrec.const [false]) (primrec_pack.comp primrec_bin))

/-- Only the right hand side of the leading row depends on the natural parameter. -/
theorem primrec_equationInput_bound (q : Equation) (ts : List (Int × Nat)) :
    Primrec (fun e : Nat =>
      (equationInput {q with rows := ⟨ts, e⟩ :: q.rows}).code) := by
  let f := Fin.ofNat (maxVariable {q with rows := ⟨ts, 0⟩ :: q.rows} + 1)
  let base := rawInput f q
  let eqCode := tuple (base.equations.map fun (u,v) => pair (patternCode u) (patternCode v))
  let rest := tuple (base.constraints.map LengthAtom.code)
  let coeffCode := (List.ofFn (fun i => intCode (coefficients f ts i))).flatten
  change Primrec (fun e : Nat =>
    (codeNat 2 ++ codeNat base.varCount) ++ (pack eqCode ++
      (pack (([true] ++ intCode e) ++ coeffCode) ++ rest)))
  exact Primrec.list_append.comp (Primrec.const _)
    (Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_append.comp (primrec_pack.comp (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const _) primrec_natIntCode) (Primrec.const _)))
        (Primrec.const _)))

end QiaoshuLi.AtlasBridge

end

-- Source module Hilbert10.PolynomialCode
section
set_option autoImplicit true

namespace Hilbert10

/-- The exponent vector of a monomial: the `i`-th entry is the exponent of variable `i`. -/
abbrev MonomialCode := List ℕ

/-- A permissive sparse encoding of a multivariate integer polynomial as a list of
`(coefficient, exponent vector)` pairs. -/
structure PolynomialCode where
  /-- The terms of the polynomial, as `(coefficient, exponent vector)` pairs. -/
  terms : List (ℤ × MonomialCode)

namespace PolynomialCode

/-- The value of a monomial at an assignment, by structural recursion on the exponent
vector and the assignment in parallel. Variables past the end of the assignment are taken
to be `0`; note `(0 : ℤ) ^ 0 = 1`, so a zero exponent is harmless there. -/
def evalMonomial : MonomialCode → List ℕ → ℤ
  | [], _ => 1
  | e :: es, [] => (0 : ℤ) ^ e * evalMonomial es []
  | e :: es, v :: vs => (v : ℤ) ^ e * evalMonomial es vs

/-- The value of an encoded polynomial at an assignment. -/
def eval (p : PolynomialCode) (x : List ℕ) : ℤ :=
  (p.terms.map fun t => t.1 * evalMonomial t.2 x).sum

/-- A presentation upper bound on the number of variables: the maximum exponent-vector
length. Trailing zero exponents inflate it, which is harmless — see the module docstring. -/
def arity (p : PolynomialCode) : ℕ :=
  (p.terms.map fun t => t.2.length).foldr max 0

@[simp] theorem evalMonomial_nil (x : List ℕ) : evalMonomial [] x = 1 := rfl

@[simp] theorem eval_mk_nil (x : List ℕ) : eval ⟨[]⟩ x = 0 := rfl

theorem evalMonomial_append_of_length_le {e : MonomialCode} {x : List ℕ} (h : e.length ≤ x.length)
    (y : List ℕ) : evalMonomial e (x ++ y) = evalMonomial e x := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp at h
    | cons v vs =>
      simp only [List.cons_append, evalMonomial]
      rw [ih (by simpa using h)]

theorem length_le_foldr_max {l : List (ℤ × MonomialCode)} {t : ℤ × MonomialCode} (ht : t ∈ l) :
    t.2.length ≤ (l.map fun s => s.2.length).foldr max 0 := by
  induction l with
  | nil => cases ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with rfl | hts
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hts) (Nat.le_max_right _ _)

theorem length_le_arity {p : PolynomialCode} {t : ℤ × MonomialCode} (ht : t ∈ p.terms) :
    t.2.length ≤ p.arity :=
  length_le_foldr_max ht

theorem eval_append_of_arity_le {p : PolynomialCode} {x : List ℕ} (h : p.arity ≤ x.length)
    (y : List ℕ) : p.eval (x ++ y) = p.eval x := by
  simp only [eval]
  congr 1
  exact List.map_congr_left fun t ht => by
    rw [evalMonomial_append_of_length_le (Nat.le_trans (length_le_arity ht) h)]

end PolynomialCode

end Hilbert10

end

-- Source module H10Adapter
section
set_option autoImplicit true

namespace LengthUD.H10Bridge

open Hilbert10

private def powExpr {X : Type} (x : NatPoly X) : ℕ → NatPoly X
  | 0 => .const 1
  | n+1 => .mul (powExpr x n) x

private theorem evalPow {X : Type} (f : X → ℕ) (p : NatPoly X) (e : ℕ) :
    (powExpr p e).eval f=(p.eval f)^e := by
  induction e with
  | zero => simp [powExpr,NatPoly.eval]
  | succ n ih => simp [powExpr,NatPoly.eval,ih,pow_succ]

private def mono {X : Type} : List ℕ → List (NatPoly X) → NatPoly X
  | [],_ => .const 1
  | e::es,[] => .mul (powExpr (.const 0) e) (mono es [])
  | e::es,x::xs => .mul (powExpr x e) (mono es xs)

private theorem evalMono {X : Type} (f : X → ℕ) (es : List ℕ) (xs : List (NatPoly X)) :
    ((mono es xs).eval f : ℤ)=PolynomialCode.evalMonomial es (xs.map (NatPoly.eval f)) := by
  induction es generalizing xs with
  | nil => simp [mono,NatPoly.eval]
  | cons e es ih =>
    cases xs with
    | nil => simp [mono,NatPoly.eval,evalPow,ih,PolynomialCode.evalMonomial]
    | cons x xs => simp [mono,NatPoly.eval,evalPow,ih,PolynomialCode.evalMonomial]

private def splitTerms {X : Type} (xs : List (NatPoly X)) :
    List (ℤ × MonomialCode) → NatPoly X × NatPoly X
  | [] => (.const 0,.const 0)
  | (coeff,exp)::ts =>
    let rest := splitTerms xs ts
    let value := mono exp xs
    (.add (.mul (.const coeff.toNat) value) rest.1,
     .add (.mul (.const (-coeff).toNat) value) rest.2)

private theorem splitValue {X : Type} (f : X → ℕ) (xs : List (NatPoly X))
    (ts : List (ℤ × MonomialCode)) :
    (PolynomialCode.mk ts).eval (xs.map (NatPoly.eval f))=
      ((splitTerms xs ts).1.eval f:ℤ)-((splitTerms xs ts).2.eval f:ℤ) := by
  induction ts with
  | nil => simp [splitTerms,NatPoly.eval,PolynomialCode.eval]
  | cons z ts ih =>
    obtain ⟨a,e⟩ := z
    change a*PolynomialCode.evalMonomial e (xs.map (NatPoly.eval f))+
      (PolynomialCode.mk ts).eval (xs.map (NatPoly.eval f))=_
    rw [ih,←evalMono f]
    simp only [splitTerms,NatPoly.eval,Nat.cast_add,Nat.cast_mul]
    have hc : a=(a.toNat:ℤ)-((-a).toNat:ℤ) := by omega
    linear_combination ((mono e xs).eval f:ℤ)*hc

private def port (k : ℕ) := Fin.castAdd k (0 : Fin 2)

private def output (k : ℕ) := Fin.castAdd k (1 : Fin 2)

/-- The external input occupies one slot, followed by an existential machine output and the
fixed finite tuple of Diophantine witnesses. The simulated machine's tape input is zero. -/
private def slots (k : ℕ) : List (NatPoly (Fin (2+k))) :=
  [.var (port k),.const 0,.var (output k)] ++
    List.ofFn fun j : Fin k => .var (Fin.natAdd 2 j)

private theorem slotValues (k : ℕ) (f : Fin (2+k) → ℕ) :
    (slots k).map (NatPoly.eval f) =
     [f (port k),0,f (output k)] ++ List.ofFn (fun j : Fin k => f (Fin.natAdd 2 j)) := by
  simp [slots,List.map_ofFn,Function.comp_def,NatPoly.eval]

def codedFormula (k : ℕ) (Q : PolynomialCode) : ConeFormula (Fin (2+k)) :=
  let pq := splitTerms (slots k) Q.terms
  compileNatEquation pq.1 pq.2

def programPort (k : ℕ) : Fin (2+k) := port k

theorem codedFormula_nonnegative (k : ℕ) (Q : PolynomialCode) (eta : Fin (2+k) → ℤ)
    (h : ConeFormula.Holds eta (codedFormula k Q)) : ∀i, 0 ≤ eta i :=
  ((holds_compileNatEquation _ _ _).mp h).1

theorem codedFormula_iff (k : ℕ) (Q : PolynomialCode) (e : ℕ) :
    (∃ eta : Fin (2+k) → ℤ, eta (programPort k)=(e:ℤ) ∧
       ConeFormula.Holds eta (codedFormula k Q)) ↔
    ∃ (y : ℕ) (w : Fin k → ℕ), Q.eval ([e,0,y] ++ List.ofFn w)=0 := by
  let pq := splitTerms (slots k) Q.terms
  have poly (f : Fin (2+k) → ℕ) :
      Q.eval ([f (port k),0,f (output k)] ++ List.ofFn (fun j : Fin k => f (Fin.natAdd 2 j)))=0 ↔
      pq.1.eval f=pq.2.eval f := by
    rw [←slotValues k f]
    have h := splitValue f (slots k) Q.terms
    change Q.eval ((slots k).map (NatPoly.eval f))=(pq.1.eval f:ℤ)-(pq.2.eval f:ℤ) at h
    omega
  constructor
  · rintro ⟨eta,he,h⟩
    let f := fun j : Fin (2+k) => (eta j).toNat
    obtain ⟨nn,hpq⟩ := (holds_compileNatEquation pq.1 pq.2 eta).mp h
    have pr : f (port k)=e := by
      change (eta (programPort k)).toNat=e
      rw [he]
      simp
    refine ⟨f (output k),fun j => f (Fin.natAdd 2 j),?_⟩
    simpa [pr] using (poly f).mpr hpq
  · rintro ⟨y,w,h⟩
    let f : Fin (2+k) → ℕ := Fin.addCases ![e,y] w
    have fp : f (port k)=e := by simp [f,port]
    have fo : f (output k)=y := by simp [f,output]
    have fw (i : Fin k) : f (Fin.natAdd 2 i)=w i := by simp [f]
    have hpq := (poly f).mp (by simpa only [fp,fo,fw] using h)
    let eta := fun j : Fin (2+k) => (f j:ℤ)
    refine ⟨eta,by change (f (port k):ℤ)=_; rw [fp],?_⟩
    apply (holds_compileNatEquation pq.1 pq.2 eta).mpr
    exact ⟨fun _ => Int.natCast_nonneg _,by simpa [eta] using hpq⟩

end LengthUD.H10Bridge

end

-- Source module H10RawPorts
section
set_option autoImplicit true

namespace LengthUD.H10Bridge

open Assembly

private def parameterPrefix (n : ℕ) : List (Token (Fin n)) := (List.finRange n).map Token.var

private theorem varsPrefix (n : ℕ) : wordVars (parameterPrefix n)=List.finRange n := by
  simp [parameterPrefix,wordVars,List.filterMap_map]

/-- Expose every nonnegative input of a model as the length of a word occurring once on
each side of the same binary equation. Both sides begin with the identical variable list. -/
def materialize {n : ℕ} (m : Model (Fin n)) : Model Empty where
  V := Fin n ⊕ m.V
  decEq := by letI := m.decEq; infer_instance
  lhs := rename Sum.inl (parameterPrefix n) ++ rename Sum.inr m.lhs
  rhs := rename Sum.inl (parameterPrefix n) ++ rename Sum.inr m.rhs
  guard := m.guard.rename Sum.inr
  perm := (List.Perm.refl _).append (m.perm.map _)
  nodup := by
    simp only [wordVars_append,wordVars_rename,varsPrefix]
    apply sum_nodup
    · exact List.nodup_finRange n
    · exact m.nodup
  covers := by
    intro v
    simp only [wordVars_append,wordVars_rename,varsPrefix,List.mem_append]
    cases v with
    | inl i => exact Or.inl (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    | inr i => exact Or.inr (List.mem_map.mpr ⟨i,m.covers i,rfl⟩)

private theorem materialized_realizes {n : ℕ} (m : Model (Fin n))
    (rho : Fin n ⊕ m.V → Word) :
    (materialize m).Realizes Empty.elim rho ↔
      m.Realizes (fun i => (rho (.inl i)).length) (rho ∘ Sum.inr) := by
  have he : (materialize m).valuation Empty.elim rho ∘ Sum.inr =
      m.valuation (fun i => (rho (.inl i)).length) (rho ∘ Sum.inr) := by
    funext z
    cases z <;> rfl
  simp only [Model.Realizes,materialize,eval_append,eval_rename,Presburger.holds_rename]
  change (_ ++ _ = _ ++ _ ∧ m.guard.Holds ((materialize m).valuation Empty.elim rho ∘ Sum.inr)) ↔ _
  rw [he,List.append_cancel_left_eq]
  exact Iff.rfl

/-- One coordinate of the complete word-length solution set, after the fixed ordinary
length guard. The input is a natural number, so computability has its usual Mathlib meaning. -/
def markedSolvable (t : Target) (j k : ℕ) : Prop :=
  ∃ rho : ℕ → Word, (rho j).length=k ∧ evalWord rho t.lhs=evalWord rho t.rhs ∧
    t.guard.Holds (fun i => (rho i).length)

private theorem encodedPoint (m : Model Empty) (rho : ℕ → Word) :
    (evalWord rho (Target.encode m).lhs=evalWord rho (Target.encode m).rhs ∧
       (Target.encode m).guard.Holds (fun i => (rho i).length)) ↔
      m.Realizes Empty.elim (rho ∘ m.name) := by
  have he : (fun i => ((rho i).length : ℤ)) ∘ Sum.elim Empty.elim m.name =
      m.valuation Empty.elim (rho ∘ m.name) := by
    funext z
    cases z with
    | inl e => exact e.elim
    | inr _ => rfl
  simp only [Model.Realizes,Target.encode,eval_rename,RawPA.encode_correct,he]

private theorem encodedMarked (m : Model Empty) (v : m.V) (k : ℕ) :
    markedSolvable (Target.encode m) (m.name v) k ↔
      ∃ rho : m.V → Word, (rho v).length=k ∧ m.Realizes Empty.elim rho := by
  constructor
  · rintro ⟨rho,hl,hw⟩
    exact ⟨rho ∘ m.name,hl,(encodedPoint m _).mp hw⟩
  · rintro ⟨rho,hl,hw⟩
    have point := congrFun (m.extend_name rho) v
    refine ⟨m.extend rho,?_,(encodedPoint m _).mpr ?_⟩
    · exact (congrArg List.length point).trans hl
    · simpa only [m.extend_name] using hw

theorem materializedMarked {n : ℕ} (m : Model (Fin n)) (i : Fin n) (k : ℕ) :
    markedSolvable (Target.encode (materialize m)) ((materialize m).name (.inl i)) k ↔
      ∃ eta : Fin n → ℤ, eta i=(k:ℤ) ∧ (∀ j,0 ≤ eta j) ∧ m.Sat eta := by
  apply (encodedMarked (materialize m) (Sum.inl i) k).trans
  constructor
  · rintro ⟨rho,hl,hw⟩
    refine ⟨fun j => (rho (.inl j)).length,by change ((rho (.inl i)).length:ℤ)=(k:ℤ); exact_mod_cast hl,
      fun _ => Int.natCast_nonneg _,rho ∘ Sum.inr,(materialized_realizes _ _).mp hw⟩
  · rintro ⟨eta,hi,nn,rho,hw⟩
    let sigma : Fin n ⊕ m.V → Word := Sum.elim (fun j => List.replicate (eta j).toNat false) rho
    have hl (j : Fin n) : ((sigma (.inl j)).length:ℤ)=eta j := by
      simp [sigma,Int.toNat_of_nonneg (nn j)]
    have env : (fun j => ((sigma (.inl j)).length:ℤ))=eta := funext hl
    refine ⟨sigma,by have hh := (hl i).trans hi; exact_mod_cast hh,
      (materialized_realizes _ _).mpr ?_⟩
    have agreement : sigma ∘ Sum.inr=rho := funext (fun _ => rfl)
    rw [env,agreement]
    exact hw

end LengthUD.H10Bridge

end

-- Source module Hilbert10.Internal.RegisterMachine
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- An instruction over `k` registers.

`inc r j` increments register `r` and jumps to `j`. `dec r jpos jzero` jumps to `jzero` leaving
the registers alone if register `r` is zero, and otherwise decrements it and jumps to `jpos`. -/
inductive Instr (k : ℕ) where
  | inc (r : Fin k) (j : ℕ)
  | dec (r : Fin k) (jpos jzero : ℕ)
  deriving DecidableEq, Repr

/-- A program is a list of instructions; the program counter indexes into it. -/
abbrev Program (k : ℕ) := List (Instr k)

/-- A configuration: a program counter and a register file. -/
structure Config (k : ℕ) where
  /-- The program counter. Out of range means halted. -/
  pc : ℕ
  /-- The contents of the registers. -/
  regs : Fin k → ℕ

/-- The configuration reached by executing `i` on the register file `regs`. -/
def Instr.exec (i : Instr k) (regs : Fin k → ℕ) : Config k :=
  match i with
  | .inc r j => ⟨j, Function.update regs r (regs r + 1)⟩
  | .dec r jpos jzero =>
      if regs r = 0 then ⟨jzero, regs⟩ else ⟨jpos, Function.update regs r (regs r - 1)⟩

/-- One step of `P`. A configuration whose program counter is out of range steps to itself. -/
def step (P : Program k) (c : Config k) : Config k :=
  match P[c.pc]? with
  | none => c
  | some i => i.exec c.regs

/-- `c` is halted for `P` when its program counter is out of range. -/
def Halted (P : Program k) (c : Config k) : Prop := P.length ≤ c.pc

instance (P : Program k) (c : Config k) : Decidable (Halted P c) := Nat.decLe _ _

theorem halted_iff_getElem?_eq_none {P : Program k} {c : Config k} :
    Halted P c ↔ P[c.pc]? = none :=
  List.getElem?_eq_none_iff.symm

@[simp] theorem step_of_halted {P : Program k} {c : Config k} (h : Halted P c) : step P c = c := by
  simp [step, halted_iff_getElem?_eq_none.mp h]

theorem step_of_getElem? {P : Program k} {c : Config k} {i : Instr k} (h : P[c.pc]? = some i) :
    step P c = i.exec c.regs := by
  simp [step, h]

/-- `run P c n` is the configuration after `n` steps of `P` from `c`. -/
def run (P : Program k) (c : Config k) (n : ℕ) : Config k := (step P)^[n] c

@[simp] theorem run_zero (P : Program k) (c : Config k) : run P c 0 = c := rfl

theorem run_succ (P : Program k) (c : Config k) (n : ℕ) :
    run P c (n + 1) = step P (run P c n) :=
  Function.iterate_succ_apply' _ _ _

theorem run_succ' (P : Program k) (c : Config k) (n : ℕ) :
    run P c (n + 1) = run P (step P c) n :=
  Function.iterate_succ_apply _ _ _

theorem run_add (P : Program k) (c : Config k) (m n : ℕ) :
    run P c (m + n) = run P (run P c m) n := by
  simp [run, Nat.add_comm m n, Function.iterate_add_apply]

/-- Halting is stable: once out of range, the program counter stays out of range. -/
theorem run_of_halted {P : Program k} {c : Config k} {n : ℕ} (h : Halted P (run P c n)) (m : ℕ) :
    run P c (n + m) = run P c n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, run_succ, ih, step_of_halted h]

theorem halted_run_of_le {P : Program k} {c : Config k} {n m : ℕ} (h : Halted P (run P c n))
    (hnm : n ≤ m) : Halted P (run P c m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_of_halted h]
  exact h

/-- `P` halts from `c` when some run reaches an out-of-range program counter. -/
def Halts (P : Program k) (c : Config k) : Prop := ∃ n, Halted P (run P c n)

theorem halts_iff_step {P : Program k} {c : Config k} :
    Halts P c ↔ Halted P c ∨ Halts P (step P c) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr ⟨n, by rwa [← run_succ']⟩
  · rintro (h | ⟨n, hn⟩)
    · exact ⟨0, h⟩
    · exact ⟨n + 1, by rwa [run_succ']⟩

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.RegisterMachineComp
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k k' k'' : ℕ}

/-- Rename the register an instruction touches. Jump targets are untouched. -/
def Instr.renameRegs (σ : Fin k → Fin k') : Instr k → Instr k'
  | .inc r j => .inc (σ r) j
  | .dec r jpos jzero => .dec (σ r) jpos jzero

/-- Rename every register of a program. -/
def renameRegs (σ : Fin k → Fin k') (P : Program k) : Program k' :=
  P.map (Instr.renameRegs σ)

@[simp] theorem Instr.renameRegs_id (i : Instr k) : i.renameRegs id = i := by
  cases i <;> rfl

@[simp] theorem Instr.renameRegs_comp (σ : Fin k → Fin k') (τ : Fin k' → Fin k'') (i : Instr k) :
    (i.renameRegs σ).renameRegs τ = i.renameRegs (τ ∘ σ) := by
  cases i <;> rfl

@[simp] theorem renameRegs_id (P : Program k) : renameRegs id P = P := by
  have : Instr.renameRegs (k := k) id = id := funext fun i => i.renameRegs_id
  simp [renameRegs, this]

@[simp] theorem renameRegs_comp (σ : Fin k → Fin k') (τ : Fin k' → Fin k'') (P : Program k) :
    renameRegs τ (renameRegs σ P) = renameRegs (τ ∘ σ) P := by
  simp [renameRegs, List.map_map, Function.comp_def]

@[simp] theorem length_renameRegs (σ : Fin k → Fin k') (P : Program k) :
    (renameRegs σ P).length = P.length :=
  List.length_map _

theorem getElem?_renameRegs (σ : Fin k → Fin k') (P : Program k) (n : ℕ) :
    (renameRegs σ P)[n]? = P[n]?.map (Instr.renameRegs σ) :=
  List.getElem?_map

/-- `c'` is `c` placed in a larger register file along `σ`: same program counter, and every
renamed register holds what the original did. Registers outside the image of `σ` are
unconstrained — that is the point, since they belong to the other machine. -/
structure Renamed (σ : Fin k → Fin k') (c : Config k) (c' : Config k') : Prop where
  /-- The program counters agree. -/
  pc : c'.pc = c.pc
  /-- Each renamed register holds the original's contents. -/
  regs : ∀ i, c'.regs (σ i) = c.regs i

theorem Renamed.exec {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {c : Config k}
    {c' : Config k'} (h : Renamed σ c c') (i : Instr k) :
    Renamed σ (i.exec c.regs) ((i.renameRegs σ).exec c'.regs) := by
  have key : ∀ (r m : Fin k) (v : ℕ),
      Function.update c'.regs (σ r) v (σ m) = Function.update c.regs r v m := by
    intro r m v
    by_cases hm : m = r
    · subst hm; simp
    · rw [Function.update_of_ne (fun hc => hm (hσ hc)), Function.update_of_ne hm, h.regs]
  cases i with
  | inc r j =>
    refine ⟨rfl, fun m => ?_⟩
    change Function.update c'.regs (σ r) (c'.regs (σ r) + 1) (σ m)
      = Function.update c.regs r (c.regs r + 1) m
    rw [h.regs r]
    exact key r m _
  | dec r jpos jzero =>
    have hr : c'.regs (σ r) = c.regs r := h.regs r
    simp only [Instr.renameRegs, Instr.exec, hr]
    split
    · exact ⟨rfl, h.regs⟩
    · exact ⟨rfl, fun m => key r m _⟩

theorem Renamed.halted_iff {σ : Fin k → Fin k'} {P : Program k} {c : Config k} {c' : Config k'}
    (h : Renamed σ c c') : Halted (renameRegs σ P) c' ↔ Halted P c := by
  simp [Halted, h.pc]

theorem Renamed.step {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') :
    Renamed σ (RegisterMachine.step P c) (RegisterMachine.step (renameRegs σ P) c') := by
  cases hp : P[c.pc]? with
  | none =>
    have hc : Halted P c := halted_iff_getElem?_eq_none.mpr hp
    rw [step_of_halted hc, step_of_halted (h.halted_iff.mpr hc)]
    exact h
  | some i =>
    have hp' : (renameRegs σ P)[c'.pc]? = some (i.renameRegs σ) := by
      rw [getElem?_renameRegs, h.pc, hp]; rfl
    rw [step_of_getElem? hp, step_of_getElem? hp']
    exact h.exec hσ i

theorem Renamed.run {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') (n : ℕ) :
    Renamed σ (RegisterMachine.run P c n) (RegisterMachine.run (renameRegs σ P) c' n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [run_succ, run_succ]; exact ih.step hσ

/-- Renaming does not touch registers outside the image of `σ`. -/
theorem Instr.regs_exec_renameRegs_of_ne {σ : Fin k → Fin k'} {r : Fin k'} (hr : ∀ i, r ≠ σ i)
    (i : Instr k) (regs : Fin k' → ℕ) : ((i.renameRegs σ).exec regs).regs r = regs r := by
  cases i with
  | inc s j => exact Function.update_of_ne (hr s) _ _
  | dec s jpos jzero =>
    by_cases h : regs (σ s) = 0 <;>
      simp [Instr.renameRegs, Instr.exec, h, Function.update_of_ne (hr s)]

theorem regs_run_renameRegs_of_ne {σ : Fin k → Fin k'} {P : Program k} {c' : Config k'}
    {r : Fin k'} (hr : ∀ i, r ≠ σ i) (n : ℕ) :
    (RegisterMachine.run (renameRegs σ P) c' n).regs r = c'.regs r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ]
    cases hp : (renameRegs σ P)[(RegisterMachine.run (renameRegs σ P) c' n).pc]? with
    | none => rw [step_of_halted (halted_iff_getElem?_eq_none.mpr hp)]; exact ih
    | some i =>
      rw [step_of_getElem? hp, getElem?_renameRegs] at *
      obtain ⟨i0, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [Instr.regs_exec_renameRegs_of_ne hr]
      exact ih

/-- **Execution equivariance.** Renaming registers along an injection does not change whether a
machine halts. -/
theorem halts_renameRegs_iff {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') :
    Halts (renameRegs σ P) c' ↔ Halts P c :=
  exists_congr fun n => (h.run hσ n).halted_iff

/-- Add `d` to every jump target of an instruction. -/
def Instr.shiftJumps (d : ℕ) : Instr k → Instr k
  | .inc r j => .inc r (j + d)
  | .dec r jpos jzero => .dec r (jpos + d) (jzero + d)

/-- Add `d` to every jump target of a program. -/
def shiftJumps (d : ℕ) (P : Program k) : Program k := P.map (Instr.shiftJumps d)

@[simp] theorem length_shiftJumps (d : ℕ) (P : Program k) : (shiftJumps d P).length = P.length :=
  List.length_map _

theorem getElem?_shiftJumps (d : ℕ) (P : Program k) (n : ℕ) :
    (shiftJumps d P)[n]? = P[n]?.map (Instr.shiftJumps d) :=
  List.getElem?_map

theorem Instr.exec_shiftJumps (d : ℕ) (i : Instr k) (regs : Fin k → ℕ) :
    (i.shiftJumps d).exec regs = ⟨(i.exec regs).pc + d, (i.exec regs).regs⟩ := by
  cases i with
  | inc r j => rfl
  | dec r jpos jzero => by_cases h : regs r = 0 <;> simp [Instr.shiftJumps, Instr.exec, h]

/-- Inside a longer program, a step taken strictly within the prefix is a step of the prefix. -/
theorem step_append_of_lt {P R : Program k} {c : Config k} (h : c.pc < P.length) :
    step (P ++ R) c = step P c := by
  rw [step, step, List.getElem?_append_left h]

/-- A run that never leaves the prefix is unchanged by appending to it. -/
theorem run_append_of_lt {P R : Program k} {c : Config k} {n : ℕ}
    (h : ∀ m < n, (run P c m).pc < P.length) : run (P ++ R) c n = run P c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
    rw [run_succ, run_succ, hstep, step_append_of_lt (h n (Nat.lt_succ_self n))]

/-- One step of the relocated suffix, seen from inside the concatenation. -/
theorem step_append_shiftJumps (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    step (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ =
      ⟨(step Q ⟨p, regs⟩).pc + P.length, (step Q ⟨p, regs⟩).regs⟩ := by
  rw [step, step, List.getElem?_append_right (Nat.le_add_left _ _)]
  simp only [Nat.add_sub_cancel, getElem?_shiftJumps]
  cases hp : Q[p]? with
  | none => simp
  | some i => simp [Instr.exec_shiftJumps]

/-- **Sequencing.** Once control reaches the relocated suffix, it runs as `Q` does, with every
program counter offset by `P.length`. -/
theorem run_append_shiftJumps (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) (n : ℕ) :
    run (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ n =
      ⟨(run Q ⟨p, regs⟩ n).pc + P.length, (run Q ⟨p, regs⟩ n).regs⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_append_shiftJumps]

theorem halted_append_shiftJumps_iff (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    Halted (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ ↔ Halted Q ⟨p, regs⟩ := by
  simp only [Halted, List.length_append, length_shiftJumps]
  omega

/-- The suffix halts inside the concatenation exactly when it halts on its own. -/
theorem halts_append_shiftJumps_iff (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    Halts (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ ↔ Halts Q ⟨p, regs⟩ :=
  exists_congr fun n => by
    rw [run_append_shiftJumps]
    exact halted_append_shiftJumps_iff P Q _ _

/-- **Composition.** If `P` exits at exactly `P.length` after `n` steps without leaving itself
first, then the concatenation halts iff `Q` halts from the register file `P` produced.

The two hypotheses are what each constructor case in #40–#43 must supply about the program it
builds; they are deliberately not packaged as a well-formedness predicate. -/
theorem halts_append_of_exits {P Q : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ m < n, (run P c m).pc < P.length) (hexit : (run P c n).pc = P.length) :
    Halts (P ++ shiftJumps P.length Q) c ↔ Halts Q ⟨0, (run P c n).regs⟩ := by
  have hn : run (P ++ shiftJumps P.length Q) c n = ⟨0 + P.length, (run P c n).regs⟩ := by
    rw [run_append_of_lt hin, Nat.zero_add, ← hexit]
  constructor
  · rintro ⟨m, hm⟩
    refine (halts_append_shiftJumps_iff P Q 0 _).mp ⟨m, ?_⟩
    rw [← hn, ← run_add]
    exact halted_run_of_le hm (Nat.le_add_left m n)
  · intro hq
    obtain ⟨m, hm⟩ := (halts_append_shiftJumps_iff P Q 0 _).mpr hq
    exact ⟨n + m, by rw [run_add, hn]; exact hm⟩

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.RegisterMachineRealises
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- `P` transforms the register file by `F`: from program counter `0` it stays inside itself,
exits at exactly `P.length`, and leaves `F regs`.

The exit position matters as much as the fact of halting. A program that jumps past its own end
would still halt, but concatenating it would drop control into the middle of whatever follows. -/
def Realises (P : Program k) (F : (Fin k → ℕ) → Fin k → ℕ) : Prop :=
  ∀ regs : Fin k → ℕ, ∃ n,
    (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
      run P ⟨0, regs⟩ n = ⟨P.length, F regs⟩

theorem Realises.congr {P : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ} (h : Realises P F)
    (hFG : ∀ regs, F regs = G regs) : Realises P G := by
  intro regs
  obtain ⟨n, hin, hex⟩ := h regs
  exact ⟨n, hin, by rw [hex, hFG]⟩

theorem length_append_shiftJumps (P Q : Program k) :
    (P ++ shiftJumps P.length Q).length = P.length + Q.length := by simp

/-- Once the prefix has exited into the join, the rest of the concatenation's run is `Q`'s,
offset by `P.length`. -/
theorem run_join {P Q : Program k} {regs mid : Fin k → ℕ} {nP : ℕ}
    (hPin : ∀ m < nP, (run P ⟨0, regs⟩ m).pc < P.length)
    (hPex : run P ⟨0, regs⟩ nP = ⟨P.length, mid⟩) (j : ℕ) :
    run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ (nP + j) =
      ⟨(run Q ⟨0, mid⟩ j).pc + P.length, (run Q ⟨0, mid⟩ j).regs⟩ := by
  have hmid : run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ nP = ⟨0 + P.length, mid⟩ := by
    rw [run_append_of_lt hPin, hPex, Nat.zero_add]
  rw [run_add, hmid, run_append_shiftJumps]

/-- Two exact exits splice into one. Shared by the total and partial sequencing lemmas, which
differ only in where the two halves' data comes from. -/
theorem join_exit {P Q : Program k} {regs mid out : Fin k → ℕ} {nP nQ : ℕ}
    (hPin : ∀ m < nP, (run P ⟨0, regs⟩ m).pc < P.length)
    (hPex : run P ⟨0, regs⟩ nP = ⟨P.length, mid⟩)
    (hQin : ∀ m < nQ, (run Q ⟨0, mid⟩ m).pc < Q.length)
    (hQex : run Q ⟨0, mid⟩ nQ = ⟨Q.length, out⟩) :
    (∀ m < nP + nQ, (run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ m).pc <
        (P ++ shiftJumps P.length Q).length) ∧
      run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ (nP + nQ) =
        ⟨(P ++ shiftJumps P.length Q).length, out⟩ := by
  have hlen := length_append_shiftJumps P Q
  refine ⟨fun m hm => ?_, ?_⟩
  · by_cases hmP : m < nP
    · rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj hmP)]
      exact Nat.lt_of_lt_of_le (hPin m hmP) (hlen ▸ Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hmP)
      have hj := hQin j (by omega)
      rw [run_join hPin hPex j, hlen]
      -- the goal projects out of a `Config` literal, which `omega` treats as an opaque atom
      exact show (run Q ⟨0, mid⟩ j).pc + P.length < P.length + Q.length by omega
  · rw [run_join hPin hPex nQ, hQex, hlen]
    simp [Nat.add_comm]

/-- **Two in-range segments of one program compose.** Both loops in #51 chain segments this way:
the counted loop over its turns, and the terminating enumeration within a single turn. -/
theorem run_segment_trans {P : Program k} {c d e : Config k} {n₁ n₂ : ℕ}
    (h1in : ∀ m < n₁, (run P c m).pc < P.length) (h1ex : run P c n₁ = d)
    (h2in : ∀ m < n₂, (run P d m).pc < P.length) (h2ex : run P d n₂ = e) :
    (∀ m < n₁ + n₂, (run P c m).pc < P.length) ∧ run P c (n₁ + n₂) = e := by
  refine ⟨fun m hm => ?_, ?_⟩
  · by_cases hms : m < n₁
    · exact h1in m hms
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hms)
      rw [run_add, h1ex]
      exact h2in j (by omega)
  · rw [run_add, h1ex, h2ex]

/-- **A relocated segment with programs on both sides.** `run_append_shiftJumps` covers a
relocated suffix; a loop body has an instruction after it as well.

Validated by both loop shapes in #51: the counted loop of `unpair` and the
terminating-enumeration loop of `pair`. -/
theorem run_middle {A B C : Program k} {regs : Fin k → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run B ⟨0, regs⟩ m).pc < B.length) (m : ℕ) (hm : m ≤ n) :
    run (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩ m =
      ⟨(run B ⟨0, regs⟩ m).pc + A.length, (run B ⟨0, regs⟩ m).regs⟩ := by
  have hpre : ∀ j < m, (run (A ++ shiftJumps A.length B) ⟨0 + A.length, regs⟩ j).pc <
      (A ++ shiftJumps A.length B).length := by
    intro j hj
    rw [run_append_shiftJumps, length_append_shiftJumps]
    have hj' := hin j (by omega)
    exact show (run B ⟨0, regs⟩ j).pc + A.length < A.length + B.length by omega
  rw [run_append_of_lt hpre, run_append_shiftJumps]

/-- **Sequencing.** Composing realised machines needs no reasoning about program counters at
the call site. -/
theorem Realises.append {P Q : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ}
    (hP : Realises P F) (hQ : Realises Q G) :
    Realises (P ++ shiftJumps P.length Q) fun regs => G (F regs) := by
  intro regs
  obtain ⟨nP, hPin, hPex⟩ := hP regs
  obtain ⟨nQ, hQin, hQex⟩ := hQ (F regs)
  exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩

/-- **Exact exits are unique.** Execution is deterministic, so a run that stops exactly at
`P.length` without leaving the program first does so at one time and in one state. -/
theorem exit_unique {P : Program k} {c : Config k} {o₁ o₂ : Fin k → ℕ} {n₁ n₂ : ℕ}
    (h1in : ∀ m < n₁, (run P c m).pc < P.length) (h1ex : run P c n₁ = ⟨P.length, o₁⟩)
    (h2in : ∀ m < n₂, (run P c m).pc < P.length) (h2ex : run P c n₂ = ⟨P.length, o₂⟩) :
    n₁ = n₂ ∧ o₁ = o₂ := by
  have hn : n₁ = n₂ := by
    rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd (h2in n₁ h) (by rw [h1ex]; exact Nat.not_lt.mpr (Nat.le_refl _))
    · exact h
    · exact absurd (h1in n₂ h) (by rw [h2ex]; exact Nat.not_lt.mpr (Nat.le_refl _))
  subst hn
  exact ⟨rfl, congrArg Config.regs (h1ex.symm.trans h2ex)⟩

/-- `P` partially transforms the register file by `F`.

Both clauses are load-bearing. Every value of `F` is reached by an *exact* exit at `P.length`;
and conversely, whenever `P` halts at all, `F` is defined there.

The converse clause is what rules out halting by jumping past the end. Without it a machine
could satisfy the first clause vacuously on an input where `F` diverges and still stop, and
concatenating that machine would drop control into the middle of whatever follows. -/
def PartRealises (P : Program k) (F : (Fin k → ℕ) →. (Fin k → ℕ)) : Prop :=
  ∀ regs : Fin k → ℕ,
    (∀ out ∈ F regs, ∃ n, (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
        run P ⟨0, regs⟩ n = ⟨P.length, out⟩) ∧
      (Halts P ⟨0, regs⟩ → (F regs).Dom)

theorem PartRealises.exit {P : Program k} {F} (h : PartRealises P F) {regs out}
    (hout : out ∈ F regs) :
    ∃ n, (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
      run P ⟨0, regs⟩ n = ⟨P.length, out⟩ :=
  (h regs).1 out hout

theorem PartRealises.dom {P : Program k} {F} (h : PartRealises P F) {regs}
    (hh : Halts P ⟨0, regs⟩) : (F regs).Dom :=
  (h regs).2 hh

theorem PartRealises.congr {P : Program k} {F G : (Fin k → ℕ) →. (Fin k → ℕ)}
    (h : PartRealises P F) (hFG : ∀ regs, F regs = G regs) : PartRealises P G := by
  intro regs
  rw [← hFG]
  exact h regs

/-- A total machine is a partial one. -/
theorem Realises.toPartRealises {P : Program k} {F} (h : Realises P F) :
    PartRealises P fun regs => Part.some (F regs) := by
  refine fun regs => ⟨fun out hout => ?_, fun _ => trivial⟩
  have hEq : out = F regs := by simpa using hout
  subst hEq
  exact h regs

/-- If a concatenation halts then its prefix does: a run that never leaves `P` never leaves
`P ++ R` either. -/
theorem halts_prefix_of_halts_append {P R : Program k} {c : Config k} (h : Halts (P ++ R) c) :
    Halts P c := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run P c m).pc < P.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨N, hN⟩ := h
  rw [run_append_of_lt fun j _ => hlt j] at hN
  exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hlt N) (by simp)))

/-- **Width lifting for total machines.** The caller supplies the lifted transformation `G` and
says how it behaves on the image of `σ` and off it; nothing here chooses registers.

The partial companion `PartComputesUnary.renameRegs` cannot be derived from this and vice versa,
so both exist. -/
theorem Realises.renameRegs {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {F : (Fin k → ℕ) → Fin k → ℕ} {G : (Fin k' → ℕ) → Fin k' → ℕ}
    (h : Realises P F) (hon : ∀ regs i, G regs (σ i) = F (regs ∘ σ) i)
    (hoff : ∀ regs r, (∀ i, r ≠ σ i) → G regs r = regs r) :
    Realises (RegisterMachine.renameRegs σ P) G := by
  classical
  intro regs
  have hren : Renamed σ ⟨0, regs ∘ σ⟩ ⟨0, regs⟩ := ⟨rfl, fun _ => rfl⟩
  obtain ⟨n, hin, hex⟩ := h (regs ∘ σ)
  have hr := hren.run (P := P) hσ n
  have hexr : (run P ⟨0, regs ∘ σ⟩ n).regs = F (regs ∘ σ) := by rw [hex]
  refine ⟨n, fun m hm => ?_, ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).pc =
        (RegisterMachine.renameRegs σ P).length := by
      rw [hr.pc, hex, length_renameRegs]
    have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).regs = G regs := by
      funext r
      by_cases hrng : ∃ i, r = σ i
      · obtain ⟨i, rfl⟩ := hrng
        rw [hr.regs i, hexr, hon]
      · push Not at hrng
        rw [regs_run_renameRegs_of_ne hrng n, hoff regs r hrng]
    rw [← hpc, ← hregs]

/-- `F` applied inside the block along `σ`, with everything outside it untouched. -/
noncomputable def blockState {k' : ℕ} (σ : Fin k → Fin k')
    (F : (Fin k → ℕ) → Fin k → ℕ) (regs : Fin k' → ℕ) : Fin k' → ℕ :=
  Function.extend σ (F (regs ∘ σ)) regs

theorem blockState_apply {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    (F : (Fin k → ℕ) → Fin k → ℕ) (regs : Fin k' → ℕ) (i : Fin k) :
    blockState σ F regs (σ i) = F (regs ∘ σ) i :=
  hσ.extend_apply _ _ _

theorem blockState_of_not_mem {k' : ℕ} {σ : Fin k → Fin k'} (F : (Fin k → ℕ) → Fin k → ℕ)
    (regs : Fin k' → ℕ) {r : Fin k'} (hr : ∀ i, r ≠ σ i) : blockState σ F regs r = regs r :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hr i rfl)

theorem Realises.renameRegs_blockState {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {F : (Fin k → ℕ) → Fin k → ℕ} (h : Realises P F) :
    Realises (RegisterMachine.renameRegs σ P) (blockState σ F) :=
  h.renameRegs hσ (fun regs i => blockState_apply hσ F regs i)
    (fun regs _ hr => blockState_of_not_mem F regs hr)

/-- **Running a renamed machine from a matching state.** The run-level analogue of
`Realises.renameRegs_blockState`: it transports a single exact run rather than a `Realises`, which
is what a machine with more than one output register needs. -/
theorem run_renameRegs_of_exit {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {inRegs outRegs : Fin k → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run P ⟨0, inRegs⟩ m).pc < P.length)
    (hex : run P ⟨0, inRegs⟩ n = ⟨P.length, outRegs⟩)
    {regs : Fin k' → ℕ} (hreg : ∀ i, regs (σ i) = inRegs i) :
    (∀ m < n, (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ m).pc <
        (RegisterMachine.renameRegs σ P).length) ∧
      run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n =
        ⟨(RegisterMachine.renameRegs σ P).length, Function.extend σ outRegs regs⟩ := by
  classical
  have hcomp : regs ∘ σ = inRegs := funext hreg
  have hren : Renamed σ ⟨0, inRegs⟩ ⟨0, regs⟩ := ⟨rfl, fun i => congrFun hcomp i⟩
  have hexr : (run P ⟨0, inRegs⟩ n).regs = outRegs := by rw [hex]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).pc =
        (RegisterMachine.renameRegs σ P).length := by
      rw [(hren.run (P := P) hσ n).pc, hex, length_renameRegs]
    have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).regs =
        Function.extend σ outRegs regs := by
      funext r
      by_cases hrng : ∃ i, r = σ i
      · obtain ⟨i, rfl⟩ := hrng
        rw [(hren.run (P := P) hσ n).regs i, hexr, hσ.extend_apply]
      · push Not at hrng
        rw [regs_run_renameRegs_of_ne hrng n,
          Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hrng i rfl)]
    rw [← hpc, ← hregs]

/-- Increment register `r`. -/
def incr (r : Fin k) : Program k := [.inc r 1]

theorem realises_incr (r : Fin k) :
    Realises (incr r) fun regs => Function.update regs r (regs r + 1) := by
  intro regs
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [Nat.lt_one_iff.mp hm]
    exact Nat.zero_lt_one
  · rw [run_succ, run_zero, step_of_getElem? (i := .inc r 1) rfl]
    rfl

/-- Set register `r` to zero, by decrementing until it is. -/
def clear (r : Fin k) : Program k := [.dec r 0 1]

private theorem run_clear (r : Fin k) (regs : Fin k → ℕ) :
    ∀ j ≤ regs r, run (clear r) ⟨0, regs⟩ j = ⟨0, Function.update regs r (regs r - j)⟩ := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hlt : j < regs r := by omega
    rw [run_succ, ih (by omega), step_of_getElem? (i := .dec r 0 1) rfl]
    have hval : Function.update regs r (regs r - j) r = regs r - j := by simp
    simp only [Instr.exec, hval]
    rw [if_neg (by omega), Function.update_idem,
      show regs r - j - 1 = regs r - (j + 1) by omega]

theorem realises_clear (r : Fin k) :
    Realises (clear r) fun regs => Function.update regs r 0 := by
  intro regs
  refine ⟨regs r + 1, fun m hm => ?_, ?_⟩
  · rw [run_clear r regs m (by omega)]
    exact Nat.zero_lt_one
  · rw [run_succ, run_clear r regs _ (Nat.le_refl _), step_of_getElem? (i := .dec r 0 1) rfl]
    simp [Instr.exec, clear]

/-- `P` computes the unary function `f` in register `0`, leaving every other register alone. -/
def ComputesUnary (P : Program (k + 1)) (f : ℕ → ℕ) : Prop :=
  Realises P fun regs => Function.update regs 0 (f (regs 0))

/-- The machine for `Nat.Partrec.Code.zero`. -/
def zeroMachine (k : ℕ) : Program (k + 1) := clear 0

theorem computesUnary_zeroMachine : ComputesUnary (zeroMachine k) fun _ => 0 :=
  realises_clear 0

/-- The machine for `Nat.Partrec.Code.succ`. -/
def succMachine (k : ℕ) : Program (k + 1) := incr 0

theorem computesUnary_succMachine : ComputesUnary (succMachine k) fun n => n + 1 :=
  realises_incr 0

/-- `P` computes the unary partial function `f` in register `0`, leaving every other register
alone wherever it converges. -/
def PartComputesUnary (P : Program (k + 1)) (f : ℕ →. ℕ) : Prop :=
  PartRealises P fun regs => (f (regs 0)).map fun y => Function.update regs 0 y

theorem ComputesUnary.toPart {P : Program (k + 1)} {f : ℕ → ℕ} (h : ComputesUnary P f) :
    PartComputesUnary P fun n => Part.some (f n) :=
  h.toPartRealises.congr fun regs => by simp

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.RegisterMachineMacros
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

theorem run_one (P : Program k) (c : Config k) : run P c 1 = step P c := rfl

theorem step_dec_pos {P : Program k} {r : Fin k} {a b p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.dec r a b)) (h : regs r ≠ 0) :
    step P ⟨p, regs⟩ = ⟨a, Function.update regs r (regs r - 1)⟩ := by
  rw [step_of_getElem? hp]
  simp [Instr.exec, h]

theorem step_dec_zero {P : Program k} {r : Fin k} {a b p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.dec r a b)) (h : regs r = 0) : step P ⟨p, regs⟩ = ⟨b, regs⟩ := by
  rw [step_of_getElem? hp]
  simp [Instr.exec, h]

theorem step_inc {P : Program k} {r : Fin k} {a p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.inc r a)) :
    step P ⟨p, regs⟩ = ⟨a, Function.update regs r (regs r + 1)⟩ := by
  rw [step_of_getElem? hp]
  rfl

/-- Sequential composition: `++` with the second program relocated. Named because the macros
below chain four of them and the raw form is unreadable at that length. -/
def seq (P Q : Program k) : Program k := P ++ shiftJumps P.length Q

@[simp] theorem length_seq (P Q : Program k) : (seq P Q).length = P.length + Q.length :=
  length_append_shiftJumps P Q

theorem Realises.seq {P Q : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ} (hP : Realises P F)
    (hQ : Realises Q G) : Realises (RegisterMachine.seq P Q) fun regs => G (F regs) :=
  hP.append hQ

/-- Add `r` into `s`, leaving `r` at zero. -/
def move (r s : Fin k) : Program k := [.dec r 1 2, .inc s 0]

/-- The register file after `j` turns of `move`'s loop. -/
private def moveState (r s : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = r then regs r - j else if i = s then regs s + j else regs i

/-- One turn of `move`'s loop, for an arbitrary register file. -/
private theorem run_move_body {r s : Fin k} (hrs : r ≠ s) (R : Fin k → ℕ) (hR : R r ≠ 0) :
    run (move r s) ⟨0, R⟩ 2 =
      ⟨0, fun i => if i = r then R r - 1 else if i = s then R s + 1 else R i⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
    step_dec_pos (P := move r s) (b := 2) rfl hR,
    step_inc (P := move r s) (p := 1) (a := 0) rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all

private theorem run_move {r s : Fin k} (hrs : r ≠ s) (regs : Fin k → ℕ) : ∀ j ≤ regs r,
    run (move r s) ⟨0, regs⟩ (2 * j) = ⟨0, moveState r s regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [moveState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hval : moveState r s regs j r = regs r - j := by simp [moveState]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, run_add, ih (by omega),
      run_move_body hrs _ (by rw [hval]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [moveState]
    split_ifs <;> simp_all <;> omega

private theorem pc_run_move {r s : Fin k} (hrs : r ≠ s) (regs : Fin k → ℕ) :
    ∀ m < 2 * regs r + 1, (run (move r s) ⟨0, regs⟩ m).pc < (move r s).length := by
  intro m hm
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
    ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
  have hval : moveState r s regs j r = regs r - j := by simp [moveState]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [Nat.add_zero, run_move hrs regs j (by omega)]
    simp [move]
  · rw [run_add, run_move hrs regs j (by omega), run_one,
      step_dec_pos (P := move r s) (b := 2) rfl (by rw [hval]; omega)]
    simp [move]

theorem realises_move {r s : Fin k} (hrs : r ≠ s) :
    Realises (move r s) fun regs i =>
      if i = r then 0 else if i = s then regs s + regs r else regs i := by
  intro regs
  refine ⟨2 * regs r + 1, pc_run_move hrs regs, ?_⟩
  have hval : moveState r s regs (regs r) r = 0 := by simp [moveState]
  rw [run_add, run_move hrs regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := move r s) (a := 1) rfl hval, show (move r s).length = 2 from rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [moveState]
  split_ifs <;> simp_all

/-- Add `r` into both `s` and `t`, leaving `r` at zero. -/
def moveTwo (r s t : Fin k) : Program k := [.dec r 1 3, .inc s 2, .inc t 0]

/-- The register file after `j` turns of `moveTwo`'s loop. -/
private def moveTwoState (r s t : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = r then regs r - j else if i = s then regs s + j
    else if i = t then regs t + j else regs i

/-- One turn of `moveTwo`'s loop, for an arbitrary register file. -/
private theorem run_moveTwo_body {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (R : Fin k → ℕ) (hR : R r ≠ 0) :
    run (moveTwo r s t) ⟨0, R⟩ 3 =
      ⟨0, fun i => if i = r then R r - 1 else if i = s then R s + 1
        else if i = t then R t + 1 else R i⟩ := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, run_add, run_add, run_one, run_one, run_one,
    step_dec_pos (P := moveTwo r s t) (b := 3) rfl hR,
    step_inc (P := moveTwo r s t) (p := 1) (a := 2) rfl,
    step_inc (P := moveTwo r s t) (p := 2) (a := 0) rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all

private theorem run_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (regs : Fin k → ℕ) : ∀ j ≤ regs r,
    run (moveTwo r s t) ⟨0, regs⟩ (3 * j) = ⟨0, moveTwoState r s t regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [moveTwoState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hval : moveTwoState r s t regs j r = regs r - j := by simp [moveTwoState]
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, run_add, ih (by omega),
      run_moveTwo_body hrs hrt hst _ (by rw [hval]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [moveTwoState]
    split_ifs <;> simp_all <;> omega

private theorem pc_run_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (regs : Fin k → ℕ) : ∀ m < 3 * regs r + 1,
    (run (moveTwo r s t) ⟨0, regs⟩ m).pc < (moveTwo r s t).length := by
  intro m hm
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 3 ∧ m = 3 * j + c :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by omega), by omega⟩
  have hjr : j ≤ regs r := by omega
  have hval : moveTwoState r s t regs j r = regs r - j := by simp [moveTwoState]
  -- `hstep` is only available once we know the loop has not already exited, which is exactly
  -- the case `c ≠ 0`: at `c = 0` the machine is sitting on the zero test.
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.add_zero, run_moveTwo hrs hrt hst regs j hjr]
    simp [moveTwo]
  · rw [run_add, run_moveTwo hrs hrt hst regs j hjr, run_one,
      step_dec_pos (P := moveTwo r s t) (b := 3) rfl (by rw [hval]; omega)]
    simp [moveTwo]
  · rw [show 3 * j + 2 = 3 * j + 1 + 1 by omega, run_add, run_add,
      run_moveTwo hrs hrt hst regs j hjr, run_one, run_one,
      step_dec_pos (P := moveTwo r s t) (regs := moveTwoState r s t regs j) (b := 3) rfl
        (by rw [hval]; omega),
      step_inc (P := moveTwo r s t) (p := 1) (a := 2) rfl]
    simp [moveTwo]

theorem realises_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Realises (moveTwo r s t) fun regs i => if i = r then 0 else if i = s then regs s + regs r
      else if i = t then regs t + regs r else regs i := by
  intro regs
  refine ⟨3 * regs r + 1, pc_run_moveTwo hrs hrt hst regs, ?_⟩
  have hval : moveTwoState r s t regs (regs r) r = 0 := by simp [moveTwoState]
  rw [run_add, run_moveTwo hrs hrt hst regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := moveTwo r s t) (a := 1) rfl hval,
    show (moveTwo r s t).length = 3 from rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [moveTwoState]
  split_ifs <;> simp_all

/-- Copy `r` into `s`, using `t` as working storage and returning it at zero. `r` is unchanged. -/
def copy (r s t : Fin k) : Program k :=
  seq (clear s) (seq (clear t) (seq (moveTwo r s t) (move t r)))

theorem realises_copy {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Realises (copy r s t) fun regs i =>
      if i = s then regs r else if i = t then 0 else regs i := by
  refine (((realises_clear s).seq ((realises_clear t).seq
    ((realises_moveTwo hrs hrt hst).seq (realises_move (Ne.symm hrt))))).congr fun regs => ?_)
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- Decrement `hi` and `lo` together until one runs out.

Both exits land at exactly `length`. The `inc hi` at position 2 undoes the decrement taken on the
turn that discovered `lo = 0`, which is why the loop tests `hi` first: the register whose test
can fail mid-turn has to be the one that is cheap to restore. -/
def syncDec (hi lo : Fin k) : Program k := [.dec hi 1 3, .dec lo 0 2, .inc hi 3]

/-- The register file after `j` synchronised decrements. -/
private def syncDecState (hi lo : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = hi then regs hi - j else if i = lo then regs lo - j else regs i

private theorem run_syncDec_body {hi lo : Fin k} (hne : hi ≠ lo) (R : Fin k → ℕ)
    (hH : R hi ≠ 0) (hL : R lo ≠ 0) :
    run (syncDec hi lo) ⟨0, R⟩ 2 =
      ⟨0, fun i => if i = hi then R hi - 1 else if i = lo then R lo - 1 else R i⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
    step_dec_pos (P := syncDec hi lo) (b := 3) rfl hH,
    step_dec_pos (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
      (by rwa [Function.update_of_ne hne.symm])]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all

private theorem run_syncDec {hi lo : Fin k} (hne : hi ≠ lo) (regs : Fin k → ℕ) :
    ∀ j ≤ min (regs hi) (regs lo),
      run (syncDec hi lo) ⟨0, regs⟩ (2 * j) = ⟨0, syncDecState hi lo regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [syncDecState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hvH : syncDecState hi lo regs j hi = regs hi - j := by simp [syncDecState]
    have hvL : syncDecState hi lo regs j lo = regs lo - j := by simp [syncDecState, hne.symm]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, run_add, ih (by omega),
      run_syncDec_body hne _ (by rw [hvH]; omega) (by rw [hvL]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [syncDecState]
    split_ifs <;> simp_all <;> omega

theorem realises_syncDec {hi lo : Fin k} (hne : hi ≠ lo) :
    Realises (syncDec hi lo) fun regs i =>
      if i = hi then regs hi - regs lo else if i = lo then regs lo - regs hi else regs i := by
  intro regs
  have hstate : ∀ j, syncDecState hi lo regs j hi = regs hi - j := by
    intro j; simp [syncDecState]
  have hstateL : ∀ j, syncDecState hi lo regs j lo = regs lo - j := by
    intro j; simp [syncDecState, hne.symm]
  by_cases hle : regs hi ≤ regs lo
  · -- `hi` runs out first: the loop exits on its own zero test.
    refine ⟨2 * regs hi + 1, fun m hm => ?_, ?_⟩
    · obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero, run_syncDec hne regs j (by omega)]
        simp [syncDec]
      · rw [run_add, run_syncDec hne regs j (by omega), run_one,
          step_dec_pos (P := syncDec hi lo) (b := 3) rfl (by rw [hstate]; omega)]
        simp [syncDec]
    · rw [run_add, run_syncDec hne regs (regs hi) (by omega), run_one,
        step_dec_zero (P := syncDec hi lo) (a := 1) rfl (by rw [hstate]; omega),
        show (syncDec hi lo).length = 3 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [syncDecState]
      split_ifs <;> simp_all
  · -- `lo` runs out first: the turn that discovers it must give `hi` its decrement back.
    refine ⟨2 * regs lo + 3, fun m hm => ?_, ?_⟩
    · obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
      rcases (show j ≤ regs lo ∨ j = regs lo + 1 by omega) with hjL | rfl
      · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [Nat.add_zero, run_syncDec hne regs j (by omega)]
          simp [syncDec]
        · rw [run_add, run_syncDec hne regs j (by omega), run_one,
            step_dec_pos (P := syncDec hi lo) (b := 3) rfl (by rw [hstate]; omega)]
          simp [syncDec]
      · have hc0 : c = 0 := by omega
        subst hc0
        rw [show 2 * (regs lo + 1) + 0 = 2 * regs lo + 1 + 1 by omega, run_add, run_add,
          run_syncDec hne regs (regs lo) (by omega), run_one, run_one,
          step_dec_pos (P := syncDec hi lo) (regs := syncDecState hi lo regs (regs lo))
            (b := 3) rfl
            (by rw [hstate]; omega),
          step_dec_zero (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
            (by rw [Function.update_of_ne hne.symm, hstateL]; omega)]
        simp [syncDec]
    · rw [show 2 * regs lo + 3 = 2 * regs lo + 1 + 1 + 1 by omega, run_add, run_add, run_add,
        run_syncDec hne regs (regs lo) (by omega), run_one, run_one, run_one,
        step_dec_pos (P := syncDec hi lo) (regs := syncDecState hi lo regs (regs lo)) (b := 3)
          rfl (by rw [hstate]; omega),
        step_dec_zero (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
          (by rw [Function.update_of_ne hne.symm, hstateL]; omega),
        step_inc (P := syncDec hi lo) (p := 2) (a := 3) rfl,
        show (syncDec hi lo).length = 3 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [Function.update_apply, syncDecState]
      split_ifs <;> simp_all <;> omega

/-- Compare `a` and `b`, leaving both residuals: `lo = b - a` and `hi = a - b`.

`a` and `b` are untouched, `lo` and `hi` are overwritten, and `tmp` is returned at zero.

Note the absence of a `b ≠ hi` hypothesis, which the other eight distinctness conditions might
lead one to expect. It is genuinely unnecessary: `b` is read into `lo` before `hi` is written, so
if `b` and `hi` coincide the statement's `i = hi` branch describes what happens and the `regs b`
on the right still refers to the original contents. `a ≠ lo` is *not* similarly droppable — there
the overwrite happens before the read. -/
def compare (a b lo hi tmp : Fin k) : Program k :=
  seq (copy b lo tmp) (seq (copy a hi tmp) (syncDec hi lo))

theorem realises_compare {a b lo hi tmp : Fin k} (hlh : lo ≠ hi) (hlt : lo ≠ tmp)
    (hht : hi ≠ tmp) (hal : a ≠ lo) (hah : a ≠ hi) (hat : a ≠ tmp) (hbl : b ≠ lo)
    (hbt : b ≠ tmp) :
    Realises (compare a b lo hi tmp) fun regs i =>
      if i = lo then regs b - regs a else if i = hi then regs a - regs b
        else if i = tmp then 0 else regs i := by
  refine (((realises_copy hbl hbt hlt).seq
    ((realises_copy hah hat hht).seq (realises_syncDec hlh.symm))).congr fun regs => ?_)
  funext i
  split_ifs <;> simp_all

/-- Partway through draining: after `m` turns the register is down by `m` and control has not
moved. -/
theorem run_drain_partial {P : Program k} {r : Fin k} {p e : ℕ}
    (hp : P[p]? = some (.dec r p e)) (regs : Fin k → ℕ) :
    ∀ m ≤ regs r, run P ⟨p, regs⟩ m = ⟨p, Function.update regs r (regs r - m)⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | succ m ih =>
    intro hm
    rw [show m + 1 = m + 1 from rfl, run_add, ih (by omega), run_one,
      step_dec_pos (P := P) hp (by rw [Function.update_self]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.update_apply]
    split_ifs <;> omega

/-- Draining takes one turn per unit plus the turn that finds zero, then falls through to `e`. -/
theorem run_drain {P : Program k} {r : Fin k} {p e : ℕ} (hp : P[p]? = some (.dec r p e))
    (regs : Fin k → ℕ) :
    run P ⟨p, regs⟩ (regs r + 1) = ⟨e, Function.update regs r 0⟩ := by
  rw [run_add, run_drain_partial hp regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := P) hp (by rw [Function.update_self]; omega)]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.ForMathlib.PairingEnumeration
section
set_option autoImplicit true

namespace Nat

/-- The successor in the pairing enumeration: the unique step from `p` to the pair whose code is
one greater. -/
def pairNext : ℕ × ℕ → ℕ × ℕ
  | (a, b) =>
      if a < b then (if a + 1 < b then (a + 1, b) else (b, 0))
      else if a = b then (0, a + 1)
      else (a, b + 1)

/-- **`pairNext` is the successor.** Proved by four cases on the shell position; no square root
and no reasoning about `Nat.sqrt` appears. -/
theorem pair_pairNext (p : ℕ × ℕ) :
    Nat.pair (pairNext p).1 (pairNext p).2 = Nat.pair p.1 p.2 + 1 := by
  obtain ⟨a, b⟩ := p
  rcases lt_trichotomy a b with h | h | h
  · by_cases h2 : a + 1 < b
    · rw [show pairNext (a, b) = (a + 1, b) by simp [pairNext, h, h2]]
      simp only [Nat.pair, if_pos h, if_pos h2]
      ring
    · have hb : b = a + 1 := by omega
      subst hb
      rw [show pairNext (a, a + 1) = (a + 1, 0) by simp [pairNext]]
      simp only [Nat.pair, if_pos h, if_neg (by omega : ¬ a + 1 < 0)]
      ring
  · subst h
    rw [show pairNext (a, a) = (0, a + 1) by simp [pairNext]]
    simp only [Nat.pair, if_pos (by omega : (0 : ℕ) < a + 1),
      if_neg (by omega : ¬ a < a)]
    ring
  · have hnlt : ¬ a < b := by omega
    have hne : ¬ a = b := by omega
    rw [show pairNext (a, b) = (a, b + 1) by simp [pairNext, hnlt, hne]]
    simp only [Nat.pair, if_neg (by omega : ¬ a < b + 1), if_neg (by omega : ¬ a < b)]
    ring

/-- **The `q`th pair of the enumeration has code `q`.** The counted-loop and
terminating-enumeration machines both need this, the second in the contrapositive form
`iterate_pairNext_ne_of_lt`. -/
theorem pair_iterate_pairNext (q : ℕ) :
    Nat.pair (pairNext^[q] (0, 0)).1 (pairNext^[q] (0, 0)).2 = q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', pair_pairNext, ih]

/-- Iterating from the origin enumerates the pairs in code order. -/
theorem iterate_pairNext (n : ℕ) : pairNext^[n] (0, 0) = Nat.unpair n := by
  conv_rhs => rw [← pair_iterate_pairNext n]
  rw [Nat.unpair_pair]

/-- **No early match.** Before step `Nat.pair a b` the enumeration has not reached `(a, b)`, so a
machine that walks it until its state matches stops exactly there. -/
theorem iterate_pairNext_ne_of_lt {q a b : ℕ} (h : q < Nat.pair a b) :
    pairNext^[q] (0, 0) ≠ (a, b) := by
  intro hq
  rw [← pair_iterate_pairNext q, hq] at h
  exact Nat.lt_irrefl _ h

/-- **The termination certificate for the `pair` direction.** Enumerating from the origin reaches
`(a, b)` after exactly `Nat.pair a b` steps, so a machine that walks the enumeration until its
state matches halts, and does so without an unbounded search. -/
theorem iterate_pairNext_pair (a b : ℕ) : pairNext^[Nat.pair a b] (0, 0) = (a, b) := by
  rw [iterate_pairNext, Nat.unpair_pair]

end Nat

end

-- Source module Hilbert10.Internal.RegisterMachinePairing
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

/-- Turn `compare`'s residuals into `pairNext`'s answer.

Positions 2, 5, 6 and 9 are drains: a `dec` whose positive branch is its own position. -/
def pairNextFinish : Program 5 :=
  [.dec 2 1 4,   -- 0: lo > 0 → 1;  lo = 0 → 4
   .dec 2 2 3,   -- 1: lo ≥ 2 → 2;  lo = 1 → 3
   .dec 2 2 8,   -- 2: drain lo → 8
   .inc 0 9,     -- 3: a++ → 9
   .dec 3 5 6,   -- 4: hi > 0 → 5;  hi = 0 → 6
   .dec 3 5 7,   -- 5: drain hi → 7
   .dec 0 6 7,   -- 6: drain a → 7
   .inc 1 10,    -- 7: b++, exit
   .inc 0 10,    -- 8: a++, exit
   .dec 1 9 10]

/-- The register file `pairNextFinish` produces, as a function of the one it is given. -/
def finishState (regs : Fin 5 → ℕ) : Fin 5 → ℕ :=
  if 2 ≤ regs 2 then fun i => if i = 0 then regs 0 + 1 else if i = 2 then 0 else regs i
  else if regs 2 = 1 then
    fun i => if i = 0 then regs 0 + 1 else if i = 1 then 0 else if i = 2 then 0 else regs i
  else if regs 3 = 0 then fun i => if i = 0 then 0 else if i = 1 then regs 1 + 1 else regs i
  else fun i => if i = 1 then regs 1 + 1 else if i = 3 then 0 else regs i

theorem realises_pairNextFinish : Realises pairNextFinish finishState := by
  intro regs
  by_cases h2 : 2 ≤ regs 2
  · -- `lo ≥ 2`: consume two, drain the rest, then `a++`
    have hL : regs 2 ≠ 0 := by omega
    have hpre : run pairNextFinish ⟨0, regs⟩ 2 =
        ⟨2, Function.update regs 2 (regs 2 - 2)⟩ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
        step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl hL,
        step_dec_pos (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
          (by rw [Function.update_self]; omega)]
      refine congrArg _ (funext fun i => ?_)
      simp only [Function.update_apply]
      split_ifs <;> omega
    have hdrain : run pairNextFinish ⟨2, Function.update regs 2 (regs 2 - 2)⟩
        (regs 2 - 2 + 1) = ⟨8, Function.update regs 2 0⟩ := by
      have h := run_drain (P := pairNextFinish) (r := 2) (p := 2) (e := 8) rfl
        (Function.update regs 2 (regs 2 - 2))
      rwa [Function.update_self, Function.update_idem] at h
    refine ⟨regs 2 + 2, fun m hm => ?_, ?_⟩
    · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 2) ∨ m = regs 2 + 1 by omega)
        with rfl | rfl | ⟨hm2, hm3⟩ | rfl
      · simp [pairNextFinish]
      · rw [run_one, step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl hL]
        simp [pairNextFinish]
      · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
          run_drain_partial (P := pairNextFinish) (r := 2) (p := 2) (e := 8) rfl _ (m - 2)
            (by rw [Function.update_self]; omega)]
        simp [pairNextFinish]
      · rw [show regs 2 + 1 = 2 + (regs 2 - 2 + 1) by omega, run_add, hpre, hdrain]
        simp [pairNextFinish]
    · rw [show regs 2 + 2 = 2 + (regs 2 - 2 + 1) + 1 by omega, run_add, run_add, hpre, hdrain,
        run_one, step_inc (P := pairNextFinish) (p := 8) (a := 10) rfl,
        show pairNextFinish.length = 10 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [finishState, if_pos h2, Function.update_apply]
      split_ifs <;> simp_all
  · by_cases h1 : regs 2 = 1
    · -- `lo = 1`: the shell rollover, `a++` and `b := 0`
      have hpre : run pairNextFinish ⟨0, regs⟩ 3 =
          ⟨9, Function.update (Function.update regs 2 0) 0 (regs 0 + 1)⟩ := by
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, run_add, run_add, run_one, run_one, run_one,
          step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
          step_dec_zero (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
            (by rw [Function.update_self]; omega),
          step_inc (P := pairNextFinish) (p := 3) (a := 9) rfl]
        refine congrArg _ (funext fun i => ?_)
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      have hdrain : run pairNextFinish
          ⟨9, Function.update (Function.update regs 2 0) 0 (regs 0 + 1)⟩ (regs 1 + 1) =
          ⟨10, Function.update
            (Function.update (Function.update regs 2 0) 0 (regs 0 + 1)) 1 0⟩ := by
        have h := run_drain (P := pairNextFinish) (r := 1) (p := 9) (e := 10) rfl
          (Function.update (Function.update regs 2 0) 0 (regs 0 + 1))
        rwa [show Function.update (Function.update regs 2 0) 0 (regs 0 + 1) 1 = regs 1 by
          simp] at h
      refine ⟨regs 1 + 4, fun m hm => ?_, ?_⟩
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ (3 ≤ m ∧ m ≤ regs 1 + 3) by omega)
          with rfl | rfl | rfl | ⟨hm3, hm4⟩
        · simp [pairNextFinish]
        · rw [run_one, step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
            (by omega)]
          simp [pairNextFinish]
        · rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_zero (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
              (by rw [Function.update_self]; omega)]
          simp [pairNextFinish]
        · rw [show m = 3 + (m - 3) by omega, run_add, hpre,
            run_drain_partial (P := pairNextFinish) (r := 1) (p := 9) (e := 10) rfl _ (m - 3)
              (by rw [show Function.update (Function.update regs 2 0) 0 (regs 0 + 1) 1 = regs 1 by
                simp]; omega)]
          simp [pairNextFinish]
      · rw [show regs 1 + 4 = 3 + (regs 1 + 1) by omega, run_add, hpre, hdrain,
          show pairNextFinish.length = 10 from rfl]
        refine congrArg _ (funext fun i => ?_)
        simp only [finishState, if_neg h2, if_pos h1, Function.update_apply]
        split_ifs <;> simp_all
    · by_cases h3 : regs 3 = 0
      · -- `lo = 0`, `hi = 0`: the diagonal, `a := 0` and `b++`
        have hpre : run pairNextFinish ⟨0, regs⟩ 2 = ⟨6, regs⟩ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_zero (P := pairNextFinish) (p := 4) (a := 5) (b := 6) rfl h3]
        have hdrain : run pairNextFinish ⟨6, regs⟩ (regs 0 + 1) =
            ⟨7, Function.update regs 0 0⟩ :=
          run_drain (P := pairNextFinish) (r := 0) (p := 6) (e := 7) rfl regs
        refine ⟨regs 0 + 4, fun m hm => ?_, ?_⟩
        · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 0 + 2) ∨ m = regs 0 + 3 by omega)
            with rfl | rfl | ⟨hm2, hm3⟩ | rfl
          · simp [pairNextFinish]
          · rw [run_one, step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
              (by omega)]
            simp [pairNextFinish]
          · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
              run_drain_partial (P := pairNextFinish) (r := 0) (p := 6) (e := 7) rfl _ (m - 2)
                (by omega)]
            simp [pairNextFinish]
          · rw [show regs 0 + 3 = 2 + (regs 0 + 1) by omega, run_add, hpre, hdrain]
            simp [pairNextFinish]
        · rw [show regs 0 + 4 = 2 + (regs 0 + 1) + 1 by omega, run_add, run_add, hpre, hdrain,
            run_one, step_inc (P := pairNextFinish) (p := 7) (a := 10) rfl,
            show pairNextFinish.length = 10 from rfl]
          refine congrArg _ (funext fun i => ?_)
          simp only [finishState, if_neg h2, if_neg h1, if_pos h3,
            Function.update_apply]
          split_ifs <;> simp_all
      · -- `lo = 0`, `hi > 0`: below the diagonal, `b++`
        have hpre : run pairNextFinish ⟨0, regs⟩ 2 =
            ⟨5, Function.update regs 3 (regs 3 - 1)⟩ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_pos (P := pairNextFinish) (p := 4) (a := 5) (b := 6) rfl h3]
        have hdrain : run pairNextFinish ⟨5, Function.update regs 3 (regs 3 - 1)⟩
            (regs 3 - 1 + 1) = ⟨7, Function.update regs 3 0⟩ := by
          have h := run_drain (P := pairNextFinish) (r := 3) (p := 5) (e := 7) rfl
            (Function.update regs 3 (regs 3 - 1))
          rwa [Function.update_self, Function.update_idem] at h
        refine ⟨regs 3 + 3, fun m hm => ?_, ?_⟩
        · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 3 + 1) ∨ m = regs 3 + 2 by omega)
            with rfl | rfl | ⟨hm2, hm3⟩ | rfl
          · simp [pairNextFinish]
          · rw [run_one, step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
              (by omega)]
            simp [pairNextFinish]
          · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
              run_drain_partial (P := pairNextFinish) (r := 3) (p := 5) (e := 7) rfl _ (m - 2)
                (by rw [Function.update_self]; omega)]
            simp [pairNextFinish]
          · rw [show regs 3 + 2 = 2 + (regs 3 - 1 + 1) by omega, run_add, hpre, hdrain]
            simp [pairNextFinish]
        · rw [show regs 3 + 3 = 2 + (regs 3 - 1 + 1) + 1 by omega, run_add, run_add, hpre,
            hdrain, run_one, step_inc (P := pairNextFinish) (p := 7) (a := 10) rfl,
            show pairNextFinish.length = 10 from rfl]
          refine congrArg _ (funext fun i => ?_)
          simp only [finishState, if_neg h2, if_neg h1, if_neg h3,
            Function.update_apply]
          split_ifs <;> simp_all

/-- One step along the pairing enumeration, on registers `0` and `1`. -/
def pairNextMachine : Program 5 := seq (compare 0 1 2 3 4) pairNextFinish

/-- **`pairNextMachine` realises `Nat.pairNext`.** Registers `0` and `1` become the components of
the successor pair; `2`, `3` and `4` come back at zero whatever they held.

The four `by_cases` fix which branch of `pairNext` applies *before* the register-by-register
comparison, rather than letting `split_ifs` enumerate the product of the two. That ordering is
not cosmetic: the other way round exhausts a million heartbeats. -/
theorem realises_pairNextMachine :
    Realises pairNextMachine fun regs i =>
      if i = 0 then (Nat.pairNext (regs 0, regs 1)).1
      else if i = 1 then (Nat.pairNext (regs 0, regs 1)).2
      else 0 := by
  refine ((realises_compare (a := 0) (b := 1) (lo := 2) (hi := 3) (tmp := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).seq realises_pairNextFinish).congr fun regs => ?_
  rw [finishState]
  simp only [Fin.reduceEq, ite_true, ite_false]
  by_cases h2 : 2 ≤ regs 1 - regs 0
  · rw [if_pos h2, show Nat.pairNext (regs 0, regs 1) = (regs 0 + 1, regs 1) by
      simp only [Nat.pairNext]
      rw [if_pos (show regs 0 < regs 1 by omega),
        if_pos (show regs 0 + 1 < regs 1 by omega)]]
    funext i
    fin_cases i <;> simp
    all_goals omega
  · rw [if_neg h2]
    by_cases h1 : regs 1 - regs 0 = 1
    · rw [if_pos h1, show Nat.pairNext (regs 0, regs 1) = (regs 0 + 1, 0) by
        simp only [Nat.pairNext]
        rw [if_pos (show regs 0 < regs 1 by omega),
          if_neg (show ¬ regs 0 + 1 < regs 1 by omega)]
        exact congrArg (fun x => (x, 0)) (by omega)]
      funext i
      fin_cases i <;> simp
      all_goals omega
    · rw [if_neg h1]
      by_cases h3 : regs 0 - regs 1 = 0
      · rw [if_pos h3, show Nat.pairNext (regs 0, regs 1) = (0, regs 0 + 1) by
          simp only [Nat.pairNext]
          rw [if_neg (show ¬ regs 0 < regs 1 by omega),
            if_pos (show regs 0 = regs 1 by omega)]]
        funext i
        fin_cases i <;> simp
        all_goals omega
      · rw [if_neg h3, show Nat.pairNext (regs 0, regs 1) = (regs 0, regs 1 + 1) by
          simp only [Nat.pairNext]
          rw [if_neg (show ¬ regs 0 < regs 1 by omega),
            if_neg (show ¬ regs 0 = regs 1 by omega)]]
        funext i
        fin_cases i <;> simp
        all_goals omega

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.CleanScratch
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- The register file a clean machine is called with, and returns: the value in register `0` and
zero everywhere else. -/
def unaryConfig (k : ℕ) (x : ℕ) : Fin (k + 1) → ℕ := Function.update (fun _ => 0) 0 x

@[simp] theorem unaryConfig_zero (k x : ℕ) : unaryConfig k x 0 = x := by simp [unaryConfig]

theorem unaryConfig_of_ne {x : ℕ} {i : Fin (k + 1)} (h : i ≠ 0) : unaryConfig k x i = 0 := by
  simp [unaryConfig, h]

@[simp] theorem update_unaryConfig (k x y : ℕ) :
    Function.update (unaryConfig k x) 0 y = unaryConfig k y := by
  simp [unaryConfig, Function.update_idem]

/-- `P` computes `f` from a clean register file to a clean register file. -/
def CleanPartComputesUnary (P : Program (k + 1)) (f : ℕ →. ℕ) : Prop :=
  ∀ x : ℕ,
    (∀ y ∈ f x, ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
        run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩) ∧
      (Halts P ⟨0, unaryConfig k x⟩ → (f x).Dom)

theorem CleanPartComputesUnary.exit {P : Program (k + 1)} {f} (h : CleanPartComputesUnary P f)
    {x y : ℕ} (hy : y ∈ f x) :
    ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
      run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩ :=
  (h x).1 y hy

theorem CleanPartComputesUnary.dom {P : Program (k + 1)} {f} (h : CleanPartComputesUnary P f)
    {x : ℕ} (hh : Halts P ⟨0, unaryConfig k x⟩) : (f x).Dom :=
  (h x).2 hh

theorem CleanPartComputesUnary.congr {P : Program (k + 1)} {f g : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hfg : ∀ x, f x = g x) : CleanPartComputesUnary P g := by
  intro x
  rw [← hfg]
  exact h x

/-- The framed contract is the stronger one: a machine that tolerates arbitrary scratch in
particular tolerates clean scratch. -/
theorem PartComputesUnary.toClean {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : PartComputesUnary P f) : CleanPartComputesUnary P f := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · have hy' : y ∈ f (unaryConfig k x 0) := by simpa using hy
    obtain ⟨n, hin, hex⟩ := h.exit (regs := unaryConfig k x)
      (Part.mem_map (fun z => Function.update (unaryConfig k x) 0 z) hy')
    exact ⟨n, hin, by rw [hex]; simp⟩
  · have hd : (f (unaryConfig k x 0)).Dom := h.dom hh
    simpa using hd

/-- Clean contracts compose, by the same splicing argument as `PartRealises.append`. -/
theorem CleanPartComputesUnary.comp {P Q : Program (k + 1)} {inner outer : ℕ →. ℕ}
    (hP : CleanPartComputesUnary P inner) (hQ : CleanPartComputesUnary Q outer) :
    CleanPartComputesUnary (P ++ shiftJumps P.length Q) fun x => inner x >>= outer := by
  intro x
  refine ⟨fun z hz => ?_, fun hh => ?_⟩
  · obtain ⟨y, hy, hz'⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hy
    obtain ⟨nQ, hQin, hQex⟩ := hQ.exit hz'
    exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
  · have hPd : (inner x).Dom := hP.dom (halts_prefix_of_halts_append hh)
    have hy : (inner x).get hPd ∈ inner x := Part.get_mem hPd
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hy
    obtain ⟨N, hN⟩ := hh
    have hNge : nP ≤ N := by
      by_contra hlt
      rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj (Nat.not_le.mp hlt))] at hN
      exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hPin N (Nat.not_le.mp hlt)) (by simp)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNge
    rw [run_join hPin hPex j] at hN
    have hQh : Halts Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ := by
      refine ⟨j, ?_⟩
      have hle : (P ++ shiftJumps P.length Q).length
          ≤ (run Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ j).pc + P.length := hN
      rw [length_append_shiftJumps] at hle
      exact show Q.length ≤ (run Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ j).pc by omega
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind hy (Part.get_mem (hQ.dom hQh))⟩

/-- **Calling a clean machine from a wider register file.**

The caller picks the injection, seeds `σ 0` with the input and zeroes the rest of the image. On
return the image holds the output in `σ 0` and zeros elsewhere, and every register outside the
image is exactly as it was — so the caller may keep controller state there and the callee cannot
disturb it. -/
theorem CleanPartComputesUnary.call {k' : ℕ} {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)} (hσ : Function.Injective σ)
    {regs : Fin (k' + 1) → ℕ} {x : ℕ} (hx : regs (σ 0) = x)
    (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) :
    (∀ y ∈ f x, ∃ n out,
        (∀ m < n, (run (renameRegs σ P) ⟨0, regs⟩ m).pc < (renameRegs σ P).length) ∧
        run (renameRegs σ P) ⟨0, regs⟩ n = ⟨(renameRegs σ P).length, out⟩ ∧
        out (σ 0) = y ∧ (∀ i, i ≠ 0 → out (σ i) = 0) ∧
        ∀ r, (∀ i, r ≠ σ i) → out r = regs r) ∧
      (Halts (renameRegs σ P) ⟨0, regs⟩ → (f x).Dom) := by
  have hcomp : regs ∘ σ = unaryConfig k x := by
    funext i
    by_cases hi : i = 0
    · subst hi; simpa using hx
    · simpa [unaryConfig_of_ne hi] using hclean i hi
  have hren : Renamed σ ⟨0, unaryConfig k x⟩ ⟨0, regs⟩ := ⟨rfl, fun i => congrFun hcomp i⟩
  refine ⟨fun y hy => ?_, fun hh => h.dom ((halts_renameRegs_iff hσ hren).mp hh)⟩
  obtain ⟨n, hin, hex⟩ := h.exit hy
  have hexr : (run P ⟨0, unaryConfig k x⟩ n).regs = unaryConfig k y := by rw [hex]
  refine ⟨n, (run (renameRegs σ P) ⟨0, regs⟩ n).regs, fun m hm => ?_, ?_, ?_, fun i hi => ?_,
    fun r hr => ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (renameRegs σ P) ⟨0, regs⟩ n).pc = (renameRegs σ P).length := by
      rw [(hren.run (P := P) hσ n).pc, hex, length_renameRegs]
    rw [← hpc]
  · rw [(hren.run (P := P) hσ n).regs 0, hexr, unaryConfig_zero]
  · rw [(hren.run (P := P) hσ n).regs i, hexr, unaryConfig_of_ne hi]
  · exact regs_run_renameRegs_of_ne hr n

/-- The register file after calling a clean machine through `σ` and getting `y`: the block along
`σ` holds `unaryConfig _ y`, and everything outside it is untouched. -/
noncomputable def callState {k k' : ℕ} (σ : Fin (k + 1) → Fin (k' + 1))
    (regs : Fin (k' + 1) → ℕ) (y : ℕ) : Fin (k' + 1) → ℕ :=
  Function.extend σ (unaryConfig k y) regs

variable {k' : ℕ} {σ : Fin (k + 1) → Fin (k' + 1)}

@[simp] theorem callState_apply (hσ : Function.Injective σ) (regs : Fin (k' + 1) → ℕ) (y : ℕ)
    (i : Fin (k + 1)) : callState σ regs y (σ i) = unaryConfig k y i :=
  hσ.extend_apply _ _ _

theorem callState_of_not_mem (regs : Fin (k' + 1) → ℕ) (y : ℕ) {r : Fin (k' + 1)}
    (hr : ∀ i, r ≠ σ i) : callState σ regs y r = regs r :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hr i rfl)

/-- **The exit of a call, as one register file.** -/
theorem CleanPartComputesUnary.call_exit {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hσ : Function.Injective σ) {regs : Fin (k' + 1) → ℕ}
    {x : ℕ} (hx : regs (σ 0) = x) (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) {y : ℕ}
    (hy : y ∈ f x) :
    ∃ n, (∀ m < n, (run (renameRegs σ P) ⟨0, regs⟩ m).pc < (renameRegs σ P).length) ∧
      run (renameRegs σ P) ⟨0, regs⟩ n =
        ⟨(renameRegs σ P).length, callState σ regs y⟩ := by
  classical
  obtain ⟨n, out, hin, hex, h0, hne, hoff⟩ := (h.call hσ hx hclean).1 y hy
  refine ⟨n, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  by_cases hrng : ∃ i, r = σ i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply hσ]
    by_cases hi : i = 0
    · subst hi; rw [h0, unaryConfig_zero]
    · rw [hne i hi, unaryConfig_of_ne hi]
  · push Not at hrng
    rw [callState_of_not_mem regs y hrng, hoff r hrng]

/-- **Halting of a call.** -/
theorem CleanPartComputesUnary.call_halts_iff {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hσ : Function.Injective σ) {regs : Fin (k' + 1) → ℕ}
    {x : ℕ} (hx : regs (σ 0) = x) (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) :
    Halts (renameRegs σ P) ⟨0, regs⟩ ↔ (f x).Dom := by
  refine ⟨(h.call hσ hx hclean).2, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.call_exit hσ hx hclean (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩

/-- `P` takes the clean configuration for `x` to the clean configuration for `y`, exactly. -/
def Accepts (P : Program (k + 1)) (x y : ℕ) : Prop :=
  ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
    run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩

theorem CleanPartComputesUnary.accepts_iff {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (x y : ℕ) : Accepts P x y ↔ y ∈ f x := by
  constructor
  · rintro ⟨n, hin, hex⟩
    have hdom : (f x).Dom := h.dom ⟨n, by rw [hex]; exact Nat.le_refl _⟩
    obtain ⟨n', hin', hex'⟩ := h.exit (Part.get_mem hdom)
    obtain ⟨-, hoo⟩ := exit_unique hin hex hin' hex'
    have hy : y = (f x).get hdom := by simpa using congrFun hoo 0
    rw [hy]
    exact Part.get_mem hdom
  · intro hy
    exact h.exit hy

/-- **Width lifting for the clean contract.** The clean analogue of
`PartComputesUnary.renameRegs`, and a direct consequence of `call`. Named `widen` rather than
`renameRegs` because a theorem in the `CleanPartComputesUnary` namespace shadows the top-level
`renameRegs` inside every other theorem in that namespace: it is what lets two machines
obtained independently be brought to a common width before composing. -/
theorem CleanPartComputesUnary.widen {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)}
    (hσ : Function.Injective σ) (hσ0 : σ 0 = 0) :
    CleanPartComputesUnary (RegisterMachine.renameRegs σ P) f := by
  classical
  have hne : ∀ i, i ≠ 0 → σ i ≠ 0 := fun i hi hc => hi (hσ (hc.trans hσ0.symm))
  intro x
  have hx : unaryConfig k' x (σ 0) = x := by rw [hσ0, unaryConfig_zero]
  have hcl : ∀ i, i ≠ 0 → unaryConfig k' x (σ i) = 0 := fun i hi =>
    unaryConfig_of_ne (hne i hi)
  refine ⟨fun y hy => ?_, fun hh => (h.call_halts_iff hσ hx hcl).mp hh⟩
  obtain ⟨n, hin, hex⟩ := h.call_exit hσ hx hcl hy
  refine ⟨n, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  by_cases hrng : ∃ i, r = σ i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply hσ]
    by_cases hi : i = 0
    · subst hi; rw [hσ0, unaryConfig_zero, unaryConfig_zero]
    · rw [unaryConfig_of_ne hi, unaryConfig_of_ne (hne i hi)]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng,
      unaryConfig_of_ne (by rintro rfl; exact hrng 0 hσ0.symm),
      unaryConfig_of_ne (by rintro rfl; exact hrng 0 hσ0.symm)]

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.RegisterMachineUnpair
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- `pairNextMachine` moved off register `0`, which the loop keeps for its counter. -/
def unpairBody : Program 6 := renameRegs Fin.succ pairNextMachine

theorem realises_unpairBody : Realises unpairBody fun regs i =>
    if i = 0 then regs 0
    else if i = 1 then (Nat.pairNext (regs 1, regs 2)).1
    else if i = 2 then (Nat.pairNext (regs 1, regs 2)).2
    else 0 := by
  refine realises_pairNextMachine.renameRegs (Fin.succ_injective 5) ?_ ?_
  · intro regs i
    fin_cases i <;> simp
  · intro regs r hr
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · simp
    · exact absurd rfl (hr i)

/-- Count down, advancing the candidate pair each turn. -/
def unpairLoop : Program 6 :=
  [Instr.dec 0 1 (unpairBody.length + 2)] ++ shiftJumps 1 unpairBody ++ [Instr.dec 5 0 0]

theorem length_unpairLoop : unpairLoop.length = unpairBody.length + 2 := by
  simp [unpairLoop]

/-- One turn: decrement the counter, advance the pair, jump back. -/
private theorem run_turn (R : Fin 6 → ℕ) (hR : R 0 ≠ 0) :
    ∃ n, (∀ m < n, (run unpairLoop ⟨0, R⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, R⟩ n = ⟨0, fun i => if i = 0 then R 0 - 1
        else if i = 1 then (Nat.pairNext (R 1, R 2)).1
        else if i = 2 then (Nat.pairNext (R 1, R 2)).2 else 0⟩ := by
  set R1 := Function.update R 0 (R 0 - 1) with hR1
  have hstep : step unpairLoop ⟨0, R⟩ = ⟨1, R1⟩ :=
    step_dec_pos (P := unpairLoop) (p := 0) (a := 1) (b := unpairBody.length + 2) rfl hR
  obtain ⟨nb, hbin, hbex⟩ := realises_unpairBody R1
  have hmid : ∀ m ≤ nb, run unpairLoop ⟨1, R1⟩ m =
      ⟨(run unpairBody ⟨0, R1⟩ m).pc + 1, (run unpairBody ⟨0, R1⟩ m).regs⟩ := fun m hm =>
    run_middle (A := [Instr.dec 0 1 (unpairBody.length + 2)]) (C := [Instr.dec 5 0 0])
      hbin m hm
  have hbody : run unpairLoop ⟨1, R1⟩ nb =
      ⟨unpairBody.length + 1, fun i => if i = 0 then R1 0
        else if i = 1 then (Nat.pairNext (R1 1, R1 2)).1
        else if i = 2 then (Nat.pairNext (R1 1, R1 2)).2 else 0⟩ := by
    rw [hmid nb (Nat.le_refl _), hbex]
  refine ⟨nb + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ nb) ∨ m = nb + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [length_unpairLoop]; simp
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_unpairLoop]
      have := hbin (m - 1) (by omega)
      exact show (run unpairBody ⟨0, R1⟩ (m - 1)).pc + 1 < unpairBody.length + 2 by omega
    · rw [show nb + 1 = 1 + nb by omega, run_add, run_one, hstep, hbody, length_unpairLoop]
      exact show unpairBody.length + 1 < unpairBody.length + 2 by omega
  · have hidx : unpairLoop[unpairBody.length + 1]? = some (Instr.dec 5 0 0) := by
      rw [unpairLoop, List.getElem?_append_right (by simp)]
      simp
    have hzero : (fun i : Fin 6 => if i = 0 then R1 0
        else if i = 1 then (Nat.pairNext (R1 1, R1 2)).1
        else if i = 2 then (Nat.pairNext (R1 1, R1 2)).2 else 0) 5 = 0 := by
      simp only [Fin.reduceEq, ite_false]
    rw [show nb + 2 = 1 + nb + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_dec_zero (P := unpairLoop) (p := unpairBody.length + 1) (a := 0) (b := 0) hidx hzero]
    refine congrArg _ (funext fun i => ?_)
    simp only [hR1, Function.update_apply]
    split_ifs <;> simp_all

/-- The register file after `q` turns, from the clean input configuration. `Nat.pairNext^[q]`
stays opaque here on purpose. -/
private def loopState (n q : ℕ) : Fin 6 → ℕ :=
  fun i => if i = 0 then n - q
    else if i = 1 then (Nat.pairNext^[q] (0, 0)).1
    else if i = 2 then (Nat.pairNext^[q] (0, 0)).2 else 0

private theorem run_loop (n : ℕ) : ∀ q ≤ n, ∃ steps,
    (∀ m < steps, (run unpairLoop ⟨0, unaryConfig 5 n⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, unaryConfig 5 n⟩ steps = ⟨0, loopState n q⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    refine congrArg _ (funext fun i => ?_)
    simp only [loopState, unaryConfig, Function.update_apply, Function.iterate_zero_apply]
    split_ifs <;> simp_all
  | succ q ih =>
    intro hq
    obtain ⟨steps, hin, hex⟩ := ih (by omega)
    have hne : loopState n q 0 ≠ 0 := by simp [loopState]; omega
    obtain ⟨nt, htin, htex⟩ := run_turn (loopState n q) hne
    refine ⟨steps + nt, (run_segment_trans hin hex htin htex).1, ?_⟩
    · rw [(run_segment_trans hin hex htin htex).2]
      have hiter : Nat.pairNext^[q + 1] (0, 0) = Nat.pairNext (Nat.pairNext^[q] (0, 0)) :=
        Function.iterate_succ_apply' _ _ _
      refine congrArg _ (funext fun i => ?_)
      simp only [loopState, hiter, Fin.reduceEq, ite_true, ite_false, Prod.mk.eta]
      split_ifs <;> simp_all
      all_goals omega

/-- **The counted loop computes `Nat.unpair`.** From the clean input configuration it exits with
the two components in registers `1` and `2` and everything else at zero.

`Nat.iterate_pairNext` is used exactly here, at `q = n`, and nowhere inside the induction. -/
theorem run_unpairLoop (n : ℕ) : ∃ steps,
    (∀ m < steps, (run unpairLoop ⟨0, unaryConfig 5 n⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, unaryConfig 5 n⟩ steps =
        ⟨unpairLoop.length, fun i => if i = 1 then (Nat.unpair n).1
          else if i = 2 then (Nat.unpair n).2 else 0⟩ := by
  obtain ⟨steps, hin, hex⟩ := run_loop n n (Nat.le_refl _)
  have hz : loopState n n 0 = 0 := by simp [loopState]
  refine ⟨steps + 1, fun m hm => ?_, ?_⟩
  · rcases (show m < steps ∨ m = steps by omega) with h | rfl
    · exact hin m h
    · rw [hex, length_unpairLoop]
      exact show 0 < unpairBody.length + 2 by omega
  · rw [run_add, hex, run_one,
      step_dec_zero (P := unpairLoop) (p := 0) (a := 1) (b := unpairBody.length + 2) rfl hz,
      length_unpairLoop]
    refine congrArg _ (funext fun i => ?_)
    simp only [loopState, Nat.iterate_pairNext]
    split_ifs <;> simp_all

/-- `Nat.Partrec.Code.left`. -/
def leftMachine : Program 6 := seq unpairLoop (seq (move 1 0) (clear 2))

/-- `Nat.Partrec.Code.right`. -/
def rightMachine : Program 6 := seq unpairLoop (seq (move 2 0) (clear 1))

theorem cleanPartComputesUnary_leftMachine :
    CleanPartComputesUnary leftMachine fun n => Part.some (Nat.unpair n).1 := by
  intro n
  refine ⟨fun y hy => ?_, fun _ => trivial⟩
  obtain rfl : y = (Nat.unpair n).1 := by simpa using hy
  obtain ⟨s1, h1in, h1ex⟩ := run_unpairLoop n
  obtain ⟨s2, h2in, h2ex⟩ := ((realises_move (show (1 : Fin 6) ≠ 0 by decide)).seq
    (realises_clear 2)) (fun i => if i = 1 then (Nat.unpair n).1
      else if i = 2 then (Nat.unpair n).2 else 0)
  refine ⟨s1 + s2, join_exit h1in h1ex h2in ?_⟩
  rw [h2ex]
  refine congrArg _ (funext fun i => ?_)
  simp only [unaryConfig, Function.update_apply, Fin.reduceEq, ite_true, ite_false]
  split_ifs <;> simp_all

theorem cleanPartComputesUnary_rightMachine :
    CleanPartComputesUnary rightMachine fun n => Part.some (Nat.unpair n).2 := by
  intro n
  refine ⟨fun y hy => ?_, fun _ => trivial⟩
  obtain rfl : y = (Nat.unpair n).2 := by simpa using hy
  obtain ⟨s1, h1in, h1ex⟩ := run_unpairLoop n
  obtain ⟨s2, h2in, h2ex⟩ := ((realises_move (show (2 : Fin 6) ≠ 0 by decide)).seq
    (realises_clear 1)) (fun i => if i = 1 then (Nat.unpair n).1
      else if i = 2 then (Nat.unpair n).2 else 0)
  refine ⟨s1 + s2, join_exit h1in h1ex h2in ?_⟩
  rw [h2ex]
  refine congrArg _ (funext fun i => ?_)
  simp only [unaryConfig, Function.update_apply, Fin.reduceEq, ite_true, ite_false]
  split_ifs <;> simp_all

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.RegisterMachinePair
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

/-- Add the coordinatewise distance from `(3, 4)` to `(0, 1)` into register `5`. -/
def measure : Program 9 :=
  seq (compare 3 0 6 7 8)
    (seq (move 6 5) (seq (move 7 5)
      (seq (compare 4 1 6 7 8) (seq (move 6 5) (move 7 5)))))

theorem realises_measure : Realises measure fun regs i =>
    if i = 5 then regs 5 + ((regs 0 - regs 3) + (regs 3 - regs 0))
        + ((regs 1 - regs 4) + (regs 4 - regs 1))
      else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0 else regs i := by
  refine (((realises_compare (a := 3) (b := 0) (lo := 6) (hi := 7) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).seq
      ((realises_move (show (6 : Fin 9) ≠ 5 by decide)).seq
        ((realises_move (show (7 : Fin 9) ≠ 5 by decide)).seq
          ((realises_compare (a := 4) (b := 1) (lo := 6) (hi := 7) (tmp := 8)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).seq
              ((realises_move (show (6 : Fin 9) ≠ 5 by decide)).seq
                (realises_move (show (7 : Fin 9) ≠ 5 by decide))))))).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
  all_goals omega

/-- Where `pairNextMachine`'s five registers go: the candidate pair and the top three scratch
registers. The accumulator, register `5`, is deliberately outside the block. -/
def pairAdvanceIdx (i : Fin 5) : Fin 9 :=
  if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 6 else if i = 3 then 7 else 8

def pairAdvance : Program 9 := renameRegs pairAdvanceIdx pairNextMachine

theorem realises_pairAdvance : Realises pairAdvance fun regs i =>
    if i = 3 then (Nat.pairNext (regs 3, regs 4)).1
    else if i = 4 then (Nat.pairNext (regs 3, regs 4)).2
    else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0 else regs i := by
  refine realises_pairNextMachine.renameRegs
    (show Function.Injective pairAdvanceIdx by decide) ?_ ?_
  · intro regs i
    fin_cases i <;> simp [pairAdvanceIdx]
  · intro regs r hr
    have h3 : r ≠ 3 := by simpa [pairAdvanceIdx] using hr 0
    have h4 : r ≠ 4 := by simpa [pairAdvanceIdx] using hr 1
    have h6 : r ≠ 6 := by simpa [pairAdvanceIdx] using hr 2
    have h7 : r ≠ 7 := by simpa [pairAdvanceIdx] using hr 3
    have h8 : r ≠ 8 := by simpa [pairAdvanceIdx] using hr 4
    simp [h3, h4, h6, h7, h8]

/-- The header state after `q` turns: the targets, the count, the `q`th pair of the enumeration,
and clean scratch. -/
def pairState (a b q : ℕ) : Fin 9 → ℕ :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then q
    else if i = 3 then (Nat.pairNext^[q] (0, 0)).1
    else if i = 4 then (Nat.pairNext^[q] (0, 0)).2 else 0

/-- The measurement, then the branch on its result. -/
private def pairPre : Program 9 :=
  measure ++ [Instr.dec 5 (measure.length + 1) (measure.length + pairAdvance.length + 3),
              Instr.dec 5 (measure.length + 1) (measure.length + 2)]

/-- Walk the enumeration, counting, until the candidate is the target. -/
def pairLoop : Program 9 := pairPre ++ shiftJumps pairPre.length pairAdvance ++ [Instr.inc 2 0]

private theorem length_pairPre : pairPre.length = measure.length + 2 := by simp [pairPre]

theorem length_pairLoop : pairLoop.length = measure.length + pairAdvance.length + 3 := by
  simp [pairLoop, pairPre]
  omega

private theorem getElem?_test : pairLoop[measure.length]? =
    some (Instr.dec 5 (measure.length + 1) (measure.length + pairAdvance.length + 3)) := by
  rw [pairLoop, List.getElem?_append_left (by simp [length_pairPre]; omega),
    List.getElem?_append_left (by rw [length_pairPre]; omega), pairPre,
    List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem getElem?_drain : pairLoop[measure.length + 1]? =
    some (Instr.dec 5 (measure.length + 1) (measure.length + 2)) := by
  rw [pairLoop, List.getElem?_append_left (by simp [length_pairPre]; omega),
    List.getElem?_append_left (by rw [length_pairPre]; omega), pairPre,
    List.getElem?_append_right (by simp)]
  simp

private theorem getElem?_inc :
    pairLoop[measure.length + pairAdvance.length + 2]? = some (Instr.inc 2 0) := by
  rw [pairLoop, List.getElem?_append_right (by simp [length_pairPre]; omega)]
  simp only [List.length_append, length_pairPre, length_shiftJumps]
  rw [show measure.length + pairAdvance.length + 2 -
    (measure.length + 2 + pairAdvance.length) = 0 by omega]
  rfl

private theorem pairLoop_eq :
    pairLoop = measure ++ ([Instr.dec 5 (measure.length + 1)
        (measure.length + pairAdvance.length + 3),
      Instr.dec 5 (measure.length + 1) (measure.length + 2)]
      ++ shiftJumps pairPre.length pairAdvance ++ [Instr.inc 2 0]) := by
  simp [pairLoop, pairPre]

private theorem run_measure_seg {R : Fin 9 → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run measure ⟨0, R⟩ m).pc < measure.length) (m : ℕ) (hm : m ≤ n) :
    run pairLoop ⟨0, R⟩ m = run measure ⟨0, R⟩ m := by
  rw [pairLoop_eq, run_append_of_lt (fun j hj => hin j (by omega))]

/-- The measurement, inside the loop, from a header state. `q` is kept abstract throughout: the
terminal turn instantiates it to `Nat.pair a b` only at the very end, since substituting it early
makes every subterm large enough to defeat `split_ifs`. -/
private theorem run_measure_header (a b q : ℕ) :
    ∃ nm, (∀ m < nm, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ nm = ⟨measure.length, fun i =>
        if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
          + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
        else pairState a b q i⟩ := by
  obtain ⟨nm, hmin, hmex⟩ := realises_measure (pairState a b q)
  refine ⟨nm, fun m hm => ?_, ?_⟩
  · rw [run_measure_seg hmin m (Nat.le_of_lt hm), length_pairLoop]
    have := hmin m hm
    omega
  · rw [run_measure_seg hmin nm (Nat.le_refl _), hmex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]

/-- The terminal turn: the candidate is the target, so the branch exits. -/
private theorem run_turn_eq (a b q : ℕ) (hcand : Nat.pairNext^[q] (0, 0) = (a, b)) :
    ∃ n, (∀ m < n, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ n = ⟨pairLoop.length, pairState a b q⟩ := by
  obtain ⟨nm, h1in, h1ex⟩ := run_measure_header a b q
  have hfix : (fun i : Fin 9 =>
      if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
        + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
      else pairState a b q i) = pairState a b q := by
    funext i
    rw [hcand]
    by_cases h : i = 5
    · subst h; simp [pairState]
    · rw [if_neg h]
  rw [hfix] at h1ex
  have hzero : pairState a b q 5 = 0 := by simp [pairState]
  have h2ex : run pairLoop ⟨measure.length, pairState a b q⟩ 1 =
      ⟨pairLoop.length, pairState a b q⟩ := by
    rw [run_one, step_dec_zero getElem?_test hzero, length_pairLoop]
  exact ⟨nm + 1, run_segment_trans h1in h1ex (fun m hm => by
    rw [show m = 0 by omega, run_zero, length_pairLoop]
    exact show measure.length < measure.length + pairAdvance.length + 3 by omega) h2ex⟩

private theorem run_advance_seg {R : Fin 9 → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run pairAdvance ⟨0, R⟩ m).pc < pairAdvance.length) (m : ℕ) (hm : m ≤ n) :
    run pairLoop ⟨0 + pairPre.length, R⟩ m =
      ⟨(run pairAdvance ⟨0, R⟩ m).pc + pairPre.length, (run pairAdvance ⟨0, R⟩ m).regs⟩ :=
  run_middle (A := pairPre) (C := [Instr.inc 2 0]) hin m hm

/-- An ordinary turn: the candidate is not the target, so the loop drains the distance, advances
the enumeration, counts, and jumps back. -/
private theorem run_turn_ne (a b q : ℕ) (hne : Nat.pairNext^[q] (0, 0) ≠ (a, b)) :
    ∃ n, (∀ m < n, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ n = ⟨0, pairState a b (q + 1)⟩ := by
  obtain ⟨nm, h1in, h1ex⟩ := run_measure_header a b q
  have hLp : pairLoop.length = measure.length + pairAdvance.length + 3 := length_pairLoop
  have hpre : (0 : ℕ) + pairPre.length = measure.length + 2 := by
    rw [Nat.zero_add, length_pairPre]
  -- the measured distance is positive, because the candidate misses the target
  set Rm : Fin 9 → ℕ := fun i =>
    if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
      + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
    else pairState a b q i with hRm
  have hd : Rm 5 ≠ 0 := by
    simp only [hRm, if_pos rfl]
    intro h0
    exact hne (Prod.ext_iff.mpr ⟨by omega, by omega⟩)
  -- step 2: the branch takes the mismatch side
  have h2ex : run pairLoop ⟨measure.length, Rm⟩ 1 =
      ⟨measure.length + 1, Function.update Rm 5 (Rm 5 - 1)⟩ := by
    rw [run_one, step_dec_pos getElem?_test hd]
  -- step 3: drain what is left of the distance
  have h3ex : run pairLoop ⟨measure.length + 1, Function.update Rm 5 (Rm 5 - 1)⟩ (Rm 5) =
      ⟨measure.length + 2, Function.update Rm 5 0⟩ := by
    have h := run_drain getElem?_drain (Function.update Rm 5 (Rm 5 - 1))
    rw [Function.update_self, Function.update_idem] at h
    rw [show Rm 5 = Rm 5 - 1 + 1 by omega]
    exact h
  -- step 4: advance the enumeration
  obtain ⟨na, hain, haex⟩ := realises_pairAdvance (Function.update Rm 5 0)
  set Ra : Fin 9 → ℕ := fun i =>
    if i = 3 then (Nat.pairNext (Function.update Rm 5 0 3, Function.update Rm 5 0 4)).1
    else if i = 4 then (Nat.pairNext (Function.update Rm 5 0 3, Function.update Rm 5 0 4)).2
    else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0
    else Function.update Rm 5 0 i with hRa
  have h4ex : run pairLoop ⟨measure.length + 2, Function.update Rm 5 0⟩ na =
      ⟨pairAdvance.length + pairPre.length, Ra⟩ := by
    rw [← hpre, run_advance_seg hain na (Nat.le_refl _), haex]
  -- step 5: count and jump back
  have h5ex : run pairLoop ⟨pairAdvance.length + pairPre.length, Ra⟩ 1 =
      ⟨0, pairState a b (q + 1)⟩ := by
    rw [show pairAdvance.length + pairPre.length = measure.length + pairAdvance.length + 2 by
      rw [length_pairPre]; omega, run_one, step_inc getElem?_inc]
    have hiter : Nat.pairNext^[q + 1] (0, 0) = Nat.pairNext (Nat.pairNext^[q] (0, 0)) :=
      Function.iterate_succ_apply' _ _ _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;>
      simp [hRa, hRm, pairState, hiter, Function.update_apply, Prod.mk.eta]
  -- the four in-range obligations
  have i2 : ∀ m < 1, (run pairLoop ⟨measure.length, Rm⟩ m).pc < pairLoop.length := by
    intro m hm
    rw [show m = 0 by omega, run_zero, hLp]
    exact show measure.length < measure.length + pairAdvance.length + 3 by omega
  have i3 : ∀ m < Rm 5, (run pairLoop ⟨measure.length + 1,
      Function.update Rm 5 (Rm 5 - 1)⟩ m).pc < pairLoop.length := by
    intro m hm
    rw [run_drain_partial getElem?_drain (Function.update Rm 5 (Rm 5 - 1)) m
      (by rw [Function.update_self]; omega), hLp]
    exact show measure.length + 1 < measure.length + pairAdvance.length + 3 by omega
  have i4 : ∀ m < na, (run pairLoop ⟨measure.length + 2, Function.update Rm 5 0⟩ m).pc <
      pairLoop.length := by
    intro m hm
    rw [← hpre, run_advance_seg hain m (Nat.le_of_lt hm), hLp, length_pairPre]
    have := hain m hm
    exact show (run pairAdvance ⟨0, Function.update Rm 5 0⟩ m).pc + (measure.length + 2) <
      measure.length + pairAdvance.length + 3 by omega
  have i5 : ∀ m < 1, (run pairLoop ⟨pairAdvance.length + pairPre.length, Ra⟩ m).pc <
      pairLoop.length := by
    intro m hm
    rw [show m = 0 by omega, run_zero, hLp, length_pairPre]
    exact show pairAdvance.length + (measure.length + 2) <
      measure.length + pairAdvance.length + 3 by omega
  obtain ⟨j2in, j2ex⟩ := run_segment_trans i4 h4ex i5 h5ex
  obtain ⟨j3in, j3ex⟩ := run_segment_trans i3 h3ex j2in j2ex
  obtain ⟨j4in, j4ex⟩ := run_segment_trans i2 h2ex j3in j3ex
  exact ⟨nm + (1 + (Rm 5 + (na + 1))), run_segment_trans h1in h1ex j4in j4ex⟩

private theorem run_loop_to (a b : ℕ) : ∀ q ≤ Nat.pair a b, ∃ n,
    (∀ m < n, (run pairLoop ⟨0, pairState a b 0⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b 0⟩ n = ⟨0, pairState a b q⟩ := by
  intro q
  induction q with
  | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), rfl⟩
  | succ q ih =>
    intro hq
    obtain ⟨n, hin, hex⟩ := ih (by omega)
    obtain ⟨nt, htin, htex⟩ := run_turn_ne a b q (Nat.iterate_pairNext_ne_of_lt (by omega))
    exact ⟨n + nt, run_segment_trans hin hex htin htex⟩

/-- **The loop terminates, after exactly `Nat.pair a b` turns.** `Nat.iterate_pairNext_ne_of_lt`
rules out an earlier match and `Nat.iterate_pairNext_pair` supplies the terminal one. -/
theorem run_pairLoop (a b : ℕ) : ∃ n,
    (∀ m < n, (run pairLoop ⟨0, pairState a b 0⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b 0⟩ n =
        ⟨pairLoop.length, pairState a b (Nat.pair a b)⟩ := by
  obtain ⟨n, hin, hex⟩ := run_loop_to a b (Nat.pair a b) (Nat.le_refl _)
  obtain ⟨nt, htin, htex⟩ := run_turn_eq a b (Nat.pair a b) (Nat.iterate_pairNext_pair a b)
  exact ⟨n + nt, run_segment_trans hin hex htin htex⟩

/-- Clear everything but the two targets. -/
def pairPrologue : Program 9 :=
  seq (clear 2) (seq (clear 3) (seq (clear 4) (seq (clear 5) (seq (clear 6)
    (seq (clear 7) (clear 8))))))

/-- Clear the candidate the loop matched on. -/
def pairEpilogue : Program 9 := seq (clear 3) (clear 4)

/-- `Nat.pair` on registers `0` and `1`, with the answer in register `2`. -/
def pairMachine : Program 9 := seq pairPrologue (seq pairLoop pairEpilogue)

theorem realises_pairPrologue : Realises pairPrologue fun regs i =>
    if i = 0 then regs 0 else if i = 1 then regs 1 else 0 := by
  refine (((realises_clear 2).seq ((realises_clear 3).seq ((realises_clear 4).seq
    ((realises_clear 5).seq ((realises_clear 6).seq
      ((realises_clear 7).seq (realises_clear 8))))))).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp

theorem realises_pairEpilogue : Realises pairEpilogue fun regs i =>
    if i = 3 then 0 else if i = 4 then 0 else regs i := by
  refine (((realises_clear 3).seq (realises_clear 4)).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp

/-- **`pairMachine` computes `Nat.pair`.** The targets survive, the answer lands in register `2`,
and every other register comes back at zero whatever it held. -/
theorem realises_pairMachine : Realises pairMachine fun regs i =>
    if i = 0 then regs 0 else if i = 1 then regs 1
    else if i = 2 then Nat.pair (regs 0) (regs 1) else 0 := by
  intro regs
  obtain ⟨n0, h0in, h0ex⟩ := realises_pairPrologue regs
  have h0ex' : run pairPrologue ⟨0, regs⟩ n0 =
      ⟨pairPrologue.length, pairState (regs 0) (regs 1) 0⟩ := by
    rw [h0ex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
  obtain ⟨n1, h1in, h1ex⟩ := run_pairLoop (regs 0) (regs 1)
  obtain ⟨n2, h2in, h2ex⟩ :=
    realises_pairEpilogue (pairState (regs 0) (regs 1) (Nat.pair (regs 0) (regs 1)))
  have h2ex' : run pairEpilogue
      ⟨0, pairState (regs 0) (regs 1) (Nat.pair (regs 0) (regs 1))⟩ n2 =
      ⟨pairEpilogue.length, fun i => if i = 0 then regs 0 else if i = 1 then regs 1
        else if i = 2 then Nat.pair (regs 0) (regs 1) else 0⟩ := by
    rw [h2ex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
  obtain ⟨jin, jex⟩ := join_exit h1in h1ex h2in h2ex'
  exact ⟨n0 + (n1 + n2), join_exit h0in h0ex' jin jex⟩

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.CodePair
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

/-- The applicative source semantics of `Code.pair`, as an existential. `cf`'s value is `a`,
`cg`'s is `b`, and the result is `Nat.pair a b` in that order. -/
theorem mem_eval_pair {f g : ℕ →. ℕ} {n y : ℕ} :
    y ∈ (Nat.pair <$> f n <*> g n) ↔ ∃ a ∈ f n, ∃ b ∈ g n, y = Nat.pair a b := by
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩

/-- The evaluation of `Code.pair` really is that applicative expression. -/
theorem mem_eval_code_pair {cf cg : Nat.Partrec.Code} {n y : ℕ} :
    y ∈ (Nat.Partrec.Code.pair cf cg).eval n ↔
      ∃ a ∈ cf.eval n, ∃ b ∈ cg.eval n, y = Nat.pair a b :=
  mem_eval_pair

variable (k k' : ℕ)

/-- `cf`'s block, starting at register `11`. -/
def embedF (i : Fin (k + 1)) : Fin (k + k' + 13) := ⟨11 + i.val, by omega⟩

/-- `cg`'s block, immediately after `cf`'s. -/
def embedG (j : Fin (k' + 1)) : Fin (k + k' + 13) := ⟨12 + k + j.val, by omega⟩

/-- `pairMachine`'s nine registers, onto `1`–`9`. -/
def embedP (i : Fin 9) : Fin (k + k' + 13) := ⟨1 + i.val, by omega⟩

variable {k k'}

@[simp] theorem embedF_val (i : Fin (k + 1)) : (embedF k k' i).val = 11 + i.val := rfl

@[simp] theorem embedG_val (j : Fin (k' + 1)) : (embedG k k' j).val = 12 + k + j.val := rfl

@[simp] theorem embedP_val (i : Fin 9) : (embedP k k' i).val = 1 + i.val := rfl

/-- The temporary that `copy` borrows: the one fixed controller register outside `0`–`9`. -/
def ten : Fin (k + k' + 13) := ⟨10, by omega⟩

theorem embedF_injective : Function.Injective (embedF k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedG_injective : Function.Injective (embedG k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedP_injective : Function.Injective (embedP k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem zero_ne_embedF (i : Fin (k + 1)) : (0 : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem zero_ne_embedG (j : Fin (k' + 1)) : (0 : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem ten_ne_embedF (i : Fin (k + 1)) : (ten : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega

theorem ten_ne_embedG (j : Fin (k' + 1)) :
    (ten : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega

theorem embedF_ne_embedG (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedF k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem embedP_ne_embedF (i : Fin 9) (j : Fin (k + 1)) : embedP k k' i ≠ embedF k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem embedP_ne_embedG (i : Fin 9) (j : Fin (k' + 1)) : embedP k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- `pairMachine`'s block is exactly registers `1`–`9`, so the controller's fixed registers `0`
and `10` are outside it too. -/
theorem embedP_ne_zero (i : Fin 9) : embedP k k' i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

theorem embedP_ne_ten (i : Fin 9) : embedP k k' i ≠ (ten : Fin (k + k' + 13)) := by
  intro h
  have := congrArg Fin.val h
  simp [ten] at this
  omega

theorem layout_cases (r : Fin (k + k' + 13)) :
    r = 0 ∨ (∃ i, r = embedP k k' i) ∨ r = ten ∨
      (∃ i, r = embedF k k' i) ∨ ∃ j, r = embedG k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ (1 ≤ r.val ∧ r.val ≤ 9) ∨ r.val = 10 ∨
      (11 ≤ r.val ∧ r.val ≤ 11 + k) ∨ 12 + k ≤ r.val by omega) with h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp [embedP]; omega)⟩)
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa [ten] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 11, by omega⟩, Fin.ext (by simp [embedF]; omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 12 - k, by omega⟩, Fin.ext (by simp [embedG]; omega)⟩)))

variable (P : Program (k + 1)) (Q : Program (k' + 1))

/-- Unit 1: put the input where `cf` will read it. -/
def seedF : Program (k + k' + 13) := copy 0 (embedF k k' 0) ten

/-- Unit 3: save `cf`'s answer into register `1`, then seed `cg` from the untouched input.

Registers `1`, `2`, `3` are written as `embedP 0`, `embedP 1`, `embedP 2` throughout. They *are*
`pairMachine`'s two targets and its answer, so naming them that way records the connection and
keeps `Fin` numerals — whose `OfNat` goes through `%` — out of every proof. -/
def saveFSeedG : Program (k + k' + 13) :=
  seq (move (embedF k k' 0) (embedP k k' 0)) (copy 0 (embedG k k' 0) ten)

/-- Unit 5: save `cg`'s answer into register `2`, pair the two, and return the answer in `0`. -/
def saveGPair : Program (k + k' + 13) :=
  seq (move (embedG k k' 0) (embedP k k' 1)) (renameRegs (embedP k k') pairMachine)

/-- Unit 5b: discard the two operands and return the answer in register `0`. -/
def finishPair : Program (k + k' + 13) :=
  seq (clear (embedP k k' 0))
    (seq (clear (embedP k k' 1)) (seq (clear 0) (move (embedP k k' 2) 0)))

/-- Unit 5. -/
def saveGFinish : Program (k + k' + 13) :=
  seq (saveGPair (k := k) (k' := k')) (finishPair (k := k) (k' := k'))

/-- The whole controller. -/
def pairController : Program (k + k' + 13) :=
  seq (seedF (k := k) (k' := k'))
    (seq (renameRegs (embedF k k') P)
      (seq (saveFSeedG (k := k) (k' := k'))
        (seq (renameRegs (embedG k k') Q) (saveGFinish (k := k) (k' := k')))))

theorem zero_ne_ten : (0 : Fin (k + k' + 13)) ≠ ten := by
  intro h; have := congrArg Fin.val h; simp [ten] at this

/-- After unit 1: the input, and a copy of it where `cf` will read it. -/
def state1 (n : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then n else 0

/-- After calling `cf`: its answer sits in its own input register, the input is untouched. -/
def state2 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then a else 0

/-- After unit 3: `cf`'s answer saved, `cg` seeded from the still-untouched input. -/
def state3 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then n else 0

/-- After calling `cg`. -/
def state4 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then b else 0

theorem run_seedF (n : ℕ) :
    ∃ N, (∀ m < N, (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ m).pc <
        (seedF (k := k) (k' := k')).length) ∧
      run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N =
        ⟨(seedF (k := k) (k' := k')).length, state1 n⟩ := by
  rw [seedF]
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedF k k' 0) (t := ten)
      (zero_ne_embedF 0) zero_ne_ten (Ne.symm (ten_ne_embedF 0)) (unaryConfig (k + k' + 12) n)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state1, unaryConfig, Function.update_apply]
  by_cases h1 : r = embedF k k' 0
  · subst h1; simp [(zero_ne_embedF 0).symm]
  · by_cases h2 : r = ten
    · subst h2; simp [h1, zero_ne_ten.symm]
    · simp [h1, h2]

/-- The disequalities among the controller's fixed registers and the two block entry points.
Collected once; every state transition below simplifies with the whole set. -/
theorem entry_ne (k k' : ℕ) :
    embedF k k' 0 ≠ 0 ∧ embedG k k' 0 ≠ 0 ∧ embedP k k' 0 ≠ 0 ∧ embedP k k' 1 ≠ 0 ∧
      embedP k k' 2 ≠ 0 ∧ (ten : Fin (k + k' + 13)) ≠ 0 ∧
      embedF k k' 0 ≠ embedG k k' 0 ∧ embedF k k' 0 ≠ embedP k k' 0 ∧
      embedF k k' 0 ≠ embedP k k' 1 ∧ embedF k k' 0 ≠ ten ∧
      embedG k k' 0 ≠ embedP k k' 0 ∧ embedG k k' 0 ≠ embedP k k' 1 ∧
      embedG k k' 0 ≠ ten ∧ embedP k k' 0 ≠ ten ∧ embedP k k' 1 ≠ ten ∧
      embedP k k' 0 ≠ embedP k k' 1 :=
  ⟨(zero_ne_embedF 0).symm, (zero_ne_embedG 0).symm, embedP_ne_zero 0, embedP_ne_zero 1,
    embedP_ne_zero 2, zero_ne_ten.symm, embedF_ne_embedG 0 0, (embedP_ne_embedF 0 0).symm,
    (embedP_ne_embedF 1 0).symm, (ten_ne_embedF 0).symm, (embedP_ne_embedG 0 0).symm,
    (embedP_ne_embedG 1 0).symm, (ten_ne_embedG 0).symm, embedP_ne_ten 0, embedP_ne_ten 1,
    fun h => absurd (embedP_injective h) (by decide)⟩

theorem run_saveFSeedG (n a : ℕ) :
    ∃ N, (∀ m < N, (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ m).pc <
        (saveFSeedG (k := k) (k' := k')).length) ∧
      run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ N =
        ⟨(saveFSeedG (k := k) (k' := k')).length, state3 n a⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  rw [saveFSeedG]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (Ne.symm (embedP_ne_embedF 0 0))).seq
      (realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedG k k' 0) (t := ten)
        (zero_ne_embedG 0) zero_ne_ten (Ne.symm (ten_ne_embedG 0)))) (state2 n a)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state2, state3]
  by_cases h1 : r = embedG k k' 0
  · subst h1
    simp_all
  · by_cases h2 : r = ten
    · subst h2
      simp_all
    · by_cases h3 : r = embedF k k' 0
      · subst h3
        simp_all
      · by_cases h4 : r = embedP k k' 0
        · subst h4
          simp_all
        · simp_all

theorem callState_state1 (n a : ℕ) :
    callState (embedF k k') (state1 (k := k) (k' := k') n) a = state2 n a := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedF k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedF_injective]
    simp only [state2, if_neg (Ne.symm (zero_ne_embedF i))]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg fun h => hi (embedF_injective h), unaryConfig_of_ne hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state1, state2, if_neg (hrng 0)]

theorem callState_state3 (n a b : ℕ) :
    callState (embedG k k') (state3 (k := k) (k' := k') n a) b = state4 n a b := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedG k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedG_injective]
    simp only [state4, if_neg (Ne.symm (zero_ne_embedG j)),
      if_neg (embedP_ne_embedG 0 j).symm]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg fun h => hj (embedG_injective h), unaryConfig_of_ne hj]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state3, state4, if_neg (hrng 0)]

/-- After `pairMachine`: both operands still present, the answer beside them. -/
def state5 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedP k k' 1 then b
    else if r = embedP k k' 2 then Nat.pair a b else 0

theorem run_saveGPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGPair (k := k) (k' := k')).length) ∧
      run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGPair (k := k) (k' := k')).length, state5 n a b⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  have hblock : (fun i => if i = embedG k k' 0 then 0
      else if i = embedP k k' 1 then
        state4 (k := k) (k' := k') n a b (embedP k k' 1) +
          state4 (k := k) (k' := k') n a b (embedG k k' 0)
      else state4 (k := k) (k' := k') n a b i) ∘ embedP k k' =
      fun j => if j = 0 then a else if j = 1 then b else 0 := by
    funext j
    fin_cases j <;>
      simp_all [state4, embedP_injective.eq_iff, embedP_ne_zero, embedP_ne_embedG]
  rw [saveGPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move gp1).seq
      (realises_pairMachine.renameRegs_blockState embedP_injective)) (state4 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_zero i).symm)]
    simp_all [state4, state5]
  · rw [blockState_apply embedP_injective, hblock]
    simp only [state5]
    fin_cases i <;> simp_all [state4, embedP_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_ten i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun j => (embedP_ne_embedF j i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_embedG i j).symm)]
    simp_all [state4, state5, embedG_injective.eq_iff]

theorem run_finishPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ m).pc <
        (finishPair (k := k) (k' := k')).length) ∧
      run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ N =
        ⟨(finishPair (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  rw [finishPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (embedP k k' 0)).seq
      ((realises_clear (embedP k k' 1)).seq
        ((realises_clear (0 : Fin (k + k' + 13))).seq (realises_move p2)))) (state5 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp only [Function.update_apply]
    fin_cases i <;>
      simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]

/-- Unit 5, the two halves spliced. -/
theorem run_saveGFinish (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGFinish (k := k) (k' := k')).length) ∧
      run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGFinish (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨N1, h1in, h1ex⟩ := run_saveGPair (k := k) (k' := k') n a b
  obtain ⟨N2, h2in, h2ex⟩ := run_finishPair (k := k) (k' := k') n a b
  exact ⟨N1 + N2, join_exit h1in h1ex h2in h2ex⟩

theorem CleanPartComputesUnary.pair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f) (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (pairController P Q) fun n => Nat.pair <$> f n <*> g n := by
  intro n
  have hxF : state1 (k := k) (k' := k') n (embedF k k' 0) = n := by
    simp [state1, (zero_ne_embedF 0).symm]
  have hcF : ∀ i, i ≠ 0 → state1 (k := k) (k' := k') n (embedF k k' i) = 0 := by
    intro i hi
    have hne : embedF k k' i ≠ embedF k k' 0 := fun h => hi (embedF_injective h)
    simp [state1, (zero_ne_embedF i).symm, hne]
  have hxG : ∀ a, state3 (k := k) (k' := k') n a (embedG k k' 0) = n := by
    intro a
    simp [state3, (zero_ne_embedG 0).symm, (embedP_ne_embedG 0 0).symm]
  have hcG : ∀ a j, j ≠ 0 → state3 (k := k) (k' := k') n a (embedG k k' j) = 0 := by
    intro a j hj
    have hne : embedG k k' j ≠ embedG k k' 0 := fun h => hj (embedG_injective h)
    simp [state3, (zero_ne_embedG j).symm, (embedP_ne_embedG 0 j).symm, hne]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_eval_pair.mp hy
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF ha
    rw [callState_state1] at e2
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n a
    obtain ⟨N4, i4, e4⟩ := hg.call_exit embedG_injective (hxG a) (hcG a) hb
    rw [callState_state3] at e4
    obtain ⟨N5, i5, e5⟩ := run_saveGFinish (k := k) (k' := k') n a b
    obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
    obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
    obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
    exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩
  · -- peel the seeding block, reaching the first call
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N1).regs =
      state1 n from by rw [e1]] at h1
    -- the first call halts, so `f n` converges
    have hdf := (hf.call_halts_iff embedF_injective hxF hcF).mp (halts_prefix_of_halts_append h1)
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF (Part.get_mem hdf)
    rw [callState_state1] at e2
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (renameRegs (embedF k k') P) ⟨0, state1 n⟩ N2).regs =
      state2 n ((f n).get hdf) from by rw [e2]] at h2
    -- peel the saving-and-seeding block, reaching the second call
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n ((f n).get hdf)
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n ((f n).get hdf)⟩ N3).regs =
      state3 n ((f n).get hdf) from by rw [e3]] at h3
    have hdg := (hg.call_halts_iff embedG_injective (hxG _) (hcG _)).mp
      (halts_prefix_of_halts_append h3)
    exact Part.dom_iff_mem.mpr ⟨Nat.pair ((f n).get hdf) ((g n).get hdg),
      mem_eval_pair.mpr ⟨_, Part.get_mem hdf, _, Part.get_mem hdg, rfl⟩⟩

/-- **`Code.pair`.** A corollary of the closure theorem and nothing else: the two `mem_` lemmas
identify the applicative source semantics with the existential the machine proof used. -/
theorem CleanPartComputesUnary.codePair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {cf cg : Nat.Partrec.Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (pairController P Q) (Nat.Partrec.Code.pair cf cg).eval :=
  (hf.pair hg).congr fun n => Part.ext fun y => by rw [mem_eval_code_pair, mem_eval_pair]

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.CodePrec
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- The primitive-recursion recurrence, named. `a` is the preserved parameter, `k` the index, and
the accumulator is threaded through the bind. -/
def precSem (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | k + 1 => precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc))

@[simp] theorem precSem_zero (f g : ℕ →. ℕ) (a : ℕ) : precSem f g a 0 = f a := rfl

theorem precSem_succ (f g : ℕ →. ℕ) (a k : ℕ) :
    precSem f g a (k + 1) = precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc)) :=
  rfl

/-- The step of the recurrence, as an existential — the form the loop's one-turn theorem wants. -/
theorem mem_precSem_succ {f g : ℕ →. ℕ} {a k y : ℕ} :
    y ∈ precSem f g a (k + 1) ↔
      ∃ acc ∈ precSem f g a k, y ∈ g (Nat.pair a (Nat.pair k acc)) := by
  rw [precSem_succ]
  exact Part.mem_bind_iff

/-- The base case converges whenever any later stage does. This is what lets the controller's
completeness proof invoke the base machine at all. -/
theorem mem_precSem_base {f g : ℕ →. ℕ} {a n y : ℕ} (hy : y ∈ precSem f g a n) :
    ∃ acc, acc ∈ f a := by
  induction n generalizing y with
  | zero => exact ⟨y, hy⟩
  | succ n ih =>
    obtain ⟨mid, hmid, _⟩ := mem_precSem_succ.mp hy
    exact ih hmid

/-- **The bridge.** `Code.prec`'s evaluation on a paired input is the recurrence. -/
theorem eval_prec_eq (cf cg : Code) (a n : ℕ) :
    (Code.prec cf cg).eval (Nat.pair a n) = precSem cf.eval cg.eval a n := by
  induction n with
  | zero => rw [Code.eval_prec_zero, precSem_zero]
  | succ n ih => rw [Code.eval_prec_succ, ih, precSem_succ]

/-- The same for an arbitrary input, which is what the machine actually receives. -/
theorem eval_prec_unpair (cf cg : Code) (x : ℕ) :
    (Code.prec cf cg).eval x = precSem cf.eval cg.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_prec_eq cf cg _ _

/-- The loop invariant's semantic step: one successful call to the step machine advances the
accumulator from stage `k` to stage `k + 1`. -/
theorem mem_precSem_step {f g : ℕ →. ℕ} {a k acc acc' : ℕ} (h : acc ∈ precSem f g a k)
    (h' : acc' ∈ g (Nat.pair a (Nat.pair k acc))) : acc' ∈ precSem f g a (k + 1) :=
  mem_precSem_succ.mpr ⟨acc, h, h'⟩

variable (k k')

/-- The parameter `a`. -/ def rA : Fin (k + k' + 32) := ⟨1, by omega⟩

/-- The current index. -/ def rK : Fin (k + k' + 32) := ⟨2, by omega⟩

/-- The remaining iterations. -/ def rR : Fin (k + k' + 32) := ⟨3, by omega⟩

/-- The accumulator. -/ def rAcc : Fin (k + k' + 32) := ⟨4, by omega⟩

/-- The temporary `copy` borrows. -/ def rTmp : Fin (k + k' + 32) := ⟨5, by omega⟩

/-- The inner pairing block, for `Nat.pair k acc`. -/
def embedPairA (i : Fin 9) : Fin (k + k' + 32) := ⟨6 + i.val, by omega⟩

/-- The outer pairing block, for `Nat.pair a` of the inner result. -/
def embedPairB (i : Fin 9) : Fin (k + k' + 32) := ⟨15 + i.val, by omega⟩

/-- The `unpairLoop` block. -/
def embedUnpair (i : Fin 6) : Fin (k + k' + 32) := ⟨24 + i.val, by omega⟩

/-- The base callee's block. -/
def embedBase (i : Fin (k + 1)) : Fin (k + k' + 32) := ⟨30 + i.val, by omega⟩

/-- The step callee's block. -/
def embedStep (j : Fin (k' + 1)) : Fin (k + k' + 32) := ⟨31 + k + j.val, by omega⟩

variable {k k'}

@[simp] theorem rA_val : (rA k k').val = 1 := rfl

@[simp] theorem rK_val : (rK k k').val = 2 := rfl

@[simp] theorem rR_val : (rR k k').val = 3 := rfl

@[simp] theorem rAcc_val : (rAcc k k').val = 4 := rfl

@[simp] theorem rTmp_val : (rTmp k k').val = 5 := rfl

@[simp] theorem embedPairA_val (i : Fin 9) : (embedPairA k k' i).val = 6 + i.val := rfl

@[simp] theorem embedPairB_val (i : Fin 9) : (embedPairB k k' i).val = 15 + i.val := rfl

@[simp] theorem embedUnpair_val (i : Fin 6) : (embedUnpair k k' i).val = 24 + i.val := rfl

@[simp] theorem embedBase_val (i : Fin (k + 1)) : (embedBase k k' i).val = 30 + i.val := rfl

@[simp] theorem embedStep_val (j : Fin (k' + 1)) :
    (embedStep k k' j).val = 31 + k + j.val := rfl

theorem embedPairA_injective : Function.Injective (embedPairA k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedPairB_injective : Function.Injective (embedPairB k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedUnpair_injective : Function.Injective (embedUnpair k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedBase_injective : Function.Injective (embedBase k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem embedStep_injective : Function.Injective (embedStep k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- **The layout is exhaustive**: `6 + 9 + 9 + 6 + (k+1) + (k'+1) = k + k' + 32`. -/
theorem precLayout_cases (r : Fin (k + k' + 32)) :
    r = 0 ∨ r = rA k k' ∨ r = rK k k' ∨ r = rR k k' ∨ r = rAcc k k' ∨ r = rTmp k k' ∨
      (∃ i, r = embedPairA k k' i) ∨ (∃ i, r = embedPairB k k' i) ∨
      (∃ i, r = embedUnpair k k' i) ∨ (∃ i, r = embedBase k k' i) ∨
      ∃ j, r = embedStep k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨
      (6 ≤ r.val ∧ r.val ≤ 14) ∨ (15 ≤ r.val ∧ r.val ≤ 23) ∨ (24 ≤ r.val ∧ r.val ≤ 29) ∨
      (30 ≤ r.val ∧ r.val ≤ 30 + k) ∨ 31 + k ≤ r.val by omega)
    with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 6, by omega⟩, Fin.ext (by simp; omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 15, by omega⟩, Fin.ext (by simp; omega)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 24, by omega⟩, Fin.ext (by simp; omega)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 30, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 31 - k, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))

theorem precFixed_ne :
    (0 : Fin (k + k' + 32)) ≠ rA k k' ∧ (0 : Fin (k + k' + 32)) ≠ rK k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rR k k' ∧ (0 : Fin (k + k' + 32)) ≠ rAcc k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rTmp k k' ∧ rA k k' ≠ rK k k' ∧ rA k k' ≠ rR k k' ∧
    rA k k' ≠ rAcc k k' ∧ rA k k' ≠ rTmp k k' ∧ rK k k' ≠ rR k k' ∧ rK k k' ≠ rAcc k k' ∧
    rK k k' ≠ rTmp k k' ∧ rR k k' ≠ rAcc k k' ∧ rR k k' ≠ rTmp k k' ∧ rAcc k k' ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this)

theorem embedPairA_ne_fixed (i : Fin 9) :
    embedPairA k k' i ≠ 0 ∧ embedPairA k k' i ≠ rA k k' ∧ embedPairA k k' i ≠ rK k k' ∧
    embedPairA k k' i ≠ rR k k' ∧ embedPairA k k' i ≠ rAcc k k' ∧
    embedPairA k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedPairB_ne_fixed (i : Fin 9) :
    embedPairB k k' i ≠ 0 ∧ embedPairB k k' i ≠ rA k k' ∧ embedPairB k k' i ≠ rK k k' ∧
    embedPairB k k' i ≠ rR k k' ∧ embedPairB k k' i ≠ rAcc k k' ∧
    embedPairB k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedUnpair_ne_fixed (i : Fin 6) :
    embedUnpair k k' i ≠ 0 ∧ embedUnpair k k' i ≠ rA k k' ∧ embedUnpair k k' i ≠ rK k k' ∧
    embedUnpair k k' i ≠ rR k k' ∧ embedUnpair k k' i ≠ rAcc k k' ∧
    embedUnpair k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedBase_ne_fixed (i : Fin (k + 1)) :
    embedBase k k' i ≠ 0 ∧ embedBase k k' i ≠ rA k k' ∧ embedBase k k' i ≠ rK k k' ∧
    embedBase k k' i ≠ rR k k' ∧ embedBase k k' i ≠ rAcc k k' ∧
    embedBase k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedStep_ne_fixed (j : Fin (k' + 1)) :
    embedStep k k' j ≠ 0 ∧ embedStep k k' j ≠ rA k k' ∧ embedStep k k' j ≠ rK k k' ∧
    embedStep k k' j ≠ rR k k' ∧ embedStep k k' j ≠ rAcc k k' ∧
    embedStep k k' j ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem embedPairA_ne_embedPairB (i j : Fin 9) : embedPairA k k' i ≠ embedPairB k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairA_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairA k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairA_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairA k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairA_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairA k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairB_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairB k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairB_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairB k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedPairB_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairB k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedUnpair_ne_embedBase (i : Fin 6) (j : Fin (k + 1)) :
    embedUnpair k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedUnpair_ne_embedStep (i : Fin 6) (j : Fin (k' + 1)) :
    embedUnpair k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem embedBase_ne_embedStep (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedBase k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem precFixed_ne' :
    rA k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rR k k' ≠ (0 : Fin (k + k' + 32)) ∧ rAcc k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rTmp k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ rA k k' ∧ rR k k' ≠ rA k k' ∧
    rAcc k k' ≠ rA k k' ∧ rTmp k k' ≠ rA k k' ∧ rR k k' ≠ rK k k' ∧ rAcc k k' ≠ rK k k' ∧
    rTmp k k' ≠ rK k k' ∧ rAcc k k' ≠ rR k k' ∧ rTmp k k' ≠ rR k k' ∧ rTmp k k' ≠ rAcc k k' :=
  ⟨precFixed_ne.1.symm, precFixed_ne.2.1.symm, precFixed_ne.2.2.1.symm,
    precFixed_ne.2.2.2.1.symm, precFixed_ne.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩

theorem embedPairA_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairA k k' i ∧ rA k k' ≠ embedPairA k k' i ∧
    rK k k' ≠ embedPairA k k' i ∧
    rR k k' ≠ embedPairA k k' i ∧ rAcc k k' ≠ embedPairA k k' i ∧ rTmp k k' ≠ embedPairA k k' i :=
  ⟨(embedPairA_ne_fixed i).1.symm, (embedPairA_ne_fixed i).2.1.symm,
    (embedPairA_ne_fixed i).2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.1.symm, (embedPairA_ne_fixed i).2.2.2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedPairB_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairB k k' i ∧ rA k k' ≠ embedPairB k k' i ∧
    rK k k' ≠ embedPairB k k' i ∧
    rR k k' ≠ embedPairB k k' i ∧ rAcc k k' ≠ embedPairB k k' i ∧ rTmp k k' ≠ embedPairB k k' i :=
  ⟨(embedPairB_ne_fixed i).1.symm, (embedPairB_ne_fixed i).2.1.symm,
    (embedPairB_ne_fixed i).2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.1.symm, (embedPairB_ne_fixed i).2.2.2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + k' + 32)) ≠ embedUnpair k k' i ∧ rA k k' ≠ embedUnpair k k' i ∧
    rK k k' ≠ embedUnpair k k' i ∧
    rR k k' ≠ embedUnpair k k' i ∧ rAcc k k' ≠ embedUnpair k k' i ∧
    rTmp k k' ≠ embedUnpair k k' i :=
  ⟨(embedUnpair_ne_fixed i).1.symm, (embedUnpair_ne_fixed i).2.1.symm,
    (embedUnpair_ne_fixed i).2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.1.symm, (embedUnpair_ne_fixed i).2.2.2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedBase_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedBase k k' i ∧ rA k k' ≠ embedBase k k' i ∧
    rK k k' ≠ embedBase k k' i ∧
    rR k k' ≠ embedBase k k' i ∧ rAcc k k' ≠ embedBase k k' i ∧ rTmp k k' ≠ embedBase k k' i :=
  ⟨(embedBase_ne_fixed i).1.symm, (embedBase_ne_fixed i).2.1.symm,
    (embedBase_ne_fixed i).2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.1.symm, (embedBase_ne_fixed i).2.2.2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedStep_ne_fixed' (i : Fin (k' + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedStep k k' i ∧ rA k k' ≠ embedStep k k' i ∧
    rK k k' ≠ embedStep k k' i ∧
    rR k k' ≠ embedStep k k' i ∧ rAcc k k' ≠ embedStep k k' i ∧ rTmp k k' ≠ embedStep k k' i :=
  ⟨(embedStep_ne_fixed i).1.symm, (embedStep_ne_fixed i).2.1.symm,
    (embedStep_ne_fixed i).2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.1.symm, (embedStep_ne_fixed i).2.2.2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.2.2.symm⟩

theorem embedPairB_ne_embedPairA (i : Fin 9) (j : Fin 9) : embedPairB k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedPairB j i).symm

theorem embedUnpair_ne_embedPairA (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedUnpair j i).symm

theorem embedBase_ne_embedPairA (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedBase j i).symm

theorem embedStep_ne_embedPairA (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedStep j i).symm

theorem embedUnpair_ne_embedPairB (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedUnpair j i).symm

theorem embedBase_ne_embedPairB (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedBase j i).symm

theorem embedStep_ne_embedPairB (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedStep j i).symm

theorem embedBase_ne_embedUnpair (i : Fin (k + 1)) (j : Fin 6) :
    embedBase k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedBase j i).symm

theorem embedStep_ne_embedUnpair (i : Fin (k' + 1)) (j : Fin 6) :
    embedStep k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedStep j i).symm

theorem embedStep_ne_embedBase (i : Fin (k' + 1)) (j : Fin (k + 1)) :
    embedStep k k' i ≠ embedBase k k' j :=
  (embedBase_ne_embedStep j i).symm

attribute [local simp] precFixed_ne embedPairA_ne_fixed embedPairB_ne_fixed
  embedUnpair_ne_fixed embedBase_ne_fixed embedStep_ne_fixed
  embedPairA_ne_embedPairB embedPairA_ne_embedUnpair embedPairA_ne_embedBase
  embedPairA_ne_embedStep embedPairB_ne_embedUnpair embedPairB_ne_embedBase
  embedPairB_ne_embedStep embedUnpair_ne_embedBase embedUnpair_ne_embedStep
  embedBase_ne_embedStep
  precFixed_ne' embedPairA_ne_fixed' embedPairB_ne_fixed' embedUnpair_ne_fixed'
  embedBase_ne_fixed' embedStep_ne_fixed'
  embedPairB_ne_embedPairA embedUnpair_ne_embedPairA embedBase_ne_embedPairA
  embedStep_ne_embedPairA embedUnpair_ne_embedPairB embedBase_ne_embedPairB
  embedStep_ne_embedPairB embedBase_ne_embedUnpair embedStep_ne_embedUnpair
  embedStep_ne_embedBase

/-- The register file at a loop head. -/
def precLoopState (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc else 0

variable (P : Program (k + 1)) (Q : Program (k' + 1))

/-- `B1`: compute `Nat.pair k acc` in the inner block. -/
def precInner : Program (k + k' + 32) :=
  seq (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
    (seq (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
      (renameRegs (embedPairA k k') pairMachine))

/-- `B2`: compute `Nat.pair a` of that in the outer block. -/
def precOuter : Program (k + k' + 32) :=
  seq (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
    (seq (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
      (renameRegs (embedPairB k k') pairMachine))

/-- `B3`: hand the argument to the step callee and give both pairing blocks back clean. -/
def precSeedStep : Program (k + k' + 32) :=
  seq (copy (embedPairB k k' 2) (embedStep k k' 0) (rTmp k k'))
    (seq (clear (embedPairA k k' 0))
      (seq (clear (embedPairA k k' 1))
        (seq (clear (embedPairA k k' 2))
          (seq (clear (embedPairB k k' 0))
            (seq (clear (embedPairB k k' 1)) (clear (embedPairB k k' 2)))))))

/-- `B5`: replace the accumulator with the step callee's answer. -/
def precSaveAcc : Program (k + k' + 32) :=
  seq (clear (rAcc k k')) (move (embedStep k k' 0) (rAcc k k'))

/-- The whole turn body: the four total units around the one call. -/
def precBody : Program (k + k' + 32) :=
  seq (precInner (k := k) (k' := k'))
    (seq (precOuter (k := k) (k' := k'))
      (seq (precSeedStep (k := k) (k' := k'))
        (seq (renameRegs (embedStep k k') Q) (precSaveAcc (k := k) (k' := k')))))

/-- The loop: test the remaining count, run a turn, increment the index, jump back.

The `dec` at position `0` is the branch; there is no comparison and no stored target. The `inc`
at the end both counts and jumps back, so no jump gadget is needed either. -/
def precLoop : Program (k + k' + 32) :=
  [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)] ++
    shiftJumps 1 (precBody (k := k) (k' := k') Q) ++ [Instr.inc (rK k k') 0]

theorem length_precLoop :
    (precLoop (k := k) (k' := k') Q).length = (precBody (k := k) (k' := k') Q).length + 2 := by
  simp [precLoop]

/-- After `B1`: the inner pairing done. -/
def precState2 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0

/-- After `B2`: the outer pairing done. -/
def precState3 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 2 then Nat.pair a (Nat.pair idx acc) else 0

/-- After `B3`: the step callee seeded, both pairing blocks clean. -/
def precState4 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then Nat.pair a (Nat.pair idx acc) else 0

/-- After the call: the step callee's answer in its own input register. -/
def precState5 (a idx rem acc acc' : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then acc' else 0

/-- After copying the index into the inner block's first target. -/
def precInnerA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else 0

/-- After copying the accumulator into the inner block's second target. -/
def precInnerB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 0 then idx else 0

/-- What `pairMachine` sees inside the inner block. Domain `Fin 9`, so `fin_cases` settles it and
no layout case split enters. -/
theorem precInnerB_comp_embedPairA (a idx rem acc : ℕ) :
    precInnerB (k := k) (k' := k') a idx rem acc ∘ embedPairA k k' =
      fun i => if i = 0 then idx else if i = 1 then acc else 0 := by
  have ha := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.1
  have hk := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.1
  have hr := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.1
  have hacc := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.2.1
  funext i
  fin_cases i <;>
    simp [precInnerB, embedPairA_injective.eq_iff, ha, hk, hr, hacc]

/-- Stage 1: the index reaches the inner block's first target. -/
theorem run_precInner_copyK (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc <
        (copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length) ∧
      run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
        ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length,
          precInnerA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rK k k') (s := embedPairA k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precLoopState (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, precInnerA, embedPairA_injective.eq_iff]

/-- Stage 2: the accumulator reaches the second target. -/
theorem run_precInner_copyAcc (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
          ⟨0, precInnerA a idx rem acc⟩ m).pc <
        (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length) ∧
      run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
        ⟨0, precInnerA a idx rem acc⟩ N =
        ⟨(copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length,
          precInnerB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rAcc k k') (s := embedPairA k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precInnerA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precInnerA, precInnerB, embedPairA_injective.eq_iff]

/-- Stage 3: the block call. Its argument is `precInnerB`, a name — which is the point of having
named the interior at all. -/
theorem run_precInner_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairA k k') pairMachine)
          ⟨0, precInnerB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairA k k') pairMachine).length) ∧
      run (renameRegs (embedPairA k k') pairMachine) ⟨0, precInnerB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairA k k') pairMachine).length, precState2 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairA_injective)
      (precInnerB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_apply embedPairA_injective, precInnerB_comp_embedPairA]
    simp only [precState2]
    fin_cases i <;> simp [embedPairA_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]

/-- `B1`, the three stages spliced. -/
theorem run_precInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precInner (k := k) (k' := k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precInner (k := k) (k' := k')).length) ∧
      run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precInner (k := k) (k' := k')).length, precState2 a idx rem acc⟩ := by
  rw [precInner]
  obtain ⟨N1, i1, e1⟩ := run_precInner_copyK (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precInner_copyAcc (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precInner_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

/-- After copying the parameter into the outer block's first target. -/
def precOuterA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0

/-- After copying the inner pairing's result into the outer block's second target. -/
def precOuterB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0

/-- What `pairMachine` sees inside the outer block. -/
theorem precOuterB_comp_embedPairB (a idx rem acc : ℕ) :
    precOuterB (k := k) (k' := k') a idx rem acc ∘ embedPairB k k' =
      fun i => if i = 0 then a else if i = 1 then Nat.pair idx acc else 0 := by
  funext i
  fin_cases i <;> simp [precOuterB, embedPairB_injective.eq_iff]

/-- Stage 1: the parameter reaches the outer block's first target. -/
theorem run_precOuter_copyA (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc <
        (copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length) ∧
      run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
        ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length,
          precOuterA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rA k k') (s := embedPairB k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precState2 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precState2, precOuterA, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]

/-- Stage 2: the inner result reaches the second target. -/
theorem run_precOuter_copyInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
          ⟨0, precOuterA a idx rem acc⟩ m).pc <
        (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length) ∧
      run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
        ⟨0, precOuterA a idx rem acc⟩ N =
        ⟨(copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length,
          precOuterB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := embedPairA k k' 2) (s := embedPairB k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precOuterA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precOuterA, precOuterB, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]

/-- Stage 3: the block call. -/
theorem run_precOuter_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairB k k') pairMachine)
          ⟨0, precOuterB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairB k k') pairMachine).length) ∧
      run (renameRegs (embedPairB k k') pairMachine) ⟨0, precOuterB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairB k k') pairMachine).length, precState3 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairB_injective)
      (precOuterB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precOuterB, precState3, embedPairA_injective.eq_iff]
  · rw [blockState_apply embedPairB_injective, precOuterB_comp_embedPairB]
    simp only [precState3]
    fin_cases i <;> simp [embedPairB_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]

/-- `B2`, the three stages spliced. -/
theorem run_precOuter (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precOuter (k := k) (k' := k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc < (precOuter (k := k) (k' := k')).length) ∧
      run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(precOuter (k := k) (k' := k')).length, precState3 a idx rem acc⟩ := by
  rw [precOuter]
  obtain ⟨N1, i1, e1⟩ := run_precOuter_copyA (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter_copyInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precOuter_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

/-- `B3`: the argument reaches the step callee and both pairing blocks come back clean. -/
theorem run_precSeedStep (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedStep (k := k) (k' := k'))
          ⟨0, precState3 a idx rem acc⟩ m).pc <
        (precSeedStep (k := k) (k' := k')).length) ∧
      run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N =
        ⟨(precSeedStep (k := k) (k' := k')).length, precState4 a idx rem acc⟩ := by
  rw [precSeedStep]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := embedPairB k k' 2) (s := embedStep k k' 0) (t := rTmp k k')
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (embedPairA k k' 0)).seq
        ((realises_clear (embedPairA k k' 1)).seq
          ((realises_clear (embedPairA k k' 2)).seq
            ((realises_clear (embedPairB k k' 0)).seq
              ((realises_clear (embedPairB k k' 1)).seq
                (realises_clear (embedPairB k k' 2))))))))
      (precState3 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  have sset : ∀ i : Fin (k' + 1), i ≠ 0 → precState4 (k := k) (k' := k') a idx rem acc
      (embedStep k k' i) = 0 := by
    intro i hi
    simp [precState4, embedStep_injective.eq_iff, hi]
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairA_injective.eq_iff]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairB_injective.eq_iff]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · by_cases hi : i = 0
    · subst hi; simp [precState3, precState4, embedPairB_injective.eq_iff]
    · simp [precState3, precState4, embedStep_injective.eq_iff, hi]

/-- The call's exit, as one register file. -/
theorem callState_precState4 (a idx rem acc acc' : ℕ) :
    callState (embedStep k k') (precState4 (k := k) (k' := k') a idx rem acc) acc' =
      precState5 a idx rem acc acc' := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedStep k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedStep_injective]
    by_cases hj : j = 0
    · subst hj; simp [precState5]
    · rw [unaryConfig_of_ne hj]
      simp [precState5, embedStep_injective.eq_iff, hj]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precState4, precState5, hrng 0]

/-- `B5`: the callee's answer becomes the accumulator, and the loop head is restored. -/
theorem run_precSaveAcc (a idx rem acc acc' : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveAcc (k := k) (k' := k'))
          ⟨0, precState5 a idx rem acc acc'⟩ m).pc <
        (precSaveAcc (k := k) (k' := k')).length) ∧
      run (precSaveAcc (k := k) (k' := k')) ⟨0, precState5 a idx rem acc acc'⟩ N =
        ⟨(precSaveAcc (k := k) (k' := k')).length, precLoopState a idx rem acc'⟩ := by
  rw [precSaveAcc]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rAcc k k')).seq
      (realises_move (r := embedStep k k' 0) (s := rAcc k k') (by simp)))
      (precState5 (k := k) (k' := k') a idx rem acc acc')
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precLoopState]
    · simp [precState5, precLoopState, embedStep_injective.eq_iff, hi]

theorem run_precBody {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precBody (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precBody (k := k) (k' := k') Q).length) ∧
      run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precBody (k := k) (k' := k') Q).length, precLoopState a idx rem acc'⟩ := by
  rw [precBody]
  obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
  obtain ⟨N4, i4, e4⟩ :=
    hg.call_exit embedStep_injective (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj]) hacc'
  rw [callState_precState4] at e4
  obtain ⟨N5, i5, e5⟩ := run_precSaveAcc (k := k) (k' := k') a idx rem acc acc'
  obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
  obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
  obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
  exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩

private theorem getElem?_precTest :
    (precLoop (k := k) (k' := k') Q)[0]? =
      some (Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)) := rfl

private theorem getElem?_precInc :
    (precLoop (k := k) (k' := k') Q)[(precBody (k := k) (k' := k') Q).length + 1]? =
      some (Instr.inc (rK k k') 0) := by
  rw [precLoop, List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_cons, List.length_nil, length_shiftJumps]
  rw [show (precBody (k := k) (k' := k') Q).length + 1 -
    (0 + 1 + (precBody (k := k) (k' := k') Q).length) = 0 by omega]
  rfl

/-- **Zero exit.** With nothing left to do the branch leaves the loop at once. -/
theorem run_precTurn_zero (a idx acc : ℕ) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx 0 acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx 0 acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a idx 0 acc⟩ := by
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [show m = 0 by omega, run_zero, length_precLoop]
    exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [run_one, step_dec_zero (getElem?_precTest Q) (by simp [precLoopState]), length_precLoop]

/-- **Positive turn.** Decrement, run the body, count the index, jump back. -/
theorem run_precTurn_succ {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx (rem + 1) acc⟩ m).pc <
        (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ N =
        ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  obtain ⟨N, hin, hex⟩ := run_precBody (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
  have hstep : step (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ =
      ⟨1, precLoopState a idx rem acc⟩ := by
    rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]
  have hmid : ∀ m ≤ N, run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ m =
      ⟨(run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).pc + 1,
        (run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).regs⟩ :=
    fun m hm => run_middle (A := [Instr.dec (rR k k') 1
      ((precBody (k := k) (k' := k') Q).length + 2)])
      (C := [Instr.inc (rK k k') 0]) hin m hm
  have hbody : run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ N =
      ⟨(precBody (k := k) (k' := k') Q).length + 1, precLoopState a idx rem acc'⟩ := by
    rw [hmid N (Nat.le_refl _), hex]
  refine ⟨N + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ N) ∨ m = N + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [run_zero, length_precLoop]
      exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_precLoop]
      have := hin (m - 1) (by omega)
      exact show (run (precBody (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx rem acc⟩ (m - 1)).pc + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show N + 1 = 1 + N by omega, run_add, run_one, hstep, hbody, length_precLoop]
      exact show (precBody (k := k) (k' := k') Q).length + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [show N + 2 = 1 + N + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_inc (getElem?_precInc Q)]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]

/-- A halting run through a relocated middle segment forces that segment to halt. Kept local
until a second controller wants it. -/
private theorem halts_middle {A B C : Program (k + k' + 32)} {regs : Fin (k + k' + 32) → ℕ}
    (h : Halts (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩) : Halts B ⟨0, regs⟩ := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run B ⟨0, regs⟩ m).pc < B.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨M, hM⟩ := h
  rw [run_middle (n := M) (fun j _ => hlt j) M (Nat.le_refl _)] at hM
  have hle : (A ++ shiftJumps A.length B ++ C).length ≤ (run B ⟨0, regs⟩ M).pc + A.length := hM
  simp only [List.length_append, length_shiftJumps] at hle
  have := hlt M
  omega

/-- **Halting inversion.** A turn halts exactly when the step call converges and the next loop
head halts. -/
theorem precTurn_halts_iff {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc : ℕ) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ ↔
      ∃ acc' ∈ g (Nat.pair a (Nat.pair idx acc)),
        Halts (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  constructor
  · intro hh
    -- the branch fires, so the run continues into the body
    have hstep : step (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ = ⟨1, precLoopState a idx rem acc⟩ := by
      rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
      refine congrArg _ (funext fun r => ?_)
      rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        simp [precLoopState]
    have hnh : ¬ Halted (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ := by
      intro hc
      have hle : (precLoop (k := k) (k' := k') Q).length ≤ 0 := hc
      rw [length_precLoop] at hle
      omega
    have h1 : Halts (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ := by
      rw [← hstep]
      exact (halts_iff_step.mp hh).resolve_left hnh
    -- and the body itself must halt
    have hbody : Halts (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ :=
      halts_middle (A := [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)])
        (C := [Instr.inc (rK k k') 0]) h1
    -- peel the three total prefixes, then read off the call
    rw [precBody] at hbody
    obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
    have hb1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
    rw [show (run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N1).regs =
      precState2 a idx rem acc from by rw [e1]] at hb1
    obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
    have hb2 := (halts_append_of_exits i2 (by rw [e2])).mp hb1
    rw [show (run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N2).regs =
      precState3 a idx rem acc from by rw [e2]] at hb2
    obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
    have hb3 := (halts_append_of_exits i3 (by rw [e3])).mp hb2
    rw [show (run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N3).regs =
      precState4 a idx rem acc from by rw [e3]] at hb3
    have hdom := (hg.call_halts_iff embedStep_injective
      (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (x := Nat.pair a (Nat.pair idx acc)) (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj])).mp
      (halts_prefix_of_halts_append hb3)
    refine ⟨_, Part.get_mem hdom, ?_⟩
    -- replay the exact turn and transfer what is left of the halting run
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc _
      (Part.get_mem hdom)
    obtain ⟨M, hM⟩ := hh
    have hMN : N ≤ M := by
      by_contra hlt
      exact absurd hM (Nat.not_le.mpr (hin M (Nat.not_le.mp hlt)))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
    rw [run_add, hex] at hM
    exact ⟨d, hM⟩
  · rintro ⟨acc', hacc', hnext⟩
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
    obtain ⟨M, hM⟩ := hnext
    exact ⟨N + M, by rw [run_add, hex]; exact hM⟩

/-- **Segment completeness.** The trailing `tail` is what makes the induction line up: the
inductive step runs the hypothesis at `tail + 1` and then appends one turn. -/
theorem run_precTurns {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ q idx acc tail out, acc ∈ precSem f g a idx → out ∈ precSem f g a (idx + q) →
      ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
            ⟨0, precLoopState a idx (q + tail) acc⟩ m).pc <
          (precLoop (k := k) (k' := k') Q).length) ∧
        run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (q + tail) acc⟩ N =
          ⟨0, precLoopState a (idx + q) tail out⟩ := by
  intro q
  induction q with
  | zero =>
    intro idx acc tail out hacc hout
    rw [Nat.add_zero] at hout
    obtain rfl : out = acc := Part.mem_unique hout hacc
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    rw [run_zero, show (0 : ℕ) + tail = tail from Nat.zero_add tail,
      show idx + 0 = idx from Nat.add_zero idx]
  | succ q ih =>
    intro idx acc tail out hacc hout
    rw [show idx + (q + 1) = idx + q + 1 by omega] at hout
    obtain ⟨mid, hmid, hstep⟩ := mem_precSem_succ.mp hout
    obtain ⟨N1, i1, e1⟩ := ih idx acc (tail + 1) mid hacc hmid
    obtain ⟨N2, i2, e2⟩ :=
      run_precTurn_succ (k := k) (k' := k') Q hg a (idx + q) tail mid out hstep
    rw [show q + 1 + tail = q + (tail + 1) by omega]
    rw [show idx + (q + 1) = idx + q + 1 by omega]
    exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩

/-- **The loop's exact exit**, from the initial head to the program's end. -/
theorem run_precLoop {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc out rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) (hout : out ∈ precSem f g a rem) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a 0 rem acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a rem 0 out⟩ := by
  obtain ⟨N1, i1, e1⟩ :=
    run_precTurns (k := k) (k' := k') Q hg a rem 0 acc 0 out hacc (by simpa using hout)
  rw [show rem + 0 = rem from Nat.add_zero rem] at e1 i1
  rw [show 0 + rem = rem from Nat.zero_add rem] at e1
  obtain ⟨N2, i2, e2⟩ := run_precTurn_zero (k := k) (k' := k') Q a rem out
  exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩

/-- **Soundness.** A halting loop delivers a value of the recurrence at the final stage. -/
theorem precLoop_halts_mem {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ rem idx acc, acc ∈ precSem f g a idx →
      Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ →
      ∃ out, out ∈ precSem f g a (idx + rem) := by
  intro rem
  induction rem with
  | zero => intro idx acc hacc _; exact ⟨acc, by simpa using hacc⟩
  | succ rem ih =>
    intro idx acc hacc hh
    obtain ⟨acc', hacc', hnext⟩ := (precTurn_halts_iff (k := k) (k' := k') Q hg a idx rem acc).mp hh
    obtain ⟨out, hout⟩ := ih (idx + 1) acc' (mem_precSem_step hacc hacc') hnext
    exact ⟨out, by rw [show idx + (rem + 1) = idx + 1 + rem by omega]; exact hout⟩

/-- **Halting is convergence at the final stage.** -/
theorem precLoop_halts_iff {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ ↔
      (precSem f g a rem).Dom := by
  constructor
  · intro hh
    obtain ⟨out, hout⟩ := precLoop_halts_mem (k := k) (k' := k') Q hg a rem 0 acc hacc hh
    rw [Nat.zero_add] at hout
    exact Part.dom_iff_mem.mpr ⟨out, hout⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_precLoop (k := k) (k' := k') Q hg a acc ((precSem f g a rem).get hd) rem hacc
        (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩

/-- Put the input where `unpairLoop` will read it, then split it. -/
def precSplit : Program (k + k' + 32) :=
  seq (copy 0 (embedUnpair k k' 0) (rTmp k k'))
    (renameRegs (embedUnpair k k') unpairLoop)

/-- Move the two components into their registers and seed the base callee. -/
def precSeedBase : Program (k + k' + 32) :=
  seq (move (embedUnpair k k' 1) (rA k k'))
    (seq (move (embedUnpair k k' 2) (rR k k'))
      (copy (rA k k') (embedBase k k' 0) (rTmp k k')))

/-- Take the base answer as the initial accumulator and clear the input register. -/
def precSaveBase : Program (k + k' + 32) :=
  seq (move (embedBase k k' 0) (rAcc k k')) (clear 0)

/-- Discard the loop's bookkeeping and return the accumulator. -/
def precFinish : Program (k + k' + 32) :=
  seq (clear (rA k k'))
    (seq (clear (rK k k')) (seq (clear (rR k k')) (move (rAcc k k') 0)))

/-- The whole controller. -/
def precController : Program (k + k' + 32) :=
  seq (precSplit (k := k) (k' := k'))
    (seq (precSeedBase (k := k) (k' := k'))
      (seq (renameRegs (embedBase k k') P)
        (seq (precSaveBase (k := k) (k' := k'))
          (seq (precLoop (k := k) (k' := k') Q) (precFinish (k := k) (k' := k'))))))

/-- After the input has been copied to the unpairing block. -/
def precCtlA (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 0 then x else if r = 0 then x else 0

/-- After unpairing: the two components still inside the block. -/
def precCtlB (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 1 then x.unpair.1
    else if r = embedUnpair k k' 2 then x.unpair.2
    else if r = 0 then x else 0

/-- After the components are moved out and the base callee is seeded. -/
def precCtlC (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then x.unpair.1
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0

/-- After the base call. -/
def precCtlD (x acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then acc
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0

theorem run_precSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSplit (k := k) (k' := k'))
          ⟨0, unaryConfig (k + k' + 31) x⟩ m).pc < (precSplit (k := k) (k' := k')).length) ∧
      run (precSplit (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 31) x⟩ N =
        ⟨(precSplit (k := k) (k' := k')).length, precCtlB x⟩ := by
  rw [precSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 32))) (s := embedUnpair k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (unaryConfig (k + k' + 31) x)
  have e1' : run (copy 0 (embedUnpair k k' 0) (rTmp k k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1 =
      ⟨(copy 0 (embedUnpair k k' 0) (rTmp k k')).length, precCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, precCtlA, embedUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit embedUnpair_injective hu2 hu3
      (regs := precCtlA (k := k) (k' := k') x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [precCtlA, unaryConfig]
        · simp [precCtlA, unaryConfig, embedUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (embedUnpair k k') unpairLoop) ⟨0, precCtlA x⟩ N2 =
      ⟨(renameRegs (embedUnpair k k') unpairLoop).length, precCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.2 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairA_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairB_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [embedUnpair_injective.extend_apply]
      simp only [precCtlB]
      fin_cases i <;> simp [embedUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedBase j i) hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedStep j i) hj)]
      simp [precCtlA, precCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩

theorem run_precSeedBase (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ m).pc <
        (precSeedBase (k := k) (k' := k')).length) ∧
      run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ N =
        ⟨(precSeedBase (k := k) (k' := k')).length, precCtlC x⟩ := by
  rw [precSeedBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedUnpair k k' 1) (s := rA k k') (by simp)).seq
      ((realises_move (r := embedUnpair k k' 2) (s := rR k k') (by simp)).seq
        (realises_copy (r := rA k k') (s := embedBase k k' 0) (t := rTmp k k')
          (by simp) (by simp) (by simp)))) (precCtlB (k := k) (k' := k') x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · simp [precCtlB, precCtlC]
  · simp [precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · fin_cases i <;> simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlB, precCtlC]
    · simp [precCtlB, precCtlC, embedBase_injective.eq_iff, hi]
  · simp [precCtlB, precCtlC]

theorem callState_precCtlC (x acc : ℕ) :
    callState (embedBase k k') (precCtlC (k := k) (k' := k') x) acc = precCtlD x acc := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedBase k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedBase_injective]
    by_cases hi : i = 0
    · subst hi; simp [precCtlD]
    · rw [unaryConfig_of_ne hi]
      simp [precCtlD, embedBase_injective.eq_iff, hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precCtlC, precCtlD, hrng 0]

theorem run_precSaveBase (x acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ m).pc <
        (precSaveBase (k := k) (k' := k')).length) ∧
      run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ N =
        ⟨(precSaveBase (k := k) (k' := k')).length,
          precLoopState x.unpair.1 0 x.unpair.2 acc⟩ := by
  rw [precSaveBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedBase k k' 0) (s := rAcc k k') (by simp)).seq
      (realises_clear (0 : Fin (k + k' + 32)))) (precCtlD (k := k) (k' := k') x acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlD, precLoopState]
    · simp [precCtlD, precLoopState, embedBase_injective.eq_iff, hi]
  · simp [precCtlD, precLoopState]

theorem run_precFinish (a n out : ℕ) :
    ∃ N, (∀ m < N, (run (precFinish (k := k) (k' := k'))
          ⟨0, precLoopState a n 0 out⟩ m).pc < (precFinish (k := k) (k' := k')).length) ∧
      run (precFinish (k := k) (k' := k')) ⟨0, precLoopState a n 0 out⟩ N =
        ⟨(precFinish (k := k) (k' := k')).length, unaryConfig (k + k' + 31) out⟩ := by
  rw [precFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rA k k')).seq
      ((realises_clear (rK k k')).seq
        ((realises_clear (rR k k')).seq
          (realises_move (r := rAcc k k') (s := (0 : Fin (k + k' + 32))) (by simp)))))
      (precLoopState (k := k) (k' := k') a n 0 out)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, unaryConfig]

theorem CleanPartComputesUnary.prec {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f)
    (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q)
      fun x => precSem f g x.unpair.1 x.unpair.2 := by
  intro x
  have hclean : ∀ i, i ≠ 0 → precCtlC (k := k) (k' := k') x (embedBase k k' i) = 0 :=
    fun i hi => by simp [precCtlC, embedBase_injective.eq_iff, hi]
  have hseed : precCtlC (k := k) (k' := k') x (embedBase k k' 0) = x.unpair.1 := by simp [precCtlC]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨acc, hacc⟩ := mem_precSem_base hy
    obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean hacc
    rw [callState_precCtlC] at e3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x acc
    obtain ⟨N5, i5, e5⟩ :=
      run_precLoop (k := k) (k' := k') Q hg x.unpair.1 acc y x.unpair.2 hacc hy
    obtain ⟨N6, i6, e6⟩ := run_precFinish (k := k) (k' := k') x.unpair.1 x.unpair.2 y
    obtain ⟨j56, f56⟩ := join_exit i5 e5 i6 e6
    obtain ⟨j456, f456⟩ := join_exit i4 e4 j56 f56
    obtain ⟨j3456, f3456⟩ := join_exit i3 e3 j456 f456
    obtain ⟨j23456, f23456⟩ := join_exit i2 e2 j3456 f3456
    exact ⟨N1 + (N2 + (N3 + (N4 + (N5 + N6)))), join_exit i1 e1 j23456 f23456⟩
  · obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (precSplit (k := k) (k' := k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1).regs = precCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (precSeedBase (k := k) (k' := k'))
      ⟨0, precCtlB x⟩ N2).regs = precCtlC x from by rw [e2]] at h2
    have hdom := (hf.call_halts_iff embedBase_injective hseed hclean).mp
      (halts_prefix_of_halts_append h2)
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean (Part.get_mem hdom)
    rw [callState_precCtlC] at e3
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (renameRegs (embedBase k k') P) ⟨0, precCtlC x⟩ N3).regs =
      precCtlD x ((f x.unpair.1).get hdom) from by rw [e3]] at h3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x ((f x.unpair.1).get hdom)
    have h4 := (halts_append_of_exits i4 (by rw [e4])).mp h3
    rw [show (run (precSaveBase (k := k) (k' := k'))
      ⟨0, precCtlD x ((f x.unpair.1).get hdom)⟩ N4).regs =
      precLoopState x.unpair.1 0 x.unpair.2 ((f x.unpair.1).get hdom) from by rw [e4]] at h4
    exact (precLoop_halts_iff (k := k) (k' := k') Q hg x.unpair.1 ((f x.unpair.1).get hdom)
      x.unpair.2 (Part.get_mem hdom)).mp (halts_prefix_of_halts_append h4)

/-- **`Code.prec`.** A `congr` corollary of the closure theorem, through `eval_prec_unpair`. -/
theorem CleanPartComputesUnary.codePrec {cf cg : Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q) (Code.prec cf cg).eval :=
  (CleanPartComputesUnary.prec (k := k) (k' := k') P Q hf hg).congr fun x =>
    (eval_prec_unpair cf cg x).symm

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.CodeRfind
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- Minimisation from an offset, named. -/
def rfindSem (f : ℕ →. ℕ) (a m : ℕ) : Part ℕ :=
  (Nat.rfind fun n => (fun z => z = 0) <$> f (Nat.pair a (n + m))).map (· + m)

/-- The predicate the search minimises, spelled out: `true` means the callee returned zero. -/
private theorem mem_map_decide_true {f : ℕ →. ℕ} {u : ℕ} :
    true ∈ ((fun z => decide (z = 0)) <$> f u) ↔ 0 ∈ f u := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    have hz' : z = 0 := by simpa using hz0
    exact hz' ▸ hz
  · intro h
    exact ⟨0, h, by simp⟩

private theorem mem_map_decide_false {f : ℕ →. ℕ} {u : ℕ} :
    false ∈ ((fun z => decide (z = 0)) <$> f u) ↔ ∃ z ∈ f u, z ≠ 0 := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩

/-- **The search characterisation**, counting unsuccessful turns. -/
theorem mem_rfindSem {f : ℕ →. ℕ} {a m y : ℕ} :
    y ∈ rfindSem f a m ↔
      ∃ q, y = q + m ∧ 0 ∈ f (Nat.pair a (q + m)) ∧
        ∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  rw [rfindSem, Part.mem_map_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq := Nat.mem_rfind.mp hq
    exact ⟨q, rfl, mem_map_decide_true.mp hq.1,
      fun j hj => mem_map_decide_false.mp (hq.2 hj)⟩
  · rintro ⟨q, rfl, hq, hmin⟩
    exact ⟨q, Nat.mem_rfind.mpr ⟨mem_map_decide_true.mpr hq,
      fun {j} hj => mem_map_decide_false.mpr (hmin j hj)⟩, rfl⟩

/-- **The bridge.** `Code.rfind'`'s evaluation on a paired input is the named search. -/
theorem eval_rfind_eq (cf : Code) (a m : ℕ) :
    (Code.rfind' cf).eval (Nat.pair a m) = rfindSem cf.eval a m := by
  rw [Code.eval, Nat.unpaired, Nat.unpair_pair]
  rfl

/-- The same for an arbitrary input, which is what the machine receives. -/
theorem eval_rfind_unpair (cf : Code) (x : ℕ) :
    (Code.rfind' cf).eval x = rfindSem cf.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_rfind_eq cf _ _

variable (k)

/-- The parameter. -/ def sA : Fin (k + 20) := ⟨1, by omega⟩

/-- The current candidate. -/ def sC : Fin (k + 20) := ⟨2, by omega⟩

/-- The temporary. -/ def sT : Fin (k + 20) := ⟨3, by omega⟩

/-- The pairing block. -/
def sPair (i : Fin 9) : Fin (k + 20) := ⟨4 + i.val, by omega⟩

/-- The unpairing block. -/
def sUnpair (i : Fin 6) : Fin (k + 20) := ⟨13 + i.val, by omega⟩

/-- The predicate callee's block. -/
def sCall (i : Fin (k + 1)) : Fin (k + 20) := ⟨19 + i.val, by omega⟩

variable {k}

@[simp] theorem sA_val : (sA k).val = 1 := rfl

@[simp] theorem sC_val : (sC k).val = 2 := rfl

@[simp] theorem sT_val : (sT k).val = 3 := rfl

@[simp] theorem sPair_val (i : Fin 9) : (sPair k i).val = 4 + i.val := rfl

@[simp] theorem sUnpair_val (i : Fin 6) : (sUnpair k i).val = 13 + i.val := rfl

@[simp] theorem sCall_val (i : Fin (k + 1)) : (sCall k i).val = 19 + i.val := rfl

theorem sPair_injective : Function.Injective (sPair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem sUnpair_injective : Function.Injective (sUnpair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem sCall_injective : Function.Injective (sCall k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- **The layout is exhaustive**: `4 + 9 + 6 + (k+1) = k + 20`. -/
theorem sLayout_cases (r : Fin (k + 20)) :
    r = 0 ∨ r = sA k ∨ r = sC k ∨ r = sT k ∨ (∃ i, r = sPair k i) ∨
      (∃ i, r = sUnpair k i) ∨ ∃ i, r = sCall k i := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ (4 ≤ r.val ∧ r.val ≤ 12) ∨
      (13 ≤ r.val ∧ r.val ≤ 18) ∨ 19 ≤ r.val by omega) with h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 13, by omega⟩, Fin.ext (by simp; omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 19, by omega⟩, Fin.ext (by simp; omega)⟩)))))

theorem sFixed_ne :
    (0 : Fin (k + 20)) ≠ sA k ∧ (0 : Fin (k + 20)) ≠ sC k ∧ (0 : Fin (k + 20)) ≠ sT k ∧
    sA k ≠ sC k ∧ sA k ≠ sT k ∧ sC k ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; simp at this)

theorem sFixed_ne' :
    sA k ≠ (0 : Fin (k + 20)) ∧ sC k ≠ (0 : Fin (k + 20)) ∧ sT k ≠ (0 : Fin (k + 20)) ∧
    sC k ≠ sA k ∧ sT k ≠ sA k ∧ sT k ≠ sC k :=
  ⟨sFixed_ne.1.symm, sFixed_ne.2.1.symm, sFixed_ne.2.2.1.symm, sFixed_ne.2.2.2.1.symm,
    sFixed_ne.2.2.2.2.1.symm, sFixed_ne.2.2.2.2.2.symm⟩

theorem sPair_ne_fixed (i : Fin 9) :
    sPair k i ≠ 0 ∧ sPair k i ≠ sA k ∧ sPair k i ≠ sC k ∧ sPair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem sUnpair_ne_fixed (i : Fin 6) :
    sUnpair k i ≠ 0 ∧ sUnpair k i ≠ sA k ∧ sUnpair k i ≠ sC k ∧ sUnpair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem sCall_ne_fixed (i : Fin (k + 1)) :
    sCall k i ≠ 0 ∧ sCall k i ≠ sA k ∧ sCall k i ≠ sC k ∧ sCall k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)

theorem sPair_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + 20)) ≠ sPair k i ∧ sA k ≠ sPair k i ∧ sC k ≠ sPair k i ∧ sT k ≠ sPair k i :=
  ⟨(sPair_ne_fixed i).1.symm, (sPair_ne_fixed i).2.1.symm, (sPair_ne_fixed i).2.2.1.symm,
    (sPair_ne_fixed i).2.2.2.symm⟩

theorem sUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + 20)) ≠ sUnpair k i ∧ sA k ≠ sUnpair k i ∧ sC k ≠ sUnpair k i ∧
      sT k ≠ sUnpair k i :=
  ⟨(sUnpair_ne_fixed i).1.symm, (sUnpair_ne_fixed i).2.1.symm, (sUnpair_ne_fixed i).2.2.1.symm,
    (sUnpair_ne_fixed i).2.2.2.symm⟩

theorem sCall_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + 20)) ≠ sCall k i ∧ sA k ≠ sCall k i ∧ sC k ≠ sCall k i ∧ sT k ≠ sCall k i :=
  ⟨(sCall_ne_fixed i).1.symm, (sCall_ne_fixed i).2.1.symm, (sCall_ne_fixed i).2.2.1.symm,
    (sCall_ne_fixed i).2.2.2.symm⟩

theorem sPair_ne_sUnpair (i : Fin 9) (j : Fin 6) : sPair k i ≠ sUnpair k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem sPair_ne_sCall (i : Fin 9) (j : Fin (k + 1)) : sPair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem sUnpair_ne_sCall (i : Fin 6) (j : Fin (k + 1)) : sUnpair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem sUnpair_ne_sPair (j : Fin 6) (i : Fin 9) : sUnpair k j ≠ sPair k i :=
  (sPair_ne_sUnpair i j).symm

theorem sCall_ne_sPair (j : Fin (k + 1)) (i : Fin 9) : sCall k j ≠ sPair k i :=
  (sPair_ne_sCall i j).symm

theorem sCall_ne_sUnpair (j : Fin (k + 1)) (i : Fin 6) : sCall k j ≠ sUnpair k i :=
  (sUnpair_ne_sCall i j).symm

attribute [local simp] sFixed_ne sFixed_ne' sPair_ne_fixed sPair_ne_fixed'
  sUnpair_ne_fixed sUnpair_ne_fixed' sCall_ne_fixed sCall_ne_fixed'
  sPair_ne_sUnpair sPair_ne_sCall sUnpair_ne_sCall
  sUnpair_ne_sPair sCall_ne_sPair sCall_ne_sUnpair

variable (Cf : Program (k + 1))

/-- Compute `Nat.pair a c` in the pairing block. -/
def rfindPairUp : Program (k + 20) :=
  seq (copy (sA k) (sPair k 0) (sT k))
    (seq (copy (sC k) (sPair k 1) (sT k)) (renameRegs (sPair k) pairMachine))

/-- Hand it to the callee and give the pairing block back clean. -/
def rfindSeedCall : Program (k + 20) :=
  seq (copy (sPair k 2) (sCall k 0) (sT k))
    (seq (clear (sPair k 0)) (seq (clear (sPair k 1)) (clear (sPair k 2))))

/-- One evaluation of the predicate at the current candidate. -/
def rfindBody : Program (k + 20) :=
  seq (rfindPairUp (k := k)) (seq (rfindSeedCall (k := k)) (renameRegs (sCall k) Cf))

/-- The search: evaluate, and on a nonzero answer discard it, step the candidate and repeat.

The `dec` at `rfindBody.length` is the branch — a zero answer leaves the loop, anything else
falls into the drain and then the increment, which also jumps back. -/
def rfindLoop : Program (k + 20) :=
  rfindBody (k := k) Cf ++
    [Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3),
      Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2),
      Instr.inc (sC k) 0]

theorem length_rfindLoop :
    (rfindLoop (k := k) Cf).length = (rfindBody (k := k) Cf).length + 3 := by
  simp [rfindLoop]

/-- Split the input. -/
def rfindSplit : Program (k + 20) :=
  seq (copy 0 (sUnpair k 0) (sT k)) (renameRegs (sUnpair k) unpairLoop)

/-- Move the parameter and the initial candidate into place. -/
def rfindSeed : Program (k + 20) :=
  seq (move (sUnpair k 1) (sA k)) (seq (move (sUnpair k 2) (sC k)) (clear 0))

/-- Return the candidate the search stopped at. -/
def rfindFinish : Program (k + 20) := seq (clear (sA k)) (move (sC k) 0)

/-- The whole controller. -/
def rfindController : Program (k + 20) :=
  seq (rfindSplit (k := k))
    (seq (rfindSeed (k := k)) (seq (rfindLoop (k := k) Cf) (rfindFinish (k := k))))

variable {Cf}

/-- The register file at a loop head. -/
def searchState (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c else 0

/-- After the pairing: the candidate's argument built. -/
def searchPaired (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sPair k 0 then a else if r = sPair k 1 then c
    else if r = sPair k 2 then Nat.pair a c else 0

/-- After the callee is seeded and the pairing block cleaned. -/
def searchSeeded (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then Nat.pair a c else 0

/-- After the call. -/
def searchAnswered (a c z : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then z else 0

/-- After the parameter reaches the pairing block. -/
def searchPairA (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0

/-- After the candidate reaches it. -/
def searchPairB (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 1 then c else if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0

theorem searchPairB_comp_sPair (a c : ℕ) :
    searchPairB (k := k) a c ∘ sPair k = fun i => if i = 0 then a else if i = 1 then c else 0 := by
  funext i
  fin_cases i <;> simp [searchPairB, sPair_injective.eq_iff]

theorem run_rfindPairUp_copyA (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ m).pc <
        (copy (sA k) (sPair k 0) (sT k)).length) ∧
      run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ N =
        ⟨(copy (sA k) (sPair k 0) (sT k)).length, searchPairA a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sA k) (s := sPair k 0) (t := sT k) (by simp) (by simp) (by simp)
      (searchState (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, searchPairA, sPair_injective.eq_iff]

theorem run_rfindPairUp_copyC (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ m).pc <
        (copy (sC k) (sPair k 1) (sT k)).length) ∧
      run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ N =
        ⟨(copy (sC k) (sPair k 1) (sT k)).length, searchPairB a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sC k) (s := sPair k 1) (t := sT k) (by simp) (by simp) (by simp)
      (searchPairA (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchPairA, searchPairB, sPair_injective.eq_iff]

theorem run_rfindPairUp_pair (a c : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ m).pc <
        (renameRegs (sPair k) pairMachine).length) ∧
      run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ N =
        ⟨(renameRegs (sPair k) pairMachine).length, searchPaired a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState sPair_injective) (searchPairB (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_apply sPair_injective, searchPairB_comp_sPair]
    simp only [searchPaired]
    fin_cases i <;> simp [sPair_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]

theorem run_rfindPairUp (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ m).pc <
        (rfindPairUp (k := k)).length) ∧
      run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N =
        ⟨(rfindPairUp (k := k)).length, searchPaired a c⟩ := by
  rw [rfindPairUp]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp_copyA (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindPairUp_copyC (k := k) a c
  obtain ⟨N3, i3, e3⟩ := run_rfindPairUp_pair (k := k) a c
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

theorem run_rfindSeedCall (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ m).pc <
        (rfindSeedCall (k := k)).length) ∧
      run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N =
        ⟨(rfindSeedCall (k := k)).length, searchSeeded a c⟩ := by
  rw [rfindSeedCall]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := sPair k 2) (s := sCall k 0) (t := sT k)
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (sPair k 0)).seq
        ((realises_clear (sPair k 1)).seq (realises_clear (sPair k 2))))) 
      (searchPaired (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · fin_cases i <;> simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
    · simp [searchPaired, searchSeeded, sCall_injective.eq_iff, hi]

theorem callState_searchSeeded (a c z : ℕ) :
    callState (sCall k) (searchSeeded (k := k) a c) z = searchAnswered a c z := by
  classical
  funext r
  by_cases hrng : ∃ i, r = sCall k i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply sCall_injective]
    by_cases hi : i = 0
    · subst hi; simp [searchAnswered]
    · rw [unaryConfig_of_ne hi]
      simp [searchAnswered, sCall_injective.eq_iff, hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [searchSeeded, searchAnswered, hrng 0]

/-- **One evaluation of the predicate.** -/
theorem run_rfindBody {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hz : z ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindBody (k := k) Cf).length) ∧
      run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
  rw [rfindBody]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  obtain ⟨N3, i3, e3⟩ :=
    hf.call_exit sCall_injective (regs := searchSeeded (k := k) a c)
      (x := Nat.pair a c) (by simp [searchSeeded])
      (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi]) hz
  rw [callState_searchSeeded] at e3
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩

private theorem getElem?_sBranch :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3)) := by
  rw [rfindLoop, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem getElem?_sDrain :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 1]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2)) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp

private theorem getElem?_sInc :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 2]? =
      some (Instr.inc (sC k) 0) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp

private theorem run_body_in_loop {S : Fin (k + 20) → ℕ} {N : ℕ}
    (hin : ∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, S⟩ m).pc <
      (rfindBody (k := k) Cf).length) (m : ℕ) (hm : m ≤ N) :
    run (rfindLoop (k := k) Cf) ⟨0, S⟩ m = run (rfindBody (k := k) Cf) ⟨0, S⟩ m := by
  rw [rfindLoop, run_append_of_lt (fun j hj => hin j (by omega))]

/-- **Zero turn.** The predicate answered zero, so the branch leaves the loop at the current
candidate. -/
theorem run_rfindTurn_zero {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hz : 0 ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a c⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c 0 hz
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c 0⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  refine ⟨N + 1, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N by omega).lt_or_eq with hlt | rfl
    · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
      have := hin j hlt
      omega
    · rw [hb, length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + 1 = N + 1 from rfl, run_add, hb, run_one,
      step_dec_zero (getElem?_sBranch (Cf := Cf)) (by simp [searchAnswered]), length_rfindLoop]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [searchAnswered, searchState]

/-- **Nonzero turn.** The predicate answered something else, so the loop discards it, steps the
candidate and returns to the head. The step count is positive, which is what the halting-time
induction needs. -/
theorem run_rfindTurn_ne {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hzm : z ∈ f (Nat.pair a c)) (hz : z ≠ 0) :
    ∃ N, 0 < N ∧ (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N = ⟨0, searchState a (c + 1)⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c z hzm
  have hval : searchAnswered (k := k) a c z (sCall k 0) = z := by simp [searchAnswered]
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  have hstep : step (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ =
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ := by
    rw [step_dec_pos (getElem?_sBranch (Cf := Cf)) (by rw [hval]; exact hz), hval]
  have hdrain : run (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ z =
      ⟨(rfindBody (k := k) Cf).length + 2,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) 0⟩ := by
    have h := run_drain (getElem?_sDrain (Cf := Cf))
      (Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1))
    rw [Function.update_self, Function.update_idem,
      show z - 1 + 1 = z from by omega] at h
    exact h
  refine ⟨N + (1 + (z + 1)), by omega, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N ∨ (N + 1 ≤ j ∧ j ≤ N + z) ∨ j = N + 1 + z by omega)
      with hle | ⟨h1, h2⟩ | rfl
    · rcases hle.lt_or_eq with hlt | rfl
      · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
        have := hin j hlt
        omega
      · rw [hb, length_rfindLoop]
        exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show j = N + 1 + (j - N - 1) by omega, run_add, run_add, run_one, hb, hstep,
        run_drain_partial (getElem?_sDrain (Cf := Cf)) _ (j - N - 1)
          (by rw [Function.update_self]; omega), length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 1 <
        (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show N + 1 + z = N + 1 + z from rfl, run_add, run_add, run_one, hb, hstep, hdrain,
        length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 2 <
        (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + (1 + (z + 1)) = N + 1 + z + 1 by omega, run_add, run_add, run_add,
      run_one, run_one, hb, hstep, hdrain, step_inc (getElem?_sInc (Cf := Cf))]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · by_cases hi : i = 0
      · subst hi; simp [searchAnswered, searchState]
      · simp [searchAnswered, searchState, sCall_injective.eq_iff, hi]

/-- A halting loop forces the predicate to converge at the current candidate. -/
theorem rfindLoop_call_dom {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hh : Halts (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩) : (f (Nat.pair a c)).Dom := by
  have hbody : Halts (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ := by
    rw [rfindLoop] at hh
    exact halts_prefix_of_halts_append hh
  rw [rfindBody] at hbody
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
  rw [show (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N1).regs =
    searchPaired a c from by rw [e1]] at h1
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
  rw [show (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N2).regs =
    searchSeeded a c from by rw [e2]] at h2
  exact (hf.call_halts_iff sCall_injective (regs := searchSeeded (k := k) a c)
    (x := Nat.pair a c) (by simp [searchSeeded])
    (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi])).mp h2

/-- **Soundness, with an explicit halting time.** A loop that halts at time `N` from candidate
`q + m` exhibits a stopping point `d ≥ q`, together with the failures in between. -/
theorem rfindLoop_sound_at {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ N q, Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + m)⟩ N) →
      ∃ d, 0 ∈ f (Nat.pair a (d + m)) ∧ q ≤ d ∧
        ∀ j, q ≤ j → j < d → ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hN
    have hdom := rfindLoop_call_dom (k := k) hf a (q + m) ⟨N, hN⟩
    by_cases hz : (f (Nat.pair a (q + m))).get hdom = 0
    · exact ⟨q, hz ▸ Part.get_mem hdom, Nat.le_refl q,
        fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · obtain ⟨steps, hpos, hin, hex⟩ :=
        run_rfindTurn_ne (k := k) hf a (q + m) _ (Part.get_mem hdom) hz
      have hle : steps ≤ N := by
        by_contra hlt
        exact absurd hN (Nat.not_le.mpr (hin N (Nat.not_le.mp hlt)))
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [run_add, hex] at hN
      have hnext : Halted (rfindLoop (k := k) Cf)
          (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + 1 + m)⟩ t) := by
        rw [show q + 1 + m = q + m + 1 from by omega]
        exact hN
      obtain ⟨d, hd0, hdq, hdj⟩ := ih t (by omega) (q + 1) hnext
      refine ⟨d, hd0, by omega, fun j h1 h2 => ?_⟩
      rcases (show j = q ∨ q + 1 ≤ j by omega) with rfl | h3
      · exact ⟨_, Part.get_mem hdom, hz⟩
      · exact hdj j h3 h2

/-- **Segment completeness.** Given `q` failures, the loop walks from candidate `m` to `q + m`. -/
theorem run_rfindFailures {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ q, (∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0) →
      ∃ steps, (∀ s < steps, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
          (rfindLoop (k := k) Cf).length) ∧
        run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ steps =
          ⟨0, searchState a (q + m)⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s), ?_⟩
    rw [run_zero, show (0 : ℕ) + m = m from Nat.zero_add m]
  | succ q ih =>
    intro hfail
    obtain ⟨s1, i1, e1⟩ := ih (fun j hj => hfail j (by omega))
    obtain ⟨z, hz, hz0⟩ := hfail q (by omega)
    obtain ⟨s2, _, i2, e2⟩ := run_rfindTurn_ne (k := k) hf a (q + m) z hz hz0
    rw [show q + m + 1 = q + 1 + m from by omega] at e2
    exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩

/-- **The loop's exact exit.** -/
theorem run_rfindLoop {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m y : ℕ)
    (hy : y ∈ rfindSem f a m) :
    ∃ N, (∀ s < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a y⟩ := by
  obtain ⟨q, rfl, hq, hmin⟩ := mem_rfindSem.mp hy
  obtain ⟨s1, i1, e1⟩ := run_rfindFailures (k := k) hf a m q hmin
  obtain ⟨s2, i2, e2⟩ := run_rfindTurn_zero (k := k) hf a (q + m) hq
  exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩

/-- **The semantic endpoint of the loop.** -/
theorem rfindLoop_halts_iff {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    Halts (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ ↔ (rfindSem f a m).Dom := by
  constructor
  · rintro ⟨N, hN⟩
    have hN' : Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (0 + m)⟩ N) := by
      rw [show (0 : ℕ) + m = m from Nat.zero_add m]
      exact hN
    obtain ⟨d, hd0, _, hdj⟩ := rfindLoop_sound_at (k := k) hf a m N 0 hN'
    exact Part.dom_iff_mem.mpr ⟨d + m,
      mem_rfindSem.mpr ⟨d, rfl, hd0, fun j hj => hdj j (Nat.zero_le j) hj⟩⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_rfindLoop (k := k) hf a m ((rfindSem f a m).get hd) (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩

/-- After the input has been copied to the unpairing block. -/
def rfindCtlA (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 0 then x else if r = 0 then x else 0

/-- After unpairing. -/
def rfindCtlB (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 1 then x.unpair.1 else if r = sUnpair k 2 then x.unpair.2
    else if r = 0 then x else 0

theorem run_rfindSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ m).pc <
        (rfindSplit (k := k)).length) ∧
      run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N =
        ⟨(rfindSplit (k := k)).length, rfindCtlB x⟩ := by
  rw [rfindSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + 20))) (s := sUnpair k 0) (t := sT k)
      (by simp) (by simp) (by simp) (unaryConfig (k + 19) x)
  have e1' : run (copy 0 (sUnpair k 0) (sT k)) ⟨0, unaryConfig (k + 19) x⟩ N1 =
      ⟨(copy 0 (sUnpair k 0) (sT k)).length, rfindCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, rfindCtlA, sUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit sUnpair_injective hu2 hu3 (regs := rfindCtlA (k := k) x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [rfindCtlA, unaryConfig]
        · simp [rfindCtlA, unaryConfig, sUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (sUnpair k) unpairLoop) ⟨0, rfindCtlA x⟩ N2 =
      ⟨(renameRegs (sUnpair k) unpairLoop).length, rfindCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.2 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sPair j i) hj)]
      simp [rfindCtlA, rfindCtlB]
    · rw [sUnpair_injective.extend_apply]
      simp only [rfindCtlB]
      fin_cases i <;> simp [sUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sCall j i) hj)]
      simp [rfindCtlA, rfindCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩

theorem run_rfindSeed (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ m).pc <
        (rfindSeed (k := k)).length) ∧
      run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N =
        ⟨(rfindSeed (k := k)).length, searchState x.unpair.1 x.unpair.2⟩ := by
  rw [rfindSeed]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := sUnpair k 1) (s := sA k) (by simp)).seq
      ((realises_move (r := sUnpair k 2) (s := sC k) (by simp)).seq
        (realises_clear (0 : Fin (k + 20))))) (rfindCtlB (k := k) x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · fin_cases i <;> simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]

theorem run_rfindFinish (a y : ℕ) :
    ∃ N, (∀ m < N, (run (rfindFinish (k := k)) ⟨0, searchState a y⟩ m).pc <
        (rfindFinish (k := k)).length) ∧
      run (rfindFinish (k := k)) ⟨0, searchState a y⟩ N =
        ⟨(rfindFinish (k := k)).length, unaryConfig (k + 19) y⟩ := by
  rw [rfindFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (sA k)).seq
      (realises_move (r := sC k) (s := (0 : Fin (k + 20))) (by simp)))
      (searchState (k := k) a y)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, unaryConfig]

/-- **`Code.rfind'`'s closure theorem.** -/
theorem CleanPartComputesUnary.rfind' {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) :
    CleanPartComputesUnary (rfindController (k := k) Cf)
      fun x => rfindSem f x.unpair.1 x.unpair.2 := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    obtain ⟨N3, i3, e3⟩ := run_rfindLoop (k := k) hf x.unpair.1 x.unpair.2 y hy
    obtain ⟨N4, i4, e4⟩ := run_rfindFinish (k := k) x.unpair.1 y
    obtain ⟨j34, f34⟩ := join_exit i3 e3 i4 e4
    obtain ⟨j234, f234⟩ := join_exit i2 e2 j34 f34
    exact ⟨N1 + (N2 + (N3 + N4)), join_exit i1 e1 j234 f234⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N1).regs =
      rfindCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N2).regs =
      searchState x.unpair.1 x.unpair.2 from by rw [e2]] at h2
    exact (rfindLoop_halts_iff (k := k) hf x.unpair.1 x.unpair.2).mp
      (halts_prefix_of_halts_append h2)

/-- **`Code.rfind'`.** `congr` through the source-semantics bridge, and nothing else. -/
theorem CleanPartComputesUnary.codeRfind {cf : Code} (hf : CleanPartComputesUnary Cf cf.eval) :
    CleanPartComputesUnary (rfindController (k := k) Cf) (Code.rfind' cf).eval :=
  (CleanPartComputesUnary.rfind' (k := k) hf).congr fun x => (eval_rfind_unpair cf x).symm

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.CodeMachine
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- **Every code is computed by a clean machine.** -/
theorem exists_cleanMachine (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), CleanPartComputesUnary P c.eval := by
  induction c with
  | zero =>
    exact ⟨0, zeroMachine 0, computesUnary_zeroMachine.toPart.toClean.congr fun x => rfl⟩
  | succ =>
    exact ⟨0, succMachine 0, computesUnary_succMachine.toPart.toClean.congr fun x => rfl⟩
  | left => exact ⟨5, leftMachine, cleanPartComputesUnary_leftMachine.congr fun x => rfl⟩
  | right => exact ⟨5, rightMachine, cleanPartComputesUnary_rightMachine.congr fun x => rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 12, _, hf.codePair hg⟩
  | comp cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    have hf' := hf.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    have hg' := hg.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    exact ⟨max kf kg, _, (hg'.comp hf').congr fun x => rfl⟩
  | prec cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 31, _, CleanPartComputesUnary.codePrec (k := kf) (k' := kg) Pf Pg hf hg⟩
  | rfind' cf ihf =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    exact ⟨kf + 19, _, CleanPartComputesUnary.codeRfind hf⟩

/-- **The graph endpoint.** A fixed machine whose trace relation is exactly the code's graph —
which is what #21 arithmetises. -/
theorem exists_machine_graph (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), ∀ x y, Accepts P x y ↔ y ∈ c.eval x := by
  obtain ⟨k, P, h⟩ := exists_cleanMachine c
  exact ⟨k, P, fun x y => h.accepts_iff x y⟩

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Computability
section
set_option autoImplicit true

namespace Hilbert10

/-- Projecting a decidable predicate along an existential over a `Primcodable` type yields a
recursively enumerable predicate.

The search runs over encodings of witnesses: at stage `n` it decodes `n`, and succeeds if it
decodes to a witness satisfying `P`. Completeness comes from `Encodable.encodek`, since the
witness `b` is found at stage `encode b`. -/
theorem ComputablePred.rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : ComputablePred P) : REPred fun a => ∃ b, P (a, b) := by
  obtain ⟨_inst, hPc⟩ := hP
  classical
  have hg : Computable₂ fun (a : α) (n : ℕ) =>
      (Encodable.decode (α := β) n).bind fun b => if P (a, b) then some b else none := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    have hdec : Computable fun z : (α × ℕ) × β => decide (P (z.1.1, z.2)) :=
      hPc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    exact (Computable.cond hdec (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq fun z => by by_cases h : P (z.1.1, z.2) <;> simp [h]
  refine ((Partrec.rfindOpt hg).dom_re).of_eq fun a => ?_
  simp only [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    cases hd : Encodable.decode (α := β) n with
    | none =>
      rw [hd] at hb
      simp at hb
    | some c =>
      rw [hd] at hb
      by_cases hP : P (a, c)
      · exact ⟨c, hP⟩
      · simp only [Option.bind, if_neg hP] at hb
        simp at hb
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, b, by simp [Encodable.encodek, hb]⟩

end Hilbert10

end

-- Source module Hilbert10.PolyBridge
section
set_option autoImplicit true

namespace Hilbert10

open MvPolynomial

variable {α β : Type*}

/-- The ring homomorphism sending a multivariate integer polynomial to the corresponding
`Poly`, i.e. to its evaluation function on natural-number valuations. -/
def toDiophPoly : MvPolynomial α ℤ →+* Poly α :=
  eval₂Hom (Int.castRingHom (Poly α)) Poly.proj

@[simp]
theorem toDiophPoly_X (i : α) : toDiophPoly (X i : MvPolynomial α ℤ) = Poly.proj i := by
  simp [toDiophPoly]

/-- The integer cast into `Poly α` is the constant function. -/
@[simp]
theorem Poly.intCast_apply (n : ℤ) (x : α → ℕ) : ((n : Poly α)) x = n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; simp [ih]
  | pred k ih => push_cast at ih ⊢; simp [ih]

@[simp]
theorem toDiophPoly_C (n : ℤ) : toDiophPoly (C n : MvPolynomial α ℤ) = Poly.const n := by
  ext x
  simp [toDiophPoly]

/-- Evaluating the `Poly` produced by `toDiophPoly` at a natural-number valuation agrees
with evaluating the original polynomial at the corresponding integer valuation. -/
@[simp]
theorem toDiophPoly_apply (p : MvPolynomial α ℤ) (x : α → ℕ) :
    toDiophPoly p x = eval (fun i => (x i : ℤ)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Every `Poly` agrees, at natural-number valuations, with some multivariate integer
polynomial.

This is an existence statement rather than a function: `Poly.induction` eliminates into
`Prop` only, so nothing here extracts syntax from a `Poly`. Note also where finiteness
enters — the `MvPolynomial` produced has finite support by construction, whereas the
variable type of the `Poly` may be arbitrary. -/
theorem exists_mvPolynomial (p : Poly α) :
    ∃ q : MvPolynomial α ℤ, ∀ x : α → ℕ, eval (fun i => (x i : ℤ)) q = p x := by
  induction p using Poly.induction with
  | H1 i => exact ⟨X i, fun x => by simp⟩
  | H2 n => exact ⟨C n, fun x => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    exact ⟨qf - qg, fun x => by simp [hqf, hqg]⟩
  | H4 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    exact ⟨qf * qg, fun x => by simp [hqf, hqg]⟩

/-- `p.RepresentsNat R` says that the polynomial `p`, in input variables `α` and witness
variables `β`, represents the relation `R` on `α`-tuples of naturals: `R x` holds exactly
when `p` has a natural-number root extending `x`.

The variable types are deliberately left general; the finite `Fin n ⊕ Fin m` shape belongs
to the normal-form theorem (#6), not to this definition.

Note this lives in the `Hilbert10` namespace rather than `MvPolynomial`: dot
notation on `MvPolynomial` is unreliable anyway, since the type unfolds to
`AddMonoidAlgebra`. It moves to the `MvPolynomial` namespace when upstreamed. -/
def RepresentsNat (p : MvPolynomial (α ⊕ β) ℤ) (R : (α → ℕ) → Prop) : Prop :=
  ∀ x : α → ℕ, R x ↔ ∃ y : β → ℕ,
    eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ))) p = 0

end Hilbert10

end

-- Source module Hilbert10.NormalForm
section
set_option autoImplicit true

namespace Hilbert10

open MvPolynomial

variable {α β : Type*} {n : ℕ}

/-- Compact the finite support of the witness variables while keeping the inputs unchanged. -/
private theorem exists_fin_right_rename {σ τ : Type*} (p : MvPolynomial (σ ⊕ τ) ℤ) :
    ∃ (m : ℕ) (f : Fin m → τ) (_ : Function.Injective f) (q : MvPolynomial (σ ⊕ Fin m) ℤ),
      p = rename (Sum.map id f) q := by
  classical
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  let e := Fintype.equivFin s.toRight
  let index : s → σ ⊕ Fin (Fintype.card s.toRight)
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, hb⟩ => .inr (e ⟨b, Finset.mem_toRight.mpr hb⟩)
  refine ⟨_, Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective,
    rename index q, ?_⟩
  rw [rename_rename]
  apply congrArg (fun f : s → σ ⊕ τ => rename f q)
  funext ⟨v, hv⟩
  cases v <;> simp [index, Function.comp_def]

/-- Casting a `Sum.elim` of natural-valued tuples agrees with `Sum.elim` of the casts. -/
theorem sum_elim_cast (x : α → ℕ) (y : β → ℕ) :
    (Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ)) = fun i => ((Sum.elim x y i : ℕ) : ℤ) := by
  funext i
  cases i <;> rfl

/-- **The finite Diophantine normal form.** A relation on `Fin n`-tuples of naturals is
Diophantine exactly when it is represented by a multivariate integer polynomial in `n`
input variables and finitely many witness variables.

This discharges the "Connect `Poly` to `MvPolynomial`" TODO of `Mathlib.NumberTheory.Dioph`
in the form the rest of the project needs. -/
theorem dioph_iff_exists_fin_mvPolynomial (R : (Fin n → ℕ) → Prop) :
    Dioph {x : Fin n → ℕ | R x} ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ), RepresentsNat p R := by
  constructor
  · rintro ⟨β, p, hp⟩
    have hp' : ∀ v : Fin n → ℕ, R v ↔ ∃ t : β → ℕ, p (Sum.elim v t) = 0 := hp
    -- Replace the bespoke `Poly` by an `MvPolynomial`: this is where finiteness appears.
    obtain ⟨q, hq⟩ := exists_mvPolynomial p
    -- Compact the witness variables, leaving the inputs alone.
    obtain ⟨m, f, hf, q', rfl⟩ := exists_fin_right_rename (σ := Fin n) q
    -- Evaluating the compacted polynomial at a witness tuple pulled back along `f`.
    have key : ∀ (x : Fin n → ℕ) (t : β → ℕ),
        eval (Sum.elim (fun i => (x i : ℤ)) fun j => ((t (f j) : ℕ) : ℤ)) q' =
          p (Sum.elim x t) := by
      intro x t
      have hassign : (Sum.elim (fun i => (x i : ℤ)) fun j => (t j : ℤ)) ∘ Sum.map id f =
          Sum.elim (fun i => (x i : ℤ)) fun j => (t (f j) : ℤ) := by
        funext i
        cases i <;> rfl
      rw [← hq (Sum.elim x t), ← sum_elim_cast, eval_rename, hassign]
    refine ⟨m, q', fun x => ?_⟩
    rw [hp' x]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨fun j => t (f j), (key x t).trans ht⟩
    · rintro ⟨y, hy⟩
      classical
      refine ⟨Function.extend f y (fun _ => 0), ?_⟩
      rw [← key x (Function.extend f y fun _ => 0)]
      simpa only [hf.extend_apply] using hy
  · rintro ⟨m, p, hp⟩
    refine ⟨Fin m, toDiophPoly p, fun x => ?_⟩
    change R x ↔ _
    rw [hp x]
    exact exists_congr fun y => by rw [toDiophPoly_apply, ← sum_elim_cast]

end Hilbert10

end

-- Source module Hilbert10.PolynomialCodeInt
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- The value of a monomial at an integer assignment, by structural recursion on the exponent
vector and the assignment in parallel. Variables past the end of the assignment are taken to be
`0`, exactly as in `evalMonomial`. -/
def evalMonomialInt : MonomialCode → List ℤ → ℤ
  | [], _ => 1
  | e :: es, [] => (0 : ℤ) ^ e * evalMonomialInt es []
  | e :: es, v :: vs => v ^ e * evalMonomialInt es vs

/-- The value of an encoded polynomial at an integer assignment. -/
def evalInt (p : PolynomialCode) (x : List ℤ) : ℤ :=
  (p.terms.map fun t => t.1 * evalMonomialInt t.2 x).sum

@[simp] theorem evalMonomialInt_nil (x : List ℤ) : evalMonomialInt [] x = 1 := rfl

@[simp] theorem evalInt_mk_nil (x : List ℤ) : evalInt ⟨[]⟩ x = 0 := rfl

@[simp] theorem evalInt_mk_cons (t : ℤ × MonomialCode) (ts : List (ℤ × MonomialCode))
    (x : List ℤ) :
    evalInt ⟨t :: ts⟩ x = t.1 * evalMonomialInt t.2 x + evalInt ⟨ts⟩ x := by
  simp [evalInt]

theorem evalMonomialInt_map_natCast :
    ∀ (m : MonomialCode) (x : List ℕ),
      evalMonomialInt m (x.map (Nat.cast : ℕ → ℤ)) = evalMonomial m x
  | [], _ => rfl
  | _ :: es, [] => by
    have ih : evalMonomialInt es [] = evalMonomial es [] := by
      simpa using evalMonomialInt_map_natCast es []
    simp only [List.map_nil, evalMonomialInt, evalMonomial, ih]
  | _ :: es, v :: vs => by
    simp only [List.map_cons, evalMonomialInt, evalMonomial,
      evalMonomialInt_map_natCast es vs]

/-- **The two evaluations agree on natural assignments.** This is what makes the natural and
integer formulations comparable: a natural root is an integer root of the same code. -/
theorem evalInt_map_natCast (p : PolynomialCode) (x : List ℕ) :
    evalInt p (x.map (Nat.cast : ℕ → ℤ)) = eval p x := by
  simp only [evalInt, eval, evalMonomialInt_map_natCast]

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.PolynomialCodeDenote
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

open MvPolynomial

noncomputable section

/-- Denotation of an exponent vector whose first entry refers to variable `i`. -/
private def denoteMonomialFrom : ℕ → MonomialCode → MvPolynomial ℕ ℤ
  | _, [] => 1
  | i, e :: es => X i ^ e * denoteMonomialFrom (i + 1) es

/-- The monomial denoted by an exponent vector: the `i`-th entry is the exponent of
variable `i`. -/
def denoteMonomial (e : MonomialCode) : MvPolynomial ℕ ℤ := denoteMonomialFrom 0 e

/-- The multivariate integer polynomial denoted by a code. -/
def denote (p : PolynomialCode) : MvPolynomial ℕ ℤ :=
  (p.terms.map fun t => C t.1 * denoteMonomial t.2).sum

@[simp] theorem denote_nil : (⟨[]⟩ : PolynomialCode).denote = 0 := rfl

theorem denote_singleton (c : ℤ) (e : MonomialCode) :
    (⟨[(c, e)]⟩ : PolynomialCode).denote = C c * denoteMonomial e := by
  simp [denote]

theorem denote_append (s t : List (ℤ × MonomialCode)) :
    (⟨s ++ t⟩ : PolynomialCode).denote =
      (⟨s⟩ : PolynomialCode).denote + (⟨t⟩ : PolynomialCode).denote := by
  simp [denote, List.map_append, List.sum_append]

private theorem denoteMonomialFrom_replicate_zero (i k : ℕ) :
    denoteMonomialFrom i (List.replicate k 0) = 1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, denoteMonomialFrom, ih]

/-- An all-zero exponent vector denotes `1`. -/
@[simp] theorem denoteMonomial_replicate_zero (k : ℕ) :
    denoteMonomial (List.replicate k 0) = 1 :=
  denoteMonomialFrom_replicate_zero 0 k

/-- Incrementing the exponent at index `k` multiplies the monomial by `X k`. Sound only
when the exponent vector is long enough to reach `k`: `List.set` past the end is silently a
no-op. Used by #11, where every exponent vector is padded to a fixed length. -/
theorem denoteMonomial_set :
    ∀ (e : MonomialCode) (k : ℕ), k < e.length →
      denoteMonomial (e.set k (e.getD k 0 + 1)) = denoteMonomial e * X k := by
  have aux : ∀ (e : MonomialCode) (i k : ℕ), k < e.length →
      denoteMonomialFrom i (e.set k (e.getD k 0 + 1)) =
        denoteMonomialFrom i e * X (i + k) := by
    intro e
    induction e with
    | nil => intro i k hk; simp at hk
    | cons a es ih =>
      intro i k hk
      cases k with
      | zero =>
        simp only [List.set_cons_zero, List.getD_cons_zero, denoteMonomialFrom, Nat.add_zero,
          pow_succ]
        ring
      | succ k =>
        have hk' : k < es.length := by simpa using hk
        simp only [List.set_cons_succ, List.getD_cons_succ, denoteMonomialFrom, ih (i + 1) k hk']
        have hi : i + 1 + k = i + (k + 1) := by omega
        rw [hi]
        ring
  intro e k hk
  simpa [denoteMonomial] using aux e 0 k hk

private theorem evalInt_denoteMonomialFrom (x : List ℤ) :
    ∀ (e : MonomialCode) (i : ℕ),
      MvPolynomial.eval (fun j => x.getD j 0) (denoteMonomialFrom i e) =
        evalMonomialInt e (x.drop i) := by
  intro e
  induction e with
  | nil => intro i; simp [denoteMonomialFrom]
  | cons a es ih =>
    intro i
    simp only [denoteMonomialFrom, map_mul, map_pow, eval_X, ih]
    by_cases hi : i < x.length
    · rw [List.drop_eq_getElem_cons hi]
      simp only [evalMonomialInt, List.getD_eq_getElem _ _ hi]
    · have hnil : x.drop i = [] := List.drop_eq_nil_of_le (le_of_not_gt hi)
      have hnil' : x.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, hnil', List.getD_eq_default _ _ (le_of_not_gt hi)]
      simp only [evalMonomialInt]

/-- **Evaluating the denotation agrees with `evalInt`**, for every integer assignment list.
Variables past the end of the list are read as `0` on both sides. -/
theorem evalInt_denote (p : PolynomialCode) (x : List ℤ) :
    MvPolynomial.eval (fun i => x.getD i 0) p.denote = p.evalInt x := by
  simp only [denote, evalInt]
  induction p.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, eval_C, ih]
    rw [denoteMonomial, evalInt_denoteMonomialFrom x t.2 0, List.drop_zero]

/-- **Evaluating the denotation agrees with `eval`**, for every natural assignment list: the
integer statement, restricted along the cast. -/
theorem eval_denote (p : PolynomialCode) (x : List ℕ) :
    MvPolynomial.eval (fun i => ((x.getD i 0 : ℕ) : ℤ)) p.denote = p.eval x := by
  have hx : (fun i => ((x.getD i 0 : ℕ) : ℤ)) = fun i => (x.map (Nat.cast : ℕ → ℤ)).getD i 0 := by
    funext i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[i]? <;> simp
  rw [← evalInt_map_natCast, ← evalInt_denote, hx]

end

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.ExistsCode
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

open MvPolynomial

variable {n m : ℕ}

/-- The variable-index contract: inputs first, then witnesses, contiguously. -/
def varIndex (n m : ℕ) : Fin n ⊕ Fin m → ℕ :=
  Sum.elim (fun i : Fin n => i.val) (fun j : Fin m => n + j.val)

/-- The contract, expressed through `finSumFinEquiv`. Injectivity and the bound are read
off from the equivalence, but every downstream statement is phrased in terms of `varIndex`
itself. -/
theorem varIndex_eq (n m : ℕ) : varIndex n m = fun v => ((finSumFinEquiv v : Fin (n + m)) : ℕ) := by
  funext v
  cases v <;> simp [varIndex]

theorem varIndex_lt (v : Fin n ⊕ Fin m) : varIndex n m v < n + m := by
  rw [varIndex_eq]
  exact (finSumFinEquiv v).isLt

/-- Multiply a code by the variable `k`, by incrementing the exponent at index `k` in every
term. Sound only when every exponent vector is long enough to reach `k`; see
`denote_mulX`. -/
private def mulX (k : ℕ) (q : PolynomialCode) : PolynomialCode :=
  ⟨q.terms.map fun t => (t.1, t.2.set k (t.2.getD k 0 + 1))⟩

private theorem denote_mulX_aux (k : ℕ) :
    ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, k < t.2.length) →
      (ts.map fun t : ℤ × MonomialCode =>
          C t.1 * denoteMonomial (t.2.set k (t.2.getD k 0 + 1))).sum =
        (ts.map fun t : ℤ × MonomialCode => C t.1 * denoteMonomial t.2).sum * X k := by
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons t ts ih =>
    intro hts
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs => hts s (List.mem_cons_of_mem _ hs),
      denoteMonomial_set t.2 k (hts t (List.mem_cons_self ..))]
    ring

private theorem denote_mulX {k : ℕ} {q : PolynomialCode}
    (hq : ∀ t ∈ q.terms, k < t.2.length) : (mulX k q).denote = q.denote * X k := by
  simp only [mulX, denote, List.map_map]
  exact denote_mulX_aux k q.terms hq

private theorem length_mem_mulX {k : ℕ} {q : PolynomialCode} {N : ℕ}
    (hq : ∀ t ∈ q.terms, t.2.length = N) :
    ∀ t ∈ (mulX k q).terms, t.2.length = N := by
  simp only [mulX]
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simpa using hq s hs

/-- Every polynomial in `n` input and `m` witness variables has a code, whose denotation is
literally the renaming of that polynomial along the variable contract.

The auxiliary conclusion — that every exponent vector has length exactly `n + m` — is what
makes the induction go through; `arity ≤ n + m` follows. -/
private theorem exists_code_aux (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ q : PolynomialCode, (∀ t ∈ q.terms, t.2.length = n + m) ∧
      q.denote = rename (varIndex n m) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨⟨[(r, List.replicate (n + m) 0)]⟩, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      simp [ht]
    · rw [denote_singleton, denoteMonomial_replicate_zero, mul_one, rename_C]
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hlen₁, hden₁⟩ := h₁
    obtain ⟨q₂, hlen₂, hden₂⟩ := h₂
    refine ⟨⟨q₁.terms ++ q₂.terms⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hlen₁ t h
      · exact hlen₂ t h
    · rw [denote_append, map_add, hden₁, hden₂]
  | mul_X p v h =>
    obtain ⟨q, hlen, hden⟩ := h
    refine ⟨mulX (varIndex n m v) q, length_mem_mulX hlen, ?_⟩
    rw [denote_mulX fun t ht => by rw [hlen t ht]; exact varIndex_lt v, hden, map_mul, rename_X]

/-- **Every finite-arity polynomial has a code.** The contract is denotation equality, not
evaluation agreement. -/
theorem exists_code (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ q : PolynomialCode, q.arity ≤ n + m ∧ q.denote = rename (varIndex n m) p := by
  obtain ⟨q, hlen, hden⟩ := exists_code_aux p
  refine ⟨q, ?_, hden⟩
  simp only [arity]
  have aux : ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, t.2.length = n + m) →
      (ts.map fun t : ℤ × MonomialCode => t.2.length).foldr max 0 ≤ n + m := by
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t ts ih =>
      intro hts
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (le_of_eq (hts t (List.mem_cons_self ..)))
        (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))
  exact aux q.terms hlen

private theorem getD_ofFn_append (x : Fin n → ℕ) (y : Fin m → ℕ) (v : Fin n ⊕ Fin m) :
    (List.ofFn x ++ List.ofFn y).getD (varIndex n m v) 0 = Sum.elim x y v := by
  cases v with
  | inl i =>
    have hi : varIndex n m (Sum.inl i) = (i : ℕ) := rfl
    rw [hi, List.getD_append _ _ _ _ (by simp)]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  | inr j =>
    have hj : varIndex n m (Sum.inr j) = n + (j : ℕ) := rfl
    rw [hj, List.getD_append_right _ _ _ _ (by simp)]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp

/-- Evaluating a code at inputs followed by witnesses agrees with evaluating the polynomial
it codes. Derived from the denotation contract via `eval_denote` and `eval_rename`, not by
pointwise reasoning about the code. -/
theorem eval_exists_code {p : MvPolynomial (Fin n ⊕ Fin m) ℤ} {q : PolynomialCode}
    (hq : q.denote = rename (varIndex n m) p) (x : Fin n → ℕ) (y : Fin m → ℕ) :
    q.eval (List.ofFn x ++ List.ofFn y) =
      MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ)) p := by
  have hassign :
      (fun i => (((List.ofFn x ++ List.ofFn y).getD i 0 : ℕ) : ℤ)) ∘ varIndex n m =
        Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ) := by
    funext v
    simp only [Function.comp_apply, getD_ofFn_append x y v]
    cases v <;> rfl
  rw [← eval_denote q (List.ofFn x ++ List.ofFn y), hq, eval_rename, hassign]

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.PolynomialCodePrimcodable
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- A `PolynomialCode` is exactly its list of terms. -/
def equivTerms : PolynomialCode ≃ List (ℤ × MonomialCode) where
  toFun := terms
  invFun := mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance : Primcodable PolynomialCode := Primcodable.ofEquiv _ equivTerms

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.Instantiate
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

@[simp] theorem eval_singleton (c : ℤ) (e : MonomialCode) (x : List ℕ) :
    eval ⟨[(c, e)]⟩ x = c * evalMonomial e x := by
  simp [eval]

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.Internal.ExpDioph
section
set_option autoImplicit true

namespace Hilbert10

variable {α β : Type}

/-- Syntax of exponential polynomials over `ℕ`. -/
inductive ExpTerm (α : Type) : Type
  | var : α → ExpTerm α
  | const : ℕ → ExpTerm α
  | add : ExpTerm α → ExpTerm α → ExpTerm α
  | mul : ExpTerm α → ExpTerm α → ExpTerm α
  | pow : ExpTerm α → ExpTerm α → ExpTerm α
  | div : ExpTerm α → ExpTerm α → ExpTerm α
  | mod : ExpTerm α → ExpTerm α → ExpTerm α
  | sub : ExpTerm α → ExpTerm α → ExpTerm α

namespace ExpTerm

/-- Value of an exponential term at an assignment. -/
def eval : ExpTerm α → (α → ℕ) → ℕ
  | var i, x => x i
  | const n, _ => n
  | add s t, x => s.eval x + t.eval x
  | mul s t, x => s.eval x * t.eval x
  | pow s t, x => s.eval x ^ t.eval x
  | div s t, x => s.eval x / t.eval x
  | mod s t, x => s.eval x % t.eval x
  | sub s t, x => s.eval x - t.eval x

/-- **The bridge.** Every exponential term denotes a Diophantine function.

One structural induction, each case a mathlib combinator; `pow` is where
`Pell.eq_pow_of_pell` enters, through `Dioph.pow_dioph`. -/
theorem diophFn (t : ExpTerm α) : Dioph.DiophFn fun x => t.eval x := by
  induction t with
  | var i => exact Dioph.proj_dioph i
  | const n => exact Dioph.const_dioph n
  | add s t hs ht => exact Dioph.add_dioph hs ht
  | mul s t hs ht => exact Dioph.mul_dioph hs ht
  | pow s t hs ht => exact Dioph.pow_dioph hs ht
  | div s t hs ht => exact Dioph.div_dioph hs ht
  | mod s t hs ht => exact Dioph.mod_dioph hs ht
  | sub s t hs ht => exact Dioph.sub_dioph hs ht

/-- Reindex the variables of a term. -/
def map (f : α → β) : ExpTerm α → ExpTerm β
  | var i => var (f i)
  | const n => const n
  | add s t => add (s.map f) (t.map f)
  | mul s t => mul (s.map f) (t.map f)
  | pow s t => pow (s.map f) (t.map f)
  | div s t => div (s.map f) (t.map f)
  | mod s t => mod (s.map f) (t.map f)
  | sub s t => sub (s.map f) (t.map f)

@[simp] theorem eval_map (f : α → β) (t : ExpTerm α) (x : β → ℕ) :
    (t.map f).eval x = t.eval (x ∘ f) := by
  induction t <;> simp_all [map, eval]

/-- Substitute a term for each variable. Unlike `map`, which only renames variables, this
replaces them by arbitrary terms — which is what an arithmetisation needs when a local
witness variable has to become a lookup into a coded sequence. -/
def subst (f : α → ExpTerm β) : ExpTerm α → ExpTerm β
  | var i => f i
  | const n => const n
  | add s t => add (s.subst f) (t.subst f)
  | mul s t => mul (s.subst f) (t.subst f)
  | pow s t => pow (s.subst f) (t.subst f)
  | div s t => div (s.subst f) (t.subst f)
  | mod s t => mod (s.subst f) (t.subst f)
  | sub s t => sub (s.subst f) (t.subst f)

@[simp] theorem eval_subst (f : α → ExpTerm β) (t : ExpTerm α) (v : β → ℕ) :
    (t.subst f).eval v = t.eval fun i => (f i).eval v := by
  induction t <;> simp_all [subst, eval]

end ExpTerm

/-- A set is exponential Diophantine when it is the projection of an equality between two
exponential terms. -/
def ExpDioph (S : Set (α → ℕ)) : Prop :=
  ∃ (β : Type) (s t : ExpTerm (α ⊕ β)),
    ∀ v, v ∈ S ↔ ∃ w : β → ℕ, s.eval (Sum.elim v w) = t.eval (Sum.elim v w)

namespace ExpDioph

/-- **Exponential Diophantine implies Diophantine.** The witnesses are projected away by
`Dioph.ex_dioph`, and the equation is `Dioph` by `Dioph.eq_dioph` applied to the two
`DiophFn`s from `ExpTerm.diophFn`. -/
theorem dioph {S : Set (α → ℕ)} (h : ExpDioph S) : Dioph S := by
  obtain ⟨β, s, t, hst⟩ := h
  have heq : Dioph {z : α ⊕ β → ℕ | s.eval z = t.eval z} :=
    Dioph.eq_dioph s.diophFn t.diophFn
  exact (Dioph.ex_dioph heq).ext fun v => (hst v).symm

/-- `ExpDioph` is closed under conjunction, with the two witness blocks combined. This is
what makes a *system* of constraints expressible, which every arithmetisation needs. -/
theorem and {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∩ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  -- Reindex each equation into the combined witness block `β ⊕ γ`.
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .add (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro ⟨hv₁, hv₂⟩
    obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv₁
    obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv₂
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    have e := key (Sum.elim w₁ w₂)
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
    omega
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    refine ⟨(h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩, (h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩⟩

/-- `ExpDioph` is closed under disjunction, via the *product* of the two symmetric equality
gaps: a product of naturals vanishes exactly when one factor does. Finite dispatch over a fixed
program's instruction list (#45) is repeated use of this, which is why it is worth having
alongside `and` rather than routing through complements. -/
theorem or {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∪ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .mul (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro (hv | hv)
    · obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv
      refine ⟨Sum.elim w₁ (fun _ => 0), ?_⟩
      have e := key (Sum.elim w₁ (fun _ => 0))
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inl (by omega))
    · obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv
      refine ⟨Sum.elim (fun _ => 0) w₂, ?_⟩
      have e := key (Sum.elim (fun _ => 0) w₂)
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inr (by omega))
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    rcases Nat.mul_eq_zero.mp hw with h | h
    · exact Or.inl ((h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩)
    · exact Or.inr ((h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩)

/-- `ExpDioph` respects extensional equality of relations. -/
theorem congr {S T : Set (α → ℕ)} (h : ExpDioph S) (hST : ∀ v, v ∈ S ↔ v ∈ T) :
    ExpDioph T := by
  obtain ⟨β, s, t, hst⟩ := h
  exact ⟨β, s, t, fun v => (hST v).symm.trans (hst v)⟩

/-- Reindexing the variables of an exponential Diophantine set. -/
theorem reindex {S : Set (α → ℕ)} (h : ExpDioph S) (f : α → β) :
    ExpDioph {v : β → ℕ | (v ∘ f) ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  refine ⟨γ, s.map (Sum.map f id), t.map (Sum.map f id), fun v => ?_⟩
  have e : ∀ w : γ → ℕ,
      Sum.elim v w ∘ Sum.map f id = Sum.elim (v ∘ f) w := by
    intro w
    funext z
    cases z <;> rfl
  simp only [Set.mem_ofPred_eq, ExpTerm.eval_map, e]
  exact hst (v ∘ f)

/-- Projecting away the last block of variables. Mirrors `Dioph.ex_dioph`; this is the
primary projection operation, not a variant of another lemma. -/
theorem ex {S : Set (α ⊕ β → ℕ)} (h : ExpDioph S) :
    ExpDioph {v : α → ℕ | ∃ w : β → ℕ, Sum.elim v w ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  -- Combine the projected block with the existing witnesses.
  let f : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ) :=
    Sum.elim (Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))) (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ, s.map f, t.map f, fun v => ?_⟩
  have e : ∀ (w : β → ℕ) (u : γ → ℕ),
      Sum.elim v (Sum.elim w u) ∘ f = Sum.elim (Sum.elim v w) u := by
    intro w u
    funext z
    rcases z with (a | b) | c <;> rfl
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := (hst (Sum.elim v w)).mp hw
    exact ⟨Sum.elim w u, by simpa only [ExpTerm.eval_map, e w u] using hu⟩
  · rintro ⟨wu, hwu⟩
    refine ⟨wu ∘ Sum.inl, (hst _).mpr ⟨wu ∘ Sum.inr, ?_⟩⟩
    have := hwu
    simp only [ExpTerm.eval_map] at this
    rwa [show Sum.elim v wu ∘ f
        = Sum.elim (Sum.elim v (wu ∘ Sum.inl)) (wu ∘ Sum.inr) by
      funext z; rcases z with (a | b) | c <;> rfl] at this

/-- `≤` between exponential terms, via a slack witness. -/
theorem of_le {s t : ExpTerm α} : ExpDioph {v | s.eval v ≤ t.eval v} := by
  refine ⟨Unit, .add (s.map Sum.inl) (.var (Sum.inr ())), t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega

/-- `<` between exponential terms, via a slack witness. -/
theorem of_lt {s t : ExpTerm α} : ExpDioph {v | s.eval v < t.eval v} := by
  refine ⟨Unit, .add (.add (s.map Sum.inl) (.var (Sum.inr ()))) (.const 1),
    t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v - 1, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega

/-- Any equation between exponential terms with no witnesses is exponential Diophantine. -/
theorem of_eq {s t : ExpTerm α} : ExpDioph {v | s.eval v = t.eval v} := by
  refine ⟨PEmpty, s.map Sum.inl, t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval_map]
  exact ⟨fun h => ⟨PEmpty.elim, by simpa using h⟩, fun ⟨_, hw⟩ => by simpa using hw⟩

/-- The trivial condition. Needed as the base case of a finite conjunction, and as the branch
a statically false side condition collapses to. -/
theorem of_true : ExpDioph (Set.univ : Set (α → ℕ)) :=
  (of_eq (s := (.const 0 : ExpTerm α)) (t := .const 0)).congr fun _ => by simp

/-- A conjunction indexed by a list. Distinct from `ex`, whose quantifier ranges over an input
of the problem: the length here is fixed when the condition is written down. -/
theorem list_and {ι : Type} {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ∀ l : List ι, ExpDioph {v | ∀ i ∈ l, v ∈ S i}
  | [] => of_true.congr fun _ => by simp
  | i :: l => (((h i).and (list_and h l)).congr fun v => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ⟨hi, hl⟩ j (rfl | hj)
        · exact hi
        · exact hl j hj
      · intro hall
        exact ⟨hall i (Or.inl rfl), fun j hj => hall j (Or.inr hj)⟩)

/-- **A finite conjunction over a fixed index type.** The number of conjuncts is determined by
the problem, not by its input, so this adds no quantifier: it unfolds to nested `and`. -/
theorem fin_and {ι : Type} [Finite ι] {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ExpDioph {v | ∀ i, v ∈ S i} := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (list_and h (Finset.univ : Finset ι).toList).congr fun v => by
    simp [Finset.mem_toList]

end ExpDioph

namespace ExpTerm

/-- The sum of a finite family of terms. -/
noncomputable def sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) : ExpTerm α :=
  (((Finset.univ : Finset ι).toList).map t).foldr ExpTerm.add (ExpTerm.const 0)

theorem eval_foldr_add (v : α → ℕ) :
    ∀ l : List (ExpTerm α),
      (l.foldr ExpTerm.add (ExpTerm.const 0)).eval v = (l.map (fun t => t.eval v)).sum
  | [] => rfl
  | t :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, eval]
    rw [eval_foldr_add v l]

@[simp] theorem eval_sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) (v : α → ℕ) :
    (sumTerm t).eval v = ∑ i, (t i).eval v := by
  rw [sumTerm, eval_foldr_add, List.map_map]
  exact Finset.sum_map_toList Finset.univ fun i => (t i).eval v

end ExpTerm

end Hilbert10

end

-- Source module Hilbert10.Internal.TupleCoding
section
set_option autoImplicit true

namespace Hilbert10

variable {α : Type}

/-- A tuple as one number, pairing to the right. -/
def tupleCode : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (tupleCode fun i => v i.succ)

/-- Drop the first `i` components of a code. -/
def tupleDrop : ℕ → ℕ → ℕ
  | 0, z => z
  | i + 1, z => tupleDrop i z.unpair.2

/-- The decoder: component `i` is the first half of what is left after dropping `i`. -/
def tupleDecode (n : ℕ) (z : ℕ) : Fin n → ℕ := fun i => (tupleDrop i z).unpair.1

@[simp] theorem tupleCode_zero (v : Fin 0 → ℕ) : tupleCode v = 0 := rfl

theorem tupleCode_succ {n : ℕ} (v : Fin (n + 1) → ℕ) :
    tupleCode v = Nat.pair (v 0) (tupleCode fun i => v i.succ) := rfl

/-- **The round trip.** -/
theorem tupleDecode_tupleCode : ∀ {n : ℕ} (v : Fin n → ℕ), tupleDecode n (tupleCode v) = v
  | 0, v => funext fun i => i.elim0
  | n + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · change (tupleDrop 0 (tupleCode v)).unpair.1 = v 0
      rw [tupleCode_succ]
      simp [tupleDrop]
    · intro j
      change (tupleDrop ((j : ℕ) + 1) (tupleCode v)).unpair.1 = v j.succ
      rw [tupleCode_succ]
      have : tupleDrop ((j : ℕ) + 1) (Nat.pair (v 0) (tupleCode fun i => v i.succ))
          = tupleDrop (j : ℕ) (tupleCode fun i => v i.succ) := by
        simp [tupleDrop]
      rw [this]
      exact congrFun (tupleDecode_tupleCode (fun i => v i.succ)) j

private theorem computable_tupleDrop (i : ℕ) : Computable (tupleDrop i) := by
  induction i with
  | zero => exact Computable.id
  | succ i ih =>
    have h : Computable fun z : ℕ => z.unpair.2 :=
      Computable.snd.comp (Primrec.unpair.to_comp)
    exact (ih.comp h).of_eq fun z => rfl

/-- The decoder at a fixed arity is computable. Transferred through the `List.Vector`
equivalence that `Primcodable (Fin n → ℕ)` is built from. -/
theorem computable_tupleDecode (n : ℕ) : Computable (tupleDecode n) := by
  have h1 : Computable fun z : ℕ =>
      List.Vector.ofFn (fun i : Fin n => (tupleDrop i z).unpair.1) :=
    Computable.vector_ofFn fun i => Computable.fst.comp
      (Primrec.unpair.to_comp.comp (computable_tupleDrop i))
  have h2 := (Primrec.of_equiv_symm (e := (Equiv.vectorEquivFin ℕ n).symm)).to_comp.comp h1
  refine h2.of_eq fun z => ?_
  funext i
  simp [Equiv.vectorEquivFin, tupleDecode]

/-- `Nat.pair` is piecewise polynomial, so its graph is a union of two polynomial conditions. -/
theorem expDioph_pair (a b c : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.pair (a.eval v) (b.eval v) = c.eval v} := by
  refine (ExpDioph.or
    (ExpDioph.and (ExpDioph.of_lt (s := a) (t := b))
      (ExpDioph.of_eq (s := c) (t := .add (.mul b b) a)))
    (ExpDioph.and (ExpDioph.of_le (s := b) (t := a))
      (ExpDioph.of_eq (s := c) (t := .add (.add (.mul a a) a) b)))).congr fun v => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ExpTerm.eval, Nat.pair]
  by_cases h : a.eval v < b.eval v
  · rw [if_pos h]
    constructor
    · rintro (⟨-, hc⟩ | ⟨hle, -⟩)
      · exact hc.symm
      · omega
    · intro hc
      exact Or.inl ⟨h, hc.symm⟩
  · rw [if_neg h]
    constructor
    · rintro (⟨hlt, -⟩ | ⟨-, hc⟩)
      · omega
      · exact hc.symm
    · intro hc
      exact Or.inr ⟨by omega, hc.symm⟩

/-- **The encoder's graph.** The tuple sits on `Fin n` variables and its code on the extra one;
the induction adds one existential per component, which is `finite existential composition` and
not a quantifier over anything the problem supplies. -/
theorem expDioph_tupleCode_graph :
    ∀ n : ℕ, ExpDioph {u : (Fin n ⊕ Unit) → ℕ |
      tupleCode (fun i => u (.inl i)) = u (.inr ())}
  | 0 => by
    refine (ExpDioph.of_eq (s := .const 0) (t := .var (.inr ()))).congr fun u => ?_
    simp [Set.mem_ofPred_eq, ExpTerm.eval]
  | n + 1 => by
    -- `f` places the induction hypothesis' variables inside the larger block
    let f : Fin n ⊕ Unit → (Fin (n + 1) ⊕ Unit) ⊕ Unit :=
      Sum.elim (fun i => .inl (.inl i.succ)) (fun _ => .inr ())
    refine (ExpDioph.congr (ExpDioph.ex (ExpDioph.and
      (ExpDioph.reindex (expDioph_tupleCode_graph n) f)
      (expDioph_pair (.var (.inl (.inl 0))) (.var (.inr ())) (.var (.inl (.inr ()))))))
      fun u => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp, ExpTerm.eval, f,
      Sum.elim_inl, Sum.elim_inr, tupleCode_succ]
    constructor
    · rintro ⟨w, h1, h2⟩
      rw [← h2, h1]
    · intro h
      exact ⟨fun _ => tupleCode (fun i : Fin n => u (.inl i.succ)), rfl, by rw [← h]⟩

end Hilbert10

end

-- Source module Hilbert10.Internal.ConfigCoding
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- Digit `i` of `code`, reading `code` in base `2 ^ w`. -/
def configField (w code i : ℕ) : ℕ := code / (2 ^ w) ^ i % 2 ^ w

theorem configField_zero (w x : ℕ) : configField w x 0 = x % 2 ^ w := by
  simp [configField]

theorem configField_succ (w x i : ℕ) : configField w x (i + 1) = configField w (x / 2 ^ w) i := by
  rw [configField, configField, Nat.div_div_eq_div_mul,
    show (2 ^ w) ^ (i + 1) = 2 ^ w * (2 ^ w) ^ i by ring]

theorem configField_lt (w x i : ℕ) : configField w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- Fields below `i` depend only on `code % (2 ^ w) ^ i`. -/
theorem configField_of_mod {w x i j : ℕ} (hj : j < i) :
    configField w (x % (2 ^ w) ^ i) j = configField w x j := by
  have key : ∀ y : ℕ, configField w y j = y % (2 ^ w) ^ (j + 1) / (2 ^ w) ^ j := by
    intro y
    rw [configField, show (2 ^ w) ^ (j + 1) = (2 ^ w) ^ j * 2 ^ w by ring,
      Nat.mod_mul_right_div_self]
  rw [key, key, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj)]

/-- Fields above `i` depend only on `code / (2 ^ w) ^ (i + 1)`. -/
theorem configField_div {w x i j : ℕ} (h : i < j) :
    configField w (x / (2 ^ w) ^ (i + 1)) (j - (i + 1)) = configField w x j := by
  rw [configField, configField, Nat.div_div_eq_div_mul, ← pow_add,
    show i + 1 + (j - (i + 1)) = j by omega]

/-- Overwrite digit `i` of `code` with `value`, in base `2 ^ w`. Total: the low part is kept,
the old digit dropped, and the high part shifted back into place. -/
def setField (w code i value : ℕ) : ℕ :=
  code % (2 ^ w) ^ i + value * (2 ^ w) ^ i + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1)

/-- `setField` regrouped so that everything above digit `i` is a single multiple of
`(2 ^ w) ^ i`. Every lemma below is a division or a modulus applied to this form. -/
theorem setField_eq (w code i value : ℕ) :
    setField w code i value
      = code % (2 ^ w) ^ i + (value + code / (2 ^ w) ^ (i + 1) * 2 ^ w) * (2 ^ w) ^ i := by
  rw [setField, show (2 ^ w) ^ (i + 1) = (2 ^ w) ^ i * 2 ^ w by ring]
  ring

theorem setField_mod (w code i value : ℕ) :
    setField w code i value % (2 ^ w) ^ i = code % (2 ^ w) ^ i := by
  rw [setField_eq, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ dvd_rfl]

/-- The written value is bounded, so the high part is untouched. -/
theorem setField_div {w code i value : ℕ} (hv : value < 2 ^ w) :
    setField w code i value / (2 ^ w) ^ (i + 1) = code / (2 ^ w) ^ (i + 1) := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  rw [show setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) from rfl,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) (i + 1)), Nat.div_eq_of_lt hlow,
    Nat.zero_add]

/-- **Read after write.** -/
theorem configField_setField_self {w code i value : ℕ} (hv : value < 2 ^ w) :
    configField w (setField w code i value) i = value := by
  rw [configField, setField_eq,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) i),
    Nat.div_eq_of_lt (Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i)),
    Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- **Read another field.** -/
theorem configField_setField_of_ne {w code i value j : ℕ} (hv : value < 2 ^ w) (hj : j ≠ i) :
    configField w (setField w code i value) j = configField w code j := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [← configField_of_mod h, setField_mod, configField_of_mod h]
  · have h : i < j := by omega
    rw [← configField_div h, setField_div hv, configField_div h]

/-- Writing a field inside range keeps the number inside range. -/
theorem setField_lt {w n code i value : ℕ} (hc : code < (2 ^ w) ^ n) (hi : i < n)
    (hv : value < 2 ^ w) : setField w code i value < (2 ^ w) ^ n := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  have hhigh : code / (2 ^ w) ^ (i + 1) < (2 ^ w) ^ (n - (i + 1)) := by
    refine Nat.div_lt_of_lt_mul ?_
    calc code < (2 ^ w) ^ n := hc
      _ = (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (n - (i + 1)) := by
          rw [← pow_add]; congr 1; omega
  calc setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := rfl
    _ < (2 ^ w) ^ (i + 1) + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := by omega
    _ = (code / (2 ^ w) ^ (i + 1) + 1) * (2 ^ w) ^ (i + 1) := by ring
    _ ≤ (2 ^ w) ^ (n - (i + 1)) * (2 ^ w) ^ (i + 1) := Nat.mul_le_mul_right _ hhigh
    _ = (2 ^ w) ^ n := by rw [← pow_add]; congr 1; omega

/-- The base-`2 ^ w` code of a field vector: `f i` in place `i`. -/
def fieldsCode (w : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ)

theorem fieldsCode_succ (w n : ℕ) (f : Fin (n + 1) → ℕ) :
    fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl

theorem fieldsCode_lt {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    fieldsCode w f < (2 ^ w) ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [fieldsCode]
  | succ n ih =>
    intro f hf
    have hrest : fieldsCode w (f ∘ Fin.succ) < (2 ^ w) ^ n := ih fun i => hf i.succ
    calc fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl
      _ < 2 ^ w + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := by have := hf 0; omega
      _ = 2 ^ w * (fieldsCode w (f ∘ Fin.succ) + 1) := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ n := Nat.mul_le_mul_left _ hrest
      _ = (2 ^ w) ^ (n + 1) := by ring

@[simp] theorem fieldsCode_const_zero (w : ℕ) : ∀ {n : ℕ}, fieldsCode w (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [fieldsCode_succ, show ((fun _ : Fin (n + 1) => 0) ∘ Fin.succ) = fun _ : Fin n => 0 from rfl,
      fieldsCode_const_zero w]
    simp

theorem field_fieldsCode {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    ∀ i : Fin n, configField w (fieldsCode w f) i = f i := by
  intro n
  induction n with
  | zero => intro f _ i; exact i.elim0
  | succ n ih =>
    intro f hf i
    refine Fin.cases ?_ ?_ i
    · rw [show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, fieldsCode_succ, configField_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · intro j
      rw [Fin.val_succ, configField_succ, fieldsCode_succ,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i => hf i.succ) j

/-- Every number below `(2 ^ w) ^ n` is the code of its own first `n` fields. -/
theorem fieldsCode_configField {w : ℕ} : ∀ {n z : ℕ}, z < (2 ^ w) ^ n →
    fieldsCode w (fun i : Fin n => configField w z i) = z := by
  intro n
  induction n with
  | zero => intro z hz; simp only [pow_zero] at hz; simpa [fieldsCode] using (by omega : 0 = z)
  | succ n ih =>
    intro z hz
    have hz' : z / 2 ^ w < (2 ^ w) ^ n := by
      refine Nat.div_lt_of_lt_mul ?_
      calc z < (2 ^ w) ^ (n + 1) := hz
        _ = 2 ^ w * (2 ^ w) ^ n := by ring
    rw [fieldsCode_succ,
      show ((fun i : Fin (n + 1) => configField w z i) ∘ Fin.succ)
          = fun i : Fin n => configField w (z / 2 ^ w) i from by
        funext i; simp only [Function.comp_apply, Fin.val_succ]; exact configField_succ w z i,
      ih hz', show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, configField_zero]
    exact Nat.mod_add_div z (2 ^ w)

/-- Two numbers below `(2 ^ w) ^ n` with the same first `n` fields are equal. This is the
extensionality principle every `configCode` computation below goes through. -/
theorem eq_of_configField_eq {w n x y : ℕ} (hx : x < (2 ^ w) ^ n) (hy : y < (2 ^ w) ^ n)
    (h : ∀ i < n, configField w x i = configField w y i) : x = y := by
  rw [← fieldsCode_configField hx, ← fieldsCode_configField hy]
  exact congrArg _ (funext fun i => h i i.isLt)

/-- A configuration as a number: the program counter in digit `0`, register `i` in digit
`i + 1`, base `2 ^ w`. -/
def configCode (w : ℕ) (c : Config k) : ℕ := fieldsCode w (@Fin.cons k (fun _ => ℕ) c.pc c.regs)

/-- `c` fits in width `w` when its program counter and every register are below `2 ^ w`. -/
def FitsConfig (w : ℕ) (c : Config k) : Prop := c.pc < 2 ^ w ∧ ∀ r, c.regs r < 2 ^ w

theorem configFields_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    ∀ i : Fin (k + 1), @Fin.cons k (fun _ => ℕ) c.pc c.regs i < 2 ^ w := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa using h.1
  · intro r; simpa using h.2 r

theorem field_configCode_zero {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configField w (configCode w c) 0 = c.pc := by
  have := field_fieldsCode (configFields_lt h) 0
  simpa [configCode] using this

theorem field_configCode_succ {w : ℕ} {c : Config k} (h : FitsConfig w c) (r : Fin k) :
    configField w (configCode w c) ((r : ℕ) + 1) = c.regs r := by
  have := field_fieldsCode (configFields_lt h) r.succ
  simpa [configCode] using this

theorem configCode_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < (2 ^ w) ^ (k + 1) :=
  fieldsCode_lt (configFields_lt h)

/-- The bound in the shape `BlockPacking` wants: a configuration is a datum of width
`w * (k + 1)`. -/
theorem configCode_lt_two_pow {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1)) := by
  rw [pow_mul]; exact configCode_lt h

theorem configCode_injective {w : ℕ} {c₁ c₂ : Config k} (h₁ : FitsConfig w c₁)
    (h₂ : FitsConfig w c₂) (h : configCode w c₁ = configCode w c₂) : c₁ = c₂ := by
  have hpc : c₁.pc = c₂.pc := by
    rw [← field_configCode_zero h₁, ← field_configCode_zero h₂, h]
  have hregs : c₁.regs = c₂.regs := by
    funext r
    rw [← field_configCode_succ h₁ r, ← field_configCode_succ h₂ r, h]
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, hregs⟩

/-- The exhaustive partition of a field index: the program counter, or one register. -/
theorem index_cases {i : ℕ} (hi : i < k + 1) : i = 0 ∨ ∃ r : Fin k, (r : ℕ) + 1 = i := by
  cases i with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨⟨n, by omega⟩, rfl⟩

/-- Jumping: writing the program counter field is exactly the code of the jumped-to
configuration. -/
theorem configCode_setPc {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w) :
    configCode w (⟨j, c.regs⟩ : Config k) = setField w (configCode w c) 0 j := by
  have hfit : FitsConfig w (⟨j, c.regs⟩ : Config k) := ⟨hj, h.2⟩
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨r, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_self hj]
  · rw [field_configCode_succ hfit r, configField_setField_of_ne hj (by omega),
      field_configCode_succ h r]

/-- Jumping and updating one register at once. Both machine instructions have this shape, and
this is the only place `configCode` is computed field by field. -/
theorem configCode_update {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w)
    (r : Fin k) {v : ℕ} (hv : v < 2 ^ w) :
    configCode w (⟨j, Function.update c.regs r v⟩ : Config k)
      = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) v := by
  have hfit : FitsConfig w (⟨j, Function.update c.regs r v⟩ : Config k) := by
    refine ⟨hj, fun s => ?_⟩
    rcases eq_or_ne s r with rfl | hs
    · simpa using hv
    · simpa [Function.update_of_ne hs] using h.2 s
  have hr : (r : ℕ) + 1 < k + 1 := by have := r.isLt; omega
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) hr hv) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨s, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_of_ne hv (by omega),
      configField_setField_self hj]
  · rw [field_configCode_succ hfit s]
    rcases eq_or_ne s r with rfl | hs
    · rw [configField_setField_self hv]
      simp
    · have hsr : (s : ℕ) ≠ (r : ℕ) := fun hh => hs (Fin.ext hh)
      rw [configField_setField_of_ne hv (by omega), configField_setField_of_ne hj (by omega),
        field_configCode_succ h s]
      simp [Function.update_of_ne hs]

/-- The configuration a number codes, read field by field. -/
def decodeConfig (w z : ℕ) : Config k :=
  ⟨configField w z 0, fun r => configField w z ((r : ℕ) + 1)⟩

/-- Unconditional: every extracted field is a remainder modulo `2 ^ w`. -/
theorem fits_decodeConfig {w z : ℕ} : FitsConfig w (decodeConfig (k := k) w z) :=
  ⟨configField_lt w z 0, fun r => configField_lt w z ((r : ℕ) + 1)⟩

theorem configCode_decodeConfig {w z : ℕ} (hz : z < 2 ^ (w * (k + 1))) :
    configCode w (decodeConfig (k := k) w z) = z := by
  rw [pow_mul] at hz
  rw [configCode,
    show @Fin.cons k (fun _ => ℕ) (decodeConfig (k := k) w z).pc (decodeConfig (k := k) w z).regs
        = fun i : Fin (k + 1) => configField w z i from by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro r; rw [Fin.cons_succ, Fin.val_succ]; rfl]
  exact fieldsCode_configField hz

theorem decodeConfig_configCode {w : ℕ} {c : Config k} (hc : FitsConfig w c) :
    decodeConfig w (configCode w c) = c := by
  obtain ⟨p, r⟩ := c
  simp only [decodeConfig, Config.mk.injEq]
  exact ⟨field_configCode_zero hc, funext fun s => field_configCode_succ hc s⟩

/-- The encoded effect of the single instruction `I` sitting at index `p`. The first conjunct
pins the program counter, which is what makes the disjunction below exclusive. -/
def Instr.EncodedStep (w p : ℕ) : Instr k → ℕ → ℕ → Prop
  | .inc r j => fun b a =>
      configField w b 0 = p ∧ j < 2 ^ w ∧ configField w b ((r : ℕ) + 1) + 1 < 2 ^ w ∧
        a = setField w (setField w b 0 j) ((r : ℕ) + 1) (configField w b ((r : ℕ) + 1) + 1)
  | .dec r jpos jzero => fun b a =>
      configField w b 0 = p ∧
        ((configField w b ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧ a = setField w b 0 jzero) ∨
          (0 < configField w b ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
            a = setField w (setField w b 0 jpos) ((r : ℕ) + 1)
              (configField w b ((r : ℕ) + 1) - 1)))

/-- The disjunction over a suffix of the program whose first instruction sits at index `p`. -/
def encodedStepFrom (w : ℕ) : ℕ → Program k → ℕ → ℕ → Prop
  | _, [], _, _ => False
  | p, I :: rest, b, a => I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a

/-- **One step of a fixed program, as a relation between two codes.** -/
def EncodedStep (P : Program k) (w b a : ℕ) : Prop := encodedStepFrom w 0 P b a

/-- The disjunction, read as a bounded existential over instruction indices. -/
theorem encodedStepFrom_iff (w : ℕ) : ∀ (L : Program k) (p b a : ℕ),
    encodedStepFrom w p L b a ↔ ∃ q, ∃ _ : q < L.length, (L[q]).EncodedStep w (p + q) b a := by
  intro L
  induction L with
  | nil => intro p b a; simp [encodedStepFrom]
  | cons I rest ih =>
    intro p b a
    rw [show encodedStepFrom w p (I :: rest) b a
        = (I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a) from rfl, ih]
    constructor
    · rintro (hI | ⟨q, hq, hstep⟩)
      · exact ⟨0, by simp, by simpa using hI⟩
      · exact ⟨q + 1, by simpa using hq, by simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep⟩
    · rintro ⟨q, hq, hstep⟩
      cases q with
      | zero => exact Or.inl (by simpa using hstep)
      | succ q =>
        refine Or.inr ⟨q, by simpa using hq, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep

theorem encodedStep_iff_exists {P : Program k} {w b a : ℕ} :
    EncodedStep P w b a ↔ ∃ q, ∃ _ : q < P.length, (P[q]).EncodedStep w q b a := by
  rw [EncodedStep]
  simpa using encodedStepFrom_iff w P 0 b a

/-- The instruction at the current program counter, encoded, is satisfied by exactly the code of
the successor configuration — and only when that successor fits. -/
theorem instr_encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    (P[c.pc]'hpc).EncodedStep w c.pc (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  have hstep : step P c = (P[c.pc]'hpc).exec c.regs :=
    step_of_getElem? (List.getElem?_eq_getElem hpc)
  have hpc0 : configField w (configCode w c) 0 = c.pc := field_configCode_zero hc
  rcases hI : (P[c.pc]'hpc) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
  · -- `inc r j`
    have hexec : step P c = ⟨j, Function.update c.regs r (c.regs r + 1)⟩ := by
      rw [hstep, hI]; rfl
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z ↔
        (j < 2 ^ w ∧ c.regs r + 1 < 2 ^ w ∧
          z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) (c.regs r + 1)) := by
      rw [show Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧ j < 2 ^ w ∧
              configField w (configCode w c) ((r : ℕ) + 1) + 1 < 2 ^ w ∧
              z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1)
                (configField w (configCode w c) ((r : ℕ) + 1) + 1)) from rfl, hreg]
      exact and_iff_right hpc0
    rw [hE, hexec]
    constructor
    · rintro ⟨hj, hv, hz⟩
      refine ⟨⟨hj, fun s => ?_⟩, by rw [hz, configCode_update hc hj r hv]⟩
      rcases eq_or_ne s r with rfl | hs
      · simpa using hv
      · simpa [Function.update_of_ne hs] using hc.2 s
    · rintro ⟨hfit, hz⟩
      have hj : j < 2 ^ w := hfit.1
      have hv : c.regs r + 1 < 2 ^ w := by simpa using hfit.2 r
      exact ⟨hj, hv, by rw [hz, configCode_update hc hj r hv]⟩
  · -- `dec r jpos jzero`
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z ↔
        ((c.regs r = 0 ∧ jzero < 2 ^ w ∧ z = setField w (configCode w c) 0 jzero) ∨
          (0 < c.regs r ∧ jpos < 2 ^ w ∧
            z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
              (c.regs r - 1))) := by
      rw [show Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧
              ((configField w (configCode w c) ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧
                  z = setField w (configCode w c) 0 jzero) ∨
                (0 < configField w (configCode w c) ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
                  z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
                    (configField w (configCode w c) ((r : ℕ) + 1) - 1)))) from rfl,
        hreg]
      exact and_iff_right hpc0
    rw [hE]
    rcases Nat.eq_zero_or_pos (c.regs r) with hz | hz
    · have hexec : step P c = ⟨jzero, c.regs⟩ := by rw [hstep, hI]; simp [Instr.exec, hz]
      rw [hexec]
      constructor
      · rintro (⟨-, hj, h⟩ | ⟨h, -, -⟩)
        · exact ⟨⟨hj, hc.2⟩, by rw [h, configCode_setPc hc hj]⟩
        · omega
      · rintro ⟨hfit, h⟩
        exact Or.inl ⟨hz, hfit.1, by rw [h, configCode_setPc hc hfit.1]⟩
    · have hexec : step P c = ⟨jpos, Function.update c.regs r (c.regs r - 1)⟩ := by
        rw [hstep, hI]; simp [Instr.exec, Nat.ne_of_gt hz]
      have hv : c.regs r - 1 < 2 ^ w := by have := hc.2 r; omega
      rw [hexec]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, hj, h⟩)
        · omega
        · refine ⟨⟨hj, fun s => ?_⟩, by rw [h, configCode_update hc hj r hv]⟩
          rcases eq_or_ne s r with rfl | hs
          · simpa using hv
          · simpa [Function.update_of_ne hs] using hc.2 s
      · rintro ⟨hfit, h⟩
        exact Or.inr ⟨hz, hfit.1, by rw [h, configCode_update hc hfit.1 r hv]⟩

/-- **The headline theorem.** For an in-range configuration that fits, the encoded step relation
holds of exactly one number, and only when the real successor fits too.

The successor-fit conjunct is not decoration. `setField` is permissive, so an out-of-range
written value carries into the next field and the resulting code is still bounded: with `w = 2`,
`[inc 0 1, dec 1 2 2]` from `⟨0, ![3, 0]⟩` would encode `⟨1, ![4, 0]⟩` as `17`, whose digits are
`(1, 0, 1)`, and the encoded run would then decrement the carried `1` and terminate at `0` where
the machine terminates at `4`. Every code stays below the bound throughout, so no outer block
constraint catches it. The per-instruction bound conjuncts are what rule it out, and #48 needs
them because the successor-fit hypothesis is not available during soundness.

Only in-range configurations get a case. `Accepts` never steps its terminal configuration, so
there is no out-of-range branch to add — and adding one would cost a disequality guard in every
disjunct downstream. -/
theorem encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  rw [encodedStep_iff_exists]
  constructor
  · rintro ⟨q, hq, hstep⟩
    have hqc : q = c.pc := by
      rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
        · rw [hI] at hstep
          have := hstep.1
          rw [field_configCode_zero hc] at this
          omega
    subst hqc
    exact (instr_encodedStep_iff hc hpc).mp hstep
  · intro h
    exact ⟨c.pc, hpc, (instr_encodedStep_iff hc hpc).mpr h⟩

/-- Completeness, in the form #47 uses: the intended successor is related. -/
theorem encodedStep_configCode {P : Program k} {w : ℕ} {c : Config k} (hc : FitsConfig w c)
    (hs : FitsConfig w (step P c)) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) (configCode w (step P c)) :=
  (encodedStep_iff hc hpc).mpr ⟨hs, rfl⟩

/-- The program counter of a related code is in range. #48 needs this before it can apply
`encodedStep_iff`, and the relation already contains it: every disjunct pins the field. -/
theorem configField_zero_lt_of_encodedStep {P : Program k} {w b a : ℕ}
    (h : EncodedStep P w b a) : configField w b 0 < P.length := by
  obtain ⟨q, hq, hstep⟩ := encodedStep_iff_exists.mp h
  rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
    · rw [hI] at hstep
      rw [hstep.1]
      exact hq

/-- **Soundness of one step, decoded.** Only the bound on `b` is needed: the strengthened
`encodedStep_iff` already proves that the real successor fits and that `a` is its exact code. -/
theorem decodeConfig_step_of_encodedStep {P : Program k} {w b a : ℕ}
    (hb : b < 2 ^ (w * (k + 1))) (h : EncodedStep P w b a) :
    decodeConfig w a = step P (decodeConfig (k := k) w b) := by
  have hc : FitsConfig w (decodeConfig (k := k) w b) := fits_decodeConfig
  have hcode : configCode w (decodeConfig (k := k) w b) = b := configCode_decodeConfig hb
  have hpc : (decodeConfig (k := k) w b).pc < P.length :=
    configField_zero_lt_of_encodedStep h
  rw [← hcode] at h
  obtain ⟨hfit, ha⟩ := (encodedStep_iff hc hpc).mp h
  rw [ha, decodeConfig_configCode hfit]

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.ConfigCodingDioph
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-- The base, `2 ^ w`, given a term for `w`. -/
def widthTerm (W : ExpTerm α) : ExpTerm α := .pow (.const 2) W

/-- Reading field `i`. -/
def fieldTerm (W t : ExpTerm α) (i : ℕ) : ExpTerm α :=
  .mod (.div t (.pow (widthTerm W) (.const i))) (widthTerm W)

@[simp] theorem eval_fieldTerm (W t : ExpTerm α) (i : ℕ) (v : α → ℕ) :
    (fieldTerm W t i).eval v = configField (W.eval v) (t.eval v) i := rfl

/-- Writing `u` into field `i`. -/
def setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) : ExpTerm α :=
  .add (.add (.mod t (.pow (widthTerm W) (.const i))) (.mul u (.pow (widthTerm W) (.const i))))
    (.mul (.div t (.pow (widthTerm W) (.const (i + 1)))) (.pow (widthTerm W) (.const (i + 1))))

@[simp] theorem eval_setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) (v : α → ℕ) :
    (setFieldTerm W t i u).eval v = setField (W.eval v) (t.eval v) i (u.eval v) := rfl

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.ForMathlib.ChooseDigit
section
set_option autoImplicit true

namespace Nat

/-- The base-`u` value of a list of the form `(range m).map f`. -/
private theorem ofDigits_range_map (u : ℕ) :
    ∀ (m : ℕ) (f : ℕ → ℕ),
      Nat.ofDigits u ((List.range m).map f) = ∑ i ∈ Finset.range m, f i * u ^ i := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    simp only [Function.comp_def]
    rw [ih (fun i => f (i + 1)), Finset.sum_range_succ' (fun i => f i * u ^ i) m]
    simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The digit list of `(u + 1) ^ n` in base `u`, when `u` is large enough. -/
private theorem digits_add_one_pow {u n : ℕ} (hu : 2 ^ n < u) :
    Nat.digits u ((u + 1) ^ n) = (List.range (n + 1)).map (n.choose ·) := by
  have hu1 : 1 < u := lt_of_le_of_lt (Nat.one_le_two_pow) hu
  have hval : Nat.ofDigits u ((List.range (n + 1)).map (n.choose ·)) = (u + 1) ^ n := by
    rw [ofDigits_range_map]
    rw [add_pow u 1 n]
    exact (Finset.sum_congr rfl fun i _ => by push_cast; ring).symm
  rw [← hval]
  refine Nat.digits_ofDigits u hu1 _ (fun l hl => ?_) (fun h => ?_)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact lt_of_le_of_lt (Nat.choose_le_two_pow n i) hu
  · rw [List.getLast_map, List.getLast_range]
    simp

/-- **Binomial coefficients are base-`u` digits.** Unconditional in `k`. -/
theorem choose_eq_baseDigit (n k : ℕ) :
    n.choose k = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % 2 ^ (n + 1) := by
  set u := 2 ^ (n + 1) with hu
  have hun : 2 ^ n < u := by
    rw [hu]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu2 : 2 ≤ u := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hgetD := Nat.getD_digits ((u + 1) ^ n) k hu2
  rw [digits_add_one_pow hun] at hgetD
  rw [← hgetD]
  -- the list lookup is the coefficient, on both sides of `k ≤ n`
  by_cases hk : k < n + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using Nat.not_lt.mp hk)]
    exact Nat.choose_eq_zero_of_lt (show n < k by omega)

end Nat

end

-- Source module Hilbert10.Internal.ForMathlib.BinarySubmask
section
set_option autoImplicit true

namespace Nat

/-- Every binary digit of `a` is at most the corresponding digit of `b`. -/
def IsBinarySubmask (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

@[simp] theorem isBinarySubmask_zero_iff {x : ℕ} : IsBinarySubmask x 0 ↔ x = 0 := by
  constructor
  · intro h
    refine Nat.zero_of_testBit_eq_false fun i => ?_
    by_contra hc
    simpa using h i (by simpa using hc)
  · rintro rfl i hi
    simp at hi

/-- A number is a submask of `2 ^ k - 1` exactly when it fits in `k` bits, since `2 ^ k - 1`
is precisely the low `k` bits. -/
theorem isBinarySubmask_two_pow_sub_one_iff {k x : ℕ} :
    IsBinarySubmask x (2 ^ k - 1) ↔ x < 2 ^ k := by
  simp only [IsBinarySubmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit x fun i hi => ?_
    by_contra hc
    exact absurd (h i (by simpa using hc)) (by omega)
  · intro hx i hi
    by_contra hik
    have hle : (2 : ℕ) ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)] at hi
    simp at hi

/-- A submask condition splits at a power-of-two boundary: below the boundary and above it
are independent bit ranges. The hypothesis is what makes `a` the low part. -/
theorem isBinarySubmask_add_mul_two_pow_iff {width x a b : ℕ} (ha : a < 2 ^ width) :
    IsBinarySubmask x (a + 2 ^ width * b) ↔
      IsBinarySubmask (x % 2 ^ width) a ∧ IsBinarySubmask (x / 2 ^ width) b := by
  have hmask : ∀ j, (a + 2 ^ width * b).testBit j =
      if j < width then a.testBit j else b.testBit (j - width) := by
    intro j
    have h : a + 2 ^ width * b = 2 ^ width * b + a := by omega
    rw [h, Nat.testBit_two_pow_mul_add b ha j]
  simp only [IsBinarySubmask, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i hi.2
      rw [hmask i, if_pos hi.1] at this
      exact this
    · have := h (i + width) hi
      rw [hmask _, if_neg (by omega)] at this
      simpa using this
  · rintro ⟨hlo, hhi⟩ i hi
    rw [hmask i]
    by_cases hiw : i < width
    · rw [if_pos hiw]
      exact hlo i ⟨hiw, hi⟩
    · rw [if_neg hiw]
      exact hhi (i - width) (by rwa [Nat.sub_add_cancel (by omega)])

end Nat

end

-- Source module Hilbert10.Internal.ForMathlib.SubmaskChoose
section
set_option autoImplicit true

namespace Nat

/-- The local Lucas factor at bit `i`: `1` unless `k` has a bit that `n` lacks. -/
private theorem choose_bit_eq_one_iff (n k i : ℕ) :
    (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 ↔ (k.testBit i = true → n.testBit i = true) := by
  rw [← toNat_testBit, ← toNat_testBit]
  cases hn : n.testBit i <;> cases hk : k.testBit i <;> simp

/-- Bits at or above a bound where both numbers vanish impose no constraint. -/
private theorem submask_iff_forall_lt {k n a : ℕ} (hk : k < 2 ^ a) :
    IsBinarySubmask k n ↔ ∀ i < a, k.testBit i = true → n.testBit i = true := by
  constructor
  · intro h i _ hi
    exact h i hi
  · intro h i hi
    by_cases hia : i < a
    · exact h i hia hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
      simp at hi

/-- **Binary submask is binomial parity.** Unconditional: no `k ≤ n` hypothesis. -/
theorem isBinarySubmask_iff_odd_choose (k n : ℕ) :
    IsBinarySubmask k n ↔ Odd (n.choose k) := by
  classical
  set a := max n k + 1 with ha
  have hn : n < 2 ^ a := lt_of_le_of_lt (le_max_left n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hk : k < 2 ^ a := lt_of_le_of_lt (le_max_right n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  -- Lucas at `p = 2`
  have hluc : n.choose k ≡ ∏ i ∈ Finset.range a,
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) [MOD 2] :=
    Choose.lucas_theorem_nat hn hk
  have hodd : Odd (n.choose k) ↔
      (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 := by
    rw [Nat.odd_iff]
    exact ⟨fun h => by rwa [← hluc], fun h => by rwa [hluc]⟩
  -- the product is odd exactly when every factor is one
  have hfac : ∀ i, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) ≤ 1 := by
    intro i
    rw [← toNat_testBit, ← toNat_testBit]
    cases n.testBit i <;> cases k.testBit i <;> simp
  have hprod : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 ↔
      ∀ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 := by
    constructor
    · intro h i hi
      by_contra hne
      have hzero : (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 0 := by
        have := hfac i; omega
      rw [Finset.prod_eq_zero hi hzero] at h
      simp at h
    · intro h
      have hone : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) = 1 := by
        rw [Finset.prod_congr rfl h]
        simp
      rw [hone]
  rw [hodd, hprod, submask_iff_forall_lt hk]
  exact ⟨fun h i hi => (choose_bit_eq_one_iff n k i).mpr (h i (Finset.mem_range.mp hi)),
    fun h i hi => (choose_bit_eq_one_iff n k i).mp (h i (Finset.mem_range.mpr hi))⟩

end Nat

end

-- Source module Hilbert10.Internal.ExpDiophChoose
section
set_option autoImplicit true

namespace Hilbert10

variable {α : Type}

namespace ExpTerm

/-- The base used to read binomial coefficients off as digits: `2 ^ (n + 1)`. -/
private def chooseBase (n : ExpTerm α) : ExpTerm α := .pow (.const 2) (.add n (.const 1))

/-- `n.choose k`, as an exponential term in `n` and `k`. -/
def chooseTerm (n k : ExpTerm α) : ExpTerm α :=
  .mod (.div (.pow (.add (chooseBase n) (.const 1)) n) (.pow (chooseBase n) k)) (chooseBase n)

@[simp] theorem eval_chooseTerm (n k : ExpTerm α) (v : α → ℕ) :
    (chooseTerm n k).eval v = (n.eval v).choose (k.eval v) := by
  simp only [chooseTerm, chooseBase, eval]
  exact (Nat.choose_eq_baseDigit (n.eval v) (k.eval v)).symm

end ExpTerm

namespace ExpDioph

/-- **#34.** The binary submask relation is exponential Diophantine — the consumer lemma the
route spike's `Guarded.mask` needs, in exactly the shape it was stated in. -/
theorem of_isBinarySubmask (a b : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.IsBinarySubmask (a.eval v) (b.eval v)} := by
  refine (of_eq (s := .mod (ExpTerm.chooseTerm b a) (.const 2)) (t := .const 1)).congr fun v => ?_
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_chooseTerm]
  rw [Nat.isBinarySubmask_iff_odd_choose, Nat.odd_iff]

end ExpDioph

end Hilbert10

end

-- Source module Hilbert10.Internal.BlockPacking
section
set_option autoImplicit true

namespace Hilbert10

open Finset

/-- `∑ i < t, b ^ i`, the geometric sum that counts one decrement per step. -/
def geom (b t : ℕ) : ℕ := ∑ i ∈ range t, b ^ i

/-- Peeling the first digit: one more step multiplies the geometric sum by the base. -/
theorem geom_succ (b n : ℕ) : geom b (n + 1) = 1 + b * geom b n := by
  simp only [geom, Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

/-- The geometric identity, in the subtraction-free form the arithmetisation needs. Holds
for every base, including degenerate ones. -/
theorem geom_spec (b t : ℕ) : geom b t * b + 1 = geom b t + b ^ t := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [geom_succ, pow_succ]
    nlinarith [ih]

/-- The geometric identity determines its solution, for any base at least `2`. This is what
lets an encoding carry the geometric sum as a *variable* rather than a computed value. -/
theorem geom_unique {b t G : ℕ} (hb : 2 ≤ b) (h : G * b + 1 = G + b ^ t) :
    G = geom b t := by
  obtain ⟨C, hC⟩ : ∃ C, b = C + 1 := ⟨b - 1, by omega⟩
  have hC0 : 0 < C := by omega
  have h1 : G * C + 1 = b ^ t := by
    have h' : G * C + G + 1 = G + b ^ t := by
      calc G * C + G + 1 = G * (C + 1) + 1 := by ring
        _ = G + b ^ t := by rw [← hC]; exact h
    omega
  have h2 : geom b t * C + 1 = b ^ t := by
    have hg := geom_spec b t
    have h' : geom b t * C + geom b t + 1 = geom b t + b ^ t := by
      calc geom b t * C + geom b t + 1 = geom b t * (C + 1) + 1 := by ring
        _ = geom b t + b ^ t := by rw [← hC]; exact hg
    omega
  exact Nat.eq_of_mul_eq_mul_right hC0 (Nat.add_right_cancel (h1.trans h2.symm))

/-- Permitted register values are `< 2 ^ k`. -/
def dataBound (k : ℕ) : ℕ := 2 ^ k

/-- The packing base: one guard bit above the data field. -/
def blockBase (k : ℕ) : ℕ := 2 ^ (k + 1)

/-- `guardMask k t` is the number whose set bits are the low `k` bits of each of the first
`t` blocks of width `k + 1`. -/
def guardMask (k t : ℕ) : ℕ := (dataBound k - 1) * geom (blockBase k) t

theorem guardMask_zero (k : ℕ) : guardMask k 0 = 0 := by simp [guardMask, geom]

/-- One more block, prepended below the rest. -/
theorem guardMask_succ (k t : ℕ) :
    guardMask k (t + 1) = (dataBound k - 1) + blockBase k * guardMask k t := by
  simp only [guardMask, geom_succ, Nat.mul_add, mul_one]
  ring

/-- The split, specialised to the block layout. The content is generic — see
`Nat.isBinarySubmask_add_mul_two_pow_iff` — since `blockBase k` is a power of two. -/
theorem isBinarySubmask_split {k x a b : ℕ} (ha : a < blockBase k) :
    Nat.IsBinarySubmask x (a + blockBase k * b) ↔
      Nat.IsBinarySubmask (x % blockBase k) a ∧ Nat.IsBinarySubmask (x / blockBase k) b :=
  Nat.isBinarySubmask_add_mul_two_pow_iff ha

/-- Fitting in the data field, specialised from
`Nat.isBinarySubmask_two_pow_sub_one_iff`. This is where the guard bit does its work:
`dataBound k - 1` permits precisely the low `k` bits. -/
theorem isBinarySubmask_dataBound_sub_one_iff {k x : ℕ} :
    Nat.IsBinarySubmask x (dataBound k - 1) ↔ x < dataBound k :=
  Nat.isBinarySubmask_two_pow_sub_one_iff

/-- **The mask characterisation.** Stated as an equivalence, so that it serves soundness
(every block bound, plus the global bound), completeness (the mask reduced to ordinary bounds
on packed values), and fixes #34's exact semantic contract. -/
theorem isBinarySubmask_guardMask_iff {k t R : ℕ} :
    Nat.IsBinarySubmask R (guardMask k t) ↔
      R < blockBase k ^ t ∧ ∀ i < t, (R / blockBase k ^ i) % blockBase k < dataBound k := by
  induction t generalizing R with
  | zero =>
    simp only [guardMask_zero, pow_zero, Nat.lt_one_iff, Nat.isBinarySubmask_zero_iff]
    constructor
    · intro h
      exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      exact h
  | succ t ih =>
    have hlow : dataBound k - 1 < blockBase k := by
      simp only [dataBound, blockBase]
      have h1 : 0 < 2 ^ k := Nat.two_pow_pos k
      have h2 : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [guardMask_succ, isBinarySubmask_split hlow, isBinarySubmask_dataBound_sub_one_iff, ih]
    have hB : 0 < blockBase k := by simp [blockBase]
    constructor
    · rintro ⟨hmod, hdiv, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hdiv
      · cases i with
        | zero => simpa using hmod
        | succ i =>
          have := hblk i (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this
    · rintro ⟨hlt, hblk⟩
      refine ⟨by simpa using hblk 0 (by omega), ?_, fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ']

end Hilbert10

end

-- Source module Hilbert10.Internal.RunWidth
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- Everything a single configuration needs to fit, added up. -/
def configWeight (c : Config k) : ℕ := c.pc + ∑ r, c.regs r

/-- The jump targets of one instruction, added up. -/
def Instr.jumpWeight : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos jzero => jpos + jzero

/-- Everything the program's own constants need to fit, added up. -/
def programWeight (P : Program k) : ℕ := P.length + (P.map Instr.jumpWeight).sum

/-- A width large enough for the first `n + 1` configurations of the run from `c`, and for the
program's constants. -/
def runWidth (P : Program k) (c : Config k) (n : ℕ) : ℕ :=
  programWeight P + ∑ i ∈ Finset.range (n + 1), configWeight (run P c i)

theorem pc_le_configWeight (c : Config k) : c.pc ≤ configWeight c := Nat.le_add_right _ _

theorem regs_le_configWeight (c : Config k) (r : Fin k) : c.regs r ≤ configWeight c :=
  le_trans (Finset.single_le_sum (f := c.regs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    (Nat.le_add_left _ _)

theorem length_le_programWeight (P : Program k) : P.length ≤ programWeight P :=
  Nat.le_add_right _ _

theorem programWeight_le_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    programWeight P ≤ runWidth P c n := Nat.le_add_right _ _

theorem configWeight_le_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    configWeight (run P c i) ≤ runWidth P c n :=
  le_trans (Finset.single_le_sum (f := fun j => configWeight (run P c j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)

/-- The one arithmetic fact this file uses: a weight is dwarfed by two to that weight. -/
theorem lt_two_pow_runWidth {P : Program k} {c : Config k} {n m : ℕ} (h : m ≤ runWidth P c n) :
    m < 2 ^ runWidth P c n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self

/-- **Every configuration of the prefix fits.** -/
theorem fits_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    FitsConfig (runWidth P c n) (run P c i) :=
  ⟨lt_two_pow_runWidth (le_trans (pc_le_configWeight _) (configWeight_le_runWidth hi)),
    fun r => lt_two_pow_runWidth
      (le_trans (regs_le_configWeight _ r) (configWeight_le_runWidth hi))⟩

theorem length_lt_two_pow_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    P.length < 2 ^ runWidth P c n :=
  lt_two_pow_runWidth (le_trans (length_le_programWeight P) (programWeight_le_runWidth P c n))

/-- The handoff to #47: at `runWidth`, consecutive configurations of the run are related by the
encoded step. This is where #45's local statement and #46's width meet, and it is the only place
the two files need to be read together. -/
theorem encodedStep_run {P : Program k} {c : Config k} {i n : ℕ} (hi : i < n)
    (hpc : (run P c i).pc < P.length) :
    EncodedStep P (runWidth P c n) (configCode (runWidth P c n) (run P c i))
      (configCode (runWidth P c n) (run P c (i + 1))) := by
  have hstep : step P (run P c i) = run P c (i + 1) := (run_succ P c i).symm
  rw [← hstep]
  exact encodedStep_configCode (fits_runWidth (by omega))
    (hstep ▸ fits_runWidth (P := P) (c := c) (i := i + 1) (n := n) (by omega)) hpc

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.PackedRun
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- **A packed run.** `R` codes `n + 1` configurations in blocks of width `w * (k + 1) + 1`,
consecutive blocks are related by one step of `P`, and the first and last are `start` and
`finish`. -/
def EncodedRun (P : Program k) (w n R start finish : ℕ) : Prop :=
  Nat.IsBinarySubmask R (guardMask (w * (k + 1)) (n + 1)) ∧
    configField (w * (k + 1) + 1) R 0 = start ∧
      configField (w * (k + 1) + 1) R n = finish ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 1) + 1) R i)
          (configField (w * (k + 1) + 1) R (i + 1))

/-- The packing: block `i` is the code of the `i`-th configuration. -/
def packRun (P : Program k) (c : Config k) (w n : ℕ) : ℕ :=
  fieldsCode (w * (k + 1) + 1) fun i : Fin (n + 1) => configCode w (run P c i)

/-- Each block of a configuration code sits strictly inside its data field, leaving the guard
bit clear. This is the one numeric fact the outer layer needs about the inner one. -/
theorem configCode_lt_dataBound {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < dataBound (w * (k + 1)) :=
  configCode_lt_two_pow h

theorem configCode_lt_blockBase {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1) + 1) :=
  lt_trans (configCode_lt_two_pow h) (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- Extraction: the blocks of `packRun` are the configuration codes. -/
theorem field_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) {i : ℕ} (hi : i ≤ n) :
    configField (w * (k + 1) + 1) (packRun P c w n) i = configCode w (run P c i) := by
  have := field_fieldsCode
    (w := w * (k + 1) + 1) (f := fun j : Fin (n + 1) => configCode w (run P c j))
    (fun j => configCode_lt_blockBase (hfit j (by omega))) ⟨i, by omega⟩
  simpa [packRun] using this

theorem packRun_lt {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    packRun P c w n < blockBase (w * (k + 1)) ^ (n + 1) :=
  fieldsCode_lt fun j => configCode_lt_blockBase (hfit j (by omega))

/-- The guard bits are clear. Immediately from `BlockPacking`'s characterisation, since each
block is a configuration code and so below `dataBound`. -/
theorem isBinarySubmask_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    Nat.IsBinarySubmask (packRun P c w n) (guardMask (w * (k + 1)) (n + 1)) := by
  refine isBinarySubmask_guardMask_iff.mpr ⟨packRun_lt hfit, fun i hi => ?_⟩
  rw [show packRun P c w n / blockBase (w * (k + 1)) ^ i % blockBase (w * (k + 1))
      = configField (w * (k + 1) + 1) (packRun P c w n) i from rfl,
    field_packRun hfit (by omega)]
  exact configCode_lt_dataBound (hfit i (by omega))

/-- **Every prefix of a run packs.** The width is #46's, so no fitting hypothesis is needed. -/
theorem encodedRun_packRun {P : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ i < n, (run P c i).pc < P.length) :
    EncodedRun P (runWidth P c n) n (packRun P c (runWidth P c n) n)
      (configCode (runWidth P c n) c) (configCode (runWidth P c n) (run P c n)) := by
  set w := runWidth P c n with hw
  have hfit : ∀ i ≤ n, FitsConfig w (run P c i) := fun i hi => fits_runWidth hi
  refine ⟨isBinarySubmask_packRun hfit, ?_, field_packRun hfit le_rfl, fun i hi => ?_⟩
  · rw [field_packRun hfit (Nat.zero_le n), run_zero]
  · rw [field_packRun hfit (by omega), field_packRun hfit (by omega)]
    exact encodedStep_run hi (hin i hi)

/-- **The endpoint #49 consumes.** An accepting run of `P` is a packed run from the clean input
configuration to the clean output configuration, *with the boundary constants bounded*.

The three bounds are not redundant with the mask. `EncodedRun` bounds its blocks, but an
oversized `x`, `y` or `P.length` carries inside `configCode` exactly as an oversized register
value carried inside `setField` before #45 was corrected, and the packed run would still satisfy
every block constraint. Stating them is what lets #48 recover the *exact* clean boundary
configurations rather than merely bounded ones. They are free at #46's width and cheap for
`ExpDioph`, being three `of_lt` conjuncts.

`Accepts` supplies exactly what `encodedRun_packRun` needs: the run length, the in-range program
counter at every transition, and the exit equation. Fitting comes from #46 internally and is
never an obligation on the caller. -/
theorem exists_encodedRun_of_accepts {P : Program (k + 1)} {x y : ℕ} (h : Accepts P x y) :
    ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
      EncodedRun P w n R
        (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
        (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  obtain ⟨n, hin, hex⟩ := h
  refine ⟨n, runWidth P ⟨0, unaryConfig k x⟩ n,
    packRun P ⟨0, unaryConfig k x⟩ (runWidth P ⟨0, unaryConfig k x⟩ n) n, ?_, ?_,
    length_lt_two_pow_runWidth P ⟨0, unaryConfig k x⟩ n, ?_⟩
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := 0) (n := n)
      (Nat.zero_le n)).2 0
    rw [run_zero] at this
    simpa using this
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := n) (n := n) le_rfl).2 0
    rw [hex] at this
    simpa using this
  · have := encodedRun_packRun (P := P) (c := ⟨0, unaryConfig k x⟩) (n := n) hin
    rwa [hex] at this

/-- The code of a clean configuration, in closed form. The register file is zero above
register `0`, so the whole code is two terms — which is what makes the endpoint equalities of
#49 ordinary exponential terms rather than nested sums. -/
theorem configCode_unaryConfig (w p x : ℕ) :
    configCode w (⟨p, unaryConfig k x⟩ : Config (k + 1)) = p + 2 ^ w * x := by
  have h1 : (@Fin.cons (k + 1) (fun _ => ℕ) p (unaryConfig k x)) ∘ Fin.succ = unaryConfig k x := by
    funext i; simp
  have h2 : (unaryConfig k x) ∘ Fin.succ = fun _ : Fin k => 0 := by
    funext i; exact unaryConfig_of_ne (Fin.succ_ne_zero i)
  rw [configCode, fieldsCode_succ, h1, fieldsCode_succ, h2, fieldsCode_const_zero]
  simp

/-- **A packed run really is a run.** Generic in the boundary configurations; the clean
specialisation comes after.

The invariant is that block `i`, decoded, is the `i`-th configuration of the run. It is
maintained by `decodeConfig_step_of_encodedStep`, which needs only the block bound the mask
already supplies, and `n = 0` needs no separate case because the base case is the identification
of block `0`. -/
theorem encodedRun_sound {P : Program k} {w n R : ℕ} {start finish : Config k}
    (hs : FitsConfig w start) (hf : FitsConfig w finish)
    (h : EncodedRun P w n R (configCode w start) (configCode w finish)) :
    (∀ i < n, (run P start i).pc < P.length) ∧ run P start n = finish := by
  obtain ⟨hmask, h0, hn, hstep⟩ := h
  have hblk : ∀ i < n + 1, configField (w * (k + 1) + 1) R i < 2 ^ (w * (k + 1)) := fun i hi =>
    (isBinarySubmask_guardMask_iff.mp hmask).2 i hi
  have key : ∀ i, i ≤ n → decodeConfig w (configField (w * (k + 1) + 1) R i) = run P start i := by
    intro i
    induction i with
    | zero => intro _; rw [h0, decodeConfig_configCode hs, run_zero]
    | succ i ih =>
      intro hi
      rw [decodeConfig_step_of_encodedStep (hblk i (by omega)) (hstep i (by omega)),
        ih (by omega), run_succ]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← key i (by omega)]
    exact configField_zero_lt_of_encodedStep (hstep i hi)
  · rw [← key n le_rfl, hn, decodeConfig_configCode hf]

/-- The clean boundary configurations fit as soon as their two constants do. -/
theorem fitsConfig_unaryConfig {w p x : ℕ} (hp : p < 2 ^ w) (hx : x < 2 ^ w) :
    FitsConfig w (⟨p, unaryConfig k x⟩ : Config (k + 1)) := by
  refine ⟨hp, fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using hx
  · simp [unaryConfig_of_ne hi]

/-- **The exact endpoint.** `Accepts` — the trace relation #20 hands over — is *equivalent* to
the existence of a packed run with bounded boundary constants.

`EncodedRun` itself stays generic; the boundary bounds live only here, where they are needed to
pin the endpoints down to the clean configurations. #49 targets this right-hand side verbatim. -/
theorem accepts_iff_exists_encodedRun {P : Program (k + 1)} {x y : ℕ} :
    Accepts P x y ↔
      ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
        EncodedRun P w n R
          (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
          (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  refine ⟨exists_encodedRun_of_accepts, ?_⟩
  rintro ⟨n, w, R, hx, hy, hlen, hrun⟩
  exact ⟨n, encodedRun_sound (fitsConfig_unaryConfig (Nat.two_pow_pos w) hx)
    (fitsConfig_unaryConfig hlen hy) hrun⟩

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.AcceptsDioph
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-- The data width of one block: `w * (k + 1)` for a `k`-register machine. -/
def dataBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.mul W (.const (k + 1)))

@[simp] theorem eval_dataBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (dataBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1)) := rfl

/-- The outer packing base: one block is the data plus one guard bit. -/
def outerBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.add (.mul W (.const (k + 1))) (.const 1))

@[simp] theorem eval_outerBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (outerBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1) + 1) := rfl

/-- **Outer block lookup at a variable index.** -/
def blockTerm (k : ℕ) (W R I : ExpTerm α) : ExpTerm α :=
  .mod (.div R (.pow (outerBaseTerm k W) I)) (outerBaseTerm k W)

@[simp] theorem eval_blockTerm (k : ℕ) (W R I : ExpTerm α) (v : α → ℕ) :
    (blockTerm k W R I).eval v
      = configField (W.eval v * (k + 1) + 1) (R.eval v) (I.eval v) := rfl

/-- **The obligation for one program**: a bounded conjunction of step relations over a variable
number of block indices, bundled with the two facts any proof of it would have to assume anyway.

Stated with `N`, `W`, `R` as terms and the index quantified semantically, so that it cannot be
satisfied by making the index a numeral or by assuming a representable lookup function.

Separated from `Aggregation` because it is provable for particular programs — see
`Spike/SelectorSliceDioph` — long before it is provable for all of them, and the endpoint below
only ever needs it at the one program it is applied to. -/
def StepBundle (P : Program k) (N W R : ExpTerm α) : Set (α → ℕ) :=
  {v : α → ℕ |
    P.length < 2 ^ W.eval v ∧
    Nat.IsBinarySubmask (R.eval v) (guardMask (W.eval v * (k + 1)) (N.eval v + 1)) ∧
    ∀ i < N.eval v,
      EncodedStep P (W.eval v)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) i)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) (i + 1))}

/-- **The sole remaining representability obligation of #21**: `StepBundle`, uniformly in the
program. -/
def Aggregation (k : ℕ) : Prop :=
  ∀ {α : Type} (P : Program k) (N W R : ExpTerm α), ExpDioph (StepBundle P N W R)

/-- The witness block of `expDioph_accepts`: `0` is the run length, `1` the width, `2` the
packed run. There is no fourth witness — the geometric sum moved inside `Aggregation`. -/
def runBody (P : Program (k + 1)) (X Y : ExpTerm α) : Set ((α ⊕ Fin 3) → ℕ) :=
  {u | (X.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    (Y.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) 0
      = 2 ^ u (Sum.inr 1) * (X.map Sum.inl).eval u ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (u (Sum.inr 0))
      = P.length + 2 ^ u (Sum.inr 1) * (Y.map Sum.inl).eval u ∧
    (P.length < 2 ^ u (Sum.inr 1) ∧
      Nat.IsBinarySubmask (u (Sum.inr 2))
        (guardMask (u (Sum.inr 1) * (k + 1 + 1)) (u (Sum.inr 0) + 1)) ∧
      ∀ i < u (Sum.inr 0),
        EncodedStep P (u (Sum.inr 1))
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) i)
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (i + 1)))}

theorem expDioph_runBody_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph (runBody P X Y) := by
  refine ExpDioph.congr (ExpDioph.and
    (ExpDioph.of_lt (s := X.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_lt (s := Y.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.const 0))
      (t := .mul (widthTerm (.var (Sum.inr 1))) (X.map Sum.inl))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.var (Sum.inr 0)))
      (t := .add (.const P.length) (.mul (widthTerm (.var (Sum.inr 1))) (Y.map Sum.inl))))
    (hP (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))))))) ?_
  intro u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, runBody, StepBundle, widthTerm, ExpTerm.eval,
    eval_blockTerm]

/-- **The endpoint, for a single program.**

Every conjunct of `accepts_iff_exists_encodedRun` other than the bundle is discharged here:
the input and output bounds, and the two endpoint equalities. Only `StepBundle` for the one
program in hand is assumed, so a program whose aggregation is provable is representable
outright, without waiting for `Aggregation`. -/
theorem expDioph_accepts_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_runBody_of_bundle hP X Y)) fun v => ?_
  simp only [runBody, Set.mem_ofPred_eq, ExpTerm.eval_map, Sum.elim_comp_inl, Sum.elim_inr]
  rw [accepts_iff_exists_encodedRun]
  simp only [EncodedRun, configCode_unaryConfig, Nat.zero_add]
  constructor
  · rintro ⟨u, hx, hy, h0, hn, hlen, hmask, hstep⟩
    exact ⟨u 0, u 1, u 2, hx, hy, hlen, hmask, h0, hn, hstep⟩
  · rintro ⟨n, w, R, hx, hy, hlen, hmask, h0, hn, hstep⟩
    exact ⟨![n, w, R], hx, hy, h0, hn, hlen, hmask, hstep⟩

/-- **The endpoint, conditional on aggregation.** -/
theorem expDioph_accepts (hagg : Aggregation (k + 1)) (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts_of_bundle (fun {β} N W R => hagg (α := β) P N W R) X Y

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.SelectorMask
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {W : ℕ}

theorem fieldsCode_add (W : ℕ) : ∀ {n : ℕ} (a c : Fin n → ℕ),
    fieldsCode W a + fieldsCode W c = fieldsCode W fun i => a i + c i
  | 0, _, _ => rfl
  | n + 1, a, c => by
    rw [fieldsCode_succ, fieldsCode_succ, fieldsCode_succ,
      show ((fun i => a i + c i) ∘ Fin.succ) = (fun i => (a ∘ Fin.succ) i + (c ∘ Fin.succ) i) from
        rfl,
      ← fieldsCode_add W (a ∘ Fin.succ) (c ∘ Fin.succ)]
    ring

theorem fieldsCode_smul (W m : ℕ) : ∀ {n : ℕ} (a : Fin n → ℕ),
    m * fieldsCode W a = fieldsCode W fun i => m * a i
  | 0, _ => by simp [fieldsCode]
  | n + 1, a => by
    rw [fieldsCode_succ, fieldsCode_succ,
      show ((fun i => m * a i) ∘ Fin.succ) = (fun i => m * (a ∘ Fin.succ) i) from rfl,
      ← fieldsCode_smul W m (a ∘ Fin.succ)]
    ring

/-- Base-`2 ^ W` uniqueness, in packing form. -/
theorem fieldsCode_injective {n : ℕ} {a c : Fin n → ℕ} (ha : ∀ i, a i < 2 ^ W)
    (hc : ∀ i, c i < 2 ^ W) (h : fieldsCode W a = fieldsCode W c) : a = c := by
  funext i
  rw [← field_fieldsCode ha i, ← field_fieldsCode hc i, h]

theorem fieldsCode_sum {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, g p i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, ih, fieldsCode_add]
    exact congrArg _ (funext fun i => (Finset.sum_insert (f := fun q => g q i) hp).symm)

theorem fieldsCode_sum_smul {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι)
    (m : ι → ℕ) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, m p * g p i := by
  rw [← fieldsCode_sum]
  exact Finset.sum_congr rfl fun p _ => fieldsCode_smul W (m p) (g p)

/-- The selector-condition shape: one global equation between a scaled sum of lanes and a lane
is the family of its block equations. -/
theorem fieldsCode_sum_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι}
    {m : ι → ℕ} {g : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (h : ∀ i, ∑ p ∈ s, m p * g p i < 2 ^ W) (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W d ↔ ∀ i, ∑ p ∈ s, m p * g p i = d i := by
  rw [fieldsCode_sum_smul]
  constructor
  · intro heq i
    exact congrFun (fieldsCode_injective h hd heq) i
  · intro heq
    exact congrArg _ (funext heq)

/-- **Only selected scalars have to fit.** A scaled sum of selectors is blockwise exactly when
every selector that is used *somewhere* carries a scalar below the block bound; a selector that
is identically zero imposes nothing at all.

This is the mechanism behind the disjunctions `Sₚ = 0 ∨ targetₚ < 2 ^ w` in the condition list.
It is what stops an oversized target on an unreachable branch from being required to fit, and it
is why the bound must be stated per branch rather than over the whole program. -/
theorem fieldsCode_selected_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι} {m : ι → ℕ}
    {sel : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (hone : ∀ i, ∑ p ∈ s, sel p i = 1)
    (hfit : ∀ p ∈ s, (∀ i, sel p i = 0) ∨ m p < 2 ^ W)
    (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (sel p) = fieldsCode W d ↔
      ∀ i, ∑ p ∈ s, m p * sel p i = d i := by
  classical
  refine fieldsCode_sum_smul_eq_iff (fun i => ?_) hd
  -- exactly one selector is `1` at block `i`, so the block value is that selector's scalar
  obtain ⟨p₀, hp₀s, hp₀⟩ : ∃ p ∈ s, sel p i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    have h1 := hone i
    rw [Finset.sum_congr rfl fun p hp => hcon p hp] at h1
    simp at h1
  have hle : sel p₀ i ≤ ∑ p ∈ s, sel p i :=
    Finset.single_le_sum (f := fun p => sel p i) (fun _ _ => Nat.zero_le _) hp₀s
  rw [hone i] at hle
  have hp₀one : sel p₀ i = 1 := by omega
  have hsplit : sel p₀ i + ∑ p ∈ s.erase p₀, sel p i = 1 :=
    (Finset.add_sum_erase s (fun p => sel p i) hp₀s).trans (hone i)
  have hzero : ∑ p ∈ s.erase p₀, sel p i = 0 := by omega
  have herase : ∑ p ∈ s.erase p₀, m p * sel p i = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [Finset.sum_eq_zero_iff.mp hzero p hp, mul_zero]
  have hval : ∑ p ∈ s, m p * sel p i = m p₀ := by
    rw [← Finset.add_sum_erase s (fun p => m p * sel p i) hp₀s, herase, hp₀one, mul_one]
    omega
  rw [hval]
  rcases hfit p₀ hp₀s with h | h
  · exact absurd (h i) hp₀
  · exact h

theorem fieldsCode_const (W v : ℕ) : ∀ {t : ℕ},
    fieldsCode W (fun _ : Fin t => v) = v * geom (2 ^ W) t
  | 0 => by simp [fieldsCode, geom]
  | t + 1 => by
    rw [fieldsCode_succ,
      show ((fun _ : Fin (t + 1) => v) ∘ Fin.succ) = fun _ : Fin t => v from rfl,
      fieldsCode_const W v, geom_succ]
    ring

/-- **The lane mask says exactly what it should.** Being a submask of `(2 ^ v - 1)` repeated in
every block is being below `(2 ^ W) ^ t` with every block below `2 ^ v`. Mirrors
`isBinarySubmask_guardMask_iff`, which is the same statement at `v = W - 1`. -/
theorem isBinarySubmask_constMask_iff {W v : ℕ} (hv : v ≤ W) : ∀ {t X : ℕ},
    Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t) ↔
      X < (2 ^ W) ^ t ∧ ∀ i < t, configField W X i < 2 ^ v := by
  intro t
  induction t with
  | zero =>
    intro X
    simp only [geom, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.lt_one_iff,
      Nat.isBinarySubmask_zero_iff]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  | succ t ih =>
    intro X
    have hlow : 2 ^ v - 1 < 2 ^ W := by
      have h1 : (2 : ℕ) ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
      have h2 : 0 < (2 : ℕ) ^ v := Nat.two_pow_pos v
      omega
    have hB : 0 < (2 : ℕ) ^ W := Nat.two_pow_pos W
    rw [geom_succ, Nat.mul_add, mul_one,
      show (2 ^ v - 1) * (2 ^ W * geom (2 ^ W) t) = 2 ^ W * ((2 ^ v - 1) * geom (2 ^ W) t) by ring,
      Nat.isBinarySubmask_add_mul_two_pow_iff hlow,
      Nat.isBinarySubmask_two_pow_sub_one_iff, ih]
    constructor
    · rintro ⟨hmod, hlt, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hlt
      · cases i with
        | zero => rwa [configField_zero]
        | succ i => rw [configField_succ]; exact hblk i (by omega)
    · rintro ⟨hlt, hblk⟩
      refine ⟨by have := hblk 0 (by omega); rwa [configField_zero] at this, ?_,
        fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [configField_succ] at this

/-- **Normalising a packed witness.** Every masked number is the packing of its own fields, with
each field bounded. This is the first move in every soundness argument: apply it once per
witness, and afterwards work only with `Fin t` functions. -/
theorem packed_eq_fieldsCode {W v t X : ℕ} (hv : v ≤ W)
    (h : Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ v := by
  obtain ⟨hlt, hblk⟩ := (isBinarySubmask_constMask_iff hv).mp h
  exact ⟨(fieldsCode_configField hlt).symm, fun i => hblk i i.isLt⟩

theorem fieldsCode_eq_sum (W : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    fieldsCode W f = ∑ i : Fin n, (2 ^ W) ^ (i : ℕ) * f i := by
  intro n
  induction n with
  | zero => simp [fieldsCode]
  | succ n ih =>
    intro f
    rw [fieldsCode_succ, ih (f ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **`R` is the scaled sum of its lanes.** The identity that lets the selector encoding talk
about registers separately while #47's packed run stays exactly as it is. -/
theorem fieldsCode_configCode_eq_lanes {k : ℕ} (w : ℕ) {n : ℕ} (cs : Fin n → Config k) :
    fieldsCode (w * (k + 1) + 1) (fun i => configCode w (cs i))
      = ∑ j : Fin (k + 1), (2 ^ w) ^ (j : ℕ) *
          fieldsCode (w * (k + 1) + 1)
            (fun i => (@Fin.cons k (fun _ => ℕ) (cs i).pc (cs i).regs) j) := by
  rw [fieldsCode_sum_smul]
  exact congrArg _ (funext fun i => fieldsCode_eq_sum w _)

theorem fieldsCode_snoc (W : ℕ) : ∀ {n : ℕ} (f : Fin (n + 1) → ℕ),
    fieldsCode W f = fieldsCode W (Fin.init f) + (2 ^ W) ^ n * f (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [fieldsCode_succ]
    simp [fieldsCode]
  | succ n ih =>
    intro f
    have h2 : ((Fin.init f) ∘ Fin.succ) = Fin.init (f ∘ Fin.succ) := by
      funext i
      exact congrArg f (Fin.ext (by simp))
    have h3 : (f ∘ Fin.succ) (Fin.last n) = f (Fin.last (n + 1)) :=
      congrArg f (Fin.ext (by simp))
    rw [fieldsCode_succ, fieldsCode_succ W n (Fin.init f), h2, ih (f ∘ Fin.succ), h3,
      show (Fin.init f) 0 = f 0 from congrArg f (Fin.ext (by simp))]
    ring

theorem fieldsCode_mod_pow {W n : ℕ} {f : Fin (n + 1) → ℕ} (hf : ∀ i, f i < 2 ^ W) :
    fieldsCode W f % (2 ^ W) ^ n = fieldsCode W (Fin.init f) := by
  rw [fieldsCode_snoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (fieldsCode_lt fun i => hf _)

theorem fieldsCode_div (W : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) (h0 : f 0 < 2 ^ W) :
    fieldsCode W f / 2 ^ W = fieldsCode W (f ∘ Fin.succ) := by
  rw [fieldsCode_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt h0,
    Nat.zero_add]

/-- A sum against an index indicator collapses to one term. -/
theorem sum_indicator {L m : ℕ} (h : m < L) (f : Fin L → ℕ) :
    ∑ p : Fin L, (if (p : ℕ) = m then f p else 0) = f ⟨m, h⟩ := by
  rw [Finset.sum_congr rfl (g := fun p : Fin L => if p = ⟨m, h⟩ then f p else 0) fun p _ => ?_]
  · simp
  · by_cases hp : (p : ℕ) = m
    · rw [if_pos hp, if_pos (Fin.ext hp)]
    · rw [if_neg hp, if_neg (fun he : p = ⟨m, h⟩ => hp (by rw [he]))]

/-- A sum whose family vanishes off one index collapses to that index. -/
theorem sum_eq_of_vanishing {L : ℕ} {g : Fin L → ℕ} {q : Fin L} (h : ∀ p, p ≠ q → g p = 0) :
    ∑ p : Fin L, g p = g q :=
  Finset.sum_eq_single q (fun p _ hp => h p hp) (fun hq => absurd (Finset.mem_univ q) hq)

/-- A family of naturals summing to `1` is `1` at one index and `0` everywhere else. -/
theorem exists_unique_of_sum_eq_one {L : ℕ} {g : Fin L → ℕ} (h : ∑ p : Fin L, g p = 1) :
    ∃ q, g q = 1 ∧ ∀ p, p ≠ q → g p = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ p : Fin L, g p ≠ 0)
  have hsplit : g q + ∑ p ∈ Finset.univ.erase q, g p = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q)]; exact h
  refine ⟨q, by omega, fun p hp => ?_⟩
  have hz : ∑ p ∈ Finset.univ.erase q, g p = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hz) p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.SelectorRegs
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

namespace Instr

/-- The target of the ordinary branch. -/
def jumpPos : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos _ => jpos

/-- The target of the zero branch; an increment has none. -/
def jumpZero : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ jzero => jzero

/-- Whether a zero branch exists at all. -/
def branches : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ _ => 1

/-- The register the instruction acts on, and whose value its branch tests. -/
def testReg : Instr k → Fin k
  | .inc r _ => r
  | .dec r _ _ => r

/-- What the ordinary branch adds to register `r`. -/
def gainAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc r' _ => if r' = r then 1 else 0
  | .dec _ _ _ => 0

/-- What the ordinary branch removes from register `r`; also which decrements test `r`. -/
def lossAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc _ _ => 0
  | .dec r' _ _ => if r' = r then 1 else 0

theorem gainAt_le_one (r : Fin k) (I : Instr k) : gainAt r I ≤ 1 := by
  unfold gainAt; split <;> [split; skip] <;> omega

theorem lossAt_le_one (r : Fin k) (I : Instr k) : lossAt r I ≤ 1 := by
  unfold lossAt; split <;> [skip; split] <;> omega

end Instr

/-- Two configurations agreeing on the program counter and every register are equal. -/
theorem config_ext {c₁ c₂ : Config k} (hpc : c₁.pc = c₂.pc) (hr : ∀ r, c₁.regs r = c₂.regs r) :
    c₁ = c₂ := by
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, funext hr⟩

/-- **The sub-sums stay one-hot.** A coefficient family bounded by `1`, summed against either
selector of a one-hot pair, is itself at most `1`. Every register equation below is an instance,
which is why no register equation can carry. -/
theorem subSum_le_one {L : ℕ} {A Z g : Fin L → ℕ} (hg : ∀ p, g p ≤ 1)
    (hone : (∑ p : Fin L, (A p + Z p)) = 1) :
    (∑ p : Fin L, g p * A p) ≤ 1 ∧ (∑ p : Fin L, g p * Z p) ≤ 1 := by
  constructor
  · calc (∑ p : Fin L, g p * A p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * A p ≤ 1 * A p := Nat.mul_le_mul_right _ (hg p)
              _ = A p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_right _ _
      _ = 1 := hone
  · calc (∑ p : Fin L, g p * Z p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * Z p ≤ 1 * Z p := Nat.mul_le_mul_right _ (hg p)
              _ = Z p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_left _ _
      _ = 1 := hone

/-- **The selector conditions at one step, for an arbitrary program on `k + 1` registers.**

Read in order: the selectors are one-hot; the program counter names the selected instruction and
jumps to its target; every register has its own subtraction-free update equation; only a
decrement may take a zero branch, and a zero branch on `r` forces `r` to vanish; every register
has a positive residual; and each selected target fits. -/
def BlockStepK (P : Program (k + 1)) (w pcHere pcNext : ℕ)
    (regsHere regsNext res : Fin (k + 1) → ℕ) (A Z : Fin P.length → ℕ) : Prop :=
  (∑ p : Fin P.length, (A p + Z p)) = 1 ∧
  pcHere = ∑ p : Fin P.length, (p : ℕ) * (A p + Z p) ∧
  pcNext = ∑ p : Fin P.length, ((P.get p).jumpPos * A p + (P.get p).jumpZero * Z p) ∧
  (∀ r, regsNext r + ∑ p : Fin P.length, (P.get p).lossAt r * A p
    = regsHere r + ∑ p : Fin P.length, (P.get p).gainAt r * A p) ∧
  (∀ p, Z p ≤ (P.get p).branches) ∧
  (∀ r, (∑ p : Fin P.length, (P.get p).lossAt r * Z p) = 1 → regsHere r = 0) ∧
  (∀ r, regsHere r = res r + ∑ p : Fin P.length, (P.get p).lossAt r * A p) ∧
  (∀ r, res r < 2 ^ w) ∧
  (∀ p, A p = 1 → (P.get p).jumpPos < 2 ^ w) ∧
  (∀ p, Z p = 1 → (P.get p).jumpZero < 2 ^ w) ∧
  pcNext < 2 ^ w ∧ (∀ r, regsNext r < 2 ^ w)

/-- The ordinary selector of a configuration: the instruction at the program counter is selected
unless it is a decrement whose tested register has run out. -/
private def ordFlagK (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) : ℕ :=
  if (P.get p).branches = 1 ∧ c.regs ((P.get p).testReg) = 0 then 0 else 1

theorem ordFlagK_le_one (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) :
    ordFlagK P c p ≤ 1 := by
  unfold ordFlagK; split <;> omega

/-- **The blockwise equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem blockStepK_iff (P : Program (k + 1)) (w n : ℕ) (cs : ℕ → Config (k + 1))
    (hfit : ∀ i, FitsConfig w (cs i)) :
    (∀ i < n, EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1)))) ↔
      ∃ A Z : ℕ → Fin P.length → ℕ, ∃ res : ℕ → Fin (k + 1) → ℕ, ∀ i < n,
        BlockStepK P w (cs i).pc (cs (i + 1)).pc (cs i).regs (cs (i + 1)).regs (res i)
          (A i) (Z i) := by
  constructor
  · intro h
    refine ⟨fun i p => if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0,
      fun i p => if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0,
      fun i r => (cs i).regs r - ∑ p : Fin P.length, (P.get p).lossAt r *
        (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0), ?_⟩
    intro i hi
    dsimp only
    have hstep := h i hi
    have hpc : (cs i).pc < P.length := by
      have := configField_zero_lt_of_encodedStep hstep
      rwa [field_configCode_zero (hfit i)] at this
    obtain ⟨hfits, hz⟩ := (encodedStep_iff (hfit i) hpc).mp hstep
    have hnext : cs (i + 1) = step P (cs i) :=
      configCode_injective (hfit (i + 1)) hfits hz
    set q : Fin P.length := ⟨(cs i).pc, hpc⟩ with hq
    have hget : step P (cs i) = (P.get q).exec (cs i).regs :=
      step_of_getElem? (by simp [hq])
    -- every sum collapses to the selected instruction
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = f q * ordFlagK P (cs i) q := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0) from by rw [e],
        sum_indicator hpc]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = f q * (1 - ordFlagK P (cs i) q) := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0) from by rw [e],
        sum_indicator hpc]
    have hsum1 : (∑ p : Fin P.length,
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = 1 := by
      have e : (fun p : Fin P.length =>
          (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then 1 else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp]
          omega
        · rw [if_neg hp, if_neg hp, if_neg hp]
      rw [show (∑ p : Fin P.length,
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then 1 else 0) from by rw [e]]
      simpa using sum_indicator hpc (fun _ => 1)
    have hsumPc : (∑ p : Fin P.length, (p : ℕ) *
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = (cs i).pc := by
      have e : (fun p : Fin P.length => (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then (p : ℕ) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp,
            show ordFlagK P (cs i) p + (1 - ordFlagK P (cs i) p) = 1 from by omega, Nat.mul_one]
        · rw [if_neg hp, if_neg hp, if_neg hp]
          simp
      rw [show (∑ p : Fin P.length, (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then (p : ℕ) else 0) from by rw [e],
        sum_indicator hpc (fun p => (p : ℕ))]
    have hbr : ∀ r, (cs i).regs r < 2 ^ w := (hfit i).2
    have hb0 : (cs (i + 1)).pc < 2 ^ w := (hfit (i + 1)).1
    have hb1 : ∀ r, (cs (i + 1)).regs r < 2 ^ w := (hfit (i + 1)).2
    rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
    · -- an increment
      have hord : ordFlagK P (cs i) q = 1 := by
        unfold ordFlagK
        rw [hinstr]
        simp [Instr.branches]
      have hexec : cs (i + 1) = ⟨j, Function.update (cs i).regs r ((cs i).regs r + 1)⟩ := by
        rw [hnext, hget, hinstr]
        rfl
      have hpcn : (cs (i + 1)).pc = j := by rw [hexec]
      have hrn : ∀ s, (cs (i + 1)).regs s
          = (cs i).regs s + (if r = s then 1 else 0) := by
        intro s
        rw [hexec]
        by_cases hs : s = r
        · subst hs; simp
        · simp [Function.update_of_ne hs, Ne.symm hs]
      refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
        (try dsimp only)
      · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
          hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
        simp [Instr.jumpPos, hpcn]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
          hinstr, hrn s]
        simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one]
        split <;> omega
      · intro p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [if_pos hp, hpq, hord]
          simp
        · simp [hp]
      · intro s hzs
        exfalso
        rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
        simp at hzs
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp [Instr.lossAt]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp only [Instr.lossAt, Nat.mul_one, Nat.sub_zero]
        exact hbr s
      · intro p hA
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [hpq, hinstr]
          simpa [Instr.jumpPos, hpcn] using hb0
        · rw [if_neg hp] at hA; omega
      · intro p hZ
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
        · rw [if_neg hp] at hZ; omega
      · exact hb1
    · -- a decrement
      rcases eq_or_ne ((cs i).regs r) 0 with hz0 | hz0
      · -- the zero branch
        have hord : ordFlagK P (cs i) q = 0 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1) = ⟨jzero, (cs i).regs⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_pos hz0]
        have hpcn : (cs (i + 1)).pc = jzero := by rw [hexec]
        have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by intro s; rw [hexec]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpZero, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hrn s]
          simp
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          rw [hsumZ (fun p => (P.get p).lossAt s), hord, hinstr] at hzs
          simp only [Instr.lossAt, Nat.sub_zero, Nat.mul_one] at hzs
          by_cases hs : r = s
          · subst hs; exact hz0
          · rw [if_neg hs] at hzs; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simp
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simpa using hbr s
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hA; omega
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpZero, hpcn] using hb0
          · rw [if_neg hp] at hZ; omega
        · exact hb1
      · -- the positive branch
        have hord : ordFlagK P (cs i) q = 1 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1)
            = ⟨jpos, Function.update (cs i).regs r ((cs i).regs r - 1)⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_neg hz0]
        have hpcn : (cs (i + 1)).pc = jpos := by rw [hexec]
        have hpos : 0 < (cs i).regs r := Nat.pos_of_ne_zero hz0
        have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
          intro s
          rw [hexec]
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [Function.update_of_ne hs, Ne.symm hs]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpPos, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hinstr]
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero]
          exact hrn s
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          exfalso
          rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
          simp at hzs
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hrn s
          by_cases hs : r = s
          · subst hs; rw [if_pos rfl] at this ⊢; omega
          · rw [if_neg hs] at this ⊢; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hbr s
          omega
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpPos, hpcn] using hb0
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
          · rw [if_neg hp] at hZ; omega
        · exact hb1
  · rintro ⟨A, Z, res, h⟩ i hi
    obtain ⟨hone, hpcH, hpcN, hupd, hzb, hzero, hres, hresb, htA, htZ, hpb, hrb⟩ := h i hi
    obtain ⟨q, hq1, hq0⟩ := exists_unique_of_sum_eq_one hone
    have hcollapse : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (A i p + Z i p)) = f q * (A i q + Z i q) :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p + Z i p = 0 from by omega, Nat.mul_zero]
    have hpcq : (cs i).pc = (q : ℕ) := by
      rw [hpcH, show (∑ p : Fin P.length, (p : ℕ) * (A i p + Z i p))
        = (q : ℕ) * (A i q + Z i q) from hcollapse _, hq1, mul_one]
    have hpcLt : (cs i).pc < P.length := by rw [hpcq]; exact q.isLt
    have hAZ : (A i q = 1 ∧ Z i q = 0) ∨ (A i q = 0 ∧ Z i q = 1) := by omega
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * A i p) = f q * A i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p = 0 from by omega, Nat.mul_zero]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * Z i p) = f q * Z i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show Z i p = 0 from by omega, Nat.mul_zero]
    have hget : step P (cs i) = (P.get ⟨(cs i).pc, hpcLt⟩).exec (cs i).regs :=
      step_of_getElem? (by simp)
    have hqe : (⟨(cs i).pc, hpcLt⟩ : Fin P.length) = q := Fin.ext hpcq
    rw [hqe] at hget
    have hnext : cs (i + 1) = step P (cs i) := by
      rw [hget]
      rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
      · -- an increment: the zero selector is forced off
        have hZq : Z i q = 0 := by
          have := hzb q
          rw [hinstr] at this
          simpa [Instr.branches] using this
        have hAq : A i q = 1 := by omega
        have hpcn : (cs (i + 1)).pc = j := by
          rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
          simp [Instr.jumpPos]
        have hrn : ∀ s, (cs (i + 1)).regs s
            = (cs i).regs s + (if r = s then 1 else 0) := by
          intro s
          have hu := hupd s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
            hinstr] at hu
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
          exact hu
        simp only [Instr.exec]
        refine config_ext (by simpa using hpcn) fun s => ?_
        change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r + 1) s
        rcases eq_or_ne s r with rfl | hs
        · rw [Function.update_self]
          have h1 := hrn s
          rw [if_pos rfl] at h1
          omega
        · rw [Function.update_of_ne hs]
          have h1 := hrn s
          rw [if_neg (Ne.symm hs)] at h1
          omega
      · rcases hAZ with ⟨hAq, hZq⟩ | ⟨hAq, hZq⟩
        · -- the positive branch
          have hloss : (∑ p : Fin P.length, (P.get p).lossAt r * A i p) = 1 := by
            rw [hsumA (fun p => (P.get p).lossAt r), hAq, hinstr]
            simp [Instr.lossAt]
          have hpos : 0 < (cs i).regs r := by have := hres r; omega
          have hpcn : (cs (i + 1)).pc = jpos := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpPos]
          have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
              hinstr] at hu
            simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_neg (by omega : ¬ (cs i).regs r = 0)]
          refine config_ext (by simpa using hpcn) fun s => ?_
          change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r - 1) s
          rcases eq_or_ne s r with rfl | hs
          · rw [Function.update_self]
            have h1 := hrn s
            rw [if_pos rfl] at h1
            omega
          · rw [Function.update_of_ne hs]
            have h1 := hrn s
            rw [if_neg (Ne.symm hs)] at h1
            omega
        · -- the zero branch
          have hzsum : (∑ p : Fin P.length, (P.get p).lossAt r * Z i p) = 1 := by
            rw [hsumZ (fun p => (P.get p).lossAt r), hZq, hinstr]
            simp [Instr.lossAt]
          have hr0 : (cs i).regs r = 0 := hzero r hzsum
          have hpcn : (cs (i + 1)).pc = jzero := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpZero]
          have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s),
              hAq] at hu
            simp only [Nat.mul_zero, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_pos hr0]
          exact config_ext (by simpa using hpcn) fun s => by simpa using hrn s
    have hfits : FitsConfig w (step P (cs i)) := by rw [← hnext]; exact hfit (i + 1)
    have := encodedStep_configCode (hfit i) hfits hpcLt
    rwa [← hnext] at this

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.SelectorRegsGlobal
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ} {P : Program (k + 1)} {w n R : ℕ}

/-- The `w`-bit data mask over `t` blocks of width `W`. -/
def laneMaskAt (W w t : ℕ) : ℕ := (2 ^ w - 1) * geom (2 ^ W) t

/-- The one-bit-per-block mask over `t` blocks of width `W`. -/
def bitMaskAt (W t : ℕ) : ℕ := geom (2 ^ W) t

theorem lane_normAt {W w t X : ℕ} (hv : w ≤ W) (h : Nat.IsBinarySubmask X (laneMaskAt W w t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ w :=
  packed_eq_fieldsCode hv h

theorem selector_normAt {W t S : ℕ} (hW : 1 ≤ W)
    (h : Nat.IsBinarySubmask S (bitMaskAt W t)) :
    S = fieldsCode W (fun i : Fin t => configField W S i) ∧
      ∀ i : Fin t, configField W S i < 2 := by
  have hb : Nat.IsBinarySubmask S ((2 ^ 1 - 1) * geom (2 ^ W) t) := by
    simpa [bitMaskAt] using h
  have := packed_eq_fieldsCode (v := 1) (W := W) hW hb
  simpa using this

theorem laneOfAt {W w t : ℕ} (hv : w ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    Nat.IsBinarySubmask (fieldsCode W f) (laneMaskAt W w t) := by
  have hlt : (2 : ℕ) ^ w ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
  rw [laneMaskAt]
  refine (isBinarySubmask_constMask_iff hv).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  exact hf ⟨i, hi⟩

theorem bitOfAt {W t : ℕ} (hW : 1 ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2) :
    Nat.IsBinarySubmask (fieldsCode W f) (bitMaskAt W t) := by
  have hlt : (2 : ℕ) ≤ 2 ^ W := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [bitMaskAt, show geom (2 ^ W) t = (2 ^ 1 - 1) * geom (2 ^ W) t from by norm_num]
  refine (isBinarySubmask_constMask_iff (v := 1) hW).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  simpa using hf ⟨i, hi⟩

/-- The instruction index a branch belongs to. -/
def branchIdx (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (p : ℕ)
  | .inr p => (p : ℕ)

/-- The target a branch jumps to. -/
def branchTgt (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (P.get p).jumpPos
  | .inr p => (P.get p).jumpZero

theorem branchIdx_lt (hlen : P.length < 2 ^ w) (c : Fin P.length ⊕ Fin P.length) :
    branchIdx P c < 2 ^ w := by
  cases c with
  | inl p => exact lt_of_lt_of_le p.isLt (by omega)
  | inr p => exact lt_of_lt_of_le p.isLt (by omega)

theorem two_pow_lt_block (w k : ℕ) : 2 ^ w < 2 ^ (w * (k + 2) + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

theorem two_mul_length_lt_block (hlen : P.length < 2 ^ w) :
    2 * P.length < 2 ^ (w * (k + 2) + 1) := by
  have h1 : (2 : ℕ) ^ (w + 1) ≤ 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  omega

/-- The zero branch's carry bound at the wider block. -/
theorem zero_carry_block {x s z : ℕ} (hx : x < 2 ^ w) (hs : s ≤ 1) (hz : z < 2 ^ w) :
    x + s * (2 ^ w - 1) + z < 2 ^ (w * (k + 2) + 1) := by
  have hpos : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have hpos2 : 0 < (2 : ℕ) ^ (w * (k + 2) + 1) := Nat.two_pow_pos _
  have hdouble : (2 : ℕ) ^ (w * (k + 2) + 1) = 2 * 2 ^ (w * (k + 2)) := by rw [pow_succ]; ring
  have hsq : (2 : ℕ) ^ w * 2 ^ w ≤ 2 ^ (w * (k + 2)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsb : s * (2 ^ w - 1) ≤ 2 ^ w - 1 := by
    calc s * (2 ^ w - 1) ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ w - 1 := one_mul _
  rcases Nat.lt_or_ge (2 ^ w) 2 with hsmall | hbig
  · have h1 : (2 : ℕ) ^ w = 1 := by omega
    have hzero : x + s * (2 ^ w - 1) + z = 0 := by rw [h1]; omega
    omega
  · have h4 : 2 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hbig
    omega

/-- **The global selector conditions for an arbitrary program on `k + 1` registers.**

`X j` is lane `j` of the packed run: `X 0` the program counter, `X r.succ` register `r`.
`S (.inl p)` and `S (.inr p)` are instruction `p`'s two branch lanes, and `Res r`, `Zres r` are
register `r`'s two residual lanes. -/
def GlobalConditionsK (P : Program (k + 1)) (w n R : ℕ) (X : Fin (k + 2) → ℕ)
    (S : Fin P.length ⊕ Fin P.length → ℕ) (Res Zres : Fin (k + 1) → ℕ) : Prop :=
  P.length < 2 ^ w ∧
  (∀ j, Nat.IsBinarySubmask (X j) (laneMaskAt (w * (k + 2) + 1) w (n + 1))) ∧
  R = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j ∧
  (∀ c, Nat.IsBinarySubmask (S c) (bitMaskAt (w * (k + 2) + 1) n)) ∧
  (∑ c, S c) = bitMaskAt (w * (k + 2) + 1) n ∧
  X 0 % (2 ^ (w * (k + 2) + 1)) ^ n = ∑ c, branchIdx P c * S c ∧
  X 0 / 2 ^ (w * (k + 2) + 1) = ∑ c, branchTgt P c * S c ∧
  (∀ r, X r.succ / 2 ^ (w * (k + 2) + 1)
      + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)
    = X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p)) ∧
  (∀ p, (P.get p).branches = 0 → S (.inr p) = 0) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p)) * (2 ^ w - 1) + Zres r
    = laneMaskAt (w * (k + 2) + 1) w n) ∧
  (∀ r, Nat.IsBinarySubmask (Zres r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
    = Res r + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)) ∧
  (∀ r, Nat.IsBinarySubmask (Res r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ c, S c = 0 ∨ branchTgt P c < 2 ^ w)

/-- **Soundness of the global system.** -/
theorem globalConditionsK_sound {X : Fin (k + 2) → ℕ}
    {S : Fin P.length ⊕ Fin P.length → ℕ} {Res Zres : Fin (k + 1) → ℕ}
    (h : GlobalConditionsK P w n R X S Res Zres) :
    P.length < 2 ^ w ∧
      Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
      ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
        (configField (w * (k + 2) + 1) R (i + 1)) := by
  obtain ⟨hlen, hmX, hR, hmS, hsum, hpcEq, hjump, hupd, hzb, hzeq, hzm, hres, hresm, htgt⟩ := h
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  have hpowmul : ((2 : ℕ) ^ w) ^ (k + 2) = 2 ^ (w * (k + 2)) := by rw [← pow_mul]
  have hstep : (2 : ℕ) ^ (w * (k + 2)) < 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- normalise every packed witness once
  have eX : ∀ j, X j = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) :=
    fun j => (lane_normAt hwW (hmX j)).1
  have bX : ∀ j, ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) (X j) i < 2 ^ w :=
    fun j => (lane_normAt hwW (hmX j)).2
  have eS : ∀ c, S c = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i) :=
    fun c => (selector_normAt h1W (hmS c)).1
  have bS : ∀ c, ∀ i : Fin n, configField (w * (k + 2) + 1) (S c) i < 2 :=
    fun c => (selector_normAt h1W (hmS c)).2
  have eRes : ∀ r, Res r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i) :=
    fun r => (lane_normAt hwW (hresm r)).1
  have bRes : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Res r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hresm r)).2
  have bZres : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Zres r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hzm r)).2
  have eZres : ∀ r, Zres r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Zres r) i) :=
    fun r => (lane_normAt hwW (hzm r)).1
  -- the lanes reassemble `R` blockwise
  have hbd : ∀ i : Fin (n + 1),
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)
        < 2 ^ (w * (k + 2) + 1) := by
    intro i
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRe : R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) =>
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)) := by
    rw [hR, show (∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j)
        = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1)
          (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) from
      Finset.sum_congr rfl fun j _ => congrArg _ (eX j),
      fieldsCode_sum_smul]
    exact congrArg _ (funext fun i => (fieldsCode_eq_sum w _).symm)
  have hblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i
      = fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i) := by
    intro i
    rw [hRe, field_fieldsCode hbd i]
  have hRblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) := by
    intro i
    rw [hblk i]
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRlt : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := by
    rw [hRe]
    exact fieldsCode_lt hbd
  refine ⟨hlen, isBinarySubmask_guardMask_iff.mpr ⟨hRlt, fun i hi => hRblk ⟨i, hi⟩⟩, ?_⟩
  -- decode: each lane is read off directly
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hRblk i)
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hlane : ∀ (i : Fin (n + 1)) (j : Fin (k + 2)),
      configField w (configField (w * (k + 2) + 1) R i) (j : ℕ)
        = configField (w * (k + 2) + 1) (X j) i := by
    intro i j
    rw [hblk i, field_fieldsCode (fun j => bX j i) j]
  have hpcv : ∀ i : Fin (n + 1), (cs i).pc = configField (w * (k + 2) + 1) (X 0) i := by
    intro i
    change configField w (configField (w * (k + 2) + 1) R i) 0 = _
    exact hlane i 0
  have hregv : ∀ (i : Fin (n + 1)) (r : Fin (k + 1)),
      (cs i).regs r = configField (w * (k + 2) + 1) (X r.succ) i := by
    intro i r
    change configField w (configField (w * (k + 2) + 1) R i) ((r : ℕ) + 1) = _
    exact hlane i r.succ
  -- the selectors are one-hot in every block
  have hone : ∀ i : Fin n,
      (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i) = 1 := by
    have hbit : bitMaskAt (w * (k + 2) + 1) n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [fieldsCode_const]; simp [bitMaskAt]
    have hkey : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ c : Fin P.length ⊕ Fin P.length,
          configField (w * (k + 2) + 1) (S c) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [← fieldsCode_sum (w * (k + 2) + 1) Finset.univ
        (fun c => fun i : Fin n => configField (w * (k + 2) + 1) (S c) i),
        show (∑ c : Fin P.length ⊕ Fin P.length, fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
            = ∑ c : Fin P.length ⊕ Fin P.length, S c from
          Finset.sum_congr rfl fun c _ => (eS c).symm, hsum, hbit]
    have hcard : Fintype.card (Fin P.length ⊕ Fin P.length) = 2 * P.length := by
      rw [Fintype.card_sum, Fintype.card_fin]; ring
    have h2L : 2 * P.length < 2 ^ (w * (k + 2) + 1) := two_mul_length_lt_block hlen
    have hbdd : ∀ i : Fin n,
        (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          < 2 ^ (w * (k + 2) + 1) := by
      intro i
      have hle : (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          ≤ ∑ _c : Fin P.length ⊕ Fin P.length, 1 :=
        Finset.sum_le_sum fun c _ => by have := bS c i; omega
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hle
      omega
    have hone_lt : (1 : ℕ) < 2 ^ (w * (k + 2) + 1) := by
      calc (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact fun i => congrFun (fieldsCode_injective hbdd (fun _ => hone_lt) hkey) i
  have honeL : ∀ i : Fin n, (∑ p : Fin P.length,
      (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i)) = 1 := by
    intro i
    calc (∑ p : Fin P.length, (configField (w * (k + 2) + 1) (S (.inl p)) i
          + configField (w * (k + 2) + 1) (S (.inr p)) i))
        = (∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i :=
          (Fintype.sum_sum_type (fun c => configField (w * (k + 2) + 1) (S c) i)).symm
      _ = 1 := hone i
  -- truncation and shift, for every lane
  have hmod : ∀ j : Fin (k + 2), X j % (2 ^ (w * (k + 2) + 1)) ^ n
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) i) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_mod_pow (fun i => lt_trans (bX j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2), X j / 2 ^ (w * (k + 2) + 1)
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) ((i : ℕ) + 1)) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_div _ _ (lt_trans (bX j 0) hwlt)
  -- the sub-sums, blockwise
  have hsubA : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inl p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).1
  have hsubZ : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inr p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).2
  have hlossle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).lossAt r ≤ 1 :=
    fun r p => Instr.lossAt_le_one r _
  have hgainle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).gainAt r ≤ 1 :=
    fun r p => Instr.gainAt_le_one r _
  -- the aggregate equations, blockwise
  have hA : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) i
      = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) i) := by
      rw [← hmod 0, hpcEq]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchIdx P) hone
      (fun c _ => Or.inr (lt_trans (branchIdx_lt hlen c) hwlt))
      (fun i => lt_trans (bX 0 i.castSucc) hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) i
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchIdx P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchIdx P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchIdx P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchIdx P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length, ((p : ℕ) * configField (w * (k + 2) + 1) (S (.inl p)) i
            + (p : ℕ) * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
      _ = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
            + configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_congr rfl fun p _ => (Nat.mul_add _ _ _).symm
  have hB : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
      = ∑ p : Fin P.length, ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
        + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)) := by
      rw [← hdiv 0, hjump]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchTgt P) hone
      (fun c _ => by
        rcases htgt c with hzero | hfit
        · exact Or.inl fun i => by rw [hzero]; simp [configField]
        · exact Or.inr (lt_trans hfit hwlt))
      (fun i => by
        have h1 : configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1) < 2 ^ w :=
          bX 0 ⟨(i : ℕ) + 1, by omega⟩
        exact lt_trans h1 hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchTgt P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchTgt P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchTgt P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchTgt P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length,
            ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
              + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
  have hC : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
        + ∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i
      = configField (w * (k + 2) + 1) (X r.succ) i
        + ∑ p : Fin P.length,
          (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
            + ∑ p : Fin P.length,
              (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← fieldsCode_sum_smul, ← fieldsCode_sum_smul,
        ← hdiv r.succ, ← hmod r.succ,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm,
        show (∑ p : Fin P.length, (P.get p).gainAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hupd r
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_) (fun i => ?_) heq) i
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1) < 2 ^ w :=
        bX r.succ ⟨(i : ℕ) + 1, by omega⟩
      have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
      omega
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w :=
        bX r.succ i.castSucc
      have h2 := hsubA (fun p => (P.get p).gainAt r) (hgainle r) i
      omega
  have hD : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
      + (∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
      + configField (w * (k + 2) + 1) (Zres r) i = 2 ^ w - 1 := by
    intro r
    have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
      (fieldsCode_const _ _).symm
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
          + (∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
          + configField (w * (k + 2) + 1) (Zres r) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← hlaneEq, ← hzeq r, ← hmod r.succ, ← eZres r,
        show (fun i : Fin n => (∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1))
          = (fun i : Fin n => (2 ^ w - 1) * ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) from
            funext fun i => Nat.mul_comm _ _,
        ← fieldsCode_smul, ← fieldsCode_sum_smul,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inr p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      rw [Nat.mul_comm (2 ^ w - 1)
        (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p))]
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_)
      (fun _ => lt_trans (by omega : 2 ^ w - 1 < 2 ^ w) hwlt) heq) i
    have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w := bX r.succ i.castSucc
    exact zero_carry_block h1 (hsubZ (fun p => (P.get p).lossAt r) (hlossle r) i) (bZres r i)
  have hE : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
        = configField (w * (k + 2) + 1) (Res r) i
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i
            + ∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_sum_smul, ← hmod r.succ, ← eRes r,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hres r
    refine fun i => congrFun (fieldsCode_injective
      (fun i => lt_trans (show configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w from
        bX r.succ i.castSucc) hwlt) (fun i => ?_) heq) i
    have h1 : configField (w * (k + 2) + 1) (Res r) (i : ℕ) < 2 ^ w := bRes r i
    have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
    omega
  -- assemble
  intro i hi
  rw [show configField (w * (k + 2) + 1) R i = configCode w (cs i) from (hcode ⟨i, by omega⟩).symm,
    show configField (w * (k + 2) + 1) R (i + 1) = configCode w (cs (i + 1)) from
      (hcode ⟨i + 1, by omega⟩).symm]
  refine (blockStepK_iff P w n cs hfitcs).mpr
    ⟨fun i p => configField (w * (k + 2) + 1) (S (.inl p)) i,
      fun i p => configField (w * (k + 2) + 1) (S (.inr p)) i,
      fun i r => configField (w * (k + 2) + 1) (Res r) i, ?_⟩ i hi
  intro j hj
  dsimp only
  refine ⟨honeL ⟨j, hj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (cs j).pc = configField (w * (k + 2) + 1) (X 0) j from hpcv ⟨j, by omega⟩]
    exact hA ⟨j, hj⟩
  · rw [show (cs (j + 1)).pc = configField (w * (k + 2) + 1) (X 0) (j + 1) from
      hpcv ⟨j + 1, by omega⟩]
    exact hB ⟨j, hj⟩
  · intro r
    rw [show (cs (j + 1)).regs r = configField (w * (k + 2) + 1) (X r.succ) (j + 1) from
        hregv ⟨j + 1, by omega⟩ r,
      show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hC r ⟨j, hj⟩
  · intro p
    dsimp only
    rcases Nat.eq_zero_or_pos ((P.get p).branches) with hz | hz
    · rw [hzb p hz]
      simp [configField]
    · have h1 : configField (w * (k + 2) + 1) (S (.inr p)) j < 2 := bS (.inr p) ⟨j, hj⟩
      omega
  · intro r hzsum
    have hd := hD r ⟨j, hj⟩
    dsimp only at hd
    rw [hzsum, one_mul] at hd
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    have h1 : configField (w * (k + 2) + 1) (X r.succ) j < 2 ^ w :=
      bX r.succ (⟨j, by omega⟩ : Fin (n + 1))
    have h2 : configField (w * (k + 2) + 1) (Zres r) j < 2 ^ w := bZres r (⟨j, hj⟩ : Fin n)
    have h3 : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
    omega
  · intro r
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hE r ⟨j, hj⟩
  · exact fun r => bRes r ⟨j, hj⟩
  · intro p hA1
    dsimp only at hA1
    rcases htgt (.inl p) with hzero | hfit
    · rw [hzero] at hA1; simp [configField] at hA1
    · exact hfit
  · intro p hZ1
    dsimp only at hZ1
    rcases htgt (.inr p) with hzero | hfit
    · rw [hzero] at hZ1; simp [configField] at hZ1
    · exact hfit
  · exact (hfitcs (j + 1)).1
  · exact (hfitcs (j + 1)).2

/-- **Completeness of the global system.** -/
theorem globalConditionsK_complete (hlen : P.length < 2 ^ w)
    (hmask : Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)))
    (hstep : ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
      (configField (w * (k + 2) + 1) R (i + 1))) :
    ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
      (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  obtain ⟨hRlt, hRblk⟩ := isBinarySubmask_guardMask_iff.mp hmask
  have hRlt' : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := hRlt
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hblkR : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) :=
    fun i => hRblk i i.isLt
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hblkR i)
  have hstep' : ∀ i < n,
      EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1))) := by
    intro i hi
    rw [show configCode w (cs i) = configField (w * (k + 2) + 1) R i from hcode ⟨i, by omega⟩,
      show configCode w (cs (i + 1)) = configField (w * (k + 2) + 1) R (i + 1) from
        hcode ⟨i + 1, by omega⟩]
    exact hstep i hi
  obtain ⟨A, Z, res, hbs⟩ := (blockStepK_iff P w n cs hfitcs).mp hstep'
  have hbs' : ∀ i : Fin n, BlockStepK P w (cs (i : ℕ)).pc (cs ((i : ℕ) + 1)).pc
      (cs (i : ℕ)).regs (cs ((i : ℕ) + 1)).regs (res (i : ℕ)) (A (i : ℕ)) (Z (i : ℕ)) :=
    fun i => hbs i i.isLt
  -- the lane family and the selector family
  set lane : Fin (k + 2) → Fin (n + 1) → ℕ :=
    fun j i => (@Fin.cons (k + 1) (fun _ => ℕ) (cs (i : ℕ)).pc (cs (i : ℕ)).regs) j with hlane
  have hlaneb : ∀ (j : Fin (k + 2)) (i : Fin (n + 1)), lane j i < 2 ^ w := by
    intro j i
    refine Fin.cases ?_ ?_ j
    · simpa [hlane] using (hfitcs (i : ℕ)).1
    · intro r; simpa [hlane] using (hfitcs (i : ℕ)).2 r
  have hlane0 : ∀ i : Fin (n + 1), lane 0 i = (cs (i : ℕ)).pc := fun i => by simp [hlane]
  have hlaneS : ∀ (r : Fin (k + 1)) (i : Fin (n + 1)),
      lane r.succ i = (cs (i : ℕ)).regs r := fun r i => by simp [hlane]
  set selv : Fin P.length ⊕ Fin P.length → Fin n → ℕ :=
    Sum.elim (fun p i => A (i : ℕ) p) (fun p i => Z (i : ℕ) p) with hselv
  have hone : ∀ i : Fin n, (∑ c : Fin P.length ⊕ Fin P.length, selv c i) = 1 := by
    intro i
    calc (∑ c : Fin P.length ⊕ Fin P.length, selv c i)
        = (∑ p : Fin P.length, A (i : ℕ) p) + ∑ p : Fin P.length, Z (i : ℕ) p :=
          Fintype.sum_sum_type (fun c => selv c i)
      _ = ∑ p : Fin P.length, (A (i : ℕ) p + Z (i : ℕ) p) := Finset.sum_add_distrib.symm
      _ = 1 := (hbs' i).1
  have hbnd : ∀ (c : Fin P.length ⊕ Fin P.length) (i : Fin n), selv c i < 2 := by
    intro c i
    have hle : selv c i ≤ ∑ c' : Fin P.length ⊕ Fin P.length, selv c' i :=
      Finset.single_le_sum (f := fun c' => selv c' i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    rw [hone i] at hle
    omega
  have hbitEq : bitMaskAt (w * (k + 2) + 1) n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
    rw [fieldsCode_const]; simp [bitMaskAt]
  have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
    (fieldsCode_const _ _).symm
  have hmod : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) % (2 ^ (w * (k + 2) + 1)) ^ n
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.castSucc) :=
    fun j => fieldsCode_mod_pow (fun i => lt_trans (hlaneb j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) / 2 ^ (w * (k + 2) + 1)
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.succ) :=
    fun j => fieldsCode_div _ _ (lt_trans (hlaneb j 0) hwlt)
  -- the zero residual, blockwise
  have hzsum : ∀ (r : Fin (k + 1)) (i : Fin n),
      (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) ≤ 1 :=
    fun r i => (subSum_le_one (fun p => Instr.lossAt_le_one r _) (hbs' i).1).2
  have hzres : ∀ (r : Fin (k + 1)) (i : Fin n),
      (cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)
        + ((2 ^ w - 1) - ((cs (i : ℕ)).regs r
          + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)))
      = 2 ^ w - 1 := by
    intro r i
    have h1 : (cs (i : ℕ)).regs r < 2 ^ w := (hfitcs (i : ℕ)).2 r
    have h2 := hzsum r i
    rcases (by omega : (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 0
        ∨ (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 1) with h | h
    · rw [h]; omega
    · rw [h, (hbs' i).2.2.2.2.2.1 r h]; omega
  refine ⟨fun j => fieldsCode (w * (k + 2) + 1) (lane j),
    fun c => fieldsCode (w * (k + 2) + 1) (selv c),
    fun r => fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => res (i : ℕ) r),
    fun r => fieldsCode (w * (k + 2) + 1) (fun i : Fin n =>
      (2 ^ w - 1) - ((cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1))),
    hlen, fun j => laneOfAt hwW _ (hlaneb j), ?_, fun c => bitOfAt h1W _ (hbnd c), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `R` is the scaled sum of its lanes
    have h1 : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) R i) = R :=
      fieldsCode_configField hRlt'
    calc R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) => configCode w (cs (i : ℕ))) := by
          rw [← h1]
          exact congrArg _ (funext fun i => (hcode i).symm)
      _ = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1) (lane j) :=
          fieldsCode_configCode_eq_lanes w (fun i : Fin (n + 1) => cs (i : ℕ))
  · -- the branches partition every block
    dsimp only
    rw [fieldsCode_sum (w * (k + 2) + 1) Finset.univ selv, hbitEq]
    exact congrArg _ (funext hone)
  · -- program-counter agreement
    dsimp only
    rw [hmod 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.castSucc = (cs (i : ℕ)).pc := hlane0 i.castSucc
      _ = ∑ p : Fin P.length, (p : ℕ) * (A (i : ℕ) p + Z (i : ℕ) p) := (hbs' i).2.1
      _ = ∑ p : Fin P.length, ((p : ℕ) * A (i : ℕ) p + (p : ℕ) * Z (i : ℕ) p) :=
          Finset.sum_congr rfl fun p _ => Nat.mul_add _ _ _
      _ = (∑ p : Fin P.length, (p : ℕ) * A (i : ℕ) p)
            + ∑ p : Fin P.length, (p : ℕ) * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchIdx P c * selv c i)).symm
  · -- the jump
    dsimp only
    rw [hdiv 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.succ = (cs ((i : ℕ) + 1)).pc := hlane0 i.succ
      _ = ∑ p : Fin P.length, ((P.get p).jumpPos * A (i : ℕ) p
            + (P.get p).jumpZero * Z (i : ℕ) p) := (hbs' i).2.2.1
      _ = (∑ p : Fin P.length, (P.get p).jumpPos * A (i : ℕ) p)
            + ∑ p : Fin P.length, (P.get p).jumpZero * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchTgt P c * selv c i)).symm
  · -- the register updates
    intro r
    dsimp only
    rw [hdiv r.succ, hmod r.succ, fieldsCode_sum_smul, fieldsCode_sum_smul, fieldsCode_add,
      fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.succ, hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.1 r
  · -- only a decrement takes a zero branch
    intro p hp
    dsimp only
    have hz : ∀ i : Fin n, Z (i : ℕ) p = 0 := by
      intro i
      have := (hbs' i).2.2.2.2.1 p
      omega
    rw [show selv (.inr p) = (fun _ : Fin n => 0) from funext hz]
    simp
  · -- the zero branch
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, Nat.mul_comm (fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ p : Fin P.length,
          (P.get p).lossAt r * selv (.inr p) i)) (2 ^ w - 1),
      fieldsCode_smul, fieldsCode_add, fieldsCode_add, hlaneEq]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc, Nat.mul_comm (2 ^ w - 1)]
    exact hzres r i
  · intro r
    exact laneOfAt hwW _ fun i => by have := (hfitcs (i : ℕ)).2 r; omega
  · -- the positive residuals
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.2.2.2.1 r
  · intro r
    exact laneOfAt hwW _ fun i => (hbs' i).2.2.2.2.2.2.2.1 r
  · -- each selected target fits
    intro c
    dsimp only
    by_cases hall : ∀ i : Fin n, selv c i = 0
    · left
      rw [show selv c = (fun _ : Fin n => 0) from funext hall]
      simp
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : selv c i = 1 := by have := hbnd c i; omega
      cases c with
      | inl p => exact (hbs' i).2.2.2.2.2.2.2.2.1 p h1
      | inr p => exact (hbs' i).2.2.2.2.2.2.2.2.2.1 p h1

/-- **The global equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem globalConditionsK_iff (P : Program (k + 1)) (w n R : ℕ) :
    (P.length < 2 ^ w ∧ Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
          (configField (w * (k + 2) + 1) R (i + 1))) ↔
      ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
        (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  constructor
  · rintro ⟨hlen, hmask, hstep⟩
    exact globalConditionsK_complete hlen hmask hstep
  · rintro ⟨_, _, _, _, h⟩
    exact globalConditionsK_sound h

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.Internal.SelectorRegsDioph
section
set_option autoImplicit true

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-- The witness block: the lanes, the branch selectors, the two residual families, and the
geometric sum. -/
abbrev RegsWitness (P : Program (k + 1)) :=
  Fin (k + 2) ⊕ (Fin P.length ⊕ Fin P.length) ⊕ Fin (k + 1) ⊕ Fin (k + 1) ⊕ Unit

namespace RegsWitness

/-- Lane `j`. -/
abbrev lane {P : Program (k + 1)} (j : Fin (k + 2)) : RegsWitness P := .inl j

/-- Branch selector `c`. -/
abbrev sel {P : Program (k + 1)} (c : Fin P.length ⊕ Fin P.length) : RegsWitness P :=
  .inr (.inl c)

/-- Register `r`'s positive residual. -/
abbrev pos {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P := .inr (.inr (.inl r))

/-- Register `r`'s zero residual. -/
abbrev zero {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P :=
  .inr (.inr (.inr (.inl r)))

/-- The geometric sum. -/
abbrev geo {P : Program (k + 1)} : RegsWitness P := .inr (.inr (.inr (.inr ())))

end RegsWitness

open RegsWitness in
/-- The body under the witnesses: the geometric sum is pinned, and the rest is
`GlobalConditionsK` verbatim. -/
def regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    Set ((α ⊕ RegsWitness P) → ℕ) :=
  {u | u (.inr geo) * 2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1) + 1
        = u (.inr geo)
          + (2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1)) ^ (N.map Sum.inl).eval u ∧
      GlobalConditionsK P ((W.map Sum.inl).eval u) ((N.map Sum.inl).eval u)
        ((R.map Sum.inl).eval u) (fun j => u (.inr (lane j))) (fun c => u (.inr (sel c)))
        (fun r => u (.inr (pos r))) (fun r => u (.inr (zero r)))}

open RegsWitness in
theorem expDioph_regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (regsBody P N W R) := by
  set W' : ExpTerm (α ⊕ RegsWitness P) := W.map Sum.inl with hW'
  set N' : ExpTerm (α ⊕ RegsWitness P) := N.map Sum.inl with hN'
  set R' : ExpTerm (α ⊕ RegsWitness P) := R.map Sum.inl with hR'
  set pw : ExpTerm (α ⊕ RegsWitness P) := .pow (.const 2) W' with hpw
  set B : ExpTerm (α ⊕ RegsWitness P) :=
    .pow (.const 2) (.add (.mul W' (.const (k + 2))) (.const 1)) with hB
  set Bn : ExpTerm (α ⊕ RegsWitness P) := .pow B N' with hBn
  set vX : Fin (k + 2) → ExpTerm (α ⊕ RegsWitness P) :=
    fun j => .var (.inr (lane j)) with hvX
  set vS : Fin P.length ⊕ Fin P.length → ExpTerm (α ⊕ RegsWitness P) :=
    fun c => .var (.inr (sel c)) with hvS
  set vRes : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (pos r)) with hvRes
  set vZres : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (zero r)) with hvZres
  set vG : ExpTerm (α ⊕ RegsWitness P) := .var (.inr geo) with hvG
  set laneN : ExpTerm (α ⊕ RegsWitness P) := .mul (.sub pw (.const 1)) vG with hlaneN
  set laneS : ExpTerm (α ⊕ RegsWitness P) :=
    .mul (.sub pw (.const 1)) (.add (.const 1) (.mul B vG)) with hlaneS
  -- the conditions, assembled from the last one back
  have c14 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, u (.inr (sel c)) = 0 ∨ branchTgt P c < 2 ^ W'.eval u} :=
    ExpDioph.fin_and fun c =>
      ExpDioph.or (ExpDioph.of_eq (s := vS c) (t := .const 0))
        (ExpDioph.of_lt (s := .const (branchTgt P c)) (t := pw))
  have c13 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (pos r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vRes r) laneN
  have c12 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.mod (vX r.succ) Bn).eval u
        = (ExpTerm.add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .mod (vX r.succ) Bn)
      (t := .add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
  have c11 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (zero r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vZres r) laneN
  have c10 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.add (.mod (vX r.succ) Bn)
          (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1))))
        (vZres r)).eval u = laneN.eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.add (.mod (vX r.succ) Bn)
        (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1)))) (vZres r))
      (t := laneN)
  have c9 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ p, (P.get p).branches = 0 → u (.inr (sel (.inr p))) = 0} :=
    ExpDioph.fin_and fun p => by
      by_cases hp : (P.get p).branches = 0
      · exact (ExpDioph.of_eq (s := vS (.inr p)) (t := .const 0)).congr fun u => by
          simp only [Set.mem_ofPred_eq, hvS, ExpTerm.eval]
          exact ⟨fun h _ => h, fun h => h hp⟩
      · exact ExpDioph.of_true.congr fun u => by
          simp only [Set.mem_univ, true_iff]
          exact fun h => absurd h hp
  have c8 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u
        = (ExpTerm.add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).gainAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
      (t := .add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).gainAt r)) (vS (.inl p))))
  have c7 := ExpDioph.and (ExpDioph.of_eq (s := .div (vX 0) B)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchTgt P c)) (vS c)))
    (ExpDioph.and c8 (ExpDioph.and c9 (ExpDioph.and c10
      (ExpDioph.and c11 (ExpDioph.and c12 (ExpDioph.and c13 c14))))))
  have c6 := ExpDioph.and (ExpDioph.of_eq (s := .mod (vX 0) Bn)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchIdx P c)) (vS c))) c7
  have c5 := ExpDioph.and
    (ExpDioph.of_eq (s := ExpTerm.sumTerm fun c => vS c) (t := vG)) c6
  have c4 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, Nat.IsBinarySubmask (u (.inr (sel c))) (vG.eval u)} :=
    ExpDioph.fin_and fun c => ExpDioph.of_isBinarySubmask (vS c) vG
  have c3 := ExpDioph.and (ExpDioph.of_eq (s := R')
    (t := ExpTerm.sumTerm fun j : Fin (k + 2) =>
      .mul (.pow pw (.const (j : ℕ))) (vX j))) (ExpDioph.and c4 c5)
  have c2 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ j, Nat.IsBinarySubmask (u (.inr (lane j))) (laneS.eval u)} :=
    ExpDioph.fin_and fun j => ExpDioph.of_isBinarySubmask (vX j) laneS
  have c1 := ExpDioph.and (ExpDioph.of_lt (s := .const P.length) (t := pw))
    (ExpDioph.and c2 c3)
  have c0 := ExpDioph.and
    (ExpDioph.of_eq (s := .add (.mul vG B) (.const 1)) (t := .add vG Bn)) c1
  refine ExpDioph.congr c0 ?_
  intro u
  have hb : (2 : ℕ) ≤ 2 ^ (W'.eval u * (k + 2) + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W'.eval u * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, regsBody, GlobalConditionsK, laneMaskAt,
    bitMaskAt, geom_succ, hlaneN, hlaneS, hpw, hB, hBn, hvX, hvS, hvRes, hvZres, hvG,
    hW', hN', hR', ExpTerm.eval, ExpTerm.eval_sumTerm]
  constructor
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG]
    exact rest
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG] at rest
    exact rest

open RegsWitness in
/-- **The obligation, for every program on `k + 1` registers.** -/
theorem expDioph_stepBundle_regs (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (StepBundle P N W R) := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_regsBody P N W R)) fun v => ?_
  simp only [StepBundle, regsBody, Set.mem_ofPred_eq, ExpTerm.eval_map, Sum.elim_comp_inl,
    Sum.elim_inr, show k + 1 + 1 = k + 2 from rfl]
  rw [globalConditionsK_iff]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨fun j => u (lane j), fun c => u (sel c), fun r => u (pos r), fun r => u (zero r), h⟩
  · rintro ⟨X, S, Res, Zres, h⟩
    refine ⟨Sum.elim X (Sum.elim S (Sum.elim Res (Sum.elim Zres
      (fun _ => geom (2 ^ (W.eval v * (k + 2) + 1)) (N.eval v))))), geom_spec _ _, h⟩

/-- **`Aggregation` at every register count.** -/
theorem aggregation_succ (k : ℕ) : Aggregation (k + 1) :=
  fun P N W R => expDioph_stepBundle_regs P N W R

/-- **Acceptance by any register machine is Diophantine**, unconditionally. -/
theorem expDioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts (aggregation_succ k) P X Y

end RegisterMachine

end Hilbert10

end

-- Source module Hilbert10.DPRM
section
set_option autoImplicit true

namespace Hilbert10

open Nat.Partrec (Code)

open RegisterMachine

/-- **The domain of a partial recursive function is Diophantine.** The output is projected out
as a witness, which is one `ExpDioph.ex` rather than a second arithmetisation. -/
theorem Nat.Partrec.dom_dioph {f : ℕ →. ℕ} (hf : _root_.Nat.Partrec f) :
    Dioph {v : Fin 1 → ℕ | (f (v 0)).Dom} := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  refine (ExpDioph.congr (ExpDioph.ex (expDioph_accepts_regs P
    (.var (Sum.inl 0)) (.var (Sum.inr ())))) fun v => ?_).dioph
  simp only [Set.mem_ofPred_eq, Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w (), by rw [← hc]; exact (hP (v 0) (w ())).mp hw⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, (hP (v 0) y).mpr (by rw [hc]; exact hy)⟩

/-- **DPRM on `ℕ`.** A recursively enumerable predicate on the naturals is Diophantine.

The `Unit`-valued witness of `REPred` is turned into a partial function with the same domain,
exactly as in `HaltingComplete`; its domain is then Diophantine. -/
theorem REPred.dioph_nat {R : ℕ → Prop} (h : REPred R) : Dioph {v : Fin 1 → ℕ | R (v 0)} := by
  have hf : Partrec fun a : ℕ =>
      (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    h.map (Computable.const (0 : ℕ)).to₂
  set f : ℕ →. ℕ := fun a => (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ)
    with hf_def
  have hdom : ∀ a, (f a).Dom ↔ R a := by
    intro a
    simp [hf_def, Part.assert]
  have hset : {v : Fin 1 → ℕ | R (v 0)} = {v : Fin 1 → ℕ | (f (v 0)).Dom} :=
    Set.ext fun v => (hdom (v 0)).symm
  rw [hset]
  exact Nat.Partrec.dom_dioph (Partrec.nat_iff.mp hf)

/-- **DPRM.** A recursively enumerable predicate on `Fin n`-tuples is Diophantine.

The tuple is coded into one number, the unary case is applied to the decoded predicate, and the
coding is imposed by its own Diophantine graph. -/
theorem REPred.dioph {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : REPred R) :
    Dioph {x : Fin n → ℕ | R x} := by
  have hRE : REPred fun z : ℕ => R (tupleDecode n z) :=
    Partrec.comp h (computable_tupleDecode n)
  have h1 : Dioph {v : Fin 1 → ℕ | R (tupleDecode n (v 0))} := REPred.dioph_nat hRE
  have h2 : Dioph {u : (Fin n ⊕ Unit) → ℕ | R (tupleDecode n (u (.inr ())))} :=
    Dioph.reindex_dioph (Fin n ⊕ Unit) (fun _ : Fin 1 => (Sum.inr () : Fin n ⊕ Unit)) h1
  have h3 : Dioph {u : (Fin n ⊕ Unit) → ℕ |
      tupleCode (fun i => u (.inl i)) = u (.inr ())} := (expDioph_tupleCode_graph n).dioph
  refine ((h3.inter h2).ex_dioph).ext fun v => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨x, hcode, hR⟩
    rw [← hcode] at hR
    rwa [tupleDecode_tupleCode] at hR
  · intro hv
    exact ⟨fun _ => tupleCode v, rfl, by rwa [tupleDecode_tupleCode]⟩

end Hilbert10

end

-- Source module Hilbert10.Internal.CodeAlgebra
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- Pointwise addition of exponent vectors, extending the shorter with zeros. `List.zipWith`
would truncate instead, which drops the longer vector's tail. -/
def addExponents : MonomialCode → MonomialCode → MonomialCode
  | [], f => f
  | e :: es, [] => e :: es
  | a :: es, b :: fs => (a + b) :: addExponents es fs

@[simp] theorem addExponents_nil_left (f : MonomialCode) : addExponents [] f = f := rfl

@[simp] theorem addExponents_nil_right : ∀ e : MonomialCode, addExponents e [] = e
  | [] => rfl
  | _ :: _ => rfl

/-- **Monomial multiplication is exponent addition.** Everything else in this file reduces to
this and list-sum distributivity. -/
theorem evalMonomialInt_addExponents :
    ∀ (e f : MonomialCode) (x : List ℤ),
      evalMonomialInt (addExponents e f) x = evalMonomialInt e x * evalMonomialInt f x
  | [], f, x => by simp [evalMonomialInt]
  | e :: es, [], x => by simp [evalMonomialInt]
  | a :: es, b :: fs, [] => by
    simp only [addExponents, evalMonomialInt, evalMonomialInt_addExponents es fs [], pow_add]
    ring
  | a :: es, b :: fs, v :: vs => by
    simp only [addExponents, evalMonomialInt, evalMonomialInt_addExponents es fs vs, pow_add]
    ring

/-- The zero polynomial. -/
def zero : PolynomialCode := ⟨[]⟩

/-- A constant. -/
def const (c : ℤ) : PolynomialCode := ⟨[(c, [])]⟩

/-- The polynomial `1`. -/
def one : PolynomialCode := const 1

/-- The variable with index `i`. -/
def X (i : ℕ) : PolynomialCode := ⟨[(1, List.replicate i 0 ++ [1])]⟩

/-- Sum: sparse representations concatenate. -/
def add (p q : PolynomialCode) : PolynomialCode := ⟨p.terms ++ q.terms⟩

/-- Negation: negate every coefficient. -/
def neg (p : PolynomialCode) : PolynomialCode := ⟨p.terms.map fun t => (-t.1, t.2)⟩

/-- Product: convolution of the term lists, multiplying coefficients and adding exponents. -/
def mul (p q : PolynomialCode) : PolynomialCode :=
  ⟨p.terms.flatMap fun t => q.terms.map fun s => (t.1 * s.1, addExponents t.2 s.2)⟩

/-- Powers, by structural recursion. -/
def npow (p : PolynomialCode) : ℕ → PolynomialCode
  | 0 => one
  | n + 1 => mul p (npow p n)

@[simp] theorem evalInt_zero (x : List ℤ) : evalInt zero x = 0 := rfl

@[simp] theorem evalInt_const (c : ℤ) (x : List ℤ) : evalInt (const c) x = c := by
  simp [evalInt, const, evalMonomialInt]

@[simp] theorem evalInt_one (x : List ℤ) : evalInt one x = 1 := by simp [one]

theorem evalMonomialInt_X : ∀ (i : ℕ) (x : List ℤ),
    evalMonomialInt (List.replicate i 0 ++ [1]) x = x.getD i 0
  | 0, [] => by simp [evalMonomialInt]
  | 0, v :: vs => by simp [evalMonomialInt]
  | i + 1, [] => by
    have ih := evalMonomialInt_X i ([] : List ℤ)
    simp only [List.replicate_succ, List.cons_append, evalMonomialInt, ih]
    simp
  | i + 1, v :: vs => by
    have ih := evalMonomialInt_X i vs
    simp only [List.replicate_succ, List.cons_append, evalMonomialInt, ih]
    simp

@[simp] theorem evalInt_X (i : ℕ) (x : List ℤ) : evalInt (X i) x = x.getD i 0 := by
  simp [evalInt, X, evalMonomialInt_X]

@[simp] theorem evalInt_add (p q : PolynomialCode) (x : List ℤ) :
    evalInt (add p q) x = evalInt p x + evalInt q x := by
  simp [evalInt, add]

@[simp] theorem evalInt_neg (p : PolynomialCode) (x : List ℤ) :
    evalInt (neg p) x = -evalInt p x := by
  simp only [evalInt, neg, List.map_map, Function.comp_def]
  induction p.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_map_const_mul {α : Type*} (c : ℤ) (l : List α) (h : α → ℤ) :
    (l.map fun s => c * h s).sum = c * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

@[simp] theorem evalInt_mul (p q : PolynomialCode) (x : List ℤ) :
    evalInt (mul p q) x = evalInt p x * evalInt q x := by
  obtain ⟨ts⟩ := p
  simp only [evalInt, mul]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hterm : (List.map (fun s : ℤ × MonomialCode =>
        (t.1 * s.1) * evalMonomialInt (addExponents t.2 s.2) x) q.terms).sum
        = (t.1 * evalMonomialInt t.2 x)
          * (List.map (fun s : ℤ × MonomialCode => s.1 * evalMonomialInt s.2 x) q.terms).sum := by
      rw [← sum_map_const_mul]
      congr 1
      exact List.map_congr_left fun s _ => by
        rw [evalMonomialInt_addExponents]; ring
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons, ih, hterm]
    ring

@[simp] theorem evalInt_npow (p : PolynomialCode) : ∀ (n : ℕ) (x : List ℤ),
    evalInt (npow p n) x = evalInt p x ^ n
  | 0, x => by simp [npow]
  | n + 1, x => by simp [npow, evalInt_npow p n x, pow_succ, mul_comm]

theorem length_addExponents : ∀ e f : MonomialCode,
    (addExponents e f).length = max e.length f.length
  | [], f => by simp
  | e :: es, [] => by simp
  | _ :: es, _ :: fs => by
    simp only [addExponents, List.length_cons, length_addExponents es fs]
    omega

/-- The bound direction of `arity`: it suffices to bound every term's exponent vector. -/
theorem arity_le_of_forall_term_length_le {p : PolynomialCode} {m : ℕ}
    (h : ∀ t ∈ p.terms, t.2.length ≤ m) : p.arity ≤ m := by
  obtain ⟨ts⟩ := p
  simp only [arity]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff]
    exact ⟨h t (by simp), ih fun s hs => h s (by simp [hs])⟩

theorem arity_mk_append (s t : List (ℤ × MonomialCode)) :
    arity ⟨s ++ t⟩ = max (arity ⟨s⟩) (arity ⟨t⟩) := by
  simp only [arity, List.map_append]
  induction s with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, max_assoc]

@[simp] theorem arity_const (c : ℤ) : (const c).arity = 0 := rfl

@[simp] theorem arity_one : one.arity = 0 := rfl

@[simp] theorem arity_X (i : ℕ) : (X i).arity = i + 1 := by
  simp [arity, X]

@[simp] theorem arity_add (p q : PolynomialCode) :
    (add p q).arity = max p.arity q.arity := arity_mk_append _ _

@[simp] theorem arity_neg (p : PolynomialCode) : (neg p).arity = p.arity := by
  simp only [arity, neg, List.map_map, Function.comp_def]

theorem arity_mul_le (p q : PolynomialCode) : (mul p q).arity ≤ max p.arity q.arity := by
  refine arity_le_of_forall_term_length_le fun t ht => ?_
  simp only [mul, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  simp only [length_addExponents, max_le_iff]
  exact ⟨le_max_of_le_left (length_le_arity ha), le_max_of_le_right (length_le_arity hb)⟩

theorem eval_eq_evalInt (p : PolynomialCode) (x : List ℕ) :
    eval p x = evalInt p (x.map (Nat.cast : ℕ → ℤ)) := (evalInt_map_natCast p x).symm

@[simp] theorem eval_const (c : ℤ) (x : List ℕ) : eval (const c) x = c := by
  rw [eval_eq_evalInt, evalInt_const]

@[simp] theorem eval_one (x : List ℕ) : eval one x = 1 := by rw [one, eval_const]

@[simp] theorem eval_add (p q : PolynomialCode) (x : List ℕ) :
    eval (add p q) x = eval p x + eval q x := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, eval_eq_evalInt q, evalInt_add]

@[simp] theorem eval_neg (p : PolynomialCode) (x : List ℕ) :
    eval (neg p) x = -eval p x := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, evalInt_neg]

@[simp] theorem eval_mul (p q : PolynomialCode) (x : List ℕ) :
    eval (mul p q) x = eval p x * eval q x := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, eval_eq_evalInt q, evalInt_mul]

@[simp] theorem eval_npow (p : PolynomialCode) (n : ℕ) (x : List ℕ) :
    eval (npow p n) x = eval p x ^ n := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, evalInt_npow]

theorem getD_map_natCast (x : List ℕ) (i : ℕ) :
    (x.map (Nat.cast : ℕ → ℤ)).getD i 0 = ((x.getD i 0 : ℕ) : ℤ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> simp

@[simp] theorem eval_X (i : ℕ) (x : List ℕ) : eval (X i) x = ((x.getD i 0 : ℕ) : ℤ) := by
  rw [eval_eq_evalInt, evalInt_X, getD_map_natCast]

/-- Evaluating a folded sum of codes is the sum of the evaluations. -/
theorem evalInt_foldr_add {α : Type*} (l : List α) (f : α → PolynomialCode) (y : List ℤ) :
    evalInt ((l.map f).foldr add zero) y = (l.map fun i => evalInt (f i) y).sum := by
  induction l with
  | nil => simp [zero]
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, evalInt_add, ih, List.sum_cons]

/-- A folded sum's arity is bounded by any common bound on its summands. -/
theorem arity_foldr_add_le {α : Type*} (l : List α) (f : α → PolynomialCode) (m : ℕ)
    (h : ∀ a ∈ l, (f a).arity ≤ m) : (((l.map f).foldr add zero)).arity ≤ m := by
  induction l with
  | nil => simp [zero, arity]
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, arity_add, max_le_iff]
    exact ⟨h a (by simp), ih fun b hb => h b (by simp [hb])⟩

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.SumSquares
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- The sum of the squares of a list of codes. -/
def sumSquaresCode (ps : List PolynomialCode) : PolynomialCode :=
  (ps.map fun p => mul p p).foldr add zero

/-- The arity of a system: the largest arity of a member, `0` for the empty system. -/
def systemArity (ps : List PolynomialCode) : ℕ := (ps.map arity).foldr max 0

@[simp] theorem sumSquaresCode_nil : sumSquaresCode [] = ⟨[]⟩ := rfl

@[simp] theorem systemArity_nil : systemArity [] = 0 := rfl

@[simp] theorem systemArity_cons (p : PolynomialCode) (ps : List PolynomialCode) :
    systemArity (p :: ps) = max p.arity (systemArity ps) := rfl

theorem arity_le_systemArity {p : PolynomialCode} {ps : List PolynomialCode} (h : p ∈ ps) :
    p.arity ≤ systemArity ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rw [systemArity_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h')

/-- **The evaluation formula, over `ℤ`.** -/
theorem evalInt_sumSquaresCode (ps : List PolynomialCode) (x : List ℤ) :
    evalInt (sumSquaresCode ps) x = (ps.map fun p => (evalInt p x) ^ 2).sum := by
  rw [sumSquaresCode, evalInt_foldr_add]
  congr 1
  exact List.map_congr_left fun p _ => by rw [evalInt_mul, sq]

/-- **The evaluation formula, over `ℕ`**, through the cast bridge. -/
theorem eval_sumSquaresCode (ps : List PolynomialCode) (x : List ℕ) :
    eval (sumSquaresCode ps) x = (ps.map fun p => (eval p x) ^ 2).sum := by
  rw [← evalInt_map_natCast, evalInt_sumSquaresCode]
  simp only [evalInt_map_natCast]

private theorem sq_nonneg' (a : ℤ) : 0 ≤ a ^ 2 := by
  rw [pow_two, ← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

private theorem sum_map_sq_nonneg {α : Type*} (f : α → ℤ) :
    ∀ l : List α, 0 ≤ (l.map fun a => f a ^ 2).sum
  | [] => le_rfl
  | a :: as => by
    have h := sum_map_sq_nonneg f as
    have ha : 0 ≤ f a ^ 2 := sq_nonneg' _
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_sq_eq_zero_iff {α : Type*} (f : α → ℤ) :
    ∀ l : List α, (l.map fun a => f a ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0
  | [] => by simp
  | a :: as => by
    have has := sum_map_sq_nonneg f as
    have ha : 0 ≤ f a ^ 2 := sq_nonneg' _
    rw [List.map_cons, List.sum_cons, List.forall_mem_cons, ← sum_map_sq_eq_zero_iff f as]
    constructor
    · intro h
      have h1 : f a ^ 2 = 0 := by omega
      exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h1, by omega⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp

/-- **The pointwise zero equivalence, over `ℕ`.** -/
theorem eval_sumSquaresCode_eq_zero_iff (ps : List PolynomialCode) (x : List ℕ) :
    eval (sumSquaresCode ps) x = 0 ↔ ∀ p ∈ ps, eval p x = 0 := by
  rw [eval_sumSquaresCode]
  exact sum_map_sq_eq_zero_iff _ ps

/-- **The transformation introduces no variables**: its arity is bounded by the system's. -/
theorem arity_sumSquaresCode_le (ps : List PolynomialCode) :
    (sumSquaresCode ps).arity ≤ systemArity ps :=
  arity_foldr_add_le _ _ _ fun p hp =>
    (arity_mul_le p p).trans (by rw [max_self]; exact arity_le_systemArity hp)

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.Degree
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- The degree of a monomial code: the sum of its exponents. -/
def monomialDegree (e : MonomialCode) : ℕ := e.sum

/-- A conservative syntactic degree bound: the largest monomial degree among the terms, `0` for
the zero code. Cancellation is ignored. -/
def degreeBound (p : PolynomialCode) : ℕ :=
  (p.terms.map fun t => monomialDegree t.2).foldr max 0

/-- The degree bound of a system: the largest bound of a member, `0` when empty. -/
def systemDegreeBound (ps : List PolynomialCode) : ℕ := (ps.map degreeBound).foldr max 0

/-- `foldr max 0` is bounded by `d` exactly when every entry is. -/
theorem foldr_max_le_iff (d : ℕ) : ∀ l : List ℕ, l.foldr max 0 ≤ d ↔ ∀ a ∈ l, a ≤ d
  | [] => by simp
  | a :: as => by
    simp only [List.foldr_cons, max_le_iff, List.forall_mem_cons, foldr_max_le_iff d as]

theorem degreeBound_le_iff (p : PolynomialCode) (d : ℕ) :
    p.degreeBound ≤ d ↔ ∀ t ∈ p.terms, monomialDegree t.2 ≤ d := by
  simp only [degreeBound, foldr_max_le_iff, List.forall_mem_map]

theorem monomialDegree_le_degreeBound {p : PolynomialCode} {t : ℤ × MonomialCode}
    (ht : t ∈ p.terms) : monomialDegree t.2 ≤ p.degreeBound :=
  (degreeBound_le_iff p _).mp le_rfl t ht

theorem systemDegreeBound_le_iff (ps : List PolynomialCode) (d : ℕ) :
    systemDegreeBound ps ≤ d ↔ ∀ p ∈ ps, p.degreeBound ≤ d := by
  simp only [systemDegreeBound, foldr_max_le_iff, List.forall_mem_map]

theorem systemArity_le_iff (ps : List PolynomialCode) (m : ℕ) :
    systemArity ps ≤ m ↔ ∀ p ∈ ps, p.arity ≤ m := by
  simp only [systemArity, foldr_max_le_iff, List.forall_mem_map]

theorem degreeBound_le_systemDegreeBound {p : PolynomialCode} {ps : List PolynomialCode}
    (h : p ∈ ps) : p.degreeBound ≤ systemDegreeBound ps :=
  (systemDegreeBound_le_iff ps _).mp le_rfl p h

@[simp] theorem degreeBound_mk_nil : degreeBound ⟨[]⟩ = 0 := rfl

@[simp] theorem systemDegreeBound_nil : systemDegreeBound [] = 0 := rfl

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.Internal.CodeAlgebraDegree
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

theorem sum_addExponents : ∀ e f : MonomialCode, (addExponents e f).sum = e.sum + f.sum
  | [], f => by simp [addExponents]
  | e :: es, [] => by simp [addExponents]
  | a :: es, b :: fs => by
    simp only [addExponents, List.sum_cons, sum_addExponents es fs]
    omega

@[simp] theorem degreeBound_zero : zero.degreeBound = 0 := rfl

@[simp] theorem degreeBound_const (c : ℤ) : (const c).degreeBound = 0 := rfl

@[simp] theorem degreeBound_one : one.degreeBound = 0 := rfl

@[simp] theorem degreeBound_X (i : ℕ) : (X i).degreeBound = 1 := by
  simp [degreeBound, X, monomialDegree]

theorem degreeBound_add_le (p q : PolynomialCode) :
    (add p q).degreeBound ≤ max p.degreeBound q.degreeBound := by
  rw [degreeBound_le_iff]
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact le_max_of_le_left (monomialDegree_le_degreeBound h)
  · exact le_max_of_le_right (monomialDegree_le_degreeBound h)

theorem degreeBound_neg_le (p : PolynomialCode) : (neg p).degreeBound ≤ p.degreeBound := by
  rw [degreeBound_le_iff]
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact monomialDegree_le_degreeBound (t := s) hs

theorem degreeBound_mul_le (p q : PolynomialCode) :
    (mul p q).degreeBound ≤ p.degreeBound + q.degreeBound := by
  rw [degreeBound_le_iff]
  intro t ht
  simp only [mul, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  simp only [monomialDegree, sum_addExponents]
  exact Nat.add_le_add (monomialDegree_le_degreeBound ha) (monomialDegree_le_degreeBound hb)

theorem degreeBound_foldr_add_le {α : Type*} (l : List α) (f : α → PolynomialCode) (m : ℕ)
    (h : ∀ a ∈ l, (f a).degreeBound ≤ m) : ((l.map f).foldr add zero).degreeBound ≤ m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    refine (degreeBound_add_le _ _).trans (max_le (h a (by simp)) ?_)
    exact ih fun b hb => h b (by simp [hb])

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.QuadraticGates
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- `xᵢ − c`. -/
def constGate (i : ℕ) (c : ℤ) : PolynomialCode := add (X i) (const (-c))

/-- `xᵢ − xⱼ`. -/
def eqGate (i j : ℕ) : PolynomialCode := add (X i) (neg (X j))

/-- `xᵢ − (xⱼ + xₖ)`. -/
def addGate (i j k : ℕ) : PolynomialCode := add (X i) (neg (add (X j) (X k)))

/-- `xᵢ − xⱼ xₖ`. -/
def mulGate (i j k : ℕ) : PolynomialCode := add (X i) (neg (mul (X j) (X k)))

theorem evalInt_constGate_eq_zero_iff (i : ℕ) (c : ℤ) (x : List ℤ) :
    evalInt (constGate i c) x = 0 ↔ x.getD i 0 = c := by
  simp only [constGate, evalInt_add, evalInt_X, evalInt_const, ← sub_eq_add_neg, sub_eq_zero]

theorem evalInt_eqGate_eq_zero_iff (i j : ℕ) (x : List ℤ) :
    evalInt (eqGate i j) x = 0 ↔ x.getD i 0 = x.getD j 0 := by
  simp only [eqGate, evalInt_add, evalInt_X, evalInt_neg, ← sub_eq_add_neg, sub_eq_zero]

theorem evalInt_addGate_eq_zero_iff (i j k : ℕ) (x : List ℤ) :
    evalInt (addGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 + x.getD k 0 := by
  simp only [addGate, evalInt_add, evalInt_X, evalInt_neg, ← sub_eq_add_neg, sub_eq_zero]

theorem evalInt_mulGate_eq_zero_iff (i j k : ℕ) (x : List ℤ) :
    evalInt (mulGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 * x.getD k 0 := by
  simp only [mulGate, evalInt_add, evalInt_X, evalInt_neg, evalInt_mul, ← sub_eq_add_neg,
    sub_eq_zero]

theorem eval_constGate_eq_zero_iff (i : ℕ) (c : ℤ) (x : List ℕ) :
    eval (constGate i c) x = 0 ↔ ((x.getD i 0 : ℕ) : ℤ) = c := by
  rw [← evalInt_map_natCast, evalInt_constGate_eq_zero_iff, getD_map_natCast]

theorem eval_eqGate_eq_zero_iff (i j : ℕ) (x : List ℕ) :
    eval (eqGate i j) x = 0 ↔ x.getD i 0 = x.getD j 0 := by
  rw [← evalInt_map_natCast, evalInt_eqGate_eq_zero_iff, getD_map_natCast, getD_map_natCast]
  exact Nat.cast_inj

theorem eval_addGate_eq_zero_iff (i j k : ℕ) (x : List ℕ) :
    eval (addGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 + x.getD k 0 := by
  rw [← evalInt_map_natCast, evalInt_addGate_eq_zero_iff, getD_map_natCast, getD_map_natCast,
    getD_map_natCast, ← Nat.cast_add]
  exact Nat.cast_inj

theorem eval_mulGate_eq_zero_iff (i j k : ℕ) (x : List ℕ) :
    eval (mulGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 * x.getD k 0 := by
  rw [← evalInt_map_natCast, evalInt_mulGate_eq_zero_iff, getD_map_natCast, getD_map_natCast,
    getD_map_natCast, ← Nat.cast_mul]
  exact Nat.cast_inj

theorem degreeBound_constGate_le (i : ℕ) (c : ℤ) : (constGate i c).degreeBound ≤ 1 := by
  refine (degreeBound_add_le _ _).trans ?_
  simp

theorem degreeBound_eqGate_le (i j : ℕ) : (eqGate i j).degreeBound ≤ 1 := by
  refine (degreeBound_add_le _ _).trans (max_le (by simp) ?_)
  exact (degreeBound_neg_le _).trans (by simp)

theorem degreeBound_addGate_le (i j k : ℕ) : (addGate i j k).degreeBound ≤ 1 := by
  refine (degreeBound_add_le _ _).trans (max_le (by simp) ?_)
  refine (degreeBound_neg_le _).trans ((degreeBound_add_le _ _).trans ?_)
  simp

theorem degreeBound_mulGate_le (i j k : ℕ) : (mulGate i j k).degreeBound ≤ 2 := by
  refine (degreeBound_add_le _ _).trans (max_le (by simp) ?_)
  refine (degreeBound_neg_le _).trans ((degreeBound_mul_le _ _).trans ?_)
  simp

theorem arity_constGate_le (i : ℕ) (c : ℤ) : (constGate i c).arity ≤ i + 1 := by
  simp [constGate]

theorem arity_eqGate_le (i j : ℕ) : (eqGate i j).arity ≤ max (i + 1) (j + 1) := by
  simp [eqGate]

theorem arity_addGate_le (i j k : ℕ) :
    (addGate i j k).arity ≤ max (i + 1) (max (j + 1) (k + 1)) := by
  simp [addGate]

theorem arity_mulGate_le (i j k : ℕ) :
    (mulGate i j k).arity ≤ max (i + 1) (max (j + 1) (k + 1)) := by
  simp only [mulGate, arity_add, arity_neg, arity_X]
  exact max_le_max le_rfl ((arity_mul_le _ _).trans (by simp))

/-- **`sumSquaresCode` at most doubles the degree bound.** With quadratic members this is the
quartic bound of #57. -/
theorem degreeBound_sumSquaresCode_le (ps : List PolynomialCode) :
    (sumSquaresCode ps).degreeBound ≤ 2 * systemDegreeBound ps := by
  refine degreeBound_foldr_add_le _ _ _ fun p hp => ?_
  refine (degreeBound_mul_le p p).trans ?_
  have := degreeBound_le_systemDegreeBound hp
  omega

end PolynomialCode

/-- An elementary gate: the equation defining variable `out` from variables read earlier. The
constant of a `const` gate is a natural number; signs are the compiler's business. -/
inductive Gate
  /-- `x_out = c`. -/
  | const (out : ℕ) (c : ℕ)
  /-- `x_out = x_i`. -/
  | copy (out i : ℕ)
  /-- `x_out = x_i + x_j`. -/
  | add (out i j : ℕ)
  /-- `x_out = x_i * x_j`. -/
  | mul (out i j : ℕ)
  deriving DecidableEq, Repr

namespace Gate

/-- The variable a gate writes. -/
def out : Gate → ℕ
  | const o _ => o
  | copy o _ => o
  | add o _ _ => o
  | mul o _ _ => o

/-- The variables a gate reads. -/
def reads : Gate → List ℕ
  | const _ _ => []
  | copy _ i => [i]
  | add _ i j => [i, j]
  | mul _ i j => [i, j]

/-- The gate's equation, as a code. -/
def code : Gate → PolynomialCode
  | const o c => PolynomialCode.constGate o c
  | copy o i => PolynomialCode.eqGate o i
  | add o i j => PolynomialCode.addGate o i j
  | mul o i j => PolynomialCode.mulGate o i j

/-- The value a gate computes from an assignment, over any semiring. -/
def value {R : Type*} [Semiring R] : Gate → List R → R
  | const _ c, _ => c
  | copy _ i, x => x.getD i 0
  | add _ i j, x => x.getD i 0 + x.getD j 0
  | mul _ i j, x => x.getD i 0 * x.getD j 0

/-- The gate's equation holds at an assignment: the output variable carries the computed value. -/
def Holds {R : Type*} [Semiring R] (g : Gate) (x : List R) : Prop := x.getD g.out 0 = g.value x

instance {R : Type*} [Semiring R] [DecidableEq R] (g : Gate) (x : List R) :
    Decidable (g.Holds x) := by
  unfold Holds
  infer_instance

/-- The equation holds at a natural assignment exactly when it holds at its cast. -/
theorem holds_map_natCast (g : Gate) (x : List ℕ) :
    g.Holds (x.map (Nat.cast : ℕ → ℤ)) ↔ g.Holds x := by
  cases g <;> simp only [Holds, value, out, PolynomialCode.getD_map_natCast] <;> norm_cast

/-- **A gate's code vanishes exactly when its equation holds**, over `ℕ`. -/
theorem eval_code_eq_zero_iff (g : Gate) (x : List ℕ) :
    PolynomialCode.eval g.code x = 0 ↔ g.Holds x := by
  cases g <;> simp [code, Holds, out, value, PolynomialCode.eval_constGate_eq_zero_iff,
    PolynomialCode.eval_eqGate_eq_zero_iff, PolynomialCode.eval_addGate_eq_zero_iff,
    PolynomialCode.eval_mulGate_eq_zero_iff]

/-- **Every gate is quadratic.** -/
theorem degreeBound_code_le (g : Gate) : g.code.degreeBound ≤ 2 := by
  cases g with
  | const o c => exact (PolynomialCode.degreeBound_constGate_le o c).trans one_le_two
  | copy o i => exact (PolynomialCode.degreeBound_eqGate_le o i).trans one_le_two
  | add o i j => exact (PolynomialCode.degreeBound_addGate_le o i j).trans one_le_two
  | mul o i j => exact PolynomialCode.degreeBound_mulGate_le o i j

/-- A gate that reads below what it writes uses no variable beyond its output. -/
theorem arity_code_le (g : Gate) (h : ∀ r ∈ g.reads, r < g.out) : g.code.arity ≤ g.out + 1 := by
  cases g with
  | const o c => exact PolynomialCode.arity_constGate_le o c
  | copy o i =>
    have hi := h i (by simp [reads])
    exact (PolynomialCode.arity_eqGate_le o i).trans (by simp [out] at hi ⊢; omega)
  | add o i j =>
    have hi := h i (by simp [reads])
    have hj := h j (by simp [reads])
    exact (PolynomialCode.arity_addGate_le o i j).trans (by simp [out] at hi hj ⊢; omega)
  | mul o i j =>
    have hi := h i (by simp [reads])
    have hj := h j (by simp [reads])
    exact (PolynomialCode.arity_mulGate_le o i j).trans (by simp [out] at hi hj ⊢; omega)

/-- The value depends only on the variables read. -/
theorem value_congr {R : Type*} [Semiring R] (g : Gate) {x y : List R}
    (h : ∀ r ∈ g.reads, x.getD r 0 = y.getD r 0) : g.value x = g.value y := by
  cases g <;> simp_all [reads, value]

/-- **The allocation contract for one gate**: it writes `n` and reads only below `n`. -/
def Fresh (g : Gate) (n : ℕ) : Prop := g.out = n ∧ ∀ r ∈ g.reads, r < n

end Gate

/-- **The allocation contract for a gate list**: starting at `n`, the gates write `n, n + 1, …`
in order, each reading only original variables (below `n`) or the outputs of earlier gates. -/
def WellOrdered : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => g.Fresh n ∧ WellOrdered (n + 1) gs

@[simp] theorem wellOrdered_nil (n : ℕ) : WellOrdered n [] := trivial

@[simp] theorem wellOrdered_cons (n : ℕ) (g : Gate) (gs : List Gate) :
    WellOrdered n (g :: gs) ↔ g.Fresh n ∧ WellOrdered (n + 1) gs := Iff.rfl

private theorem getD_of_take_eq {R : Type*} [Zero R] {y x : List R} {n : ℕ} (h : y.take n = x)
    {r : ℕ} (hr : r < n) : y.getD r 0 = x.getD r 0 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr]

/-- **Soundness of the contract.** An assignment of the first `n` variables extends, along a
well-ordered gate list, to an assignment of `n + gs.length` variables satisfying every gate; the
original variables are preserved as a prefix. Over any semiring, so natural inputs get natural
auxiliary values. -/
theorem exists_extension {R : Type*} [Semiring R] :
    ∀ (gs : List Gate) (n : ℕ), WellOrdered n gs → ∀ x : List R, x.length = n →
      ∃ y : List R, y.length = n + gs.length ∧ y.take n = x ∧ ∀ g ∈ gs, g.Holds y
  | [], n, _, x, hx => ⟨x, by simp [hx], by rw [← hx, List.take_length], by simp⟩
  | g :: gs, n, ⟨⟨hout, hreads⟩, hwo⟩, x, hx => by
    obtain ⟨y, hy, hyx, hgs⟩ :=
      exists_extension gs (n + 1) hwo (x ++ [g.value x]) (by simp [hx])
    have hsplit : y = (x ++ [g.value x]) ++ y.drop (n + 1) := by
      rw [← hyx, List.take_append_drop]
    have hyn : y.take n = x := by
      rw [hsplit, List.append_assoc, List.take_left' hx]
    refine ⟨y, by simp [hy]; omega, hyn, ?_⟩
    rw [List.forall_mem_cons]
    refine ⟨?_, hgs⟩
    have hval : g.value y = g.value x :=
      g.value_congr fun r hr => getD_of_take_eq hyn (hreads r hr)
    have hread : y.getD n 0 = g.value x := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hx]), ← hx,
        List.getElem?_concat_length, Option.getD_some]
    change y.getD g.out 0 = g.value y
    rw [hout, hread, hval]

end Hilbert10

end

-- Source module Hilbert10.SubUV
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- The assignment `x = u - v`, componentwise. -/
def diffList (u v : List ℕ) : List ℤ :=
  List.zipWith (fun a b => (a : ℤ) - (b : ℤ)) u v

@[simp] theorem length_diffList (u v : List ℕ) :
    (diffList u v).length = min u.length v.length := by
  simp [diffList]

@[simp] theorem diffList_cons (a b : ℕ) (u v : List ℕ) :
    diffList (a :: u) (b :: v) = ((a : ℤ) - (b : ℤ)) :: diffList u v := rfl

/-- The variable `xᵢ` after substitution: `uᵢ - vᵢ`, at the frozen block layout. -/
def diffVar (n i : ℕ) : PolynomialCode := add (X i) (neg (X (n + i)))

@[simp] theorem arity_diffVar (n i : ℕ) : (diffVar n i).arity = n + i + 1 := by
  simp only [diffVar, arity_add, arity_neg, arity_X]
  omega

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.FourSquares
section
set_option autoImplicit true

namespace Hilbert10

namespace PolynomialCode

/-- The sum of four squares drawn from variable `i`'s witness block. -/
def fourSq (n i : ℕ) : PolynomialCode :=
  add (add (npow (X (n + 4 * i)) 2) (npow (X (n + 4 * i + 1)) 2))
    (add (npow (X (n + 4 * i + 2)) 2) (npow (X (n + 4 * i + 3)) 2))

/-- The constraint forcing `xᵢ` to equal a sum of four squares, as a square so that it is
nonnegative over `ℤ`. -/
def fourSqConstraint (n i : ℕ) : PolynomialCode :=
  npow (add (X i) (neg (fourSq n i))) 2

@[simp] theorem evalInt_fourSq (n i : ℕ) (y : List ℤ) :
    evalInt (fourSq n i) y
      = (y.getD (n + 4 * i) 0) ^ 2 + (y.getD (n + 4 * i + 1) 0) ^ 2
        + ((y.getD (n + 4 * i + 2) 0) ^ 2 + (y.getD (n + 4 * i + 3) 0) ^ 2) := by
  simp [fourSq]

@[simp] theorem evalInt_fourSqConstraint (n i : ℕ) (y : List ℤ) :
    evalInt (fourSqConstraint n i) y
      = (y.getD i 0 - evalInt (fourSq n i) y) ^ 2 := by
  simp only [fourSqConstraint, evalInt_npow, evalInt_add, evalInt_neg, evalInt_X]
  ring

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.QuadraticLowering
section
set_option autoImplicit true

namespace Hilbert10

open PolynomialCode

/-- The value of the exponent vector `e`, its first entry referring to variable `j`, at an
assignment, over any semiring. Variables past the end of the assignment read as `0`. -/
def monomialValueFrom {R : Type*} [Semiring R] : ℕ → MonomialCode → List R → R
  | _, [], _ => 1
  | j, a :: es, x => x.getD j 0 ^ a * monomialValueFrom (j + 1) es x

theorem evalMonomialInt_drop_eq (x : List ℤ) :
    ∀ (e : MonomialCode) (i : ℕ), evalMonomialInt e (x.drop i) = monomialValueFrom i e x := by
  intro e
  induction e with
  | nil => intro i; simp [monomialValueFrom]
  | cons a es ih =>
    intro i
    by_cases hi : i < x.length
    · rw [List.drop_eq_getElem_cons hi]
      simp only [evalMonomialInt, monomialValueFrom, List.getD_eq_getElem _ _ hi, ih]
    · have hnil : x.drop i = [] := List.drop_eq_nil_of_le (le_of_not_gt hi)
      have hnil' : x.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have h0 : x.getD i 0 = 0 := List.getD_eq_default _ _ (le_of_not_gt hi)
      rw [hnil]
      simp only [evalMonomialInt, monomialValueFrom, h0, ← ih (i + 1), hnil']

/-- The wire format's integer monomial evaluator, in `getD` form. -/
theorem evalMonomialInt_eq_monomialValue (e : MonomialCode) (x : List ℤ) :
    evalMonomialInt e x = monomialValueFrom 0 e x := by
  simpa using evalMonomialInt_drop_eq x e 0

theorem wellOrdered_append (n : ℕ) :
    ∀ gs₁ gs₂ : List Gate,
      WellOrdered n (gs₁ ++ gs₂) ↔ WellOrdered n gs₁ ∧ WellOrdered (n + gs₁.length) gs₂
  | [], gs₂ => by simp
  | g :: gs₁, gs₂ => by
    simp only [List.cons_append, wellOrdered_cons, List.length_cons, wellOrdered_append (n + 1)
      gs₁ gs₂, and_assoc]
    rw [Nat.add_assoc, Nat.add_comm gs₁.length 1]

/-- A compiled expression: its defining gates, the wire carrying its value, and the next
unused wire. -/
structure Compiled where
  /-- The defining gates, well ordered from the wire the compilation started at. -/
  gates : List Gate
  /-- The wire carrying the expression's value. -/
  out : ℕ
  /-- The next unused wire. -/
  next : ℕ
  deriving DecidableEq, Repr

/-- `a` multiplications of wire `acc` by variable `j`, allocating from `next`. -/
def mulPow (j acc next : ℕ) : ℕ → Compiled
  | 0 => ⟨[], acc, next⟩
  | a + 1 =>
    let c := mulPow j next (next + 1) a
    ⟨Gate.mul next acc j :: c.gates, c.out, c.next⟩

theorem mulPow_next (j acc next : ℕ) : ∀ a : ℕ, (mulPow j acc next a).next = next + a
  | 0 => rfl
  | a + 1 => by
    simp only [mulPow, mulPow_next j next (next + 1) a]
    omega

theorem mulPow_length (j acc next : ℕ) : ∀ a : ℕ, (mulPow j acc next a).gates.length = a
  | 0 => rfl
  | a + 1 => by simp [mulPow, mulPow_length j next (next + 1) a]

theorem mulPow_out_lt (j : ℕ) :
    ∀ (a acc next : ℕ), acc < next → (mulPow j acc next a).out < next + a
  | 0, acc, next, h => by simpa [mulPow] using h
  | a + 1, acc, next, _ => by
    have := mulPow_out_lt j a next (next + 1) (Nat.lt_succ_self next)
    simp only [mulPow]
    omega

theorem mulPow_wellOrdered (j : ℕ) :
    ∀ (a acc next : ℕ), acc < next → j < next → WellOrdered next (mulPow j acc next a).gates
  | 0, _, _, _, _ => trivial
  | a + 1, acc, next, hacc, hj => by
    refine ⟨⟨rfl, ?_⟩, mulPow_wellOrdered j a next (next + 1) (Nat.lt_succ_self next) (by omega)⟩
    intro r hr
    simp only [Gate.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption

/-- **Soundness**: any assignment satisfying the gates reads `acc · xⱼᵃ` from the output. -/
theorem mulPow_sound {R : Type*} [Semiring R] (j : ℕ) (x : List R) :
    ∀ (a acc next : ℕ), (∀ g ∈ (mulPow j acc next a).gates, g.Holds x) →
      x.getD (mulPow j acc next a).out 0 = x.getD acc 0 * x.getD j 0 ^ a
  | 0, acc, next, _ => by simp [mulPow]
  | a + 1, acc, next, h => by
    simp only [mulPow, List.forall_mem_cons] at h
    obtain ⟨hg, hrest⟩ := h
    have ih := mulPow_sound j x a next (next + 1) hrest
    simp only [Gate.Holds, Gate.out, Gate.value] at hg
    simp only [mulPow, ih, hg, pow_succ', mul_assoc]

/-- Multiply wire `acc` by the monomial `es` whose first entry refers to variable `j`,
allocating from `next`. -/
def compileMonomialFrom (acc next : ℕ) : ℕ → MonomialCode → Compiled
  | _, [] => ⟨[], acc, next⟩
  | j, a :: es =>
    let c₁ := mulPow j acc next a
    let c₂ := compileMonomialFrom c₁.out c₁.next (j + 1) es
    ⟨c₁.gates ++ c₂.gates, c₂.out, c₂.next⟩

theorem compileMonomialFrom_next :
    ∀ (es : MonomialCode) (acc next j : ℕ),
      (compileMonomialFrom acc next j es).next = next + es.sum
  | [], _, _, _ => by simp [compileMonomialFrom]
  | a :: es, acc, next, j => by
    simp only [compileMonomialFrom, compileMonomialFrom_next es, mulPow_next, List.sum_cons]
    omega

theorem compileMonomialFrom_length :
    ∀ (es : MonomialCode) (acc next j : ℕ),
      (compileMonomialFrom acc next j es).gates.length = es.sum
  | [], _, _, _ => rfl
  | a :: es, acc, next, j => by
    simp [compileMonomialFrom, mulPow_length, compileMonomialFrom_length es]

theorem compileMonomialFrom_out_lt :
    ∀ (es : MonomialCode) (acc next j : ℕ), acc < next →
      (compileMonomialFrom acc next j es).out < next + es.sum
  | [], acc, next, j, h => by simpa [compileMonomialFrom] using h
  | a :: es, acc, next, j, h => by
    have h1 := mulPow_out_lt j a acc next h
    have h2 := compileMonomialFrom_out_lt es (mulPow j acc next a).out (mulPow j acc next a).next
      (j + 1) (by rw [mulPow_next]; exact h1)
    simp only [compileMonomialFrom, mulPow_next, List.sum_cons] at h2 ⊢
    omega

theorem compileMonomialFrom_wellOrdered :
    ∀ (es : MonomialCode) (acc next j : ℕ), acc < next → j + es.length ≤ next →
      WellOrdered next (compileMonomialFrom acc next j es).gates
  | [], _, _, _, _, _ => trivial
  | a :: es, acc, next, j, hacc, hj => by
    simp only [List.length_cons] at hj
    have h1 := mulPow_wellOrdered j a acc next hacc (by omega)
    have h2 := compileMonomialFrom_wellOrdered es (mulPow j acc next a).out
      (mulPow j acc next a).next (j + 1)
      (by rw [mulPow_next]; exact mulPow_out_lt j a acc next hacc) (by rw [mulPow_next]; omega)
    simp only [compileMonomialFrom, wellOrdered_append, mulPow_length]
    simp only [mulPow_next] at h2 ⊢
    exact ⟨h1, h2⟩

/-- **Soundness**: any assignment satisfying the gates reads `acc · (the monomial)` from the
output. -/
theorem compileMonomialFrom_sound {R : Type*} [Semiring R] (x : List R) :
    ∀ (es : MonomialCode) (acc next j : ℕ),
      (∀ g ∈ (compileMonomialFrom acc next j es).gates, g.Holds x) →
        x.getD (compileMonomialFrom acc next j es).out 0 = x.getD acc 0 * monomialValueFrom j es x
  | [], acc, next, j, _ => by simp [compileMonomialFrom, monomialValueFrom]
  | a :: es, acc, next, j, h => by
    simp only [compileMonomialFrom, List.forall_mem_append] at h
    obtain ⟨h1, h2⟩ := h
    have s1 := mulPow_sound j x a acc next h1
    have s2 := compileMonomialFrom_sound x es _ _ (j + 1) h2
    simp only [compileMonomialFrom, monomialValueFrom, s2, s1, mul_assoc]

/-- Compile one monomial, allocating from `next`: a wire holding `1`, then the multiplications.
The empty exponent vector compiles to that single wire. -/
def compileMonomial (e : MonomialCode) (next : ℕ) : Compiled :=
  let c := compileMonomialFrom next (next + 1) 0 e
  ⟨Gate.const next 1 :: c.gates, c.out, c.next⟩

theorem compileMonomial_next (e : MonomialCode) (n : ℕ) :
    (compileMonomial e n).next = n + 1 + e.sum := by
  simp [compileMonomial, compileMonomialFrom_next]

theorem compileMonomial_length (e : MonomialCode) (n : ℕ) :
    (compileMonomial e n).gates.length = 1 + e.sum := by
  simp [compileMonomial, compileMonomialFrom_length]
  omega

theorem compileMonomial_out_lt (e : MonomialCode) (n : ℕ) :
    (compileMonomial e n).out < (compileMonomial e n).next := by
  have := compileMonomialFrom_out_lt e n (n + 1) 0 (Nat.lt_succ_self n)
  simp only [compileMonomial, compileMonomialFrom_next]
  omega

/-- **Well-ordering**, given that the monomial reads only original variables below `n`. -/
theorem compileMonomial_wellOrdered (e : MonomialCode) (n : ℕ) (h : e.length ≤ n) :
    WellOrdered n (compileMonomial e n).gates :=
  ⟨⟨rfl, by simp [Gate.reads]⟩,
    compileMonomialFrom_wellOrdered e n (n + 1) 0 (Nat.lt_succ_self n) (by omega)⟩

/-- **Soundness**: any assignment satisfying the gates reads the monomial's value from the
output wire, over any semiring. -/
theorem compileMonomial_sound {R : Type*} [Semiring R] (e : MonomialCode) (n : ℕ) (x : List R)
    (h : ∀ g ∈ (compileMonomial e n).gates, g.Holds x) :
    x.getD (compileMonomial e n).out 0 = monomialValueFrom 0 e x := by
  simp only [compileMonomial, List.forall_mem_cons] at h
  obtain ⟨h0, hrest⟩ := h
  simp only [Gate.Holds, Gate.out, Gate.value, Nat.cast_one] at h0
  simp only [compileMonomial, compileMonomialFrom_sound x e n (n + 1) 0 hrest, h0, one_mul]

/-- The `ℤ` reading: the output wire carries `evalMonomialInt e x`. -/
theorem compileMonomial_sound_int (e : MonomialCode) (n : ℕ) (x : List ℤ)
    (h : ∀ g ∈ (compileMonomial e n).gates, g.Holds x) :
    x.getD (compileMonomial e n).out 0 = evalMonomialInt e x := by
  rw [compileMonomial_sound e n x h, evalMonomialInt_eq_monomialValue]

/-- A partially or fully compiled polynomial. -/
structure CompiledPoly where
  /-- The defining gates so far. -/
  gates : List Gate
  /-- The wire accumulating the terms with nonnegative coefficient. -/
  pos : ℕ
  /-- The wire accumulating the terms with negative coefficient. -/
  neg : ℕ
  /-- The next unused wire. -/
  next : ℕ
  deriving DecidableEq, Repr

/-- The gates one term adds: its monomial, a constant holding `|c|`, their product, and the
addition into the accumulator its sign selects. -/
def termGates (s : CompiledPoly) (t : ℤ × MonomialCode) : List Gate :=
  let cm := compileMonomial t.2 s.next
  cm.gates ++ [Gate.const cm.next t.1.natAbs, Gate.mul (cm.next + 1) cm.out cm.next,
    Gate.add (cm.next + 2) (if 0 ≤ t.1 then s.pos else s.neg) (cm.next + 1)]

/-- Compile one term onto the state. -/
def compileTerm (s : CompiledPoly) (t : ℤ × MonomialCode) : CompiledPoly :=
  let cm := compileMonomial t.2 s.next
  { gates := s.gates ++ termGates s t
    pos := if 0 ≤ t.1 then cm.next + 2 else s.pos
    neg := if 0 ≤ t.1 then s.neg else cm.next + 2
    next := cm.next + 3 }

/-- Compile a term list onto the state, left to right. -/
def compileTerms (s : CompiledPoly) : List (ℤ × MonomialCode) → CompiledPoly
  | [] => s
  | t :: ts => compileTerms (compileTerm s t) ts

/-- **Compile a polynomial**, allocating from `next`: a zero wire that both accumulators start
from, then the terms in order. -/
def compilePoly (p : PolynomialCode) (next : ℕ) : CompiledPoly :=
  compileTerms ⟨[Gate.const next 0], next, next, next + 1⟩ p.terms

theorem termGates_length (s : CompiledPoly) (t : ℤ × MonomialCode) :
    (termGates s t).length = t.2.sum + 4 := by
  simp only [termGates, List.length_append, compileMonomial_length, List.length_cons,
    List.length_nil]
  omega

theorem termGates_wellOrdered (s : CompiledPoly) (t : ℤ × MonomialCode) (hpos : s.pos < s.next)
    (hneg : s.neg < s.next) (he : t.2.length ≤ s.next) : WellOrdered s.next (termGates s t) := by
  have hout := compileMonomial_out_lt t.2 s.next
  have hnext := compileMonomial_next t.2 s.next
  simp only [termGates, wellOrdered_append, compileMonomial_length]
  refine ⟨compileMonomial_wellOrdered _ _ he, ?_⟩
  by_cases hc : 0 ≤ t.1 <;>
    simp only [hc, ite_true, ite_false, WellOrdered, Gate.Fresh, Gate.out, Gate.reads,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;>
    omega

/-- **Soundness of one term**: any assignment satisfying its gates moves `pos − neg` by exactly
`c · monomial`. -/
theorem termGates_sound (s : CompiledPoly) (t : ℤ × MonomialCode) (y : List ℤ)
    (h : ∀ g ∈ termGates s t, g.Holds y) :
    y.getD (compileTerm s t).pos 0 - y.getD (compileTerm s t).neg 0 =
      y.getD s.pos 0 - y.getD s.neg 0 + t.1 * evalMonomialInt t.2 y := by
  simp only [termGates, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, and_true] at h
  obtain ⟨hm, hk, hmul, hadd⟩ := h
  have hout := compileMonomial_sound_int t.2 s.next y hm
  simp only [Gate.Holds, Gate.out, Gate.value] at hk hmul hadd
  simp only [compileTerm]
  rw [Int.natCast_natAbs] at hk
  by_cases hc : 0 ≤ t.1
  · simp only [hc, ite_true] at hadd ⊢
    rw [hadd, hmul, hout, hk, abs_of_nonneg hc]
    ring
  · simp only [hc, ite_false] at hadd ⊢
    rw [hadd, hmul, hout, hk, abs_of_neg (lt_of_not_ge hc)]
    ring

theorem mem_gates_compileTerms (s : CompiledPoly) :
    ∀ ts, ∀ g ∈ s.gates, g ∈ (compileTerms s ts).gates
  | [], _, hg => hg
  | t :: ts, g, hg =>
    mem_gates_compileTerms (compileTerm s t) ts g (by simp [compileTerm, hg])

/-- The invariant carried along the fold: well ordered from `n`, exact bookkeeping, and both
accumulators already allocated. -/
structure CompiledPoly.Inv (n : ℕ) (s : CompiledPoly) : Prop where
  wellOrdered : WellOrdered n s.gates
  next_eq : s.next = n + s.gates.length
  pos_lt : s.pos < s.next
  neg_lt : s.neg < s.next

theorem CompiledPoly.Inv.compileTerm {n : ℕ} {s : CompiledPoly} (hs : s.Inv n)
    {t : ℤ × MonomialCode} (he : t.2.length ≤ n) : (Hilbert10.compileTerm s t).Inv n where
  wellOrdered := by
    simp only [Hilbert10.compileTerm, wellOrdered_append]
    rw [← hs.next_eq]
    exact ⟨hs.wellOrdered, termGates_wellOrdered s t hs.pos_lt hs.neg_lt
      (he.trans (by rw [hs.next_eq]; exact Nat.le_add_right n _))⟩
  next_eq := by
    have := compileMonomial_next t.2 s.next
    simp only [Hilbert10.compileTerm, List.length_append, termGates_length, hs.next_eq] at this ⊢
    omega
  pos_lt := by
    have := compileMonomial_next t.2 s.next
    have := hs.pos_lt
    simp only [Hilbert10.compileTerm]
    split_ifs <;> omega
  neg_lt := by
    have := compileMonomial_next t.2 s.next
    have := hs.neg_lt
    simp only [Hilbert10.compileTerm]
    split_ifs <;> omega

theorem CompiledPoly.Inv.compileTerms {n : ℕ} :
    ∀ (ts : List (ℤ × MonomialCode)) {s : CompiledPoly}, s.Inv n → (∀ t ∈ ts, t.2.length ≤ n) →
      (Hilbert10.compileTerms s ts).Inv n
  | [], _, hs, _ => hs
  | t :: ts, s, hs, h =>
    CompiledPoly.Inv.compileTerms ts (hs.compileTerm (h t (by simp)))
      fun u hu => h u (by simp [hu])

theorem compileTerms_length (s : CompiledPoly) :
    ∀ ts : List (ℤ × MonomialCode),
      (compileTerms s ts).gates.length = s.gates.length + (ts.map fun t => t.2.sum + 4).sum
  | [] => by simp [compileTerms]
  | t :: ts => by
    change (compileTerms (compileTerm s t) ts).gates.length = _
    rw [compileTerms_length (compileTerm s t) ts]
    simp only [compileTerm, List.length_append, termGates_length, List.map_cons, List.sum_cons]
    omega

theorem compileTerms_next (s : CompiledPoly) :
    ∀ ts : List (ℤ × MonomialCode),
      (compileTerms s ts).next = s.next + (ts.map fun t => t.2.sum + 4).sum
  | [] => by simp [compileTerms]
  | t :: ts => by
    change (compileTerms (compileTerm s t) ts).next = _
    rw [compileTerms_next (compileTerm s t) ts]
    simp only [compileTerm, compileMonomial_next, List.map_cons, List.sum_cons]
    omega

/-- **Soundness of the fold**: any satisfying assignment moves `pos − neg` by exactly the value
of the terms compiled. -/
theorem compileTerms_sound (y : List ℤ) :
    ∀ (ts : List (ℤ × MonomialCode)) (s : CompiledPoly),
      (∀ g ∈ (compileTerms s ts).gates, g.Holds y) →
        y.getD (compileTerms s ts).pos 0 - y.getD (compileTerms s ts).neg 0 =
          y.getD s.pos 0 - y.getD s.neg 0 + evalInt ⟨ts⟩ y
  | [], s, _ => by simp [compileTerms]
  | t :: ts, s, h => by
    have h1 : ∀ g ∈ termGates s t, g.Holds y := fun g hg =>
      h g (mem_gates_compileTerms _ ts g (by simp [compileTerm, hg]))
    have e1 := termGates_sound s t y h1
    have e2 := compileTerms_sound y ts (compileTerm s t) h
    simp only [compileTerms] at e2 ⊢
    rw [e2, e1, evalInt_mk_cons]
    ring

theorem compilePoly_inv (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    (compilePoly p n).Inv n := by
  have h0 : CompiledPoly.Inv n ⟨[Gate.const n 0], n, n, n + 1⟩ :=
    ⟨by simp [WellOrdered, Gate.Fresh, Gate.reads, Gate.out], rfl, Nat.lt_succ_self n,
      Nat.lt_succ_self n⟩
  exact CompiledPoly.Inv.compileTerms p.terms h0 fun t ht => (length_le_arity ht).trans h

/-- **Well-ordering**, given that allocation starts at or above the arity. -/
theorem compilePoly_wellOrdered (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    WellOrdered n (compilePoly p n).gates :=
  (compilePoly_inv p n h).wellOrdered

/-- **Exact bookkeeping**: one zero wire, then `exponent sum + 4` gates per term. -/
theorem compilePoly_length (p : PolynomialCode) (n : ℕ) :
    (compilePoly p n).gates.length = 1 + (p.terms.map fun t => t.2.sum + 4).sum := by
  simp [compilePoly, compileTerms_length]

/-- Bookkeeping needs no freshness hypothesis: the next wire is always `n + gates.length`. -/
theorem compilePoly_next (p : PolynomialCode) (n : ℕ) :
    (compilePoly p n).next = n + (compilePoly p n).gates.length := by
  rw [compilePoly_length]
  simp only [compilePoly, compileTerms_next]
  omega

theorem compilePoly_pos_lt (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    (compilePoly p n).pos < (compilePoly p n).next :=
  (compilePoly_inv p n h).pos_lt

theorem compilePoly_neg_lt (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    (compilePoly p n).neg < (compilePoly p n).next :=
  (compilePoly_inv p n h).neg_lt

/-- **Soundness over `ℤ`**: at any assignment satisfying the gates, the polynomial's value is
the positive accumulator minus the negative one. No freshness hypothesis: this is algebra. -/
theorem compilePoly_sound (p : PolynomialCode) (n : ℕ) (y : List ℤ)
    (h : ∀ g ∈ (compilePoly p n).gates, g.Holds y) :
    evalInt p y = y.getD (compilePoly p n).pos 0 - y.getD (compilePoly p n).neg 0 := by
  have hz : y.getD n 0 = 0 := by
    have := h (Gate.const n 0) (mem_gates_compileTerms _ p.terms _ (by simp))
    simpa [Gate.Holds, Gate.out, Gate.value] using this
  rw [compilePoly, compileTerms_sound y p.terms _ h, hz]
  simp

/-- **Soundness over `ℕ`**, through the cast: never a truncated subtraction. -/
theorem compilePoly_sound_nat (p : PolynomialCode) (n : ℕ) (y : List ℕ)
    (h : ∀ g ∈ (compilePoly p n).gates, g.Holds y) :
    eval p y =
      ((y.getD (compilePoly p n).pos 0 : ℕ) : ℤ) - ((y.getD (compilePoly p n).neg 0 : ℕ) : ℤ) := by
  rw [← evalInt_map_natCast, compilePoly_sound p n (y.map Nat.cast)
    (fun g hg => (Gate.holds_map_natCast g y).mpr (h g hg)), getD_map_natCast, getD_map_natCast]

/-- The number of auxiliary variables the lowering allocates, starting at `n`. -/
def gateCountFrom (p : PolynomialCode) (n : ℕ) : ℕ := (compilePoly p n).gates.length

/-- **The quadratic system of a polynomial, allocating from `n`**: the defining gates as
equations, then the terminal equality `pos = neg`. -/
def quadraticSystemFrom (p : PolynomialCode) (n : ℕ) : List PolynomialCode :=
  (compilePoly p n).gates.map Gate.code ++ [eqGate (compilePoly p n).pos (compilePoly p n).neg]

/-- **Pointwise semantics over `ℕ`.** -/
theorem quadraticSystemFrom_eval_zero_iff_nat (p : PolynomialCode) (n : ℕ) (y : List ℕ) :
    (∀ q ∈ quadraticSystemFrom p n, eval q y = 0) ↔
      (∀ g ∈ (compilePoly p n).gates, g.Holds y) ∧
        y.getD (compilePoly p n).pos 0 = y.getD (compilePoly p n).neg 0 := by
  simp only [quadraticSystemFrom, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
    Gate.eval_code_eq_zero_iff, eval_eqGate_eq_zero_iff]

/-- **Extension correctness over `ℕ`, allocating from `n ≥ p.arity`**: natural inputs get natural
auxiliaries. -/
theorem eval_eq_zero_iff_exists_aux_from (p : PolynomialCode) (n : ℕ) (hn : p.arity ≤ n)
    (x : List ℕ) (hx : x.length = n) :
    eval p x = 0 ↔
      ∃ aux : List ℕ, aux.length = gateCountFrom p n ∧
        ∀ q ∈ quadraticSystemFrom p n, eval q (x ++ aux) = 0 := by
  have hwo := compilePoly_wellOrdered p n hn
  have hax : p.arity ≤ x.length := by rw [hx]; exact hn
  constructor
  · intro h0
    obtain ⟨y, hy, hyx, hg⟩ := exists_extension _ _ hwo x hx
    refine ⟨y.drop n, ?_, ?_⟩
    · simp [hy, gateCountFrom]
    · have hsplit : x ++ y.drop n = y := by rw [← hyx, List.take_append_drop]
      rw [hsplit, quadraticSystemFrom_eval_zero_iff_nat]
      refine ⟨hg, ?_⟩
      have hs := compilePoly_sound_nat p n y hg
      have hval : eval p y = 0 := by
        rw [← hsplit, eval_append_of_arity_le hax]
        exact h0
      rw [hval] at hs
      exact_mod_cast sub_eq_zero.mp hs.symm
  · rintro ⟨aux, -, hsys⟩
    rw [quadraticSystemFrom_eval_zero_iff_nat] at hsys
    obtain ⟨hg, heq⟩ := hsys
    have hs := compilePoly_sound_nat p n (x ++ aux) hg
    rw [eval_append_of_arity_le hax, heq, sub_self] at hs
    exact hs

/-- **Every equation of the system is quadratic**, wherever allocation starts. -/
theorem systemDegreeBound_quadraticSystemFrom_le (p : PolynomialCode) (n : ℕ) :
    systemDegreeBound (quadraticSystemFrom p n) ≤ 2 := by
  rw [systemDegreeBound_le_iff]
  simp only [quadraticSystemFrom, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  exact ⟨fun g _ => Gate.degreeBound_code_le g, (degreeBound_eqGate_le _ _).trans one_le_two⟩

/-- In a well-ordered list starting at `n`, every gate writes below `n + length` and reads below
what it writes. -/
theorem WellOrdered.out_lt_and_reads_lt {n : ℕ} :
    ∀ {gs : List Gate}, WellOrdered n gs →
      ∀ g ∈ gs, g.out < n + gs.length ∧ ∀ r ∈ g.reads, r < g.out
  | [], _, g, hg => by simp at hg
  | g' :: gs, ⟨⟨hout, hreads⟩, hwo⟩, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨by simp [hout], by rw [hout]; exact hreads⟩
    · obtain ⟨h1, h2⟩ := WellOrdered.out_lt_and_reads_lt hwo g hg'
      exact ⟨by simp only [List.length_cons]; omega, h2⟩

/-- **The system uses at most `n + gateCountFrom p n` variables**, given `p.arity ≤ n`. -/
theorem systemArity_quadraticSystemFrom_le (p : PolynomialCode) (n : ℕ) (hn : p.arity ≤ n) :
    systemArity (quadraticSystemFrom p n) ≤ n + gateCountFrom p n := by
  have hwo := compilePoly_wellOrdered p n hn
  have hnext := compilePoly_next p n
  rw [systemArity_le_iff]
  simp only [quadraticSystemFrom, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true, gateCountFrom]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨hout, hreads⟩ := hwo.out_lt_and_reads_lt g hg
    exact (Gate.arity_code_le g hreads).trans (by omega)
  · have hp := compilePoly_pos_lt p n hn
    have hn' := compilePoly_neg_lt p n hn
    exact (arity_eqGate_le _ _).trans (by omega)

end Hilbert10

end

-- Source module Hilbert10.Internal.QuadraticLoweringComp
section
set_option autoImplicit true

namespace Hilbert10

open PolynomialCode Primrec

/-- `Gate` as a sum of tuples: the tag is the summand. -/
def Gate.equivSum : Gate ≃ (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) where
  toFun
    | .const o c => .inl (o, c)
    | .copy o i => .inr (.inl (o, i))
    | .add o i j => .inr (.inr (.inl (o, i, j)))
    | .mul o i j => .inr (.inr (.inr (o, i, j)))
  invFun
    | .inl (o, c) => .const o c
    | .inr (.inl (o, i)) => .copy o i
    | .inr (.inr (.inl (o, i, j))) => .add o i j
    | .inr (.inr (.inr (o, i, j))) => .mul o i j
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ <;> rfl

instance : Primcodable Gate := Primcodable.ofEquiv _ Gate.equivSum

/-- `Compiled` as a triple. -/
def Compiled.equivProd : Compiled ≃ List Gate × ℕ × ℕ where
  toFun c := (c.gates, c.out, c.next)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Compiled := Primcodable.ofEquiv _ Compiled.equivProd

/-- `CompiledPoly` as a quadruple. -/
def CompiledPoly.equivProd : CompiledPoly ≃ List Gate × ℕ × ℕ × ℕ where
  toFun s := (s.gates, s.pos, s.neg, s.next)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable CompiledPoly := Primcodable.ofEquiv _ CompiledPoly.equivProd

namespace PolynomialCode

end PolynomialCode

end Hilbert10

end

-- Source module Hilbert10.Universal
section
set_option autoImplicit true

open Nat.Partrec (Code)

namespace Hilbert10

/-- **The index-decoding convention**: every natural number is a program. -/
def program (e : ℕ) : Code := Denumerable.ofNat Code e

/-- Every program has an index. -/
theorem program_encode (c : Code) : program (Encodable.encode c) = c :=
  Denumerable.ofNat_encode c

/-- **Universal evaluation**, as a relation on triples: program index, input, output. -/
def UnivEval (v : Fin 3 → ℕ) : Prop := v 2 ∈ (program (v 0)).eval (v 1)

private theorem univEval_iff_exists_evaln (v : Fin 3 → ℕ) :
    UnivEval v ↔ ∃ s : ℕ, Code.evaln s (program (v 0)) (v 1) = some (v 2) := by
  simp only [UnivEval, Code.evaln_complete, Option.mem_def]

private theorem primrec_proj (i : Fin 3) : Primrec fun z : (Fin 3 → ℕ) × ℕ => z.1 i :=
  Primrec.fin_app.comp Primrec.fst (Primrec.const i)

theorem rePred_univEval : REPred UnivEval := by
  have hP : ComputablePred fun z : (Fin 3 → ℕ) × ℕ =>
      Code.evaln z.2 (program (z.1 0)) (z.1 1) = some (z.1 2) := by
    refine PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq ?_ ?_)
    · exact Code.primrec_evaln.comp
        ((Primrec.snd.pair ((Primrec.ofNat Code).comp (primrec_proj 0))).pair (primrec_proj 1))
    · exact Primrec.option_some.comp (primrec_proj 2)
  exact (ComputablePred.rePred_exists hP).of_eq fun v => (univEval_iff_exists_evaln v).symm

theorem dioph_univEval : Dioph {v : Fin 3 → ℕ | UnivEval v} := REPred.dioph rePred_univEval

/-- **One universal polynomial.** There are `k` and `U` in `3 + k` variables such that, for every
index `e`, input `x` and output `y`, the program `e` returns `y` on `x` exactly when
`U (e, x, y, z) = 0` has a natural solution `z`. -/
theorem exists_universal_mvPolynomial :
    ∃ (k : ℕ) (U : MvPolynomial (Fin 3 ⊕ Fin k) ℤ), ∀ e x y : ℕ,
      y ∈ (program e).eval x ↔
        ∃ z : Fin k → ℕ,
          MvPolynomial.eval (Sum.elim (fun i => ((![e, x, y] i : ℕ) : ℤ)) fun j => (z j : ℤ)) U
            = 0 := by
  obtain ⟨k, U, hU⟩ := (dioph_iff_exists_fin_mvPolynomial UnivEval).mp dioph_univEval
  refine ⟨k, U, fun e x y => ?_⟩
  simpa [UnivEval] using hU ![e, x, y]

/-- **The universal polynomial, in the wire format**: a code of arity at most `3 + k`, read at the
parameters followed by the witnesses. This is the input the degree-four stage lowers. -/
theorem exists_universal_code :
    ∃ (k : ℕ) (q : PolynomialCode), q.arity ≤ 3 + k ∧ ∀ e x y : ℕ,
      y ∈ (program e).eval x ↔
        ∃ z : Fin k → ℕ, q.eval (List.ofFn ![e, x, y] ++ List.ofFn z) = 0 := by
  obtain ⟨k, U, hU⟩ := exists_universal_mvPolynomial
  obtain ⟨q, hq, hden⟩ := PolynomialCode.exists_code U
  refine ⟨k, q, hq, fun e x y => (hU e x y).trans (exists_congr fun z => ?_)⟩
  rw [PolynomialCode.eval_exists_code hden]

/-- A list of the right length is `List.ofFn` of some function. -/
private theorem exists_ofFn_eq {m : ℕ} {l : List ℕ} (hl : l.length = m) :
    ∃ w : Fin m → ℕ, List.ofFn w = l := by
  subst hl
  exact ⟨fun i => l[i], List.ofFn_getElem⟩

/-- **One universal polynomial of degree at most four.** There is a code `Q` of degree bound at
most four in `3 + k` variables such that program `e` returns `y` on `x` exactly when
`Q (e, x, y, w) = 0` has a natural solution `w`. Obtained by lowering the universal code of
`exists_universal_code` with the parameters kept in place. -/
theorem exists_universal_quartic_code :
    ∃ (k : ℕ) (Q : PolynomialCode), Q.degreeBound ≤ 4 ∧ Q.arity ≤ 3 + k ∧ ∀ e x y : ℕ,
      y ∈ (program e).eval x ↔
        ∃ w : Fin k → ℕ, Q.eval (List.ofFn ![e, x, y] ++ List.ofFn w) = 0 := by
  obtain ⟨k, q, hq, hU⟩ := exists_universal_code
  -- allocate the lowering from wire `3 + k`: parameters, then the original witnesses, are a prefix
  refine ⟨k + gateCountFrom q (3 + k),
    PolynomialCode.sumSquaresCode (quadraticSystemFrom q (3 + k)), ?_, ?_, fun e x y => ?_⟩
  · exact (PolynomialCode.degreeBound_sumSquaresCode_le _).trans
      (by have := systemDegreeBound_quadraticSystemFrom_le q (3 + k); omega)
  · exact (PolynomialCode.arity_sumSquaresCode_le _).trans
      (by have := systemArity_quadraticSystemFrom_le q (3 + k) hq; omega)
  · rw [hU e x y]
    constructor
    · rintro ⟨z, hz⟩
      have hlen : (List.ofFn ![e, x, y] ++ List.ofFn z).length = 3 + k := by
        simp only [List.length_append, List.length_ofFn]
      obtain ⟨aux, haux, hsys⟩ :=
        (eval_eq_zero_iff_exists_aux_from q (3 + k) hq _ hlen).mp hz
      obtain ⟨w, hw⟩ := exists_ofFn_eq (m := k + gateCountFrom q (3 + k))
        (l := List.ofFn z ++ aux) (by simp [haux])
      refine ⟨w, ?_⟩
      rw [hw, ← List.append_assoc, PolynomialCode.eval_sumSquaresCode_eq_zero_iff]
      exact hsys
    · rintro ⟨w, hw⟩
      rw [PolynomialCode.eval_sumSquaresCode_eq_zero_iff] at hw
      -- the first `k` witness wires are the original witnesses; the rest are the fresh wires
      obtain ⟨z, hz⟩ := exists_ofFn_eq (m := k) (l := (List.ofFn w).take k)
        (by simp only [List.length_take, List.length_ofFn]; omega)
      refine ⟨z, ?_⟩
      have hlen : (List.ofFn ![e, x, y] ++ List.ofFn z).length = 3 + k := by
        simp only [List.length_append, List.length_ofFn]
      refine (eval_eq_zero_iff_exists_aux_from q (3 + k) hq _ hlen).mpr
        ⟨(List.ofFn w).drop k, ?_, ?_⟩
      · simp only [List.length_drop, List.length_ofFn]
        omega
      · rw [hz, List.append_assoc, List.take_append_drop]
        exact hw

end Hilbert10

end

-- Source module H10Rows
section
set_option autoImplicit true

namespace LengthUD.H10Bridge.Rows

open Assembly EqualityOnly Hilbert10

def marked (t : Equation) (j k : ℕ) : Prop :=
  ∃ ws : List Word, (Target.finiteAssignment ws j).length=k ∧ t.Holds (Target.finiteAssignment ws)

private theorem normMarked (m : Model Empty) (i : m.V) (k : ℕ) :
    (∃ s : (normalize m).V → Word, (s (Sum.inl i)).length=k ∧ (normalize m).Realizes Empty.elim s) ↔
    ∃ rho : m.V → Word, (rho i).length=k ∧ m.Realizes Empty.elim rho := by
  let p := Pack.lower (stripPorts m)
  change (∃s : m.V ⊕ p.A → Word, (s (Sum.inl i)).length=k ∧
    (withReadouts m p).Realizes Empty.elim s) ↔ _
  have val (s : m.V ⊕ p.A → Word) :
      (withReadouts m p).valuation Empty.elim s ∘ Sum.inr =
      Pack.env (fun i => (s (.inl i)).length) (fun i => (s (.inr i)).length) := by
    funext z
    cases z <;> rfl
  constructor
  · rintro ⟨s,hl,he,hg⟩
    refine ⟨s ∘ Sum.inl,hl,?_,?_⟩
    · change evalWord s (rename Sum.inl m.lhs ++ readouts p.names) =
          evalWord s (rename Sum.inl m.rhs ++ readouts p.names) at he
      simpa only [eval_append,eval_rename,List.append_cancel_right_eq] using he
    · change ((guardRows p.rows).rename Sum.inr).Holds _ at hg
      have hr := (guardRows_iff _ _).mp (val s ▸ (Presburger.holds_rename _ _ _).mp hg)
      have hs : p.Sat (fun j => (s (.inl j)).length) := ⟨fun j => (s (.inr j)).length,hr⟩
      apply (stripPorts_iff _ _).mp
      exact (Pack.lower_correct _ _).mp hs
  · rintro ⟨rho,hl,he,hg⟩
    have hh := (stripPorts_iff _ _).mpr hg
    obtain ⟨u,hu⟩ := (Pack.lower_correct _ _).mpr hh
    let s : m.V ⊕ p.A → Word := Sum.elim rho (fun a => List.replicate (u a) false)
    refine ⟨s,hl,?_,?_⟩
    · simpa [withReadouts,eval_append,eval_rename,s,Function.comp_def] using he
    · change ((guardRows p.rows).rename Sum.inr).Holds ((withReadouts m p).valuation Empty.elim s)
      rw [Presburger.holds_rename,val,guardRows_iff]
      simpa [s] using hu

private theorem sourcePoint (n : Model Empty) (rho : ℕ → Word) :
    (evalWord rho (Target.encode n).lhs=evalWord rho (Target.encode n).rhs ∧
     (Target.encode n).guard.Holds (fun j => (rho j).length)) ↔
      n.Realizes Empty.elim (rho ∘ n.name) := by
  have he : (fun j => ((rho j).length:ℤ)) ∘ Sum.elim Empty.elim n.name=
      n.valuation Empty.elim (rho ∘ n.name) := by
    funext z
    cases z with
    | inl p => exact p.elim
    | inr _ => rfl
  simp only [Target.encode,Model.Realizes,eval_rename,RawPA.encode_correct,he]

private theorem rawMarked (n : Model Empty) (v : n.V) (k : ℕ) :
    markedSolvable (Target.encode n) (n.name v) k ↔
      ∃ rho : n.V → Word, (rho v).length=k ∧ n.Realizes Empty.elim rho := by
  constructor
  · rintro ⟨rho,hl,hm⟩
    exact ⟨rho ∘ n.name,hl,(sourcePoint n _).mp hm⟩
  · rintro ⟨rho,hl,hm⟩
    refine ⟨n.extend rho,?_,(sourcePoint n _).mpr ?_⟩
    · exact (congrArg List.length (congrFun (n.extend_name rho) v)).trans hl
    · simpa only [n.extend_name] using hm

theorem encodeMarked (m : Model Empty) (v : m.V) (k : ℕ) :
    marked (Equation.encode m) ((normalize m).name (.inl v)) k ↔
      markedSolvable (Target.encode m) (m.name v) k := by
  let n := normalize m
  apply Iff.trans _ ((normMarked m v k).trans (rawMarked m v k).symm)
  constructor
  · rintro ⟨ws,hl,hw⟩
    have hh := (Equation.holds_rows m _).mp hw
    exact ⟨Target.finiteAssignment ws ∘ n.name,hl,(sourcePoint n _).mp hh⟩
  · rintro ⟨s,hl,hw⟩
    let ws := (wordVars n.lhs).map s
    have hws : Target.finiteAssignment ws=n.extend s := by
      funext j
      by_cases hj : j < (wordVars n.lhs).length
      · simp [ws,Target.finiteAssignment,Model.extend,hj]
      · simp [ws,Target.finiteAssignment,Model.extend,hj]
    have hcomp : Target.finiteAssignment ws ∘ n.name=s := by rw [hws,n.extend_name]
    refine ⟨ws,?_,(Equation.holds_rows m _).mpr ((sourcePoint n _).mpr ?_)⟩
    · exact (congrArg List.length (congrFun hcomp (Sum.inl v))).trans hl
    · simpa only [hcomp] using hw

def pinRow (t : Equation) (j k : ℕ) : Equation :=
  {t with rows := ⟨[(1,j)],(k:ℤ)⟩::t.rows}

theorem pinRow_sat (t : Equation) (j k : ℕ) : (pinRow t j k).Sat ↔ marked t j k := by
  constructor
  · rintro ⟨ws,he,hr⟩
    have hk := hr (Row.mk [(1,j)] (k:ℤ)) (List.mem_cons_self ..)
    change _*(Target.finiteAssignment ws j).length+0=(k:ℤ) at hk
    simp only [one_mul,add_zero] at hk
    exact ⟨ws,by exact_mod_cast hk,he,fun r h => hr r (List.mem_cons_of_mem _ h)⟩
  · rintro ⟨ws,hl,he,hs⟩
    refine ⟨ws,he,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · change 1*((Target.finiteAssignment ws j).length:ℤ)+0=(k:ℤ)
      simp [hl]
    · exact hs r hr

end LengthUD.H10Bridge.Rows

end

-- Source module H10RowsFinished
section
set_option autoImplicit true

namespace LengthUD.H10Bridge.Rows

open Assembly EqualityOnly Hilbert10

/-- All guards are explicit lists of integer-coefficient equalities on lengths of variables
occurring exactly once on either side. A single fixed equation and fixed rows have an
undecidable length section, even with solutions given by finite lists of actual words. -/
theorem fixed_equality_length_section :
    ∃ (q : Equation) (j : ℕ), q.Strict ∧ j ∈ wordVars q.lhs ∧ j ∈ wordVars q.rhs ∧
      (∀ e : ℕ, marked q j e ↔ ((program e).eval 0).Dom) ∧
      ¬ ComputablePred (fun e : ℕ => (pinRow q j e).Sat) := by
  obtain ⟨k,Q,_,_,universality⟩ := exists_universal_quartic_code
  let F := codedFormula k Q
  let m := compile F
  let i := programPort k
  let visible := materialize m
  let v : visible.V := .inl i
  let nn := EqualityOnly.normalize visible
  let j := nn.name (Sum.inl v)
  let q := Equation.encode visible
  have agrees (e : ℕ) : marked q j e ↔ ((program e).eval 0).Dom := by
    have h0 := (encodeMarked visible v e).trans (materializedMarked m i e)
    change marked q j e ↔ _ at h0
    rw [h0,Part.dom_iff_mem]
    have line : (∃ eta : Fin (2+k) → ℤ, eta i=(e:ℤ) ∧ (∀ a,0 ≤ eta a) ∧ m.Sat eta) ↔
        ∃ eta : Fin (2+k) → ℤ, eta i=(e:ℤ) ∧ F.Holds eta := by
      constructor
      · rintro ⟨eta,hi,_,hm⟩
        exact ⟨eta,hi,(compile_correct F eta).mp hm⟩
      · rintro ⟨eta,hi,hf⟩
        exact ⟨eta,hi,codedFormula_nonnegative k Q eta hf,(compile_correct F eta).mpr hf⟩
    rw [line,codedFormula_iff k Q e]
    apply exists_congr
    intro y
    exact (universality e 0 y).symm
  have hl : j∈wordVars q.lhs := by
    change nn.name (.inl v)∈wordVars (rename nn.name nn.lhs)
    rw [wordVars_rename]
    exact List.mem_map_of_mem (nn.covers _)
  have hr : j∈wordVars q.rhs := by
    change nn.name (.inl v)∈wordVars (rename nn.name nn.rhs)
    rw [wordVars_rename]
    exact List.mem_map_of_mem (nn.rhs_covers _)
  refine ⟨q,j,Equation.encode_strict visible,hl,hr,agrees,?_⟩
  intro computablePin
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ computablePin
  refine ⟨Encodable.encode,Primrec.encode.to_comp,?_⟩
  intro c
  have h := (pinRow_sat q j (Encodable.encode c)).trans (agrees (Encodable.encode c))
  rw [program_encode] at h
  exact h.symm

end LengthUD.H10Bridge.Rows

end

-- Source module Solutions.AtlasReduction
section
set_option autoImplicit true

set_option autoImplicit false

namespace QiaoshuLi.AtlasBridge

open LengthUD.EqualityOnly (Equation)

open LengthUD.H10Bridge.Rows (pinRow fixed_equality_length_section)

/-- The marked length is the only input-dependent part of the Atlas instance. -/
theorem pinRow_reduction (q : Equation) (j : Nat) :
    ManyOneReducible (fun e : Nat => (pinRow q j e).Sat) InputLanguage := by
  refine ⟨fun e => (equationInput (pinRow q j e)).code,
    (primrec_equationInput_bound q [(1, j)]).to_comp, ?_⟩
  intro e
  exact ((encoded_input_sat _ (by decide : 1 ≤ 2)).trans
    (equationInput_sat (pinRow q j e))).symm

/-- The Atlas language of word equations with linear length constraints is undecidable. -/
theorem inputLanguage_not_computable : ¬ ComputablePred InputLanguage := by
  obtain ⟨q, j, _, _, _, _, hard⟩ := fixed_equality_length_section
  intro h
  exact hard (ComputablePred.computable_of_manyOneReducible (pinRow_reduction q j) h)

end QiaoshuLi.AtlasBridge

end

-- Source module Solutions.Sol_TCS500_Atlas_TCS6562
set_option autoImplicit false

/-- There is no total deterministic algorithm for the Atlas word-equation
language with a conjunction of linear constraints on total variable lengths. -/
theorem solution : ¬ AtlasA.TCS6562 := by
  intro h
  exact QiaoshuLi.AtlasBridge.inputLanguage_not_computable
    (QiaoshuLi.AtlasBridge.recursive_computable _
      (QiaoshuLi.AtlasBridge.atlas_target_iff.mp h))
